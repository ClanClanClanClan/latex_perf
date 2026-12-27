(* Utf8_wf — the ONE UTF-8 well-formedness decoder of the compile belt.

   Every byte of the input lies in exactly one UNIT. A unit is an ASCII byte, a
   well-formed multi-byte sequence (never reported), or one reported FINDING. A
   lead byte consumes the continuation bytes (80-BF) that follow it, up to the
   length its bit pattern announces; it never consumes an ASCII byte, so no
   finding contains '%', a line end, a brace or a backslash, and any offset
   filter keeps or drops whole findings.

   decode s = [] iff s is well-formed UTF-8 per Unicode Table 3-7 (the stdlib's
   String.is_valid_utf_8 is the test oracle). The executable specification this
   mirrors is design/utf8/tools/utf8_wf_ref.py of the 2026-11-27 belt work.

   ENC-001/005/006/009 used to be four separate hand-written scans with
   overlapping and inconsistent ideas of a "sequence": three of them reported
   the same stray byte, none of them applied the narrowed second-byte ranges of
   E0/ED/F0/F4, and a complete F5-F7 or F4 90.. shape was accepted by all four
   (a measured false READY: pdflatex refuses U+110000 and the bytes F5-F7). *)

type cls =
  | Stray_continuation
  | Bad_lead
  | Truncated
  | Truncated_eof
  | Overlong
  | Surrogate
  | Above_max

type finding = { off : int; len : int; cls : cls }

let is_cont b = b >= 0x80 && b <= 0xBF

let decode (s : string) : finding list =
  let n = String.length s in
  let out = ref [] in
  let i = ref 0 in
  while !i < n do
    let b = Char.code (String.unsafe_get s !i) in
    if b <= 0x7F then incr i
    else if b <= 0xBF then (
      out := { off = !i; len = 1; cls = Stray_continuation } :: !out;
      incr i)
    else if b >= 0xF8 then (
      out := { off = !i; len = 1; cls = Bad_lead } :: !out;
      incr i)
    else
      let l = if b <= 0xDF then 2 else if b <= 0xEF then 3 else 4 in
      let k = ref 0 in
      while
        !k < l - 1
        && !i + 1 + !k < n
        && is_cont (Char.code (String.unsafe_get s (!i + 1 + !k)))
      do
        incr k
      done;
      let span = 1 + !k in
      let cls =
        if !k = l - 1 then (
          (* complete shape: classify the decoded value *)
          let v = ref (b land (0x7F lsr l)) in
          for j = 1 to l - 1 do
            v :=
              (!v lsl 6) lor (Char.code (String.unsafe_get s (!i + j)) land 0x3F)
          done;
          let min_v = match l with 2 -> 0x80 | 3 -> 0x800 | _ -> 0x10000 in
          if !v < min_v then Some Overlong
          else if !v >= 0xD800 && !v <= 0xDFFF then Some Surrogate
          else if !v > 0x10FFFF then Some Above_max
          else None)
        else if b = 0xC0 || b = 0xC1 || b >= 0xF5 then
          (* a byte that never occurs in UTF-8, with an incomplete shape *)
          Some Bad_lead
        else if !i + span = n then Some Truncated_eof
        else Some Truncated
      in
      (match cls with
      | Some c -> out := { off = !i; len = span; cls = c } :: !out
      | None -> ());
      i := !i + span
  done;
  List.rev !out

let value (s : string) (f : finding) : int =
  match f.cls with
  | Overlong | Surrogate | Above_max ->
      let b = Char.code s.[f.off] in
      let v = ref (b land (0x7F lsr f.len)) in
      for j = 1 to f.len - 1 do
        v := (!v lsl 6) lor (Char.code s.[f.off + j] land 0x3F)
      done;
      !v
  | Stray_continuation | Bad_lead | Truncated | Truncated_eof ->
      invalid_arg "Utf8_wf.value: only complete shapes carry a value"

let utf16_bom (s : string) : bool =
  String.length s >= 2
  &&
  let b0 = Char.code s.[0] and b1 = Char.code s.[1] in
  (b0 = 0xFF && b1 = 0xFE) || (b0 = 0xFE && b1 = 0xFF)

let rule_id = function
  | Bad_lead | Above_max -> "ENC-001"
  | Stray_continuation | Truncated | Truncated_eof -> "ENC-005"
  | Overlong -> "ENC-006"
  | Surrogate -> "ENC-009"

let cls_to_string = function
  | Stray_continuation -> "Stray_continuation"
  | Bad_lead -> "Bad_lead"
  | Truncated -> "Truncated"
  | Truncated_eof -> "Truncated_eof"
  | Overlong -> "Overlong"
  | Surrogate -> "Surrogate"
  | Above_max -> "Above_max"

let has_hathat (s : string) : bool =
  let n = String.length s in
  let rec go i =
    i + 1 < n
    && ((String.unsafe_get s i = '^' && String.unsafe_get s (i + 1) = '^')
       || go (i + 1))
  in
  go 0

(* 2026-11-28 (final fix round, reviews false_not_ready F1 and regression F3):
   which ^^ sequences can change what a raw byte scanner believes TeX reads. The
   first-level decode of a "^^" at [i] (tex.web §355): two LOWERCASE hex digits
   give that byte; a following byte c below 0x80 gives c+0x40 (c < 0x40) or
   c-0x40; a following byte of 0x80 or more (or the end of input) is no ^^
   sequence at all. A decoded byte is HARMLESS iff it is TAB, LF or SPACE
   (catcode 10 or 12 in LaTeX: no comment, no escape, no group, no letter) or
   0x80 and above (an active UTF-8 byte: it can only add an encoding error,
   which the ^^ view reports). Every other decoded byte is HARMFUL: a letter or
   the at sign extends a control word (\iffals^^65 is \iffalse); backslash,
   percent, braces, brackets and the caret (a chain) change escapes, comments,
   groups and optional arguments; CR (catcode 5) drops the rest of the line; NUL
   is ignored; so do the other specials and the remaining controls. *)
let hathat_decode_at (s : string) (i : int) : (char * int) option =
  let n = String.length s in
  if i + 2 >= n || s.[i] <> '^' || s.[i + 1] <> '^' then None
  else
    let c2 = s.[i + 2] in
    let is_hex c = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') in
    let hex c =
      if c >= '0' && c <= '9' then Char.code c - 48 else Char.code c - 87
    in
    if i + 3 < n && is_hex c2 && is_hex s.[i + 3] then
      Some (Char.chr ((hex c2 * 16) + hex s.[i + 3]), 4)
    else if Char.code c2 < 0x80 then
      let k = Char.code c2 in
      Some (Char.chr (if k < 0x40 then k + 0x40 else k - 0x40), 3)
    else None

let hathat_harmless_byte (c : char) : bool =
  c = '\t' || c = '\n' || c = ' ' || Char.code c >= 0x80

let harmful_hathat_at (s : string) (i : int) : bool =
  match hathat_decode_at s i with
  | None -> false
  | Some (c, _) -> not (hathat_harmless_byte c)

let harmful_hathat (s : string) ~(skip : (int * int) list) : bool =
  let n = String.length s in
  let skip = List.sort compare skip in
  let rec go i rs =
    if i + 1 >= n then false
    else
      match rs with
      | (_, e) :: rest when e <= i -> go i rest
      | (a, e) :: _ when a <= i -> go e rs
      | _ ->
          String.unsafe_get s i = '^'
          && String.unsafe_get s (i + 1) = '^'
          && harmful_hathat_at s i
          || go (i + 1) rs
  in
  has_hathat s && go 0 skip

(* TeX's ^^ notation (tex.web §355): with '^' of catcode 7, "^^" followed by two
   LOWERCASE hex digits is that byte; otherwise "^^" followed by a character c
   below 0x80 is c+0x40 (c < 0x40) or c-0x40. The produced byte is re-examined
   (TeX goes back to [reswitch]), so "^^5e^ff" yields FF.

   The logical input stream is [pending] (a byte just produced) followed by
   s[i..]. Each replacement consumes at least three logical bytes and produces
   one, so the stream strictly shrinks: the walk is linear and terminates. A
   sequence that STARTS inside a skip range (verbatim, \verb, url: where '^' is
   not catcode 7) is copied unchanged; one that starts outside may run into a
   range, which can only over-convert. Over-conversion adds findings to a view
   that the caller unions with the raw view, and an added finding on a document
   that compiles is a false NOT-READY: callers convert only what TeX reads (the
   comment-blanked, tail-cut view) unless the harmful-^^ breaker fires. *)
let hathat_view (s : string) ~(skip : (int * int) list) : string =
  if not (has_hathat s) then s
  else
    let n = String.length s in
    let buf = Buffer.create n in
    let pending = ref None in
    let i = ref 0 in
    let skip = ref (List.sort compare skip) in
    (* the [j]-th logical byte (0 = first) *)
    let peek j =
      match !pending with
      | Some c ->
          if j = 0 then Some c
          else if !i + j - 1 < n then Some s.[!i + j - 1]
          else None
      | None -> if !i + j < n then Some s.[!i + j] else None
    in
    let consume m =
      match !pending with
      | Some _ ->
          pending := None;
          i := !i + (m - 1)
      | None -> i := !i + m
    in
    let is_hex c = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') in
    let hex c =
      if c >= '0' && c <= '9' then Char.code c - 48 else Char.code c - 87
    in
    let continue = ref true in
    while !continue do
      match peek 0 with
      | None -> continue := false
      | Some c0 -> (
          (* a range is entered only from the input, never from [pending] *)
          let in_skip =
            !pending = None
            &&
            (while
               match !skip with (_, e) :: _ when e <= !i -> true | _ -> false
             do
               skip := List.tl !skip
             done;
             match !skip with (a, _) :: _ -> a <= !i | [] -> false)
          in
          if in_skip then (
            let e = match !skip with (_, e) :: _ -> min e n | [] -> n in
            Buffer.add_substring buf s !i (e - !i);
            i := e)
          else
            match (c0, peek 1, peek 2) with
            | '^', Some '^', Some c2 -> (
                match peek 3 with
                | Some c3 when is_hex c2 && is_hex c3 ->
                    consume 4;
                    pending := Some (Char.chr ((hex c2 * 16) + hex c3))
                | _ when Char.code c2 < 0x80 ->
                    consume 3;
                    let k = Char.code c2 in
                    pending :=
                      Some (Char.chr (if k < 0x40 then k + 0x40 else k - 0x40))
                | _ ->
                    Buffer.add_char buf c0;
                    consume 1)
            | _ ->
                Buffer.add_char buf c0;
                consume 1)
    done;
    Buffer.contents buf
