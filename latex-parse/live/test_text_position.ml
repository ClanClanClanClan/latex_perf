(* Test of [Text_position]: where a byte offset falls in a text.

   It checks the module in four ways.

   First, on short texts written by hand, against answers written by hand.

   Second, on texts built from pieces whose widths are known, against positions
   computed from the list of pieces, without decoding anything.

   Third, on texts that hold bytes that are not valid UTF-8, against a slow
   function that walks the text from its first byte.

   Fourth, against the checker's reader, and against a copy of the conversion
   that the design gives for the command line's [--places] option.

   The texts are made here. Nothing is read from a file. *)

open Latex_parse_live.Text_position

let fails = ref 0
let checks = ref 0

let check (what : string) (ok : bool) : unit =
  incr checks;
  if not ok then (
    incr fails;
    if !fails <= 40 then Printf.eprintf "FAIL %s\n%!" what)

let show_position = function
  | None -> "none"
  | Some { line; column } -> Printf.sprintf "%d:%d" line column

let show_end = function Newline_only -> "newline" | Editor -> "editor"

let show_unit = function
  | Bytes -> "bytes"
  | Code_points -> "code-points"
  | Utf16_units -> "utf16"

let all_ends = [ Newline_only; Editor ]
let all_units = [ Bytes; Code_points; Utf16_units ]

(* [expect text line_end unit off line column] checks one answer. *)
let expect (text : string) (le : line_end) (u : column_unit) (off : int)
    (want : position option) : unit =
  let got = position (of_string text) le u off in
  check
    (Printf.sprintf "%S %s %s offset %d: got %s, expected %s" text (show_end le)
       (show_unit u) off (show_position got) (show_position want))
    (got = want)

let at line column = Some { line; column }

(* ── 1. Short texts with answers written by hand ─────────────────────── *)

let by_hand () =
  (* Plain text: every unit and both conventions agree. *)
  let plain = "abc\ndef" in
  List.iter
    (fun le ->
      List.iter
        (fun u ->
          expect plain le u 0 (at 0 0);
          expect plain le u 3 (at 0 3);
          expect plain le u 4 (at 1 0);
          expect plain le u 5 (at 1 1);
          (* The offset equal to the length is the end of the text. *)
          expect plain le u 7 (at 1 3);
          expect plain le u 8 None;
          expect plain le u (-1) None)
        all_units)
    all_ends;
  check "plain: length" (length (of_string plain) = 7);
  check "plain: valid" (is_valid_utf8 (of_string plain));
  check "plain: line and column from 1"
    (line_column_from_1 (of_string plain) 5 = Some (2, 2));

  (* One character of 2 bytes (e acute), one of 3 (euro sign), one of 4 (a
     face). The offsets of the characters: a 0, e acute 1, euro 3, face 6, b 10;
     the text is 11 bytes long. *)
  let wide = "a\xc3\xa9\xe2\x82\xac\xf0\x9f\x98\x80b" in
  check "wide: valid" (is_valid_utf8 (of_string wide));
  check "wide: length" (length (of_string wide) = 11);
  List.iter
    (fun le ->
      expect wide le Bytes 1 (at 0 1);
      expect wide le Code_points 1 (at 0 1);
      expect wide le Utf16_units 1 (at 0 1);
      expect wide le Bytes 3 (at 0 3);
      expect wide le Code_points 3 (at 0 2);
      expect wide le Utf16_units 3 (at 0 2);
      expect wide le Bytes 6 (at 0 6);
      expect wide le Code_points 6 (at 0 3);
      expect wide le Utf16_units 6 (at 0 3);
      (* After the face: it is one code point and two UTF-16 units. *)
      expect wide le Bytes 10 (at 0 10);
      expect wide le Code_points 10 (at 0 4);
      expect wide le Utf16_units 10 (at 0 5);
      expect wide le Bytes 11 (at 0 11);
      expect wide le Code_points 11 (at 0 5);
      expect wide le Utf16_units 11 (at 0 6);
      (* An offset inside a character gets the column of its first byte. *)
      expect wide le Bytes 2 (at 0 1);
      expect wide le Code_points 2 (at 0 1);
      expect wide le Bytes 5 (at 0 3);
      expect wide le Utf16_units 4 (at 0 2);
      List.iter
        (fun off ->
          expect wide le Bytes off (at 0 6);
          expect wide le Code_points off (at 0 3);
          expect wide le Utf16_units off (at 0 3))
        [ 7; 8; 9 ])
    all_ends;
  List.iter
    (fun (off, want) ->
      check
        (Printf.sprintf "wide: boundary at %d" off)
        (on_char_boundary (of_string wide) off = want))
    [
      (0, true);
      (1, true);
      (2, false);
      (3, true);
      (4, false);
      (5, false);
      (6, true);
      (7, false);
      (8, false);
      (9, false);
      (10, true);
      (11, true);
      (12, false);
      (-1, false);
    ];
  (* The line and column from 1 count plain bytes: no move to the first byte of
     the character. *)
  check "wide: line and column from 1 inside a character"
    (line_column_from_1 (of_string wide) 8 = Some (1, 9));

  (* The same characters on a second line: the columns start again. *)
  let two = "x\n\xc3\xa9\xf0\x9f\x98\x80y" in
  List.iter
    (fun le ->
      expect two le Bytes 8 (at 1 6);
      expect two le Code_points 8 (at 1 2);
      expect two le Utf16_units 8 (at 1 3))
    all_ends;

  (* "\r\n" ends one line under both conventions. Under the newline-only
     convention the "\r" is a character of the line. *)
  let crlf = "a\r\nb" in
  List.iter
    (fun u ->
      List.iter
        (fun le ->
          expect crlf le u 1 (at 0 1);
          (* Between the two bytes of the pair: still the first line. *)
          expect crlf le u 2 (at 0 2);
          expect crlf le u 3 (at 1 0);
          expect crlf le u 4 (at 1 1))
        all_ends)
    all_units;

  (* A "\r" that no "\n" follows ends a line for an editor only. *)
  let cr = "a\rb" in
  List.iter
    (fun u ->
      expect cr Editor u 1 (at 0 1);
      expect cr Editor u 2 (at 1 0);
      expect cr Editor u 3 (at 1 1);
      expect cr Newline_only u 2 (at 0 2);
      expect cr Newline_only u 3 (at 0 3))
    all_units;
  let cr_last = "a\r" in
  expect cr_last Editor Bytes 2 (at 1 0);
  expect cr_last Newline_only Bytes 2 (at 0 2);
  (* "\r\r\n": the first "\r" ends a line alone, then the pair ends one. *)
  let cr_crlf = "\r\r\n" in
  expect cr_crlf Editor Bytes 0 (at 0 0);
  expect cr_crlf Editor Bytes 1 (at 1 0);
  expect cr_crlf Editor Bytes 2 (at 1 1);
  expect cr_crlf Editor Bytes 3 (at 2 0);
  expect cr_crlf Newline_only Bytes 2 (at 0 2);
  expect cr_crlf Newline_only Bytes 3 (at 1 0);
  (* "\n\r": two line ends for an editor, one for the reader. *)
  let lf_cr = "\n\rz" in
  expect lf_cr Editor Bytes 2 (at 2 0);
  expect lf_cr Newline_only Bytes 2 (at 1 1);

  (* The empty text. *)
  let empty = of_string "" in
  check "empty: length" (length empty = 0);
  check "empty: valid" (is_valid_utf8 empty);
  check "empty: boundary at 0" (on_char_boundary empty 0);
  check "empty: no boundary at 1" (not (on_char_boundary empty 1));
  check "empty: line and column from 1"
    (line_column_from_1 empty 0 = Some (1, 1));
  check "empty: nothing at 1" (line_column_from_1 empty 1 = None);
  check "empty: nothing at -1" (line_column_from_1 empty (-1) = None);
  List.iter
    (fun le ->
      List.iter
        (fun u ->
          expect "" le u 0 (at 0 0);
          expect "" le u 1 None;
          expect "" le u (-1) None)
        all_units)
    all_ends;

  (* A text that ends with a line end has an empty last line. *)
  let ended = "ab\n" in
  expect ended Newline_only Bytes 3 (at 1 0);
  expect ended Editor Bytes 3 (at 1 0);
  check "ended: line and column from 1"
    (line_column_from_1 (of_string ended) 3 = Some (2, 1));

  (* Bytes that are not valid UTF-8. "\xff" can start no character: it is one
     failed step. "\xe2\x82" is the start of a 3-byte character cut short: the
     standard library reads the two bytes as one failed step. *)
  let bad = "a\xffb" in
  check "bad: not valid" (not (is_valid_utf8 (of_string bad)));
  expect bad Newline_only Bytes 2 (at 0 2);
  expect bad Newline_only Code_points 2 (at 0 2);
  expect bad Newline_only Utf16_units 2 (at 0 2);
  check "bad: boundary after the byte" (on_char_boundary (of_string bad) 2);
  let cut = "\xe2\x82a\n\x80\x80z" in
  check "cut: not valid" (not (is_valid_utf8 (of_string cut)));
  expect cut Newline_only Bytes 1 (at 0 0);
  expect cut Newline_only Bytes 2 (at 0 2);
  expect cut Newline_only Code_points 2 (at 0 1);
  expect cut Newline_only Utf16_units 2 (at 0 1);
  expect cut Newline_only Code_points 3 (at 0 2);
  check "cut: inside the failed step" (not (on_char_boundary (of_string cut) 1));
  (* Two bytes that can only continue a character: two failed steps. *)
  expect cut Newline_only Code_points 5 (at 1 1);
  expect cut Newline_only Code_points 6 (at 1 2);
  expect cut Newline_only Utf16_units 6 (at 1 2);
  expect cut Newline_only Bytes 6 (at 1 2);
  check "cut: boundary between the two" (on_char_boundary (of_string cut) 5);

  (* The two ends of a place. *)
  let t = of_string wide in
  check "range: two ends"
    (range t Editor Utf16_units (6, 10)
    = Some ({ line = 0; column = 3 }, { line = 0; column = 5 }));
  check "range: no width is allowed"
    (range t Editor Bytes (3, 3)
    = Some ({ line = 0; column = 3 }, { line = 0; column = 3 }));
  check "range: stop before start" (range t Editor Bytes (6, 3) = None);
  check "range: stop after the text" (range t Editor Bytes (6, 12) = None);
  check "range: start before the text" (range t Editor Bytes (-1, 3) = None);
  let lines = of_string "ab\ncd\nef" in
  check "range: over two lines"
    (range lines Newline_only Bytes (1, 7)
    = Some ({ line = 0; column = 1 }, { line = 2; column = 1 }))

(* ── Numbers that look random and are the same at every run ──────────── *)

let seed = ref 20261231

let pick (bound : int) : int =
  seed := ((!seed * 1103515245) + 12345) land 0x3FFFFFFF;
  (!seed lsr 8) mod bound

(* ── 2. Texts built from pieces of known width ───────────────────────── *)

(* A piece: its bytes, and how many code points and UTF-16 units it is. Each
   piece is one character. *)
type piece = { bytes : string; points : int; units : int }

let pieces : piece array =
  [|
    { bytes = "a"; points = 1; units = 1 };
    { bytes = " "; points = 1; units = 1 };
    { bytes = "\\"; points = 1; units = 1 };
    { bytes = "\t"; points = 1; units = 1 };
    { bytes = "\n"; points = 1; units = 1 };
    { bytes = "\r"; points = 1; units = 1 };
    { bytes = "\xc3\xa9"; points = 1; units = 1 };
    { bytes = "\xe2\x82\xac"; points = 1; units = 1 };
    { bytes = "\xef\xbf\xbd"; points = 1; units = 1 };
    { bytes = "\xf0\x9f\x98\x80"; points = 1; units = 2 };
    { bytes = "\xf4\x8f\xbf\xbf"; points = 1; units = 2 };
  |]

(* The expected position of every offset of the text that the pieces make, from
   offset 0 to the length. It is computed from the pieces alone. *)
let expected_from_pieces (ps : piece list) (le : line_end) (u : column_unit) :
    position array =
  let out = ref [] in
  let line = ref 0 and column = ref 0 in
  let rec go = function
    | [] -> out := { line = !line; column = !column } :: !out
    | p :: rest ->
        (* Every byte of the piece has the position of its first byte. *)
        String.iter
          (fun _ -> out := { line = !line; column = !column } :: !out)
          p.bytes;
        let next_is_newline =
          match rest with q :: _ -> q.bytes = "\n" | [] -> false
        in
        let ends_line =
          p.bytes = "\n"
          || (le = Editor && p.bytes = "\r" && not next_is_newline)
        in
        (if ends_line then (
           incr line;
           column := 0)
         else
           column :=
             !column
             +
             match u with
             | Bytes -> String.length p.bytes
             | Code_points -> p.points
             | Utf16_units -> p.units);
        go rest
  in
  go ps;
  Array.of_list (List.rev !out)

let from_pieces () =
  let texts = ref 0 in
  for _ = 1 to 400 do
    let n = pick 40 in
    let ps = List.init n (fun _ -> pieces.(pick (Array.length pieces))) in
    let text = String.concat "" (List.map (fun p -> p.bytes) ps) in
    let t = of_string text in
    incr texts;
    check (Printf.sprintf "pieces %S: valid" text) (is_valid_utf8 t);
    List.iter
      (fun le ->
        List.iter
          (fun u ->
            let want = expected_from_pieces ps le u in
            check
              (Printf.sprintf "pieces %S: one expected position per offset" text)
              (Array.length want = String.length text + 1);
            Array.iteri
              (fun off w ->
                let got = position t le u off in
                check
                  (Printf.sprintf
                     "pieces %S %s %s offset %d: got %s, expected %s" text
                     (show_end le) (show_unit u) off (show_position got)
                     (show_position (Some w)))
                  (got = Some w))
              want)
          all_units)
      all_ends;
    (* An offset is on a boundary exactly when a piece starts there, or the text
       ends there. *)
    let starts = Array.make (String.length text + 2) false in
    let off = ref 0 in
    List.iter
      (fun p ->
        starts.(!off) <- true;
        off := !off + String.length p.bytes)
      ps;
    starts.(!off) <- true;
    Array.iteri
      (fun o want ->
        check
          (Printf.sprintf "pieces %S: boundary at %d" text o)
          (on_char_boundary t o = want))
      starts
  done;
  check "pieces: texts were made" (!texts = 400)

(* ── 3. Any bytes, against a slow walk from the first byte ───────────── *)

(* The position of [off], found by reading the text one character at a time from
   its first byte, as the standard library decodes it. *)
let slow_position (s : string) (le : line_end) (u : column_unit) (off : int) :
    position option =
  let n = String.length s in
  if off < 0 || off > n then None
  else
    let line = ref 0 and column = ref 0 and i = ref 0 in
    let inside = ref false in
    while (not !inside) && !i < off do
      let d = String.get_utf_8_uchar s !i in
      let len = Uchar.utf_decode_length d in
      if !i + len > off then inside := true
      else
        let c = s.[!i] in
        let ends_line =
          c = '\n'
          || (le = Editor && c = '\r' && not (!i + 1 < n && s.[!i + 1] = '\n'))
        in
        (if ends_line then (
           incr line;
           column := 0)
         else
           column :=
             !column
             +
             match u with
             | Bytes -> len
             | Code_points -> 1
             | Utf16_units ->
                 if Uchar.to_int (Uchar.utf_decode_uchar d) >= 0x10000 then 2
                 else 1);
        i := !i + len
    done;
    Some { line = !line; column = !column }

let slow_boundary (s : string) (off : int) : bool =
  let n = String.length s in
  if off < 0 || off > n then false
  else
    let i = ref 0 in
    while !i < off do
      i := !i + Uchar.utf_decode_length (String.get_utf_8_uchar s !i)
    done;
    !i = off

(* The conversion that the design gives for the command line's [--places]
   option, copied here. [line_column_from_1] must agree with it, because the two
   will be compared on every place the command line prints. *)
let cli_line_starts (src : string) : int array =
  let acc = ref [ 0 ] in
  String.iteri (fun i c -> if c = '\n' then acc := (i + 1) :: !acc) src;
  Array.of_list (List.rev !acc)

let cli_line_col (starts : int array) (off : int) : int * int =
  let lo = ref 0 and hi = ref (Array.length starts) in
  while !hi - !lo > 1 do
    let mid = (!lo + !hi) / 2 in
    if starts.(mid) <= off then lo := mid else hi := mid
  done;
  (!lo + 1, off - starts.(!lo) + 1)

(* Bytes chosen to break UTF-8 often: starts of characters without their rest,
   bytes that can only continue a character, bytes that are never allowed, and
   line ends between them. *)
let hard_bytes =
  "a \n\
   \r\n\
   \r\xc3\xa9\xe2\x82\xac\xf0\x9f\x98\x80\x80\xbf\xc0\xc1\xe0\xed\xa0\xf4\x90\xf5\xff"

let any_bytes () =
  let texts = ref 0 and invalid = ref 0 in
  for _ = 1 to 600 do
    let n = pick 48 in
    let text =
      String.init n (fun _ ->
          if pick 4 = 0 then Char.chr (pick 256)
          else hard_bytes.[pick (String.length hard_bytes)])
    in
    let t = of_string text in
    incr texts;
    if not (String.is_valid_utf_8 text) then incr invalid;
    check
      (Printf.sprintf "bytes %S: valid or not" text)
      (is_valid_utf8 t = String.is_valid_utf_8 text);
    check (Printf.sprintf "bytes %S: length" text) (length t = n);
    let starts = cli_line_starts text in
    for off = -2 to n + 2 do
      List.iter
        (fun le ->
          List.iter
            (fun u ->
              let got = position t le u off in
              let want = slow_position text le u off in
              check
                (Printf.sprintf "bytes %S %s %s offset %d: got %s, expected %s"
                   text (show_end le) (show_unit u) off (show_position got)
                   (show_position want))
                (got = want))
            all_units)
        all_ends;
      check
        (Printf.sprintf "bytes %S: boundary at %d" text off)
        (on_char_boundary t off = slow_boundary text off);
      let want_1 =
        if 0 <= off && off <= n then Some (cli_line_col starts off) else None
      in
      check
        (Printf.sprintf "bytes %S: line and column from 1 at %d" text off)
        (line_column_from_1 t off = want_1);
      (* On a boundary the line and column from 1 are the newline-only position
         in bytes, plus one each. *)
      if slow_boundary text off then
        check
          (Printf.sprintf "bytes %S: the two byte answers agree at %d" text off)
          (match
             (position t Newline_only Bytes off, line_column_from_1 t off)
           with
          | Some { line; column }, Some (l, c) -> l = line + 1 && c = column + 1
          | _ -> false)
    done;
    (* Places: every pair of two offsets taken near the text. *)
    for _ = 1 to 6 do
      let a = pick (n + 3) - 1 and b = pick (n + 3) - 1 in
      let want =
        if b < a then None
        else
          match
            ( slow_position text Editor Utf16_units a,
              slow_position text Editor Utf16_units b )
          with
          | Some x, Some y -> Some (x, y)
          | _ -> None
      in
      check
        (Printf.sprintf "bytes %S: place %d to %d" text a b)
        (range t Editor Utf16_units (a, b) = want)
    done
  done;
  check "bytes: texts were made" (!texts = 600);
  (* The texts must really exercise bytes that are not valid UTF-8. *)
  check "bytes: at least 300 of the texts are not valid UTF-8" (!invalid >= 300)

(* ── 4. Against the checker's reader ─────────────────────────────────── *)

(* The reader counts lines from 1 and columns from 0, in bytes, and a line ends
   at "\n" only. So the line and column from 1 of a position the reader reports
   must be its line and its column plus one. The texts have no end of the
   document environment: after the top-level one the reader jumps to the end of
   the text without counting. *)
let reader_texts =
  [
    "plain words\non two lines\n";
    "\\section{One}\n\n\
     Some $x^2$ and \\emph{more}.\n\n\
     \\begin{itemize}\n\
     \\item a\n\
     \\item b\n\
     \\end{itemize}\n";
    "caf\xc3\xa9 \xe2\x82\xac 5 \xf0\x9f\x98\x80\n\
     \\textbf{na\xc3\xafve} % c\n\
     next \\cite{k}\n";
    "a\r\nb\r\n\\emph{c}\r\n$d$\r\n";
    "one\rtwo\r\\emph{three}\n$four$\n";
    "\\begin{equation}\n\
     x = 1\n\
     \\end{equation}\n\
     text\n\
     \\begin{verbatim}\n\
     $ { \\ \n\
     \\end{verbatim}\n\
     after\n";
    "open $math never closes\nand more\n";
    "\\begin{itemize}\n\\item never closed\n";
    "first\n\\end{itemize}\nsecond \\end{center}\nthird\n";
    "\n\n\n   \n\\[ a \\]\n\\( b \\)\n{group {nested} end}\n";
    "";
    "text\n\\begin{verbatim}\nnever closed\n";
    "line one\nline two\n\\begin{equation}\nx = \xc3\xa9\n";
    "a\n\\[ never closed\n";
    "a\nb \\( never closed\n";
    "\\begin{center}\nx\n\\end{quote}\ny\n";
    "last line \\verb";
    "\\title{A \xe2\x82\xac title}\n\
     \\author{B}\n\
     \\maketitle\n\n\
     \\section{S}\n\
     Words, \\ref{a}, \\cite{b} and \\footnote{note}.\n\n\
     \\subsection{T}\n\
     More words~here; $a+b$; \\textit{it}; \\textbf{bf}.\n";
  ]

let against_reader () =
  let compared = ref 0 and errors = ref 0 in
  List.iter
    (fun text ->
      let t = of_string text in
      let nodes, errs = Latex_parse_lib.Parser_l2.parse_located text in
      let same (what : string) (loc : Latex_parse_lib.Parser_l2.loc) =
        incr compared;
        check
          (Printf.sprintf "reader %S: %s at offset %d (reader %d:%d)" text what
             loc.offset loc.line loc.col)
          (line_column_from_1 t loc.offset = Some (loc.line, loc.col + 1))
      in
      List.iter
        (fun (n : Latex_parse_lib.Parser_l2.located_node) -> same "node" n.loc)
        nodes;
      List.iter
        (fun (_, loc) ->
          incr errors;
          same "error" loc)
        errs)
    reader_texts;
  (* The comparison must have had something to compare. *)
  check
    (Printf.sprintf "reader: 100 positions or more were compared (%d)" !compared)
    (!compared >= 100);
  check
    (Printf.sprintf "reader: 8 errors or more were compared (%d)" !errors)
    (!errors >= 8)

let () =
  by_hand ();
  from_pieces ();
  any_bytes ();
  against_reader ();
  if !checks < 100_000 then (
    incr fails;
    Printf.eprintf "FAIL: only %d checks ran\n%!" !checks);
  if !fails > 0 then (
    Printf.eprintf "[text-position] %d failure(s) in %d checks\n%!" !fails
      !checks;
    exit 1)
  else Printf.printf "[text-position] PASS %d checks\n%!" !checks
