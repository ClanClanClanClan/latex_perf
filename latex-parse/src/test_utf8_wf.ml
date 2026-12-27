(** Unit tests for [Utf8_wf], the one UTF-8 well-formedness decoder of the
    compile belt (2026-11-27 belt work, design utf8 D1). Reads no corpora: every
    input is constructed here. *)

open Latex_parse_lib
open Test_helpers
open Utf8_wf

let show (fs : finding list) =
  "["
  ^ String.concat "; "
      (List.map
         (fun f ->
           Printf.sprintf "(%d,%d,%s)" f.off f.len (cls_to_string f.cls))
         fs)
  ^ "]"

let hex s =
  String.concat " "
    (List.init (String.length s) (fun i ->
         Printf.sprintf "%02x" (Char.code s.[i])))

(* Shape length announced by a lead byte C0-F7. *)
let shape_len b = if b <= 0xDF then 2 else if b <= 0xEF then 3 else 4
let is_cont b = b >= 0x80 && b <= 0xBF

(* The partition properties of [decode s]; [None] when they hold, else the first
   violation. *)
let partition_violation (s : string) : string option =
  let n = String.length s in
  let fs = decode s in
  let err = ref None in
  let fail m = if !err = None then err := Some m in
  let prev = ref 0 in
  List.iter
    (fun f ->
      if f.len < 1 || f.off < !prev || f.off + f.len > n then
        fail "findings not sorted, disjoint and in bounds"
      else (
        if not (String.is_valid_utf_8 (String.sub s !prev (f.off - !prev))) then
          fail "a gap between findings is ill-formed";
        for j = f.off to f.off + f.len - 1 do
          if Char.code s.[j] < 0x80 then fail "a finding contains an ASCII byte"
        done;
        let b = Char.code s.[f.off] in
        let conts_ok =
          let ok = ref true in
          for j = f.off + 1 to f.off + f.len - 1 do
            if not (is_cont (Char.code s.[j])) then ok := false
          done;
          !ok
        in
        let next_not_cont =
          f.off + f.len >= n || not (is_cont (Char.code s.[f.off + f.len]))
        in
        (match f.cls with
        | Stray_continuation ->
            if not (f.len = 1 && is_cont b) then
              fail "Stray is not one 80-BF byte"
        | Bad_lead ->
            let bad = b = 0xC0 || b = 0xC1 || b >= 0xF5 in
            if not bad then fail "Bad_lead on a lead that occurs in UTF-8"
            else if b >= 0xF8 then (
              if f.len <> 1 then fail "Bad_lead F8-FF longer than 1")
            else if not (f.len < shape_len b && conts_ok && next_not_cont) then
              fail "Bad_lead C0/C1/F5-F7 is not an incomplete shape"
        | Truncated | Truncated_eof ->
            if not (b >= 0xC2 && b <= 0xF4) then fail "Truncated lead not C2-F4"
            else if not (f.len < shape_len b && conts_ok && next_not_cont) then
              fail "Truncated is not an incomplete shape"
            else if f.cls = Truncated_eof <> (f.off + f.len = n) then
              fail "Truncated_eof does not end at n (or Truncated does)"
        | Overlong | Surrogate | Above_max ->
            if not (b >= 0xC0 && b <= 0xF7 && f.len = shape_len b && conts_ok)
            then fail "a value class on an incomplete shape"
            else
              let v = value s f in
              let min_v =
                match f.len with 2 -> 0x80 | 3 -> 0x800 | _ -> 0x10000
              in
              let ok =
                match f.cls with
                | Overlong -> v < min_v
                | Surrogate -> v >= min_v && v >= 0xD800 && v <= 0xDFFF
                | _ -> v >= min_v && v > 0x10FFFF
              in
              if not ok then fail "value class does not match its value");
        prev := f.off + f.len))
    fs;
  if not (String.is_valid_utf_8 (String.sub s !prev (n - !prev))) then
    fail "the final gap is ill-formed";
  !err

let () =
  (* 1. Table test: Unicode Table 3-7 boundaries plus the Latin-1 shapes, with
     their expected findings (design/utf8/table37_expected.tsv). *)
  let table =
    [
      ("\x00", []);
      ("\x7f", []);
      ("\x80", [ (0, 1, Stray_continuation) ]);
      ("\xbf", [ (0, 1, Stray_continuation) ]);
      ("\xc0", [ (0, 1, Bad_lead) ]);
      ("\xc0\x41", [ (0, 1, Bad_lead) ]);
      ("\xc0\x80", [ (0, 2, Overlong) ]);
      ("\xc1\xbf", [ (0, 2, Overlong) ]);
      ("\xc1\xbf\xbf", [ (0, 2, Overlong); (2, 1, Stray_continuation) ]);
      ("\xc2", [ (0, 1, Truncated_eof) ]);
      ("\xc2\x41", [ (0, 1, Truncated) ]);
      ("\xc2\x80", []);
      ("\xdf\xbf", []);
      ("\xc2\xc2\x80", [ (0, 1, Truncated) ]);
      ("\xe0", [ (0, 1, Truncated_eof) ]);
      ("\xe0\x41", [ (0, 1, Truncated) ]);
      ("\xe0\x20", [ (0, 1, Truncated) ]);
      ("\xe0\x80", [ (0, 2, Truncated_eof) ]);
      ("\xe0\x80\x41", [ (0, 2, Truncated) ]);
      ("\xe0\x9f\xbf", [ (0, 3, Overlong) ]);
      ("\xe0\xa0", [ (0, 2, Truncated_eof) ]);
      ("\xe0\xa0\x80", []);
      ("\xe0\xbf\xbf", []);
      ("\xe1\x80\x80", []);
      ("\xec\xbf\xbf", []);
      ("\xed\x80\x80", []);
      ("\xed\x9f\xbf", []);
      ("\xed\xa0", [ (0, 2, Truncated_eof) ]);
      ("\xed\xbb\x20", [ (0, 2, Truncated) ]);
      ("\xed\xa0\x80", [ (0, 3, Surrogate) ]);
      ("\xed\xbf\xbf", [ (0, 3, Surrogate) ]);
      ("\xed\xa0\xbd\xed\xb8\x80", [ (0, 3, Surrogate); (3, 3, Surrogate) ]);
      ("\xee\x80\x80", []);
      ("\xef\xbf\xbf", []);
      ("\xef\xbb\xbf", []);
      ("\xf0", [ (0, 1, Truncated_eof) ]);
      ("\xf0\x8f\xbf", [ (0, 3, Truncated_eof) ]);
      ("\xf0\x8f\xbf\xbf", [ (0, 4, Overlong) ]);
      ("\xf0\x90\x80\x80", []);
      ("\xf0\x9f\x98\x80", []);
      ("\xf1\x80\x80\x80", []);
      ("\xf3\xbf\xbf\xbf", []);
      ("\xf4\x8f\xbf\xbf", []);
      ("\xf4\x90\x80\x80", [ (0, 4, Above_max) ]);
      ("\xf4\x90\x80", [ (0, 3, Truncated_eof) ]);
      ("\xf4\xbf\xbf\xbf", [ (0, 4, Above_max) ]);
      ("\xf5", [ (0, 1, Bad_lead) ]);
      ("\xf5\x80", [ (0, 2, Bad_lead) ]);
      ("\xf5\x80\x80\x80", [ (0, 4, Above_max) ]);
      ("\xf7\xbf\xbf\xbf", [ (0, 4, Above_max) ]);
      ("\xf8", [ (0, 1, Bad_lead) ]);
      ( "\xf8\x80\x80\x80\x80",
        [
          (0, 1, Bad_lead);
          (1, 1, Stray_continuation);
          (2, 1, Stray_continuation);
          (3, 1, Stray_continuation);
          (4, 1, Stray_continuation);
        ] );
      ("\xfc", [ (0, 1, Bad_lead) ]);
      ("\xfe", [ (0, 1, Bad_lead) ]);
      ("\xff", [ (0, 1, Bad_lead) ]);
      ("\xff\xfe", [ (0, 1, Bad_lead); (1, 1, Bad_lead) ]);
      ("\xe9\x20", [ (0, 1, Truncated) ]);
      ("\xe9\x93\x6f", [ (0, 2, Truncated) ]);
      ("\xe9\x96\x20", [ (0, 2, Truncated) ]);
      ("\x63\x61\x66\xe9", [ (3, 1, Truncated_eof) ]);
      ("\xc3\xa9", []);
      ("\xc3\xa9\xa9", [ (2, 1, Stray_continuation) ]);
      ("\xe2\x80\x93", []);
      ("\xe2\x80\x78", [ (0, 2, Truncated) ]);
      (* design test 1 extras *)
      ("\xe9\x93\x94", []);
      ("\xe0 ", [ (0, 1, Truncated) ]);
    ]
  in
  List.iter
    (fun (s, want) ->
      run
        ("table " ^ hex s)
        (fun tag ->
          let want = List.map (fun (off, len, cls) -> { off; len; cls }) want in
          let got = decode s in
          expect (got = want)
            (Printf.sprintf "%s: got %s, want %s" tag (show got) (show want))))
    table;

  (* rule_id is the D2 partition *)
  run "rule_id partition" (fun tag ->
      expect
        (List.map rule_id
           [
             Bad_lead;
             Above_max;
             Stray_continuation;
             Truncated;
             Truncated_eof;
             Overlong;
             Surrogate;
           ]
        = [
            "ENC-001";
            "ENC-001";
            "ENC-005";
            "ENC-005";
            "ENC-005";
            "ENC-006";
            "ENC-009";
          ])
        tag);
  run "utf16_bom" (fun tag ->
      expect
        (utf16_bom "\xff\xfex"
        && utf16_bom "\xfe\xff"
        && (not (utf16_bom "\xff"))
        && not (utf16_bom "x\xff\xfe"))
        tag);
  run "value of complete shapes" (fun tag ->
      let v s = match decode s with [ f ] -> value s f | _ -> -1 in
      expect
        (v "\xe0\x81\x81" = 0x41
        && v "\xf0\x80\x80\xaf" = 0x2F
        && v "\xed\xa0\x80" = 0xD800
        && v "\xf4\x90\x80\x80" = 0x110000
        && v "\xf7\xbf\xbf\xbf" = 0x1FFFFF
        && v "\xf0\x8d\xa0\x80" = 0xD800)
        tag);

  (* 2. Oracle: decode s = [] <=> String.is_valid_utf_8 s, plus 3. the partition
     properties, on exhaustive short strings, every lead followed by three edge
     bytes, and seeded random strings mostly from 80-FF. *)
  let oracle_fail = ref 0 and partition_fail = ref 0 and checked = ref 0 in
  let first = ref "" in
  let check_one ?(partition = true) s =
    incr checked;
    if decode s = [] <> String.is_valid_utf_8 s then (
      if !oracle_fail = 0 then first := "oracle: " ^ hex s;
      incr oracle_fail);
    if partition then
      match partition_violation s with
      | None -> ()
      | Some m ->
          if !partition_fail = 0 then first := m ^ ": " ^ hex s;
          incr partition_fail
  in
  for a = 0 to 255 do
    check_one (String.make 1 (Char.chr a));
    for b = 0 to 255 do
      check_one (String.init 2 (fun i -> Char.chr (if i = 0 then a else b)))
    done
  done;
  (* all 3-byte strings: the oracle only (16.7M), the partition on a stride *)
  let buf = Bytes.create 3 in
  for a = 0 to 255 do
    Bytes.set buf 0 (Char.chr a);
    for b = 0 to 255 do
      Bytes.set buf 1 (Char.chr b);
      for c = 0 to 255 do
        Bytes.set buf 2 (Char.chr c);
        let s = Bytes.to_string buf in
        check_one ~partition:(c land 15 = 0) s
      done
    done
  done;
  let edges =
    [|
      0x00;
      0x41;
      0x7F;
      0x80;
      0x8F;
      0x90;
      0x9F;
      0xA0;
      0xBF;
      0xC0;
      0xC2;
      0xE0;
      0xED;
      0xF0;
      0xF4;
      0xF5;
      0xFF;
    |]
  in
  for lead = 0xC0 to 0xFF do
    Array.iter
      (fun x ->
        Array.iter
          (fun y ->
            Array.iter
              (fun z ->
                check_one
                  (String.init 4 (fun i ->
                       Char.chr
                         (match i with 0 -> lead | 1 -> x | 2 -> y | _ -> z))))
              edges)
          edges)
      edges
  done;
  Random.init 20261127;
  let ascii = [| 0x00; 0x20; 0x25; 0x41; 0x5C; 0x7B; 0x7D; 0x7F |] in
  for _ = 1 to 100_000 do
    let len = 1 + Random.int 12 in
    check_one
      (String.init len (fun _ ->
           if Random.int 10 < 8 then Char.chr (0x80 + Random.int 128)
           else Char.chr ascii.(Random.int (Array.length ascii))))
  done;
  run "oracle: decode s = [] iff String.is_valid_utf_8 s" (fun tag ->
      (* 256 + 65,536 + 16,777,216 + 64 * 17^3 + 100,000 strings *)
      expect
        (!oracle_fail = 0 && !checked = 17_257_440)
        (Printf.sprintf "%s: %d of %d strings disagree (first %s)" tag
           !oracle_fail !checked !first));
  run "partition: sorted, disjoint, gaps well-formed, classes meet definitions"
    (fun tag ->
      expect (!partition_fail = 0)
        (Printf.sprintf "%s: %d violations (first %s)" tag !partition_fail
           !first));

  (* D7: the ^^ view (O9) *)
  let hv ?(skip = []) s = hathat_view s ~skip in
  List.iter
    (fun (inp, want) ->
      run
        ("hathat_view " ^ String.escaped inp)
        (fun tag ->
          let got = hv inp in
          expect (got = want)
            (Printf.sprintf "%s: got %S, want %S" tag got want)))
    [
      ("^^ff", "\xff");
      ("^^c3^^a9", "\xc3\xa9");
      ("^^5e^ff", "\xff");
      ("^^M", "\r");
      ("^^?", "\x7f");
      ("^^5C", "uC");
      ("^^^^^^", "\x1e\x1e");
      ("a ^^c3 b", "a \xc3 b");
      ("no carets", "no carets");
      ("x^y^^", "x^y^^");
    ];
  run "hathat_view leaves a skip range alone" (fun tag ->
      let s = "\\verb|^^ff| ^^ff" in
      (* the \verb range is [0, 11) *)
      expect (hv ~skip:[ (0, 11) ] s = "\\verb|^^ff| \xff") tag);
  run "hathat_view returns the same string when there is no ^^" (fun tag ->
      let s = "plain text" in
      expect (hv s == s) tag);

  finalise "utf8-wf"
