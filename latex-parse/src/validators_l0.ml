open Validators_common
include Validators_l0_typo

(* STRUCT family: document-structure rules (PR #241 p1.3, memo §10). Previously
   these ran with ad-hoc lowercase IDs (no_tabs, etc.) and bypassed the
   rule-contract drift gate via an is_catalogue_id filter. Renamed to the
   FAMILY-NNN convention so every runtime rule has a contract. *)

(* STRUCT-003: Tab characters found.

   Fix producer (v27.1.21): replace each hard TAB (0x09) with a single space,
   but ONLY outside protected regions — verbatim / \verb / comment / url / math
   — via [mk_result_with_fix_exempt], which drops any edit whose offset lands in
   an exempt range. This is the complement of VERB-002 (which deliberately
   expands tabs INSIDE verbatim to 4 spaces): STRUCT-003 owns the body-text
   tabs, VERB-002 owns the verbatim ones, so the two never fight over the same
   byte. One space per tab keeps byte length identical (offset-stable). The
   diagnostic count and Error severity are unchanged (every tab is still
   tallied); only the fix is withheld in protected regions. Idempotent: a space
   is not a tab. *)
let no_tabs : rule =
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    let edits = ref [] in
    for i = 0 to n - 1 do
      if s.[i] = '\t' then (
        incr cnt;
        edits :=
          Cst_edit.replace ~start_offset:i ~end_offset:(i + 1) " " :: !edits)
    done;
    if !cnt > 0 then
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"STRUCT-003" ~severity:Error
           ~message:"Tab characters found" ~count:!cnt ~fix:(List.rev !edits))
    else None
  in
  { id = "STRUCT-003"; run; languages = [] }

let require_documentclass : rule =
  let run s =
    let pilot_mode =
      match Sys.getenv_opt "L0_VALIDATORS" with
      | Some ("1" | "true" | "TRUE" | "on" | "ON" | "pilot" | "PILOT") -> true
      | _ -> false
    in
    if pilot_mode then None
    else if contains_substring s "\\documentclass" then None
    else if not (contains_substring s "\\begin{document}") then
      (* OPEN-071. A file with neither \documentclass NOR \begin{document} is an
         \input FRAGMENT, not a broken root -- a fragment having no preamble is
         the entire point of a fragment. This rule used to fire on every one of
         them and INSERT \documentclass{article} at byte 0, which is how a user
         running the tool across their project destroys it: the parent then hits
         `! LaTeX Error: Two \documentclass or \documentstyle commands.` or `!
         LaTeX Error: Can be used only in preamble.` MEASURED over 40
         deterministically-sampled real arXiv papers, of which 30 compile at the
         pin: the default --apply-fixes broke 19, and 11 of those 19 failed with
         exactly those two errors -- the single largest cause, ahead of every
         other producer.

         A genuine broken root still fires: a file WITH \begin{document} but
         WITHOUT \documentclass really is missing its preamble, and pdflatex
         really does refuse it. That is the case this rule is for. *)
      None
    else
      (* v26.3 §3 item A: BOM-aware insertion. If the source begins with a UTF-8
         BOM (EF BB BF, 3 bytes), insert AFTER it so the BOM stays at byte 0 of
         the output. Otherwise insert at byte 0. *)
      let n = String.length s in
      let has_bom =
        n >= 3
        && Char.code s.[0] = 0xEF
        && Char.code s.[1] = 0xBB
        && Char.code s.[2] = 0xBF
      in
      let insert_offset = if has_bom then 3 else 0 in
      let fix =
        [ Cst_edit.insert ~at:insert_offset "\\documentclass{article}\n" ]
      in
      Some
        (mk_result_with_fix ~id:"STRUCT-001" ~severity:Warning
           ~message:"Missing \\documentclass" ~count:1 ~fix)
  in
  { id = "STRUCT-001"; run; languages = [] }

let unmatched_braces : rule =
  let run s =
    let open String in
    let n = length s in
    let bal = ref 0 in
    for i = 0 to n - 1 do
      match s.[i] with '{' -> incr bal | '}' -> decr bal | _ -> ()
    done;
    if !bal <> 0 then
      Some
        (mk_result ~id:"STRUCT-004" ~severity:Warning
           ~message:"Unmatched braces count" ~count:(abs !bal))
    else None
  in
  { id = "STRUCT-004"; run; languages = [] }

let missing_section_title : rule =
  (* v26.3 §3 item E (deferred batch): fix replaces empty [\section{...}] braces
     with [\section{Untitled}] (preserving the existing braces, replacing only
     the empty/whitespace body). *)
  let message = "Empty section title" in
  let re_empty = Re_compat.regexp "\\\\section{[ \\t\\n]*}" in
  let collect_match_ranges re s =
    let acc = ref [] in
    let i = ref 0 in
    let n = String.length s in
    (try
       while !i < n do
         let _mr, pos = Re_compat.search_forward re s !i in
         let end_pos = Re_compat.match_end _mr in
         acc := (pos, end_pos) :: !acc;
         i := end_pos
       done
     with Not_found -> ());
    List.rev !acc
  in
  let run s =
    let ranges = collect_match_ranges re_empty s in
    if ranges = [] then None
    else
      (* For each match [(start, stop)], the literal `\section` is 8 chars, `{`
         at start+8, `}` at stop-1. Replace [start+9, stop-1) (whatever spaces
         are between the braces) with "Untitled". *)
      let fix =
        List.map
          (fun (start, stop) ->
            Cst_edit.replace ~start_offset:(start + 9) ~end_offset:(stop - 1)
              "Untitled")
          ranges
      in
      let count = List.length ranges in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"STRUCT-002" ~severity:Warning
           ~message ~count ~fix)
  in
  { id = "STRUCT-002"; run; languages = [] }

let rules_basic : rule list =
  [ no_tabs; require_documentclass; unmatched_braces; missing_section_title ]

(* ── ENC rules: encoding / Unicode character detection ─────────────── *)

(* ENC-007: Zero-width space U+200B. v27.0.22: fix producer that deletes each
   U+200B (3 bytes UTF-8: e2 80 8b). Zero-width spaces are invisible in editors
   but cause rendering quirks and copy-paste corruption — they are almost
   universally accidental in LaTeX source (typically introduced via
   web/rich-text paste). The fix simply deletes them. No math context concerns:
   U+200B is wrong everywhere in source. First fix producer in the ENC family
   beyond ENC-002 — opens 22+ ENC rules for future cycles. *)
let r_enc_007 : rule =
  let needle = "\xe2\x80\x8b" in
  let nlen = 3 in
  let run s =
    let cnt = count_substring s needle in
    if cnt > 0 then
      let offsets = find_all_non_overlapping s needle in
      let fix =
        List.map
          (fun off ->
            Cst_edit.delete ~start_offset:off ~end_offset:(off + nlen))
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"ENC-007" ~severity:Warning
           ~message:"Zero‑width space U+200B present" ~count:cnt ~fix)
    else None
  in
  { id = "ENC-007"; run; languages = [] }

(* ENC-012: C1 control characters U+0080-009F. v27.0.28: fix producer reusing
   the pre-v27.0.28 custom range scanner — extended to record offsets. All 32
   codepoints share UTF-8 prefix `\xc2` with last byte in `\x80..\x9f`. The
   custom single-pass scan is more efficient than a 32-needle list iteration
   that would scan the source 32 times.

   C1 controls are legacy ISO/IEC 6429 control codes — invisible (or
   locale-dependent) in editors and have no place in modern LaTeX source. The
   fix simply deletes them.

   Mirrors v27.0.22-v27.0.27 ENC deletion pattern but with a custom range
   scanner instead of needle-list. Severity Error preserved (higher than the
   v27.0.22-v27.0.27 ENC fixes' Warning — C1 controls can corrupt compilation
   downstream). No math context concerns. *)
let r_enc_012 : rule =
  let run s =
    let n = String.length s in
    let offsets = ref [] in
    let i = ref 0 in
    while !i < n - 1 do
      if
        Char.code s.[!i] = 0xC2
        && Char.code s.[!i + 1] >= 0x80
        && Char.code s.[!i + 1] <= 0x9F
      then (
        offsets := !i :: !offsets;
        i := !i + 2)
      else incr i
    done;
    let offsets = List.rev !offsets in
    let cnt = List.length offsets in
    if cnt > 0 then
      let fix =
        List.map
          (fun off -> Cst_edit.delete ~start_offset:off ~end_offset:(off + 2))
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"ENC-012" ~severity:Error
           ~message:"C1 control characters U+0080–009F present" ~count:cnt ~fix)
    else None
  in
  { id = "ENC-012"; run; languages = [] }

(* ENC-017: Soft hyphen U+00AD. v27.0.23: fix producer that deletes each U+00AD
   (2 bytes UTF-8: c2 ad). The soft hyphen is a discretionary line-break marker
   — invisible in editors but instructs renderers to break the word at that
   position if needed. In LaTeX source it is almost always accidental (typically
   introduced via web/rich-text paste); LaTeX has its own discretionary-break
   primitive (\-) that should be used instead. The fix simply deletes the U+00AD
   bytes; the user can re-add \- where breaks are genuinely desired. Mirrors
   v27.0.22 ENC-007 shape (single short UTF-8 needle, mechanical deletion). No
   math context concerns: U+00AD is wrong everywhere in source. *)
let r_enc_017 : rule =
  let needle = "\xc2\xad" in
  let nlen = 2 in
  let run s =
    let cnt = count_substring s needle in
    if cnt > 0 then
      let offsets = find_all_non_overlapping s needle in
      let fix =
        List.map
          (fun off ->
            Cst_edit.delete ~start_offset:off ~end_offset:(off + nlen))
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"ENC-017" ~severity:Warning
           ~message:"Soft hyphen U+00AD found in source" ~count:cnt ~fix)
    else None
  in
  { id = "ENC-017"; run; languages = [] }

(* ENC-020: Invisible formatting marks U+200E (LRM) / U+200F (RLM). v27.0.25:
   first multi-needle ENC fix producer. Deletes each U+200E (Left-to-Right Mark,
   3 bytes UTF-8 e2 80 8e) and each U+200F (Right-to-Left Mark, 3 bytes UTF-8 e2
   80 8f). Both are bidirectional control marks that influence the visual
   rendering order of mixed RTL/LTR text — invisible in editors and almost
   universally accidental in LaTeX source (typically introduced via
   web/rich-text paste). The fix simply deletes them.

   Mirrors v27.0.22 ENC-007 / v27.0.23 ENC-017 / v27.0.24 ENC-021 deletion
   shape, but extends to dual-needle (compare v27.0.17 TYPO-049 dual-needle
   pattern). Count semantic preserved (sum of both needle counts). The rewrite
   engine sorts the concatenated offset list before applying, so emit order is
   irrelevant. No math context concerns. *)
let r_enc_020 : rule =
  let lrm = "\xe2\x80\x8e" in
  let rlm = "\xe2\x80\x8f" in
  let nlen = 3 in
  let run s =
    let cnt = count_substring s lrm + count_substring s rlm in
    if cnt > 0 then
      let offsets =
        find_all_non_overlapping s lrm @ find_all_non_overlapping s rlm
      in
      let fix =
        List.map
          (fun off ->
            Cst_edit.delete ~start_offset:off ~end_offset:(off + nlen))
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"ENC-020" ~severity:Warning
           ~message:"Invisible formatting mark U+200E/U+200F present" ~count:cnt
           ~fix)
    else None
  in
  { id = "ENC-020"; run; languages = [] }

(* ENC-021: WORD JOINER U+2060. v27.0.24: fix producer that deletes each U+2060
   (3 bytes UTF-8: e2 81 a0). The WORD JOINER prevents line-breaking between
   adjacent characters; like the soft hyphen (ENC-017) and zero- width space
   (ENC-007), it is invisible in editors and almost universally accidental in
   LaTeX source. LaTeX provides ~ (NBSP) and \mbox{} for intentional
   break-prevention. The fix simply deletes the U+2060 bytes. Mirrors v27.0.22
   ENC-007 / v27.0.23 ENC-017 shape (single short UTF-8 needle, mechanical
   deletion). No math context concerns. *)
let r_enc_021 : rule =
  let needle = "\xe2\x81\xa0" in
  let nlen = 3 in
  let run s =
    let cnt = count_substring s needle in
    if cnt > 0 then
      let offsets = find_all_non_overlapping s needle in
      let fix =
        List.map
          (fun off ->
            Cst_edit.delete ~start_offset:off ~end_offset:(off + nlen))
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"ENC-021" ~severity:Warning
           ~message:"WORD JOINER U+2060 present" ~count:cnt ~fix)
    else None
  in
  { id = "ENC-021"; run; languages = [] }

(* ENC-022: Interlinear annotation chars U+FFF9-FFFB. v27.0.26: fix producer
   that deletes each interlinear annotation char in the 3-codepoint range U+FFF9
   (ANCHOR) / U+FFFA (SEPARATOR) / U+FFFB (TERMINATOR). All three are 3-byte
   UTF-8 sequences sharing the prefix `ef bf` and differing only in the third
   byte (`b9`/`ba`/`bb`). Used for Ruby-style annotations in Asian text — never
   appropriate in LaTeX source.

   Extends the v27.0.25 ENC-020 dual-needle pattern to an N-needle list:
   `List.fold_left` for the count, `List.concat_map` for the offsets. The
   rewrite engine sorts the concatenated offset list before applying, so emit
   order is irrelevant. No math context concerns. *)
let r_enc_022 : rule =
  let needles = [ "\xef\xbf\xb9"; "\xef\xbf\xba"; "\xef\xbf\xbb" ] in
  let nlen = 3 in
  let run s =
    let cnt =
      List.fold_left (fun acc n -> acc + count_substring s n) 0 needles
    in
    if cnt > 0 then
      let offsets =
        List.concat_map (fun n -> find_all_non_overlapping s n) needles
      in
      let fix =
        List.map
          (fun off ->
            Cst_edit.delete ~start_offset:off ~end_offset:(off + nlen))
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"ENC-022" ~severity:Warning
           ~message:"Interlinear annotation chars U+FFF9–FFFB detected"
           ~count:cnt ~fix)
    else None
  in
  { id = "ENC-022"; run; languages = [] }

(* ENC-023: Narrow no-break space U+202F outside French context. v27.0.33: fix
   producer that replaces each U+202F (3 bytes UTF-8: e2 80 af) with the
   canonical regular non-breaking space U+00A0 (2 bytes UTF-8: c2 a0). Both
   preserve the no-break property; U+00A0 is the conventional NBSP outside
   French typography (where U+202F is the narrow variant used for thin spacing
   before colon/semicolon/etc.). The rule message implies the user mistakenly
   used the French-typography variant outside French context.

   Replace 3 bytes with 2 bytes. Severity Warning preserved.

   Mirrors v27.0.30 ENC-013 transformational pattern (replaces N bytes with M,
   where N != M). *)
let r_enc_023 : rule =
  let needle = "\xe2\x80\xaf" in
  let nlen = 3 in
  let replacement = "\xc2\xa0" in
  let run s =
    let cnt = count_substring s needle in
    if cnt > 0 then
      let offsets = find_all_non_overlapping s needle in
      let fix =
        List.map
          (fun off ->
            Cst_edit.replace ~start_offset:off ~end_offset:(off + nlen)
              replacement)
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"ENC-023" ~severity:Warning
           ~message:"NARROW NB‑SPACE U+202F outside French context" ~count:cnt
           ~fix)
    else None
  in
  { id = "ENC-023"; run; languages = [] }

(* ENC-024: Bidirectional embeddings U+202A-U+202E. v27.0.27: fix producer that
   deletes each bidi formatting char in the 5-codepoint range: U+202A LRE
   (Left-to-Right Embedding) U+202B RLE (Right-to-Left Embedding) U+202C PDF
   (Pop Directional Formatting) U+202D LRO (Left-to-Right Override) U+202E RLO
   (Right-to-Left Override) All five are 3-byte UTF-8 sequences sharing the
   prefix `e2 80` and differing only in the third byte (`aa` through `ae`). They
   are bidirectional control chars — invisible in editors and almost universally
   accidental in LaTeX source. The ENC-020 LRM/RLM fix (v27.0.25) handles
   invisible bidi MARKS; this rule handles the stronger EMBEDDINGS/OVERRIDES.

   Extends the v27.0.26 ENC-022 N-needle list pattern to 5 needles. The rewrite
   engine sorts the concatenated offset list before applying. No math context
   concerns. *)
let r_enc_024 : rule =
  let needles =
    [
      "\xe2\x80\xaa";
      "\xe2\x80\xab";
      "\xe2\x80\xac";
      "\xe2\x80\xad";
      "\xe2\x80\xae";
    ]
  in
  let nlen = 3 in
  let run s =
    let cnt =
      List.fold_left (fun acc n -> acc + count_substring s n) 0 needles
    in
    if cnt > 0 then
      let offsets =
        List.concat_map (fun n -> find_all_non_overlapping s n) needles
      in
      let fix =
        List.map
          (fun off ->
            Cst_edit.delete ~start_offset:off ~end_offset:(off + nlen))
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"ENC-024" ~severity:Warning
           ~message:"Bidirectional embeddings U+202A–U+202E present" ~count:cnt
           ~fix)
    else None
  in
  { id = "ENC-024"; run; languages = [] }

(* ── The UTF-8 well-formedness belt: ENC-001/005/006/009 ────────────────

   ONE decoder ([Utf8_wf.decode]) and a PARTITION of its findings: every
   ill-formed unit is reported by exactly one of the four rules (owner decision
   O1 of the 2026-11-27 belt work), ENC-001 for bad leads and values above
   U+10FFFF, ENC-005 for stray and truncated units, ENC-006 for overlong forms,
   ENC-009 for surrogates. When the file starts with a UTF-16 BOM, the units at
   offsets 0-1 belong to ENC-014 and are dropped here.

   Before this, four hand-written scans disagreed about what a sequence is: a
   stray byte, a truncation or a bad lead was reported by both ENC-001 and
   ENC-005, none applied the narrowed second-byte ranges (E0 A0.., ED ..9F, F0
   90.., F4 ..8F), and a complete F4 90 80 80 or F5-F7 shape passed all four — a
   measured false READY (pdflatex: "Unicode character (U+110000)", "Invalid
   UTF-8 byte F5"; probes b13, b14, b18e). *)

(* One decode per document: the six rules below read the same source object in
   one [run_all] pass. A 1-entry cache keyed by physical equality, as for the
   range scanners in Validators_common; a different string misses and
   recomputes, so correctness is unconditional. *)
let _wf_cache : (string * Utf8_wf.finding list) option ref = ref None

let enc_wf_decode (s : string) : Utf8_wf.finding list =
  match !_wf_cache with
  | Some (s', fs) when s' == s -> fs
  | _ ->
      let fs = Utf8_wf.decode s in
      _wf_cache := Some (s, fs);
      fs

let enc_wf_findings (s : string) (classes : Utf8_wf.cls list) :
    Utf8_wf.finding list =
  let fs = enc_wf_decode s in
  let fs =
    if Utf8_wf.utf16_bom s then
      List.filter (fun (f : Utf8_wf.finding) -> f.off >= 2) fs
    else fs
  in
  List.filter (fun (f : Utf8_wf.finding) -> List.mem f.cls classes) fs

(* ENC-001: a byte that never occurs in UTF-8 (F8-FF; C0, C1 or F5-F7 with an
   incomplete shape) or a complete shape whose value is above U+10FFFF. *)
let r_enc_001 : rule =
  let run s =
    let cnt =
      List.length (enc_wf_findings s [ Utf8_wf.Bad_lead; Utf8_wf.Above_max ])
    in
    if cnt > 0 then
      Some
        (mk_result ~id:"ENC-001" ~severity:Error
           ~message:
             "Non‑UTF‑8 byte sequence detected: a byte that never occurs in \
              UTF‑8, or a code point above U+10FFFF"
           ~count:cnt)
    else None
  in
  { id = "ENC-001"; run; languages = [] }

(* ENC-002: U+FEFF (EF BB BF) at any offset except 0. Warning, not
   compile-blocking. Whether a U+FEFF breaks pdflatex depends on the construct
   around it, not on the bytes: under utf8.def it is nothing in vertical and
   math mode and \nobreak in horizontal mode. Measured compiling: running text,
   math, the preamble, \label/\ref/\cite keys, %-comments, \verb bodies, the
   verbatim environment, after \end{document}. Measured fatal (not exhaustive):
   names (\documentclass, \usepackage, \input, \begin, \newcommand,
   \newenvironment, graphics files), between a macro and its argument, alignment
   rows, dimension and keyword scanning in horizontal mode, delimited parameter
   text, listings and a \verb delimiter, \discretionary, \uppercase, TikZ
   coordinates, a non-UTF-8 inputenc, a user \DeclareUnicodeCharacter{FEFF}. The
   belt does not catch these classes for any other token either (probes:
   design/feff, check/feff of the 2026-11-27 belt work). Owns the interior-BOM
   fix: it deletes each interior occurrence (3 bytes EF BB BF) and leaves any
   leading BOM in place (v26.3 §3 item E). *)
let r_enc_002 : rule =
  let message = "Byte‑order mark U+FEFF present in middle of file" in
  let run s =
    let bom = "\xef\xbb\xbf" in
    let total = count_substring s bom in
    let at_start = String.length s >= 3 && String.sub s 0 3 = bom in
    let interior = if at_start then total - 1 else total in
    if interior > 0 then
      let all_offsets =
        let rec scan i acc =
          if i + 3 > String.length s then List.rev acc
          else if String.sub s i 3 = bom then scan (i + 3) (i :: acc)
          else scan (i + 1) acc
        in
        scan 0 []
      in
      let interior_offsets = List.filter (fun off -> off <> 0) all_offsets in
      let fix =
        List.map
          (fun off -> Cst_edit.delete ~start_offset:off ~end_offset:(off + 3))
          interior_offsets
      in
      if fix = [] then
        Some
          (mk_result ~id:"ENC-002" ~severity:Warning ~message ~count:interior)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"ENC-002" ~severity:Warning
             ~message ~count:interior ~fix)
    else None
  in
  { id = "ENC-002"; run; languages = [] }

(* ENC-003: LATIN-1 smart quotes detected (bare high bytes 0x91-0x94).

   A byte 0x91-0x94 is counted iff it is a lone legacy character: a
   [Stray_continuation] unit of [Utf8_wf.decode] (a byte 80-BF where a lead is
   expected). The old scan skipped 2-4 bytes after any byte >= C0 without
   checking them, so a Latin-1 letter followed by a space swallowed the quote
   after it ("caf\xe9 \x93ok": count 0). A continuation byte of a well-formed
   sequence (U+94D4 = E9 93 94) is never counted, and since 2026-11-28 (final
   fix round, review regression F6) neither is one of a complete overlong,
   surrogate or above-max unit, or of a cut multi-byte unit: those are not
   Latin-1 quotes, and their units belong to ENC-006, ENC-009, ENC-001 and
   ENC-005 (the O1 partition). *)
let r_enc_003 : rule =
  let run s =
    let cnt = ref 0 in
    List.iter
      (fun (f : Utf8_wf.finding) ->
        if f.cls = Utf8_wf.Stray_continuation then
          for j = f.off to f.off + f.len - 1 do
            let b = Char.code s.[j] in
            if b >= 0x91 && b <= 0x94 then incr cnt
          done)
      (enc_wf_decode s);
    if !cnt > 0 then
      Some
        (mk_result ~id:"ENC-003" ~severity:Warning
           ~message:"LATIN‑1 smart quotes detected" ~count:!cnt)
    else None
  in
  { id = "ENC-003"; run; languages = [] }

(* ENC-004: Windows-1252 characters outside UTF-8.

   v27.0.71: fix producer. A bare byte in the C1 range 0x80-0x9F is invalid
   UTF-8 (a valid stream never carries a lone continuation/C1 byte — the scanner
   below skips the continuation bytes of well-formed multibyte sequences), so in
   practice it is a Windows-1252 "smart punctuation" character (en/em dash,
   ellipsis, curly quotes, …) that survived a bad transcode. The standard,
   well-defined recovery — the same CP-1252 interpretation HTML5 mandates for
   these bytes — replaces each with the UTF-8 encoding of its Windows-1252
   codepoint.

   This fix ships past the lint-only differential gate, so the byte-level
   mapping is made un-typoable: only the CP-1252 codepoints are hardcoded (each
   trivially checkable against the published table) and the UTF-8 bytes come
   from the stdlib [Buffer.add_utf_8_uchar]. The five CP-1252-undefined
   positions (0x81, 0x8D, 0x8F, 0x90, 0x9D) get no fix; they are still counted
   (count semantic unchanged → 0 lint diffs) and left for manual review.

   2026-11-27 (belt work, owner decision O6 as narrowed by the check) and
   2026-11-28 (final fix round, review regression F6): a byte 0x80-0x9F is
   COUNTED, and gets the cp1252 EDIT, iff it is itself a stray continuation (a
   length-1 [Stray_continuation] unit of [Utf8_wf.decode]); the old scan skipped
   2-4 unchecked bytes after any lead, so "caf\xe9 \x96 b" lost its dash. A byte
   inside a truncated, overlong, surrogate, above-max or bad-lead unit is not
   counted: "a \xe2\x80 x" is more likely a cut UTF-8 en dash than a cp1252 euro
   sign, a CESU-8 surrogate pair is no cp1252 text, and those units belong to
   ENC-005, ENC-006, ENC-009 and ENC-001 (the O1 partition). After the fix each
   edited byte sits inside a well-formed E2 xx xx (or C5/C6/CB xx) unit, so the
   rule converges. *)
let r_enc_004 : rule =
  (* index = byte - 0x80; -1 = undefined in Windows-1252 *)
  let cp1252_c1 =
    [|
      0x20AC;
      -1;
      0x201A;
      0x0192;
      0x201E;
      0x2026;
      0x2020;
      0x2021;
      0x02C6;
      0x2030;
      0x0160;
      0x2039;
      0x0152;
      -1;
      0x017D;
      -1;
      -1;
      0x2018;
      0x2019;
      0x201C;
      0x201D;
      0x2022;
      0x2013;
      0x2014;
      0x02DC;
      0x2122;
      0x0161;
      0x203A;
      0x0153;
      -1;
      0x017E;
      0x0178;
    |]
  in
  let utf8_of_cp cp =
    let buf = Buffer.create 4 in
    Buffer.add_utf_8_uchar buf (Uchar.of_int cp);
    Buffer.contents buf
  in
  let run s =
    let cnt = ref 0 in
    let edits = ref [] in
    List.iter
      (fun (f : Utf8_wf.finding) ->
        if f.cls = Utf8_wf.Stray_continuation then
          for j = f.off to f.off + f.len - 1 do
            let b = Char.code s.[j] in
            if b >= 0x80 && b <= 0x9F then (
              incr cnt;
              let cp = cp1252_c1.(b - 0x80) in
              if cp >= 0 then
                edits :=
                  Cst_edit.replace ~start_offset:j ~end_offset:(j + 1)
                    (utf8_of_cp cp)
                  :: !edits)
          done)
      (enc_wf_decode s);
    if !cnt > 0 then
      let fix = List.rev !edits in
      let message = "Windows‑1252 characters (– — …) outside UTF‑8" in
      if fix = [] then
        Some (mk_result ~id:"ENC-004" ~severity:Warning ~message ~count:!cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"ENC-004" ~severity:Warning
             ~message ~count:!cnt ~fix)
    else None
  in
  { id = "ENC-004"; run; languages = [] }

(* ENC-013: Mixed CRLF and LF line endings. v27.0.30: fix producer that
   normalizes mixed endings to LF (Unix-style). The pre-v27.0.30 rule fires when
   the source contains BOTH `\r\n` (CRLF) and bare `\n` (LF) sequences; count is
   a fixed 1 (binary state, not occurrence count). The fix replaces every `\r\n`
   with `\n`, leaving an all-LF result.

   LF is the cross-platform convention for source code (Git auto-converts on
   Windows checkout). The user already opted into mixed-endings detection by
   enabling this rule; the fix direction is canonical. Severity Info preserved.

   Distinct from prior ENC fixes: emits N replace edits where N depends on the
   CRLF count, but the rule's count remains 1. The fix is transformational
   rather than purely deletive (replaces 2 bytes with 1). *)
let r_enc_013 : rule =
  let run s =
    let n = String.length s in
    let has_crlf = ref false in
    let has_bare_lf = ref false in
    let crlf_offsets = ref [] in
    let i = ref 0 in
    while !i < n do
      if s.[!i] = '\r' && !i + 1 < n && s.[!i + 1] = '\n' then (
        has_crlf := true;
        crlf_offsets := !i :: !crlf_offsets;
        i := !i + 2)
      else if s.[!i] = '\n' then (
        has_bare_lf := true;
        incr i)
      else incr i
    done;
    if !has_crlf && !has_bare_lf then
      let fix =
        List.map
          (fun off ->
            Cst_edit.replace ~start_offset:off ~end_offset:(off + 2) "\n")
          (List.rev !crlf_offsets)
      in
      Some
        (mk_result_with_fix ~id:"ENC-013" ~severity:Info
           ~message:"Mixed CRLF and LF line endings" ~count:1 ~fix)
    else None
  in
  { id = "ENC-013"; run; languages = [] }

(* ENC-014: UTF-16 byte-order mark present. v27.0.29: fix producer that deletes
   the UTF-16 BOM at file start (`\xFF\xFE` LE or `\xFE\xFF` BE, 2 bytes). The
   BOM only ever appears at offset 0; emit a single delete edit covering bytes
   [0, 2).

   CAVEAT: this fix does not "convert" UTF-16 to UTF-8 — if the rest of the file
   is genuine UTF-16, deletion leaves garbled UTF-8 output. The fix is correct
   for the common case of a stray UTF-16 BOM at the start of an otherwise-UTF-8
   source (e.g., from a concatenation accident or a shell redirect that wrote a
   BOM). Severity Error preserved.

   Distinct from v27.0.28 ENC-012's custom range scanner: ENC-014 has a FIXED
   match position (offset 0) rather than scanning the whole source — the
   simplest possible single-edit producer. *)
let r_enc_014 : rule =
  let run s =
    let n = String.length s in
    let is_bom =
      n >= 2
      && ((Char.code s.[0] = 0xFF && Char.code s.[1] = 0xFE)
         || (Char.code s.[0] = 0xFE && Char.code s.[1] = 0xFF))
    in
    if is_bom then
      let fix = [ Cst_edit.delete ~start_offset:0 ~end_offset:2 ] in
      Some
        (mk_result_with_fix ~id:"ENC-014" ~severity:Error
           ~message:"UTF‑16 byte‑order mark present" ~count:1 ~fix)
    else None
  in
  { id = "ENC-014"; run; languages = [] }

(* ENC-008: Private-use codepoint U+E000-F8FF detected *)
let r_enc_008 : rule =
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    let i = ref 0 in
    while !i < n do
      let b0 = Char.code s.[!i] in
      (* OPEN-059: both branches used to advance on the LEAD BYTE ALONE, never
         checking that the next two bytes are UTF-8 continuations. Latin-1 'î'
         (0xEE) and 'ï' (0xEF) therefore counted as private-use codepoints, and
         measured over all 2,961 corpus papers FOUR of ENC-008's FIVE fires were
         false positives on legacy 8-bit encodings. CHAR-004
         (validators_l1_expl3.ml:22-33) always had the guard and correctly
         abstained on all four — which is why the plan's suggestion to delete
         CHAR-004 as "the Reserved duplicate" would have kept the wrong rule.
         Same defect class as the language detector's byte scans. *)
      let cont j = j < n && Char.code s.[j] land 0xC0 = 0x80 in
      if b0 = 0xEE && !i + 2 < n && cont (!i + 1) && cont (!i + 2) then (
        (* U+E000-EFFF: EE 80 80 — EE BF BF *)
        incr cnt;
        i := !i + 3)
      else if b0 = 0xEF && !i + 2 < n && cont (!i + 1) && cont (!i + 2) then
        let b1 = Char.code s.[!i + 1] in
        if b1 <= 0xA3 then (
          (* U+F000-F8FF: EF 80 80 — EF A3 BF *)
          incr cnt;
          i := !i + 3)
        else i := !i + 1
      else incr i
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"ENC-008" ~severity:Warning
           ~message:"Private‑use codepoint detected" ~count:!cnt)
    else None
  in
  { id = "ENC-008"; run; languages = [] }

(* ENC-009: a UTF-8-encoded surrogate code point U+D800-DFFF (a complete ED
   A0..BF 80..BF unit). Every such encoding is ill-formed in UTF-8, paired or
   not (a CESU-8 pair is two findings), so the old "Unpaired" wording was false.
   The old scan also never checked the third byte ("\xed\xbb x" is a truncated
   unit: ENC-005). *)
let r_enc_009 : rule =
  let run s =
    let cnt = List.length (enc_wf_findings s [ Utf8_wf.Surrogate ]) in
    if cnt > 0 then
      Some
        (mk_result ~id:"ENC-009" ~severity:Error
           ~message:"UTF‑8‑encoded surrogate code point U+D800–DFFF" ~count:cnt)
    else None
  in
  { id = "ENC-009"; run; languages = [] }

(* ENC-010: Non-canonical NFC form — detect multi-codepoint sequences that
   should be NFC-normalised. We check for the most common cases: combining acute
   (CC 81), combining grave (CC 80), combining diaeresis (CC 88), combining
   tilde (CC 83), combining circumflex (CC 82), combining cedilla (CC A7)
   immediately following an ASCII letter. These sequences have precomposed NFC
   equivalents and should not appear in well-formed LaTeX. *)
let r_enc_010 : rule =
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    let i = ref 0 in
    while !i < n - 1 do
      let b0 = Char.code s.[!i] in
      let b1 = Char.code s.[!i + 1] in
      (* ASCII letter followed by CC xx (combining diacritical marks
         U+0300-U+036F encoded as CC 80 .. CD AF) *)
      if
        ((b0 >= 0x41 && b0 <= 0x5A) || (b0 >= 0x61 && b0 <= 0x7A))
        && b1 = 0xCC
        && !i + 2 < n
      then
        let b2 = Char.code s.[!i + 2] in
        if b2 >= 0x80 && b2 <= 0xAF then (
          incr cnt;
          i := !i + 3)
        else i := !i + 1
      else i := !i + 1
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"ENC-010" ~severity:Info
           ~message:"Non‑canonical NFC form" ~count:!cnt)
    else None
  in
  { id = "ENC-010"; run; languages = [] }

(* ENC-011: Byte sequence resembles MacRoman encoding — detect byte sequences
   that are valid MacRoman but invalid or unusual UTF-8. Common MacRoman
   artifacts: 0x8E (e-acute), 0x8A (a-umlaut), 0x9C (u-umlaut), 0x85
   (c-cedilla), 0x92 (right-quote in Windows), 0xD2/0xD3 (smart quotes). We
   detect isolated high bytes (0x80-0x9F) that are NOT valid UTF-8 lead bytes —
   in valid UTF-8, 0x80-0xBF are only continuation bytes and 0xC0-0xC1 are
   overlong. Isolated bytes in 0x80-0x9F preceded and followed by ASCII suggest
   MacRoman or CP1252 encoding. *)
let r_enc_011 : rule =
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    for i = 0 to n - 1 do
      let c = Char.code s.[i] in
      if c >= 0x80 && c <= 0x9F then
        (* Check if this byte is part of a valid UTF-8 multi-byte sequence by
           looking back up to 3 positions for a UTF-8 lead byte that would
           encompass this position. In valid UTF-8, bytes 0x80-0x9F only appear
           as continuation bytes following a lead byte. *)
        let is_valid_utf8 =
          let rec check_back offset =
            if offset > 3 || i - offset < 0 then false
            else
              let p = Char.code s.[i - offset] in
              if p >= 0xC2 && p <= 0xDF then offset = 1
              else if p >= 0xE0 && p <= 0xEF then offset >= 1 && offset <= 2
              else if p >= 0xF0 && p <= 0xF4 then offset >= 1 && offset <= 3
              else if p >= 0x80 && p <= 0xBF then check_back (offset + 1)
              else false
          in
          check_back 1
        in
        if not is_valid_utf8 then incr cnt
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"ENC-011" ~severity:Warning
           ~message:"Byte sequence resembles MacRoman encoding" ~count:!cnt)
    else None
  in
  { id = "ENC-011"; run; languages = [] }

(* ENC-015: Non-NFKC homoglyph character — detect characters that have
   NFKC-equivalent ASCII/Latin forms but appear in their compatibility variant.
   Most common cases: - U+00B5 MICRO SIGN (C2 B5) vs U+03BC GREEK SMALL MU (CE
   BC) - U+2126 OHM SIGN (E2 84 A6) vs U+03A9 GREEK CAPITAL OMEGA (CE A9) -
   U+212B ANGSTROM SIGN (E2 84 AB) vs U+00C5 LATIN CAPITAL A WITH RING (C3 85) -
   U+017F LATIN SMALL LONG S (C5 BF) vs 's' We flag the compatibility variants
   that should be normalised. *)
let r_enc_015 : rule =
  (* Each homoglyph maps to its NFKC-normal form (codepoint hardcoded, emitted
     via [Buffer.add_utf_8_uchar] like ENC-004): U+00B5 MICRO SIGN (C2 B5) →
     U+03BC GREEK SMALL MU (CE BC) U+2126 OHM SIGN (E2 84 A6) → U+03A9 GREEK
     CAPITAL OMEGA (CE A9) U+212B ANGSTROM (E2 84 AB) → U+00C5 LATIN CAP A RING
     (C3 85) U+017F LONG S (C5 BF) → 's' (U+0073) None of the NFKC targets is
     itself a needle, so the fix is idempotent and convergent (a second pass
     finds nothing to rewrite). *)
  let utf8_of_cp cp =
    let buf = Buffer.create 4 in
    Buffer.add_utf_8_uchar buf (Uchar.of_int cp);
    Buffer.contents buf
  in
  (* (needle, byte length, NFKC codepoint) *)
  (* ⚠ TWO OF THE FOUR NFKC MAPPINGS AUTO-FIXED A COMPILING DOCUMENT INTO A
     BROKEN ONE, AND THEY ARE GONE FROM THIS TABLE. Measured at the pin (pdfTeX
     3.141592653-2.6-1.40.29), four-line article, one character changed and
     nothing else:

     Each row is a pdflatex run, not an opinion. ⚠ Written as whole sentences
     rather than an aligned table on purpose: `.ocamlformat` sets `wrap-comments
     = true`, which reflows prose AND `{v v}` blocks inside a plain `(* *)`
     comment (verbatim blocks only survive in a `(** *)` docstring). An aligned
     table therefore gets rewrapped into a run-on that detaches each rc from its
     codepoint, which turns the evidence into noise. Encode meaning in the
     sentence, never in the whitespace.

     - U+00B5 MICRO SIGN typesets (rc 0) and its NFKC target U+03BC GREEK SMALL
     MU does NOT (rc 1) — mapping DROPPED, it broke 2507.09697v1. - U+2126 OHM
     SIGN typesets (rc 0) and its target U+03A9 GREEK CAPITAL OMEGA does NOT (rc
     1) — mapping DROPPED. - U+212B ANGSTROM SIGN does NOT typeset (rc 1) and
     its target U+00C5 LATIN CAPITAL A WITH RING DOES (rc 0) — mapping KEPT, it
     repairs. - U+017F LATIN SMALL LONG S does NOT typeset (rc 1) and its target
     's' does (rc 0) — mapping KEPT, it repairs.

     NFKC is a relation on Unicode; typesettability is a relation on LaTeX; this
     rule assumed they were the same relation. The two Greek-block targets have
     no definition under pdflatex's default UTF-8 support, so rewriting to them
     is fatal -- it is what broke 2507.09697v1 in the offset-2300 window with `!
     LaTeX Error: Unicode character mu (U+03BC)`. The two Latin-1/ASCII targets
     genuinely REPAIR a document that does not compile, and stay.

     DETECTION is unchanged: [cnt] below still counts all four, so the rule
     still reports the compatibility character. Only the AUTO-FIX is withdrawn
     for the unsafe pair -- diagnose, do not rewrite. (OPEN-106, C-66/C-67.) *)
  let homoglyphs = [ ("\xe2\x84\xab", 3, 0x00C5); ("\xc5\xbf", 2, 0x0073) ] in
  let run s =
    (* U+00B5 MICRO SIGN = C2 B5 *)
    let cnt_micro = count_substring s "\xc2\xb5" in
    (* U+2126 OHM SIGN = E2 84 A6 *)
    let cnt_ohm = count_substring s "\xe2\x84\xa6" in
    (* U+212B ANGSTROM SIGN = E2 84 AB *)
    let cnt_angstrom = count_substring s "\xe2\x84\xab" in
    (* U+017F LATIN SMALL LONG S = C5 BF *)
    let cnt_long_s = count_substring s "\xc5\xbf" in
    let cnt = cnt_micro + cnt_ohm + cnt_angstrom + cnt_long_s in
    if cnt > 0 then
      (* Fix offsets are computed on the ORIGINAL source [s] only. *)
      let fix =
        List.concat_map
          (fun (needle, len, cp) ->
            let repl = utf8_of_cp cp in
            List.map
              (fun off ->
                Cst_edit.replace ~start_offset:off ~end_offset:(off + len) repl)
              (find_all_non_overlapping s needle))
          homoglyphs
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"ENC-015" ~severity:Warning
           ~message:"Non‑NFKC homoglyph character (Greek μ vs µ)" ~count:cnt
           ~fix)
    else None
  in
  { id = "ENC-015"; run; languages = [] }

(* ENC-016: Fullwidth digits U+FF10-FF19 (Arabic numeral look-alikes). v27.0.35:
   fix producer that replaces each fullwidth digit (3 bytes UTF-8 `ef bc
   90..99`) with its ASCII equivalent (1 byte `30..39`). The mapping is the
   NFKC-canonical fullwidth → halfwidth digit transform; replacement direction
   is unambiguous (fullwidth digits in LaTeX source are almost universally
   accidental, typically from CJK paste).

   Replacement byte derived from the third needle byte: `b2 - 0x60` maps
   `0x90..0x99` to `0x30..0x39` (ASCII '0'..'9').

   Reuses the pre-v27.0.35 custom range scanner shape (mirror of v27.0.28
   ENC-012 C1-controls). Severity Warning preserved. *)
let r_enc_016 : rule =
  let run s =
    let n = String.length s in
    let offsets = ref [] in
    let i = ref 0 in
    while !i < n - 2 do
      let b0 = Char.code s.[!i] in
      let b1 = Char.code s.[!i + 1] in
      let b2 = Char.code s.[!i + 2] in
      if b0 = 0xEF && b1 = 0xBC && b2 >= 0x90 && b2 <= 0x99 then (
        offsets := (!i, b2 - 0x60) :: !offsets;
        i := !i + 3)
      else incr i
    done;
    let offsets = List.rev !offsets in
    let cnt = List.length offsets in
    if cnt > 0 then
      let fix =
        List.map
          (fun (off, ascii) ->
            Cst_edit.replace ~start_offset:off ~end_offset:(off + 3)
              (String.make 1 (Char.chr ascii)))
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"ENC-016" ~severity:Warning
           ~message:"Arabic numerals replaced by Unicode look‑alikes" ~count:cnt
           ~fix)
    else None
  in
  { id = "ENC-016"; run; languages = [] }

(* ENC-005: an ill-formed unit that is a stray continuation byte (80-BF where a
   lead is expected) or a lead C2-F4 whose shape is cut short by a
   non-continuation byte or by the end of input. Bytes that never occur in UTF-8
   are ENC-001's: before the partition both rules reported every stray byte,
   truncation and bad lead. *)
let r_enc_005 : rule =
  let run s =
    let cnt =
      List.length
        (enc_wf_findings s
           [
             Utf8_wf.Stray_continuation;
             Utf8_wf.Truncated;
             Utf8_wf.Truncated_eof;
           ])
    in
    if cnt > 0 then
      Some
        (mk_result ~id:"ENC-005" ~severity:Error
           ~message:
             "Invalid UTF‑8 continuation byte: a continuation byte with no \
              lead byte, or a lead byte missing its continuation bytes"
           ~count:cnt)
    else None
  in
  { id = "ENC-005"; run; languages = [] }

(* ENC-006: Overlong UTF-8 encoding sequence.

   Bucket-C CANDIDATE (not an auto-fix): an overlong sequence is an ILL-FORMED /
   corrupt (often adversarial) byte run. Re-encoding it in minimal form is
   deterministic ONLY when its continuation bytes are well-formed, and the
   minimal codepoint is frequently a control character (e.g. C0 80 -> U+0000
   NUL, C0 A0 -> U+0020 space) - inserting such bytes silently would be unsafe,
   and the author's true intent (delete? keep? which glyph?) is unknowable. So
   we SURFACE a re-encode suggestion for review rather than auto-applying it.

   2026-11-27 (belt work): the count is the number of [Utf8_wf.Overlong] units,
   i.e. complete shapes only. The old scan counted E0 followed by ANY byte below
   A0 and F0 followed by any byte below 90, continuation or not, and C0/C1 with
   nothing after them, so a Latin-1 "\xe0 " (a-grave, then a space) was reported
   as overlong; it is a truncated unit (ENC-005). *)
let r_enc_006 : rule =
  let utf8_encode cp =
    let b = Buffer.create 4 in
    if cp < 0x80 then Buffer.add_char b (Char.chr cp)
    else if cp < 0x800 then (
      Buffer.add_char b (Char.chr (0xC0 lor (cp lsr 6)));
      Buffer.add_char b (Char.chr (0x80 lor (cp land 0x3F))))
    else (
      Buffer.add_char b (Char.chr (0xE0 lor (cp lsr 12)));
      Buffer.add_char b (Char.chr (0x80 lor ((cp lsr 6) land 0x3F)));
      Buffer.add_char b (Char.chr (0x80 lor (cp land 0x3F))));
    Buffer.contents b
  in
  let label = "Re-encode overlong UTF-8 sequence in minimal form" in
  let run s =
    let fs = enc_wf_findings s [ Utf8_wf.Overlong ] in
    let cnt = List.length fs in
    (* An overlong value is always below 0x10000, so [utf8_encode] suffices. No
       candidate when the value is a surrogate (F0 8D A0 80 .. F0 8D BF BF): its
       minimal form ED A0 80 .. is itself ill-formed (ENC-009). *)
    let cands =
      List.filter_map
        (fun (f : Utf8_wf.finding) ->
          let v = Utf8_wf.value s f in
          if v >= 0xD800 && v <= 0xDFFF then None
          else
            Some
              {
                c_edits =
                  [
                    Cst_edit.replace ~start_offset:f.off
                      ~end_offset:(f.off + f.len) (utf8_encode v);
                  ];
                c_label = label;
              })
        fs
    in
    if cnt > 0 then
      let candidates = candidates_drop_exempt s cands in
      let res =
        if candidates = [] then
          mk_result ~id:"ENC-006" ~severity:Error
            ~message:"Overlong UTF‑8 encoding sequence" ~count:cnt
        else
          mk_result_with_candidates ~id:"ENC-006" ~severity:Error
            ~message:"Overlong UTF‑8 encoding sequence" ~count:cnt ~candidates
      in
      Some res
    else None
  in
  { id = "ENC-006"; run; languages = [] }

(* ENC-018: Non-breaking hyphen U+2011 present outside URLs. v27.0.31: fix
   producer that replaces each U+2011 (3 bytes UTF-8: e2 80 91) outside math AND
   outside `\url{...}` with a regular hyphen-minus `-` (1 byte). The fix's
   intended use: when the user accidentally inserted U+2011 in regular prose
   where they meant a hyphen.

   Pivot from pre-v27.0.31 implementation: scans original `s` directly with
   `find_math_ranges` (rather than `strip_math_segments`+s_text) so the
   collected offsets map back to source positions for fix-edit emission.

   URL detection rewritten as a single FORWARD-PASS state tracker (vs
   pre-v27.0.31 backscan which was O(N) per match → O(N²) total). The new
   scanner maintains an `in_url` flag: enter on `\url{`, exit on the next `}`
   while in URL. Total O(N) for the whole rule — critical for live-editing
   performance. Semantically equivalent to the prior backscan: both compute "the
   most recent of {\\url{, }} before each NBHY".

   Inside URLs, U+2011 is sometimes intentional (preventing breaks in hyphenated
   URLs) — the rule and fix both skip those. In math, the user typically uses
   `-` (subtraction) anyway — the rule and fix both skip math. Severity Info
   preserved. *)
let r_enc_018 : rule =
  let run s =
    let n = String.length s in
    let math = find_math_ranges s in
    let offsets = ref [] in
    let in_url = ref false in
    let starts_url_open p = p + 5 <= n && String.sub s p 5 = "\\url{" in
    let i = ref 0 in
    while !i < n - 2 do
      (* Forward-pass URL state update at every position. Enter on `\url{`, exit
         on `}` while in URL. NBHY bytes (e2 80 91) are not `\\`, `{`, or `}`,
         so the i+=3 advance after a NBHY match doesn't skip any
         URL-state-relevant bytes. *)
      if (not !in_url) && starts_url_open !i then in_url := true
      else if !in_url && s.[!i] = '}' then in_url := false;
      if
        Char.code s.[!i] = 0xE2
        && Char.code s.[!i + 1] = 0x80
        && Char.code s.[!i + 2] = 0x91
      then (
        let in_math = is_in_math_range math !i in
        if (not in_math) && not !in_url then offsets := !i :: !offsets;
        i := !i + 3)
      else incr i
    done;
    let offsets = List.rev !offsets in
    let cnt = List.length offsets in
    if cnt > 0 then
      let fix =
        List.map
          (fun off ->
            Cst_edit.replace ~start_offset:off ~end_offset:(off + 3) "-")
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"ENC-018" ~severity:Info
           ~message:"Non‑breaking hyphen U+2011 present outside URLs" ~count:cnt
           ~fix)
    else None
  in
  { id = "ENC-018"; run; languages = [] }

(* ENC-019: Duplicate combining accents on same base glyph *)
let r_enc_019 : rule =
  let is_combining b0 b1 =
    (* Combining diacritical marks: U+0300–036F = CC 80 – CD AF *)
    (b0 = 0xCC && b1 >= 0x80) || (b0 = 0xCD && b1 <= 0xAF)
  in
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    let fixes = ref [] in
    let i = ref 0 in
    while !i < n do
      let b0 = Char.code s.[!i] in
      if b0 < 0x80 then (
        (* ASCII base char; check for combining after *)
        let j = ref (!i + 1) in
        let prev_combining = ref (-1, -1) in
        while !j + 1 < n do
          let c0 = Char.code s.[!j] in
          let c1 = Char.code s.[!j + 1] in
          if is_combining c0 c1 then (
            let pc0, pc1 = !prev_combining in
            if pc0 = c0 && pc1 = c1 then (
              incr cnt;
              (* Delete the DUPLICATE combining mark (2 UTF-8 bytes at [!j]),
                 keeping the first occurrence. Offset is into the ORIGINAL [s];
                 deleting a whole combining sequence never emits a control word
                 (no glue hazard). Idempotent: once each consecutive duplicate
                 is gone, no base is followed by two identical marks so the
                 detector cannot re-fire. *)
              fixes :=
                Cst_edit.delete ~start_offset:!j ~end_offset:(!j + 2) :: !fixes);
            prev_combining := (c0, c1);
            j := !j + 2)
          else j := n (* exit inner loop *)
        done;
        incr i)
      else if b0 >= 0xC0 && b0 < 0xE0 then (
        (* 2-byte char; check for combining after *)
        let base_end = !i + 2 in
        let j = ref base_end in
        let prev_combining = ref (-1, -1) in
        while !j + 1 < n do
          let c0 = Char.code s.[!j] in
          let c1 = Char.code s.[!j + 1] in
          if is_combining c0 c1 then (
            let pc0, pc1 = !prev_combining in
            if pc0 = c0 && pc1 = c1 then (
              incr cnt;
              fixes :=
                Cst_edit.delete ~start_offset:!j ~end_offset:(!j + 2) :: !fixes);
            prev_combining := (c0, c1);
            j := !j + 2)
          else j := n
        done;
        i := base_end)
      else if b0 >= 0xE0 && b0 < 0xF0 then i := !i + 3
      else if b0 >= 0xF0 then i := !i + 4
      else incr i
    done;
    if !cnt > 0 then
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"ENC-019" ~severity:Warning
           ~message:"Duplicate combining accents on same base glyph" ~count:!cnt
           ~fix:(List.rev !fixes))
    else None
  in
  { id = "ENC-019"; run; languages = [] }

let rules_enc : rule list =
  [
    r_enc_001;
    r_enc_002;
    r_enc_003;
    r_enc_004;
    r_enc_005;
    r_enc_006;
    r_enc_007;
    r_enc_008;
    r_enc_009;
    r_enc_010;
    r_enc_011;
    r_enc_012;
    r_enc_013;
    r_enc_014;
    r_enc_015;
    r_enc_016;
    r_enc_017;
    r_enc_018;
    r_enc_019;
    r_enc_020;
    r_enc_021;
    r_enc_022;
    r_enc_023;
    r_enc_024;
  ]

(* The rules the compile contract runs DIRECTLY on a view it builds itself (an
   \input child, the ^^-converted view): every Error ENC rule except ENC-002,
   none of which reads shared context, so no re-parse is needed. *)
let rules_enc_utf8 : rule list =
  [ r_enc_001; r_enc_005; r_enc_006; r_enc_009; r_enc_012; r_enc_014 ]

(* ── CHAR rules: control character detection ───────────────────────── *)

(* CHAR-005: Control characters U+0000-001F present (excluding TAB 0x09, LF
   0x0A, CR 0x0D which are handled by other rules, and excluding 0x07/0x08/0x0C
   which have dedicated CHAR-007/006/008 rules). v27.0.41: fix producer that
   deletes each matching control byte. Same single-byte-delete shape as v27.0.37
   CHAR-006 through v27.0.40 CHAR-009, with an exclusion-set guard so we do not
   double-emit edits for bytes already handled by those rules. Severity Error
   preserved. *)
let r_char_005 : rule =
  let is_target c =
    c <= 0x1F
    && c <> 0x09
    && c <> 0x0A
    && c <> 0x0D
    && c <> 0x07
    && c <> 0x08
    && c <> 0x0C
  in
  let run s =
    let n = String.length s in
    let offsets = ref [] in
    for i = 0 to n - 1 do
      if is_target (Char.code s.[i]) then offsets := i :: !offsets
    done;
    let cnt = List.length !offsets in
    if cnt > 0 then
      let fix =
        List.rev_map
          (fun off -> Cst_edit.delete ~start_offset:off ~end_offset:(off + 1))
          !offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"CHAR-005" ~severity:Error
           ~message:"Control characters U+0000–001F present" ~count:cnt ~fix)
    else None
  in
  { id = "CHAR-005"; run; languages = [] }

(* CHAR-006: Backspace U+0008. v27.0.37: fix producer that deletes each
   backspace byte (`\x08`). Backspace is an ASCII control character with no
   meaningful place in LaTeX source — almost universally accidental (terminal
   paste, OCR artifact, or copy from a glitched buffer). Single-byte deletion.
   Severity Error preserved.

   First CHAR-family fix producer. Establishes the pattern for the other
   single-byte control-character rules (CHAR-007 bell, CHAR-008 form feed,
   CHAR-009 delete) which can ship as follow-on cycles using the same
   single-byte-delete shape. *)
let r_char_006 : rule =
  let needle_char = '\x08' in
  let run s =
    let n = String.length s in
    let offsets = ref [] in
    for i = 0 to n - 1 do
      if s.[i] = needle_char then offsets := i :: !offsets
    done;
    let cnt = List.length !offsets in
    if cnt > 0 then
      let fix =
        List.rev_map
          (fun off -> Cst_edit.delete ~start_offset:off ~end_offset:(off + 1))
          !offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"CHAR-006" ~severity:Error
           ~message:"Backspace U+0008 present" ~count:cnt ~fix)
    else None
  in
  { id = "CHAR-006"; run; languages = [] }

(* CHAR-007: Bell/alert U+0007. v27.0.38: fix producer that deletes each bell
   byte (`\x07`). Bell is an ASCII control byte with no role in LaTeX source —
   exclusively a paste/OCR artifact. Single-byte deletion, identical shape to
   v27.0.37 CHAR-006 (backspace), just a different needle. Severity Error
   preserved. *)
let r_char_007 : rule =
  let needle_char = '\x07' in
  let run s =
    let n = String.length s in
    let offsets = ref [] in
    for i = 0 to n - 1 do
      if s.[i] = needle_char then offsets := i :: !offsets
    done;
    let cnt = List.length !offsets in
    if cnt > 0 then
      let fix =
        List.rev_map
          (fun off -> Cst_edit.delete ~start_offset:off ~end_offset:(off + 1))
          !offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"CHAR-007" ~severity:Error
           ~message:"Bell/alert U+0007 present" ~count:cnt ~fix)
    else None
  in
  { id = "CHAR-007"; run; languages = [] }

(* CHAR-008: Form feed U+000C. v27.0.39: fix producer that deletes each form
   feed byte (`\x0c`). Form feed is an ASCII control byte that some legacy
   editors insert as a page-break marker, but LaTeX uses `\newpage` /
   `\clearpage` instead — bare U+000C in source is exclusively a paste/legacy
   artifact. Single-byte deletion, identical shape to v27.0.37 CHAR-006 and
   v27.0.38 CHAR-007. Severity Warning preserved (less critical than bell or
   backspace; form feeds are sometimes intentional in non-LaTeX text). *)
let r_char_008 : rule =
  let needle_char = '\x0c' in
  let run s =
    let n = String.length s in
    let offsets = ref [] in
    for i = 0 to n - 1 do
      if s.[i] = needle_char then offsets := i :: !offsets
    done;
    let cnt = List.length !offsets in
    if cnt > 0 then
      let fix =
        List.rev_map
          (fun off -> Cst_edit.delete ~start_offset:off ~end_offset:(off + 1))
          !offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"CHAR-008" ~severity:Warning
           ~message:"Form feed U+000C present" ~count:cnt ~fix)
    else None
  in
  { id = "CHAR-008"; run; languages = [] }

(* CHAR-009: Delete U+007F. v27.0.40: fix producer that deletes each DEL byte
   (`\x7f`). DEL is an ASCII control byte with no role in LaTeX source —
   exclusively a paste/OCR artifact. Closes the CHAR-006..009 single-byte
   control-character fix-producer block opened in v27.0.37 (backspace),
   continued in v27.0.38 (bell) and v27.0.39 (form feed). Severity Warning
   preserved (DEL is rarely catastrophic but always wrong in source). *)
let r_char_009 : rule =
  let needle_char = '\x7f' in
  let run s =
    let n = String.length s in
    let offsets = ref [] in
    for i = 0 to n - 1 do
      if s.[i] = needle_char then offsets := i :: !offsets
    done;
    let cnt = List.length !offsets in
    if cnt > 0 then
      let fix =
        List.rev_map
          (fun off -> Cst_edit.delete ~start_offset:off ~end_offset:(off + 1))
          !offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"CHAR-009" ~severity:Warning
           ~message:"Delete U+007F present" ~count:cnt ~fix)
    else None
  in
  { id = "CHAR-009"; run; languages = [] }

(* CHAR-013: Bidirectional isolate chars U+2066-U+2069 (LRI/RLI/FSI/PDI).
   v27.0.41: fix producer that deletes each isolate byte. These are runtime
   bidi-formatting controls used by display layers; LaTeX handles directionality
   at typeset time via the bidi/polyglossia packages, so source-level isolates
   are exclusively paste artifacts. N-needle list pattern, mirrors v27.0.26
   ENC-022 and v27.0.27 ENC-024. Each needle is a 3-byte UTF-8 sequence sharing
   the prefix `e2 81`; disjoint from the `e2 80` ENC-007/017/020/021/024
   needles. Severity Warning preserved. *)
let r_char_013 : rule =
  let needles =
    [ "\xe2\x81\xa6"; "\xe2\x81\xa7"; "\xe2\x81\xa8"; "\xe2\x81\xa9" ]
  in
  let run s =
    let offsets =
      List.concat_map (fun n -> find_all_non_overlapping s n) needles
    in
    let cnt = List.length offsets in
    if cnt > 0 then
      let fix =
        List.map
          (fun off -> Cst_edit.delete ~start_offset:off ~end_offset:(off + 3))
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"CHAR-013" ~severity:Warning
           ~message:"Bidirectional isolate chars U+2066–U+2069 present"
           ~count:cnt ~fix)
    else None
  in
  { id = "CHAR-013"; run; languages = [] }

(* CHAR-014: Unicode replacement character U+FFFD. v27.0.41: fix producer that
   deletes each U+FFFD byte (`ef bf bd`). U+FFFD is by Unicode definition the
   placeholder a decoder inserts when it encounters input it cannot decode; the
   original data is already lost at the encoding step before we see the source,
   so deletion is the minimum-surprise choice (the file already shows a
   corruption marker; we just clean it up). Single-needle delete, mirrors
   v27.0.22 ENC-007, v27.0.23 ENC-017, v27.0.24 ENC-021, v27.0.33 ENC-023
   exactly. *)
let r_char_014 : rule =
  let needle = "\xef\xbf\xbd" in
  let run s =
    let offsets = find_all_non_overlapping s needle in
    let cnt = List.length offsets in
    if cnt > 0 then
      let fix =
        List.map
          (fun off -> Cst_edit.delete ~start_offset:off ~end_offset:(off + 3))
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"CHAR-014" ~severity:Warning
           ~message:"Unicode replacement � found – decoding error" ~count:cnt
           ~fix)
    else None
  in
  { id = "CHAR-014"; run; languages = [] }

(* CHAR-021: Zero-width no-break space U+FEFF (BOM) at any offset except 0.

   Info since 2026-11-27 (belt work, design feff, reconciliation R2): this is
   ENC-002's predicate and count exactly (and SPC-012's), so it duplicates
   ENC-002, which owns the diagnostic at Warning and the fix. It keeps firing on
   every path; no conflicts_with edge suppresses it (an edge would let a policy
   that disables the winner silently hide all three). The message's "inside
   paragraph" is not computed: it fires in comments, the preamble and after
   \end{document}. The message is kept because unicode_golden pins it. *)
let r_char_021 : rule =
  let run s =
    (* Count U+FEFF occurrences, skip the one at file start (legitimate BOM) *)
    let bom = "\xef\xbb\xbf" in
    let total = count_substring s bom in
    let starts_with_bom = String.length s >= 3 && String.sub s 0 3 = bom in
    let cnt = if starts_with_bom then total - 1 else total in
    if cnt > 0 then
      Some
        (mk_result ~id:"CHAR-021" ~severity:Info
           ~message:"Zero‑width no‑break space U+FEFF inside paragraph"
           ~count:cnt)
    else None
  in
  { id = "CHAR-021"; run; languages = [] }

(* CHAR-015: Emoji detected in source *)
let r_char_015 : rule =
  let run s =
    (* Scan for common emoji ranges encoded in UTF-8: U+1F300-1F9FF = F0 9F 8C
       80 .. F0 9F A7 BF (4-byte seqs) *)
    let n = String.length s in
    let cnt = ref 0 in
    let i = ref 0 in
    while !i < n - 3 do
      if Char.code s.[!i] = 0xF0 && Char.code s.[!i + 1] = 0x9F then
        let b2 = Char.code s.[!i + 2] in
        (* U+1F300 = F0 9F 8C 80 through U+1F9FF = F0 9F A7 BF *)
        if b2 >= 0x8C && b2 <= 0xA7 then (
          incr cnt;
          i := !i + 4)
        else i := !i + 4
      else incr i
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"CHAR-015" ~severity:Info
           ~message:"Emoji detected in source" ~count:!cnt)
    else None
  in
  { id = "CHAR-015"; run; languages = [] }

(* CHAR-017: Full-width Latin letters detected.

   v27.0.54: fix producer that replaces each fullwidth Latin letter (3 bytes
   UTF-8) with its ASCII equivalent (1 byte): - U+FF21..U+FF3A (Ａ..Ｚ, EF BC
   A1..BA) → ASCII A..Z (0x41..5A); byte mapping `b2 - 0x60` (e.g. EF BC A1 →
   0x41). - U+FF41..U+FF5A (ａ..ｚ, EF BD 81..9A) → ASCII a..z (0x61..7A); byte
   mapping `b2 - 0x20` (e.g. EF BD 81 → 0x61).

   The NFKC-canonical fullwidth → halfwidth transform; replacement direction is
   unambiguous (fullwidth Latin letters in LaTeX source are almost universally
   accidental, typically from CJK paste). Reuses the pre-v27.0.54 custom range
   scanner shape, same pattern as v27.0.35 ENC-016 (fullwidth digits) but with
   two range branches and per-branch offset.

   Severity Warning preserved. *)
let r_char_017 : rule =
  let run s =
    let n = String.length s in
    let offsets = ref [] in
    let i = ref 0 in
    while !i < n - 2 do
      let b0 = Char.code s.[!i] in
      let b1 = Char.code s.[!i + 1] in
      let b2 = Char.code s.[!i + 2] in
      if b0 = 0xEF && b1 = 0xBC && b2 >= 0xA1 && b2 <= 0xBA then (
        offsets := (!i, b2 - 0x60) :: !offsets;
        i := !i + 3)
      else if b0 = 0xEF && b1 = 0xBD && b2 >= 0x81 && b2 <= 0x9A then (
        offsets := (!i, b2 - 0x20) :: !offsets;
        i := !i + 3)
      else incr i
    done;
    let offsets = List.rev !offsets in
    let cnt = List.length offsets in
    if cnt > 0 then
      let fix =
        List.map
          (fun (off, ascii) ->
            Cst_edit.replace ~start_offset:off ~end_offset:(off + 3)
              (String.make 1 (Char.chr ascii)))
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"CHAR-017" ~severity:Warning
           ~message:"Full‑width Latin letters detected" ~count:cnt ~fix)
    else None
  in
  { id = "CHAR-017"; run; languages = [] }

(* CHAR-018: Deprecated ligature characters present.

   v27.0.53: fix producer that replaces each precomposed Latin ligature
   codepoint (U+FB00 ﬀ, U+FB01 ﬁ, U+FB02 ﬂ, U+FB03 ﬃ, U+FB04 ﬄ — all 3 bytes
   UTF-8 `EF AC 80..84`) with its ASCII letter sequence (`ff`, `fi`, `fl`,
   `ffi`, `ffl`). LaTeX's font ligature-substitution will re-form the glyph at
   typeset time, so the visual output is preserved while making the source
   portable across input encodings and fonts.

   Shape: simple N-needle replace (no math/escape/URL filter — these ligature
   characters carry no math semantics and shouldn't appear inside math anyway).
   Same shape as v27.0.41 CHAR-005/013/014 batch but with non-uniform
   replacement strings.

   Severity Info preserved. *)
let r_char_018 : rule =
  let ligatures =
    [
      ("\xef\xac\x80", "ff");
      ("\xef\xac\x81", "fi");
      ("\xef\xac\x82", "fl");
      ("\xef\xac\x83", "ffi");
      ("\xef\xac\x84", "ffl");
    ]
  in
  let mk_fix_edits s =
    List.concat_map
      (fun (needle, replacement) ->
        let nlen = String.length needle in
        List.map
          (fun off ->
            Cst_edit.replace ~start_offset:off ~end_offset:(off + nlen)
              replacement)
          (Validators_l0_typo.find_all_non_overlapping s needle))
      ligatures
  in
  let run s =
    let cnt =
      List.fold_left
        (fun acc (needle, _) -> acc + count_substring s needle)
        0 ligatures
    in
    if cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"CHAR-018" ~severity:Info
             ~message:"Deprecated ligature ﬀ/ﬁ/ﬂ characters present" ~count:cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"CHAR-018" ~severity:Info
             ~message:"Deprecated ligature ﬀ/ﬁ/ﬂ characters present" ~count:cnt
             ~fix)
    else None
  in
  { id = "CHAR-018"; run; languages = [] }

(* CHAR-022: Deprecated tag characters U+E0000-E007F *)
let r_char_022 : rule =
  let run s =
    (* U+E0000-E007F = F3 A0 80 80 .. F3 A0 81 BF in UTF-8 *)
    let n = String.length s in
    let cnt = ref 0 in
    let i = ref 0 in
    while !i < n - 3 do
      if
        Char.code s.[!i] = 0xF3
        && Char.code s.[!i + 1] = 0xA0
        && (Char.code s.[!i + 2] = 0x80 || Char.code s.[!i + 2] = 0x81)
      then (
        incr cnt;
        i := !i + 4)
      else incr i
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"CHAR-022" ~severity:Warning
           ~message:"Deprecated tag characters U+E0000–E007F present"
           ~count:!cnt)
    else None
  in
  { id = "CHAR-022"; run; languages = [] }

(* CHAR-016: Double-width CJK punctuation in ASCII context.

   v27.0.63: fix producer with cross-rule delegation. CHAR-016 fires on all 8
   fullwidth CJK punctuation chars (count semantic preserved); the fix-set
   covers 6 of them and DELEGATES the other 2 (U+FF0C, U+FF0E) to CJK-001 /
   CJK-002 respectively to avoid overlapping edits. Same delegation shape as
   v27.0.60 TYPO-010 → SPC-016/021 and v27.0.56 SPC-035 / TYPO-051.

   Fix-set (3 bytes → 1 ASCII byte): - U+3001 `、` → `,` - U+3002 `。` → `.` -
   U+FF1A `：` → `:` - U+FF1B `；` → `;` - U+FF01 `！` → `!` - U+FF1F `？` → `?` -
   U+FF0C `，` — owned by CJK-001 (no edit emitted here) - U+FF0E `．` — owned by
   CJK-002 (no edit emitted here)

   Gates: outside math AND `is_ascii_context` (same shape as CJK-001/002). In
   genuinely-CJK runs the count still fires but no fix is emitted. *)
let r_char_016 : rule =
  let chars =
    [
      ("\xe3\x80\x81", ",", false);
      ("\xe3\x80\x82", ".", false);
      ("\xef\xbc\x8c", ",", true);
      (* delegated to CJK-001 *)
      ("\xef\xbc\x8e", ".", true);
      (* delegated to CJK-002 *)
      ("\xef\xbc\x9a", ":", false);
      ("\xef\xbc\x9b", ";", false);
      ("\xef\xbc\x81", "!", false);
      ("\xef\xbc\x9f", "?", false);
    ]
  in
  let run s =
    let cnt = ref 0 in
    let fix_edits = ref [] in
    let math = lazy (find_math_ranges s) in
    List.iter
      (fun (needle, ascii, delegated) ->
        let occurrences = find_all_non_overlapping s needle in
        cnt := !cnt + List.length occurrences;
        if not delegated then
          List.iter
            (fun off ->
              if
                (not (is_in_math_range (Lazy.force math) off))
                && is_ascii_context s off
              then
                fix_edits :=
                  Cst_edit.replace ~start_offset:off ~end_offset:(off + 3) ascii
                  :: !fix_edits)
            occurrences)
      chars;
    if !cnt > 0 then
      let msg = "Double‑width CJK punctuation in ASCII context" in
      if !fix_edits = [] then
        Some
          (mk_result ~id:"CHAR-016" ~severity:Warning ~message:msg ~count:!cnt)
      else
        (* Sort edits by start offset before emission for predictable apply
           order (fix_edits accumulated in arbitrary per-needle order). *)
        let sorted =
          List.sort
            (fun (a : Cst_edit.t) b -> compare a.start_offset b.start_offset)
            !fix_edits
        in
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"CHAR-016" ~severity:Warning
             ~message:msg ~count:!cnt ~fix:sorted)
    else None
  in
  { id = "CHAR-016"; run; languages = [] }

(* CHAR-019: Unicode minus U+2212 in text mode. v27.0.44: math-aware fix
   producer that replaces each U+2212 (`\xe2\x88\x92`, 3 bytes) outside math
   with an ASCII `-` (1 byte).

   U+2212 MINUS SIGN is the typographically correct minus character INSIDE math
   mode (LaTeX renders it via `-` in math; in Unicode-input documents the
   character is often the intended math minus). In TEXT mode it has no role —
   text minus is the ASCII hyphen `-`. Pre-v27.0.44 the count already filtered
   to text mode via `strip_math_segments` (so math-mode U+2212 doesn't fire);
   the fix emits replace edits at text-mode offsets computed via
   `find_math_ranges`+`is_in_math_range` (same shape as v27.0.7 TYPO-005 /
   v27.0.6 TYPO-004).

   Severity Info preserved. Each replace: 3 bytes → 1 byte. *)
let r_char_019 : rule =
  let needle = "\xe2\x88\x92" in
  let mk_fix_edits s =
    let math = find_math_ranges s in
    let outside off = not (is_in_math_range math off) in
    let offsets = List.filter outside (find_all_non_overlapping s needle) in
    List.map
      (fun off -> Cst_edit.replace ~start_offset:off ~end_offset:(off + 3) "-")
      offsets
  in
  let run s =
    (* Count semantic preserved from pre-v27.0.44: text-mode only (via
       strip_math_segments). Diverges from fix only on pathological cases the
       math-stripper handles differently from the offset filter; documented
       TYPO-002/003 pattern. *)
    let stripped = strip_math_segments s in
    let cnt = count_substring stripped needle in
    if cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"CHAR-019" ~severity:Info
             ~message:"Unicode minus U+2212 in text mode" ~count:cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"CHAR-019" ~severity:Info
             ~message:"Unicode minus U+2212 in text mode" ~count:cnt ~fix)
    else None
  in
  { id = "CHAR-019"; run; languages = [] }

(* CHAR-020: Sharp S in uppercase context — suggest SS *)
let r_char_020 : rule =
  let run s =
    (* U+00DF = C3 9F (lowercase sharp s) *)
    let n = String.length s in
    let cnt = ref 0 in
    let i = ref 0 in
    while !i < n - 1 do
      if Char.code s.[!i] = 0xC3 && Char.code s.[!i + 1] = 0x9F then (
        (* Check if surrounded by uppercase context *)
        let prev_upper =
          !i >= 1
          &&
          let c = Char.code s.[!i - 1] in
          c >= 0x41 && c <= 0x5A
        in
        let next_upper =
          !i + 2 < n
          &&
          let c = Char.code s.[!i + 2] in
          c >= 0x41 && c <= 0x5A
        in
        if prev_upper || next_upper then incr cnt;
        i := !i + 2)
      else incr i
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"CHAR-020" ~severity:Info
           ~message:"Sharp S ß in uppercase context – suggest SS" ~count:!cnt)
    else None
  in
  { id = "CHAR-020"; run; languages = [] }

(* CHAR-010: Right-to-left mark U+200F outside RTL context *)
let r_char_010 : rule =
  let run s =
    (* U+200F = E2 80 8F *)
    let n = String.length s in
    let cnt = ref 0 in
    let i = ref 0 in
    while !i < n - 2 do
      if
        Char.code s.[!i] = 0xE2
        && Char.code s.[!i + 1] = 0x80
        && Char.code s.[!i + 2] = 0x8F
      then (
        incr cnt;
        i := !i + 3)
      else incr i
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"CHAR-010" ~severity:Info
           ~message:"Right‑to‑left mark U+200F outside RTL context" ~count:!cnt)
    else None
  in
  { id = "CHAR-010"; run; languages = [] }

(* CHAR-011: Left-to-right mark U+200E unnecessary *)
let r_char_011 : rule =
  let run s =
    (* U+200E = E2 80 8E *)
    let n = String.length s in
    let cnt = ref 0 in
    let i = ref 0 in
    while !i < n - 2 do
      if
        Char.code s.[!i] = 0xE2
        && Char.code s.[!i + 1] = 0x80
        && Char.code s.[!i + 2] = 0x8E
      then (
        incr cnt;
        i := !i + 3)
      else incr i
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"CHAR-011" ~severity:Info
           ~message:"Left‑to‑right mark U+200E unnecessary" ~count:!cnt)
    else None
  in
  { id = "CHAR-011"; run; languages = [] }

(* CHAR-012: Zero-width joiner U+200D outside ligature context.

   v27.0.57: fix producer that deletes each U+200D (3 bytes UTF-8 `E2 80 8D`).
   Single-needle delete shape; same as v27.0.41 CHAR-014 (U+FFFD) and the
   v27.0.37..40 CHAR-006..009 batch.

   Note: legitimate ZWJ uses exist in emoji sequences (e.g. 👨‍💻 = man + ZWJ +
   computer), but those are extraordinarily rare in LaTeX source and are exactly
   what the rule already warns about — the spec description "outside ligature
   context" reflects that the typical ZWJ-in-LaTeX is accidental (Word/Slack
   paste). The current rule body fires unconditionally; the fix matches that
   semantic.

   Severity Info preserved. *)
let r_char_012 : rule =
  let needle = "\xe2\x80\x8d" in
  let mk_fix_edits s =
    List.map
      (fun off -> Cst_edit.delete ~start_offset:off ~end_offset:(off + 3))
      (Validators_l0_typo.find_all_non_overlapping s needle)
  in
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    let i = ref 0 in
    while !i < n - 2 do
      if
        Char.code s.[!i] = 0xE2
        && Char.code s.[!i + 1] = 0x80
        && Char.code s.[!i + 2] = 0x8D
      then (
        incr cnt;
        i := !i + 3)
      else incr i
    done;
    if !cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"CHAR-012" ~severity:Info
             ~message:"Zero‑width joiner U+200D outside ligature context"
             ~count:!cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"CHAR-012" ~severity:Info
             ~message:"Zero‑width joiner U+200D outside ligature context"
             ~count:!cnt ~fix)
    else None
  in
  { id = "CHAR-012"; run; languages = [] }

let rules_char : rule list =
  [
    r_char_005;
    r_char_006;
    r_char_007;
    r_char_008;
    r_char_009;
    r_char_010;
    r_char_011;
    r_char_012;
    r_char_013;
    r_char_014;
    r_char_015;
    r_char_016;
    r_char_017;
    r_char_018;
    r_char_019;
    r_char_020;
    r_char_021;
    r_char_022;
  ]

(* ── SPC rules: spacing and whitespace ─────────────────────────────── *)

(* SPC-001: Line longer than 120 characters *)
let r_spc_001 : rule =
  let run s =
    let _, matched = any_line_pred s (fun line -> String.length line > 120) in
    if matched > 0 then
      Some
        (mk_result ~id:"SPC-001" ~severity:Info
           ~message:"Line longer than 120 characters" ~count:matched)
    else None
  in
  { id = "SPC-001"; run; languages = [] }

(* Walk source line by line, emitting (line_start, line_end_excl_newline)
   offsets for each line. The trailing line without a newline counts. *)
let iter_line_spans (s : string) (f : int -> int -> unit) : unit =
  let n = String.length s in
  let line_start = ref 0 in
  let i = ref 0 in
  while !i < n do
    if s.[!i] = '\n' then (
      f !line_start !i;
      line_start := !i + 1;
      incr i)
    else incr i
  done;
  if !line_start < n then f !line_start n

(* SPC-002: Line containing only whitespace *)
let r_spc_002 : rule =
  let run s =
    let is_ws_only_substr ofs len =
      len > 0
      &&
      let ok = ref true in
      for j = 0 to len - 1 do
        let c = s.[ofs + j] in
        if c <> ' ' && c <> '\t' && c <> '\r' then ok := false
      done;
      !ok
    in
    let matched = ref 0 in
    let edits = ref [] in
    iter_line_spans s (fun lstart lend ->
        if is_ws_only_substr lstart (lend - lstart) then (
          incr matched;
          edits :=
            Cst_edit.replace ~start_offset:lstart ~end_offset:lend "" :: !edits));
    if !matched > 0 then
      let fix = List.rev !edits in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-002" ~severity:Info
             ~message:"Line containing only whitespace" ~count:!matched)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"SPC-002" ~severity:Info
             ~message:"Line containing only whitespace" ~count:!matched ~fix)
    else None
  in
  { id = "SPC-002"; run; languages = [] }

(* SPC-003: Hard tab precedes non-tab text (mixed indent) *)
let r_spc_003 : rule =
  let run s =
    (* Compute mixed-indent state and the indent length (chars to replace). *)
    let analyse_line lstart lend =
      let i = ref lstart in
      let has_tab = ref false in
      let has_space = ref false in
      while !i < lend && (s.[!i] = ' ' || s.[!i] = '\t') do
        if s.[!i] = '\t' then has_tab := true else has_space := true;
        incr i
      done;
      let mixed = !has_tab && !has_space && !i < lend in
      (mixed, !i)
    in
    let matched = ref 0 in
    let edits = ref [] in
    iter_line_spans s (fun lstart lend ->
        let mixed, indent_end = analyse_line lstart lend in
        if mixed then (
          incr matched;
          (* Replace tabs in the indent run with 4 spaces, preserving any space
             characters already in the indent. *)
          let buf = Buffer.create (indent_end - lstart) in
          for j = lstart to indent_end - 1 do
            if s.[j] = '\t' then Buffer.add_string buf "    "
            else Buffer.add_char buf s.[j]
          done;
          edits :=
            Cst_edit.replace ~start_offset:lstart ~end_offset:indent_end
              (Buffer.contents buf)
            :: !edits));
    if !matched > 0 then
      let fix = List.rev !edits in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-003" ~severity:Warning
             ~message:"Hard tab precedes non‑tab text (mixed indent)"
             ~count:!matched)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"SPC-003" ~severity:Warning
             ~message:"Hard tab precedes non‑tab text (mixed indent)"
             ~count:!matched ~fix)
    else None
  in
  { id = "SPC-003"; run; languages = [] }

(* SPC-004: Carriage return U+000D without LF *)
let r_spc_004 : rule =
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    let edits = ref [] in
    for i = 0 to n - 1 do
      if s.[i] = '\r' && not (i + 1 < n && s.[i + 1] = '\n') then (
        incr cnt;
        edits :=
          Cst_edit.replace ~start_offset:i ~end_offset:(i + 1) "\n" :: !edits)
    done;
    if !cnt > 0 then
      let fix = List.rev !edits in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-004" ~severity:Warning
             ~message:"Carriage return U+000D without LF" ~count:!cnt)
      else
        Some
          (mk_result_with_fix ~id:"SPC-004" ~severity:Warning
             ~message:"Carriage return U+000D without LF" ~count:!cnt ~fix)
    else None
  in
  { id = "SPC-004"; run; languages = [] }

(* SPC-005: Trailing tab at end of line *)
let r_spc_005 : rule =
  let run s =
    let matched = ref 0 in
    let edits = ref [] in
    iter_line_spans s (fun lstart lend ->
        if lend > lstart && s.[lend - 1] = '\t' then (
          incr matched;
          (* Strip the trailing tab run (tabs at end of line). *)
          let trim_start = ref lend in
          while !trim_start > lstart && s.[!trim_start - 1] = '\t' do
            decr trim_start
          done;
          edits :=
            Cst_edit.replace ~start_offset:!trim_start ~end_offset:lend ""
            :: !edits));
    if !matched > 0 then
      let fix = List.rev !edits in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-005" ~severity:Info
             ~message:"Trailing tab at end of line" ~count:!matched)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"SPC-005" ~severity:Info
             ~message:"Trailing tab at end of line" ~count:!matched ~fix)
    else None
  in
  { id = "SPC-005"; run; languages = [] }

(* SPC-006: Indentation mixes spaces and tabs *)
let r_spc_006 : rule =
  let run s =
    let has_mixed_indent line =
      let len = String.length line in
      if len = 0 then false
      else
        let seen_tab = ref false in
        let seen_space_after_tab = ref false in
        let i = ref 0 in
        while !i < len && (line.[!i] = ' ' || line.[!i] = '\t') do
          if line.[!i] = '\t' then seen_tab := true
          else if !seen_tab then seen_space_after_tab := true;
          incr i
        done;
        !seen_space_after_tab
    in
    let _, matched = any_line_pred s has_mixed_indent in
    if matched > 0 then (
      (* v27.x: fix producer (catalog token [convert_tabs]). The count above is
         UNCHANGED — it still counts lines whose leading whitespace places a
         space after a tab. The fix converts each leading-indentation tab on a
         matched line to 4 spaces (same convention as TYPO-006), normalising the
         indentation to all-spaces so the space-after-tab mix disappears.
         Idempotent: a re-run finds no tabs in the indent, so no further edits.
         Tabs inside verbatim/comment/url/math are left untouched via the shared
         exempt set, falling back to a diagnose-only result if every edit
         drops. *)
      let exempt = find_exempt_ranges s in
      let len = String.length s in
      let edits = ref [] in
      let process_line line_start line_end =
        let line = String.sub s line_start (line_end - line_start) in
        if has_mixed_indent line then
          let j = ref line_start in
          while !j < line_end && (s.[!j] = ' ' || s.[!j] = '\t') do
            if s.[!j] = '\t' && not (is_in_exempt_range exempt !j) then
              edits :=
                Cst_edit.replace ~start_offset:!j ~end_offset:(!j + 1) "    "
                :: !edits;
            incr j
          done
      in
      let cur = ref 0 in
      let i = ref 0 in
      while !i < len do
        if s.[!i] = '\n' then (
          process_line !cur !i;
          cur := !i + 1);
        incr i
      done;
      if !cur < len then process_line !cur len;
      let fix = List.rev !edits in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-006" ~severity:Info
             ~message:"Indentation mixes spaces and tabs" ~count:matched)
      else
        Some
          (mk_result_with_fix ~id:"SPC-006" ~severity:Info
             ~message:"Indentation mixes spaces and tabs" ~count:matched ~fix))
    else None
  in
  { id = "SPC-006"; run; languages = [] }

(* SPC-012: BOM not at file start.

   v26.3 §3 item E (deferred batch) originally added a fix producer that deleted
   each interior BOM occurrence — but ENC-002 (shipped in the same v26.3.0
   release) emits the IDENTICAL delete edit for the IDENTICAL byte sequence at
   the IDENTICAL offsets. Two rules producing duplicate fixes for one source
   condition forces `apply_best_effort` to deduplicate and bloats the diagnostic
   stream.

   v27.0.46 cleanup: SPC-012 reverts to count-only [mk_result] (no fix emission)
   so only ENC-002 owns the auto-fix for mid-file BOMs. Both rules still fire as
   separate diagnostics — this preserves the v26.3.0 contract (the two rules
   document different aspects of the same source issue: ENC for encoding
   hygiene, SPC for paragraph structure) and the existing
   test_validators_enc_char_spc.ml assertions (lines 324, 330, 437).

   2026-11-27 (belt work, design feff, reconciliation R2): severities are now
   ENC-002 Warning (it left the compile belt: U+FEFF is not a compile predicate)
   and SPC-012 Info, like CHAR-021, which counts the same bytes. All three still
   fire as separate diagnostics. *)
let r_spc_012 : rule =
  let message = "BOM not at file start" in
  let run s =
    let bom = "\xef\xbb\xbf" in
    let total = count_substring s bom in
    let at_start = String.length s >= 3 && String.sub s 0 3 = bom in
    let interior = if at_start then total - 1 else total in
    if interior > 0 then
      Some (mk_result ~id:"SPC-012" ~severity:Info ~message ~count:interior)
    else None
  in
  { id = "SPC-012"; run; languages = [] }

(* SPC-024: Leading spaces on blank line *)
let r_spc_024 : rule =
  let run s =
    let is_spaces_only_blank line =
      let len = String.length line in
      len > 0
      &&
      let all_space = ref true in
      for i = 0 to len - 1 do
        if line.[i] <> ' ' && line.[i] <> '\t' then all_space := false
      done;
      !all_space
    in
    let _, matched = any_line_pred s is_spaces_only_blank in
    if matched > 0 then
      Some
        (mk_result ~id:"SPC-024" ~severity:Info
           ~message:"Leading spaces on blank line" ~count:matched)
    else None
  in
  { id = "SPC-024"; run; languages = [] }

(* SPC-028: Multiple consecutive ~ (non-breaking spaces).

   v27.0.58: fix producer that collapses each run of 2+ consecutive `~` chars to
   a single `~`. Emits one delete-edit per run, covering the N-1 surplus tildes.
   Same shape family as v27.0.43 TYPO-055 (`\,\,` collapse) and v27.0.15
   TYPO-042 (`??+` collapse).

   Count semantic preserved from pre-v27.0.58 (`count_substring s "~~"`,
   overlapping: 3 tildes = 2 matches, 4 = 3, etc.). The fix emits ONE edit per
   RUN regardless of run length, so the fix-edit count and the diagnostic count
   diverge on long runs — same pattern as TYPO-042 / TYPO-055.

   No cross-rule audit conflict: SPC-028 is the only rule firing on `~`.

   Severity Warning preserved. *)
let r_spc_028 : rule =
  let mk_fix_edits s =
    let runs = Validators_l0_typo.find_consecutive_runs s '~' ~min_len:2 in
    List.map
      (fun (start, stop) ->
        Cst_edit.delete ~start_offset:(start + 1) ~end_offset:stop)
      runs
  in
  let run s =
    let cnt = count_substring s "~~" in
    if cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-028" ~severity:Warning
             ~message:"Multiple consecutive ~ NBSPs" ~count:cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"SPC-028" ~severity:Warning
             ~message:"Multiple consecutive ~ NBSPs" ~count:cnt ~fix)
    else None
  in
  { id = "SPC-028"; run; languages = [] }

(* SPC-007: Three or more consecutive blank lines *)
let r_spc_007 : rule =
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    let consecutive_newlines = ref 0 in
    for i = 0 to n - 1 do
      if s.[i] = '\n' then (
        incr consecutive_newlines;
        (* 3 consecutive newlines = 2+ blank lines between content; 4 = 3+ blank
           lines which is what we flag *)
        if !consecutive_newlines = 4 then incr cnt
        else if !consecutive_newlines > 4 then () (* already counted *))
      else if s.[i] <> '\r' && s.[i] <> ' ' && s.[i] <> '\t' then
        consecutive_newlines := 0
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"SPC-007" ~severity:Info
           ~message:"Three or more consecutive blank lines" ~count:!cnt)
    else None
  in
  { id = "SPC-007"; run; languages = [] }

(* SPC-008: Paragraph starts with whitespace (indented first line after
   blank) *)
let r_spc_008 : rule =
  (* v26.5 §7: paragraph-starts-with-whitespace fix. Walks line spans in the
     original source so fix offsets are exact. Skips lines that start with
     `\item` after the leading whitespace (per the original count logic). *)
  let run s =
    let line_is_blank lstart lend =
      let i = ref lstart in
      while
        !i < lend
        &&
        let c = s.[!i] in
        c = ' ' || c = '\t' || c = '\r'
      do
        incr i
      done;
      !i = lend
    in
    let leading_ws_end lstart lend =
      let i = ref lstart in
      while !i < lend && (s.[!i] = ' ' || s.[!i] = '\t') do
        incr i
      done;
      !i
    in
    let starts_with_item lstart lend =
      let trim = leading_ws_end lstart lend in
      trim + 5 <= lend && String.sub s trim 5 = "\\item"
    in
    let cnt = ref 0 in
    let edits = ref [] in
    let prev_blank = ref true in
    iter_line_spans s (fun lstart lend ->
        let has_leading_ws =
          lend > lstart && (s.[lstart] = ' ' || s.[lstart] = '\t')
        in
        if !prev_blank && has_leading_ws && not (starts_with_item lstart lend)
        then (
          incr cnt;
          let trim = leading_ws_end lstart lend in
          if trim > lstart then
            edits :=
              Cst_edit.replace ~start_offset:lstart ~end_offset:trim ""
              :: !edits);
        prev_blank := line_is_blank lstart lend);
    if !cnt > 0 then
      let fix = List.rev !edits in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-008" ~severity:Info
             ~message:"Paragraph starts with whitespace" ~count:!cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"SPC-008" ~severity:Info
             ~message:"Paragraph starts with whitespace" ~count:!cnt ~fix)
    else None
  in
  { id = "SPC-008"; run; languages = [] }

(* SPC-009: Non-breaking space ~ at line start *)
let r_spc_009 : rule =
  let run s =
    let matched = ref 0 in
    let edits = ref [] in
    iter_line_spans s (fun lstart lend ->
        if lend > lstart then
          if s.[lstart] = '~' then (
            incr matched;
            edits :=
              Cst_edit.replace ~start_offset:lstart ~end_offset:(lstart + 1) ""
              :: !edits)
          else if
            lend - lstart >= 2
            && Char.code s.[lstart] = 0xC2
            && Char.code s.[lstart + 1] = 0xA0
          then (
            incr matched;
            edits :=
              Cst_edit.replace ~start_offset:lstart ~end_offset:(lstart + 2) ""
              :: !edits));
    if !matched > 0 then
      let fix = List.rev !edits in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-009" ~severity:Warning
             ~message:"Non‑breaking space ~ at line start" ~count:!matched)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"SPC-009" ~severity:Warning
             ~message:"Non‑breaking space ~ at line start" ~count:!matched ~fix)
    else None
  in
  { id = "SPC-009"; run; languages = [] }

(* SPC-013: Whitespace-only paragraph *)
let r_spc_013 : rule =
  let run s =
    (* A paragraph that contains only whitespace chars but is non-empty. Blank
       line = truly empty (length 0). Whitespace-only = length > 0, all chars
       are spaces/tabs. *)
    let lines = String.split_on_char '\n' s in
    let cnt = ref 0 in
    let para_started = ref false in
    let para_has_content = ref false in
    let para_has_ws = ref false in
    let flush () =
      if !para_started && !para_has_ws && not !para_has_content then incr cnt;
      para_started := false;
      para_has_content := false;
      para_has_ws := false
    in
    List.iter
      (fun line ->
        if String.length line = 0 then flush ()
        else
          let all_ws = ref true in
          String.iter
            (fun c ->
              if c <> ' ' && c <> '\t' && c <> '\r' then all_ws := false)
            line;
          if !all_ws then (
            para_started := true;
            para_has_ws := true)
          else (
            para_started := true;
            para_has_content := true))
      lines;
    flush ();
    if !cnt > 0 then
      Some
        (mk_result ~id:"SPC-013" ~severity:Info
           ~message:"Whitespace‑only paragraph" ~count:!cnt)
    else None
  in
  { id = "SPC-013"; run; languages = [] }

(* SPC-014: Mixed LF and CRLF within same file *)
let r_spc_014 : rule =
  let run s =
    let n = String.length s in
    let has_crlf = ref false in
    let has_bare_lf = ref false in
    let i = ref 0 in
    while !i < n do
      if s.[!i] = '\r' && !i + 1 < n && s.[!i + 1] = '\n' then (
        has_crlf := true;
        i := !i + 2)
      else if s.[!i] = '\n' then (
        has_bare_lf := true;
        incr i)
      else incr i
    done;
    if !has_crlf && !has_bare_lf then
      Some
        (mk_result ~id:"SPC-014" ~severity:Info
           ~message:"Mixed LF and CRLF within paragraph" ~count:1)
    else None
  in
  { id = "SPC-014"; run; languages = [] }

(* SPC-015: Indentation exceeds 8 spaces *)
let r_spc_015 : rule =
  let run s =
    let deep_indent line =
      let len = String.length line in
      let i = ref 0 in
      while !i < len && line.[!i] = ' ' do
        incr i
      done;
      !i > 8 && !i < len
    in
    let _, matched = any_line_pred s deep_indent in
    if matched > 0 then
      Some
        (mk_result ~id:"SPC-015" ~severity:Info
           ~message:"Indentation exceeds 8 spaces" ~count:matched)
    else None
  in
  { id = "SPC-015"; run; languages = [] }

(* SPC-016: Space before semicolon.

   v27.0.60: fix producer. For each `" ;"` occurrence outside math, emit a
   single-byte delete at the leading-space offset. Count semantic preserved from
   pre-v27.0.60 (`count_substring (strip_math_segments s) " ;"`); the fix uses
   `find_all_non_overlapping` + `find_math_ranges` filter, which produces the
   same offset set as the strip-then-count semantic for the non-self-
   overlapping ASCII needle ` ;`.

   Cross-rule: TYPO-010 (space before `, . ; : ? !`) also fires on the same `;`
   positions at Info severity. v27.0.60 filters TYPO-010's fix-set at `;`/`:`
   positions, delegating to SPC-016/021 — same shape as v27.0.56
   SPC-035/TYPO-051 leading-run filter. SPC-016 stays Warning, TYPO-010 stays
   Info; both diagnostics emit, only one fix per offset (SPC-016's 1-byte delete
   supersedes TYPO-010's 2-byte→1-byte replace).

   Severity Warning preserved. *)
let r_spc_016 : rule =
  let needle = " ;" in
  let run s =
    let cnt = count_substring (strip_math_segments s) needle in
    if cnt > 0 then
      let math = find_math_ranges s in
      let fix_offsets =
        List.filter
          (fun off -> not (is_in_math_range math off))
          (find_all_non_overlapping s needle)
      in
      let fix =
        List.map
          (fun off -> Cst_edit.delete ~start_offset:off ~end_offset:(off + 1))
          fix_offsets
      in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-016" ~severity:Warning
             ~message:"Space before semicolon" ~count:cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"SPC-016" ~severity:Warning
             ~message:"Space before semicolon" ~count:cnt ~fix)
    else None
  in
  { id = "SPC-016"; run; languages = [] }

(* SPC-017: Missing thin space before units — detect patterns like "5cm",
   "100kg", "3.5 GHz" where a number directly adjoins a unit abbreviation
   without a thin space (\,). We check for digit-letter transitions in text mode
   where the letter sequence matches a known SI/common unit. *)
let r_spc_017 : rule =
  let re =
    Re_compat.regexp
      {|[0-9]\(mm\|cm\|km\|m\|kg\|g\|mg\|lb\|oz\|ml\|kl\|dB\|Hz\|kHz\|MHz\|GHz\|THz\|eV\|keV\|MeV\|GeV\|TeV\|K\|Pa\|kPa\|MPa\|bar\|atm\|mol\|cd\|lm\|lx\|Bq\|Gy\|Sv\|kat\|rad\|sr\|V\|kV\|mV\|W\|kW\|MW\|GW\|J\|kJ\|MJ\|cal\|kcal\|A\|mA\|N\|kN\|s\|ms\|ns\|min\|h\)\b|}
  in
  let run s =
    let s_text = strip_math_segments s in
    let cnt = ref 0 in
    let i = ref 0 in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward re s_text !i in
         incr cnt;
         i := Re_compat.match_end _mr
       done
     with Not_found -> ());
    if !cnt > 0 then (
      (* Bucket-C CANDIDATE: insert a thin space \, between the number and the
         unit (e.g. `5cm` -> `5\,cm`). The diagnostic COUNT is computed on the
         math-stripped copy [s_text] (whose offsets do NOT map back to [s]), so
         candidates are produced by RE-searching the ORIGINAL [s] and dropping
         any that fall in a protected region (incl. math) via
         [candidates_drop_exempt]. match_beginning is the digit; the unit starts
         one byte later, so the insertion point is match_beginning + 1. *)
      let cands = ref [] in
      let j = ref 0 in
      (try
         while true do
           let mr, _ = Re_compat.search_forward re s !j in
           let mb = Re_compat.match_beginning mr in
           cands :=
             {
               c_edits = [ Cst_edit.insert ~at:(mb + 1) "\\," ];
               c_label = "Insert a thin space \\, between the number and unit";
             }
             :: !cands;
           j := Re_compat.match_end mr
         done
       with Not_found -> ());
      let candidates = candidates_drop_exempt s (List.rev !cands) in
      if candidates = [] then
        Some
          (mk_result ~id:"SPC-017" ~severity:Info
             ~message:"Missing thin space before units (e.g. 5 cm)" ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"SPC-017" ~severity:Info
             ~message:"Missing thin space before units (e.g. 5 cm)" ~count:!cnt
             ~candidates))
    else None
  in
  { id = "SPC-017"; run; languages = [] }

(* SPC-019: Trailing full-width space U+3000 at line end.

   v27.0.55: fix producer that, for each line ending in one-or-more U+3000
   ideographic space chars (3 bytes UTF-8 `E3 80 80`), emits a delete edit
   covering the entire trailing run. Count semantic preserved from pre-v27.0.55
   (= number of lines where the last 3 bytes are U+3000 == lines with ≥1
   trailing U+3000); the fix may delete multiple chars per matched line.

   Custom line-scanner pattern (vs `any_line_pred`) because the fix needs
   absolute byte offsets, not just a count.

   Severity Warning preserved. *)
let r_spc_019 : rule =
  let run s =
    let len = String.length s in
    let edits = ref [] in
    let matched = ref 0 in
    let process_line line_start line_end =
      let trim_end = ref line_end in
      while
        !trim_end - line_start >= 3
        && Char.code s.[!trim_end - 3] = 0xE3
        && Char.code s.[!trim_end - 2] = 0x80
        && Char.code s.[!trim_end - 1] = 0x80
      do
        trim_end := !trim_end - 3
      done;
      if !trim_end < line_end then (
        incr matched;
        edits :=
          Cst_edit.delete ~start_offset:!trim_end ~end_offset:line_end :: !edits)
    in
    let cur = ref 0 in
    let i = ref 0 in
    while !i < len do
      if s.[!i] = '\n' then (
        process_line !cur !i;
        cur := !i + 1);
      incr i
    done;
    if !cur < len then process_line !cur len;
    let edits = List.rev !edits in
    if !matched > 0 then
      if edits = [] then
        Some
          (mk_result ~id:"SPC-019" ~severity:Warning
             ~message:"Trailing full‑width space U+3000 at line end"
             ~count:!matched)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"SPC-019" ~severity:Warning
             ~message:"Trailing full‑width space U+3000 at line end"
             ~count:!matched ~fix:edits)
    else None
  in
  { id = "SPC-019"; run; languages = [] }

(* SPC-021: Space before colon.

   v27.0.60: fix producer. Same shape as SPC-016 (space-before-semicolon):
   single-byte delete at leading-space offset, math-aware via
   `find_math_ranges`, count semantic preserved from the prior `count_substring
   (strip_math_segments s) " :"`.

   Cross-rule with TYPO-010: TYPO-010 still counts `:` at Info severity but its
   fix-set is filtered to skip `:` positions in v27.0.60, delegating to
   SPC-021. *)
let r_spc_021 : rule =
  let needle = " :" in
  let run s =
    let cnt = count_substring (strip_math_segments s) needle in
    if cnt > 0 then
      let math = find_math_ranges s in
      let fix_offsets =
        List.filter
          (fun off -> not (is_in_math_range math off))
          (find_all_non_overlapping s needle)
      in
      let fix =
        List.map
          (fun off -> Cst_edit.delete ~start_offset:off ~end_offset:(off + 1))
          fix_offsets
      in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-021" ~severity:Warning
             ~message:"Space before colon" ~count:cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"SPC-021" ~severity:Warning
             ~message:"Space before colon" ~count:cnt ~fix)
    else None
  in
  { id = "SPC-021"; run; languages = [] }

(* SPC-025: Space before ellipsis \dots.

   v27.0.59: fix producer that deletes the leading space before each ellipsis
   match (`" \dots"` 6 bytes or `" \xe2\x80\xa6"` 4 bytes, the latter being the
   literal U+2026 codepoint). Emits a single-byte delete at the match offset
   (the leading space) for each occurrence.

   Two-needle list shape; same as v27.0.17 TYPO-049 (delete space after curly
   opening quote). Count semantic preserved (overlapping `count_substring` per
   needle; non-overlapping match offsets for the fix-set may diverge on
   pathological inputs but this needle pair does not self-overlap).

   Cross-rule audit clean: - TYPO-005 fires on `...` (3 dots → `\dots`),
   different needle. - TYPO-053 fires on U+22EF, different needle. - TYPO-010
   (space-before-punct) excludes `\dots` (not in punct list).

   Severity Info preserved. *)
let r_spc_025 : rule =
  let needles = [ " \\dots"; " \xe2\x80\xa6" ] in
  let mk_fix_edits s =
    List.concat_map
      (fun needle ->
        List.map
          (fun off ->
            (* Delete the leading space (1 byte at the match offset). *)
            Cst_edit.delete ~start_offset:off ~end_offset:(off + 1))
          (Validators_l0_typo.find_all_non_overlapping s needle))
      needles
  in
  let run s =
    let cnt = count_substring s " \\dots" + count_substring s " \xe2\x80\xa6" in
    if cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-025" ~severity:Info
             ~message:{|Space before ellipsis \dots|} ~count:cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"SPC-025" ~severity:Info
             ~message:{|Space before ellipsis \dots|} ~count:cnt ~fix)
    else None
  in
  { id = "SPC-025"; run; languages = [] }

(* SPC-026: Mixed indentation width at same list depth — detect inconsistent
   indentation levels inside list environments (itemize/enumerate/description).
   If \item lines within the same environment use different leading whitespace
   widths, this rule fires. *)
let r_spc_026 : rule =
  let run s =
    let envs = [ "itemize"; "enumerate"; "description" ] in
    let cnt = ref 0 in
    let cands = ref [] in
    List.iter
      (fun env ->
        (* Absolute (content_start, content_end) of every block body, so the
           candidate can emit edits at real source offsets. Mirrors the byte
           range walked by [extract_env_blocks] used for the count. *)
        let ranges = extract_env_block_ranges env s in
        List.iter
          (fun (cstart, cend) ->
            let blk = String.sub s cstart (cend - cstart) in
            let lines = String.split_on_char '\n' blk in
            (* Collect (abs_line_start, indent_width) for each \item line. *)
            let items = ref [] in
            let line_off = ref cstart in
            List.iter
              (fun line ->
                let len = String.length line in
                let j = ref 0 in
                while !j < len && (line.[!j] = ' ' || line.[!j] = '\t') do
                  incr j
                done;
                if
                  !j < len
                  && !j + 5 <= len
                  && String.sub line !j (min 5 (len - !j)) = "\\item"
                then items := (!line_off, !j) :: !items;
                (* advance past this line + the '\n' that split removed *)
                line_off := !line_off + len + 1)
              lines;
            let items = List.rev !items in
            let widths = List.map snd items in
            match widths with
            | [] | [ _ ] -> ()
            | first :: rest ->
                if List.exists (fun w -> w <> first) rest then (
                  incr cnt;
                  (* Bucket-C CANDIDATE (v27.1.48): normalise every \item's
                     leading whitespace to a canonical width = the MODAL indent
                     (most common), ties broken by the FIRST \item's width. Each
                     off-target line gets one edit replacing its [line_start,
                     line_start+width) run of leading whitespace with the target
                     number of spaces. Byte-safe (review-only). *)
                  let tally = Hashtbl.create 8 in
                  List.iter
                    (fun w ->
                      Hashtbl.replace tally w
                        (1 + try Hashtbl.find tally w with Not_found -> 0))
                    widths;
                  (* modal width; on a tie prefer the first \item's width *)
                  let target =
                    List.fold_left
                      (fun best w ->
                        let cw = Hashtbl.find tally w in
                        let cb = Hashtbl.find tally best in
                        if cw > cb then w else best)
                      first widths
                  in
                  let edits =
                    List.filter_map
                      (fun (loff, w) ->
                        if w <> target then
                          Some
                            (Cst_edit.replace ~start_offset:loff
                               ~end_offset:(loff + w) (String.make target ' '))
                        else None)
                      items
                  in
                  if edits <> [] then
                    cands :=
                      {
                        c_edits = edits;
                        c_label =
                          "Normalise \\item indentation to the modal width";
                      }
                      :: !cands))
          ranges)
      envs;
    if !cnt > 0 then
      let candidates = candidates_drop_exempt s (List.rev !cands) in
      if candidates = [] then
        Some
          (mk_result ~id:"SPC-026" ~severity:Info
             ~message:"Mixed indentation width at same list depth" ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"SPC-026" ~severity:Info
             ~message:"Mixed indentation width at same list depth" ~count:!cnt
             ~candidates)
    else None
  in
  { id = "SPC-026"; run; languages = [] }

(* SPC-029: Indentation uses NBSP U+00A0 characters.

   v27.1.9: fix producer (catalog token `replace_space`). Count semantic is
   UNCHANGED — `any_line_pred s nbsp_indent` still tallies one per line whose
   first two bytes are the NBSP `C2 A0`. The fix replaces, for each such line,
   the entire line-leading run of NBSP chars with the same number of ASCII
   spaces (0x20), building the edit over the ORIGINAL source `s` (absolute
   offsets) and dropping it if it lands in an exempt range via
   `mk_result_with_fix_exempt`. Replacing leading NBSP with ASCII space is
   idempotent: a second pass finds no leading `C2 A0`. *)
let r_spc_029 : rule =
  let run s =
    let nbsp_indent line =
      String.length line >= 2
      && Char.code line.[0] = 0xC2
      && Char.code line.[1] = 0xA0
    in
    let _, matched = any_line_pred s nbsp_indent in
    if matched > 0 then (
      let len = String.length s in
      let edits = ref [] in
      let process_line line_start line_end =
        if
          line_end - line_start >= 2
          && Char.code s.[line_start] = 0xC2
          && Char.code s.[line_start + 1] = 0xA0
        then (
          let run_end = ref line_start in
          while
            line_end - !run_end >= 2
            && Char.code s.[!run_end] = 0xC2
            && Char.code s.[!run_end + 1] = 0xA0
          do
            run_end := !run_end + 2
          done;
          let nspaces = (!run_end - line_start) / 2 in
          edits :=
            Cst_edit.replace ~start_offset:line_start ~end_offset:!run_end
              (String.make nspaces ' ')
            :: !edits)
      in
      let cur = ref 0 in
      let i = ref 0 in
      while !i < len do
        if s.[!i] = '\n' then (
          process_line !cur !i;
          cur := !i + 1);
        incr i
      done;
      if !cur < len then process_line !cur len;
      let edits = List.rev !edits in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"SPC-029" ~severity:Warning
           ~message:"Indentation uses NBSP characters" ~count:matched ~fix:edits))
    else None
  in
  { id = "SPC-029"; run; languages = [] }

(* SPC-030: Line starts with full-width space U+3000.

   v27.0.56: fix producer that, for each line starting with one-or-more U+3000
   ideographic-space chars (3 bytes UTF-8 `E3 80 80`), emits a single delete
   edit covering the entire leading run. Mirror of v27.0.55 SPC-019 (trailing
   U+3000) but at line-start.

   Count semantic preserved: pre-v27.0.56 counted lines whose FIRST 3 bytes
   equal `E3 80 80` (i.e. lines with ≥1 leading U+3000). Severity Warning
   preserved. *)
let r_spc_030 : rule =
  let run s =
    let len = String.length s in
    let edits = ref [] in
    let matched = ref 0 in
    let process_line line_start line_end =
      let trim_start = ref line_start in
      while
        line_end - !trim_start >= 3
        && Char.code s.[!trim_start] = 0xE3
        && Char.code s.[!trim_start + 1] = 0x80
        && Char.code s.[!trim_start + 2] = 0x80
      do
        trim_start := !trim_start + 3
      done;
      if !trim_start > line_start then (
        incr matched;
        edits :=
          Cst_edit.delete ~start_offset:line_start ~end_offset:!trim_start
          :: !edits)
    in
    let cur = ref 0 in
    let i = ref 0 in
    while !i < len do
      if s.[!i] = '\n' then (
        process_line !cur !i;
        cur := !i + 1);
      incr i
    done;
    if !cur < len then process_line !cur len;
    let edits = List.rev !edits in
    if !matched > 0 then
      if edits = [] then
        Some
          (mk_result ~id:"SPC-030" ~severity:Warning
             ~message:"Line starts with full‑width space U+3000" ~count:!matched)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"SPC-030" ~severity:Warning
             ~message:"Line starts with full‑width space U+3000" ~count:!matched
             ~fix:edits)
    else None
  in
  { id = "SPC-030"; run; languages = [] }

(* SPC-031: Three spaces after period.

   v27: fix producer (catalog token `collapse_spaces`). Count semantic is
   UNCHANGED: `count_substring (strip_math_segments s) ". "` — one per period
   followed by >=3 ASCII spaces, in math-stripped text. The fix collapses each
   such run of spaces to a single space, building edits over the ORIGINAL source
   `s` (absolute offsets) and dropping any edit that lands in an exempt range
   (verbatim/\verb/comment/url/math) via `find_exempt_ranges`, falling back to
   the diagnose-only result if every edit is dropped. Replacing a run of >=3
   spaces with a single space is idempotent: a second pass finds no `. `. *)
let r_spc_031 : rule =
  let run s =
    let stripped = strip_math_segments s in
    let cnt = count_substring stripped ".   " in
    if cnt > 0 then (
      let n = String.length s in
      let exempt = find_exempt_ranges s in
      let edits = ref [] in
      let i = ref 0 in
      while !i <= n - 4 do
        if
          s.[!i] = '.'
          && s.[!i + 1] = ' '
          && s.[!i + 2] = ' '
          && s.[!i + 3] = ' '
        then (
          (* span the full run of ASCII spaces following the period *)
          let j = ref (!i + 1) in
          while !j < n && s.[!j] = ' ' do
            incr j
          done;
          if not (is_in_exempt_range exempt !i) then
            edits :=
              Cst_edit.replace ~start_offset:(!i + 1) ~end_offset:!j " "
              :: !edits;
          i := !j)
        else incr i
      done;
      let fix = List.rev !edits in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-031" ~severity:Info
             ~message:"Three spaces after period" ~count:cnt)
      else
        Some
          (mk_result_with_fix ~id:"SPC-031" ~severity:Info
             ~message:"Three spaces after period" ~count:cnt ~fix))
    else None
  in
  { id = "SPC-031"; run; languages = [] }

(* SPC-032: Indentation with mix of NBSP and regular space.

   v27.1.10: fix producer (catalog token `replace_space`). Count semantic is
   UNCHANGED — `any_line_pred s mixed_nbsp_indent` still tallies one per line
   whose line-leading whitespace run mixes at least one NBSP (`C2 A0`) with at
   least one ASCII space. The fix rewrites, for each such line, the ENTIRE
   line-leading whitespace run (NBSP + ASCII space + tab) to the same number of
   ASCII spaces (0x20) — one space per character, each NBSP counting as one
   character. Edits are built over the ORIGINAL source `s` (absolute offsets)
   and dropped if they land in an exempt range via `mk_result_with_fix_exempt`.
   After the fix the leading run is pure ASCII space (no NBSP) → the predicate's
   `has_nbsp` is false → the rule no longer fires there (idempotent /
   convergent). The process_line scan mirrors `mixed_nbsp_indent` exactly so the
   fix and the count agree line-for-line. *)
let r_spc_032 : rule =
  let run s =
    let mixed_nbsp_indent line =
      let len = String.length line in
      let i = ref 0 in
      let has_nbsp = ref false in
      let has_space = ref false in
      while !i < len do
        if
          !i + 1 < len
          && Char.code line.[!i] = 0xC2
          && Char.code line.[!i + 1] = 0xA0
        then (
          has_nbsp := true;
          i := !i + 2)
        else if line.[!i] = ' ' then (
          has_space := true;
          incr i)
        else if line.[!i] = '\t' then incr i
        else i := len (* exit *)
      done;
      !has_nbsp && !has_space
    in
    let _, matched = any_line_pred s mixed_nbsp_indent in
    if matched > 0 then (
      let len = String.length s in
      let edits = ref [] in
      (* Scan the line-leading whitespace run over the ORIGINAL source. Mirror
         `mixed_nbsp_indent`: NBSP (2 bytes), ASCII space (1), tab (1); stop at
         the first non-whitespace byte. Only emit an edit when the run mixes at
         least one NBSP with at least one ASCII space (== the fire
         condition). *)
      let process_line line_start line_end =
        let i = ref line_start in
        let nchars = ref 0 in
        let has_nbsp = ref false in
        let has_space = ref false in
        let stop = ref false in
        while (not !stop) && !i < line_end do
          if
            !i + 1 < line_end
            && Char.code s.[!i] = 0xC2
            && Char.code s.[!i + 1] = 0xA0
          then (
            has_nbsp := true;
            incr nchars;
            i := !i + 2)
          else if s.[!i] = ' ' then (
            has_space := true;
            incr nchars;
            incr i)
          else if s.[!i] = '\t' then (
            incr nchars;
            incr i)
          else stop := true
        done;
        if !has_nbsp && !has_space then
          edits :=
            Cst_edit.replace ~start_offset:line_start ~end_offset:!i
              (String.make !nchars ' ')
            :: !edits
      in
      let cur = ref 0 in
      let i = ref 0 in
      while !i < len do
        if s.[!i] = '\n' then (
          process_line !cur !i;
          cur := !i + 1);
        incr i
      done;
      if !cur < len then process_line !cur len;
      let fix = List.rev !edits in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"SPC-032" ~severity:Info
           ~message:"Paragraph indented with mix of NBSP and space"
           ~count:matched ~fix))
    else None
  in
  { id = "SPC-032"; run; languages = [] }

(* SPC-033: No-break space before em-dash in English text *)
let r_spc_033 : rule =
  let run s =
    (* U+00A0 = C2 A0 before em-dash U+2014 = E2 80 94 or --- *)
    let cnt =
      count_substring s "\xc2\xa0\xe2\x80\x94" + count_substring s "\xc2\xa0---"
    in
    if cnt > 0 then
      (* Fix: replace the NBSP (C2 A0, 2 bytes) preceding the em-dash with a
         regular ASCII space (0x20). Offsets are computed on the ORIGINAL source
         [s]; each needle starts with the NBSP, so [off..off+2) is exactly the
         NBSP byte-pair. The two needles cannot share an NBSP, so concatenating
         their offsets yields non-overlapping edits. Idempotent: after the
         rewrite the NBSP is gone, so the rule no longer fires at that spot.

         v27.1.11: this fix is the exact inverse of RU-001 (Russian: NBSP
         REQUIRED before em-dash). Both run universally in the --apply-fixes
         converge loop, so to avoid a space↔NBSP oscillation the fix is
         SUPPRESSED (count untouched) wherever there is Cyrillic text nearby
         ([has_cyrillic_context]) — there RU-001 owns the NBSP. In non-Cyrillic
         (English) context this rule keeps removing the NBSP as before. *)
      let offsets =
        find_all_non_overlapping s "\xc2\xa0\xe2\x80\x94"
        @ find_all_non_overlapping s "\xc2\xa0---"
      in
      let fix =
        List.filter_map
          (fun off ->
            if has_cyrillic_context s (off + 2) then None
            else
              Some
                (Cst_edit.replace ~start_offset:off ~end_offset:(off + 2) " "))
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"SPC-033" ~severity:Info
           ~message:"No‑break space before em‑dash in English text forbidden"
           ~count:cnt ~fix)
    else None
  in
  { id = "SPC-033"; run; languages = [] }

(* SPC-034: Thin-space U+2009 before en-dash *)
let r_spc_034 : rule =
  let run s =
    (* U+2009 = E2 80 89 before en-dash U+2013 = E2 80 93 or -- *)
    let cnt =
      count_substring s "\xe2\x80\x89\xe2\x80\x93"
      + count_substring s "\xe2\x80\x89--"
    in
    if cnt > 0 then
      (* Fix (remove_space): delete the U+2009 thin-space (3 bytes) before each
         en-dash; the en-dash itself is preserved. The count above is computed
         exactly as before (diagnostic semantics unchanged); only a fix-set is
         added. Edits inside verbatim/comment/url/math are dropped via the
         shared exempt ranges (prose-targeting rule). *)
      let exempt = find_exempt_ranges s in
      let offsets =
        find_all_non_overlapping s "\xe2\x80\x89\xe2\x80\x93"
        @ find_all_non_overlapping s "\xe2\x80\x89--"
      in
      let edits =
        List.filter_map
          (fun off ->
            if is_in_exempt_range exempt off then None
            else Some (Cst_edit.delete ~start_offset:off ~end_offset:(off + 3)))
          offsets
      in
      let edits = List.sort Cst_edit.compare edits in
      let message = "Thin‑space before en‑dash in command‑line flags removed" in
      if edits = [] then
        Some (mk_result ~id:"SPC-034" ~severity:Info ~message ~count:cnt)
      else
        Some
          (mk_result_with_fix ~id:"SPC-034" ~severity:Info ~message ~count:cnt
             ~fix:edits)
    else None
  in
  { id = "SPC-034"; run; languages = [] }

(* SPC-035: Leading thin-space U+2009 at start of line.

   v27.0.56: fix producer that, for each line starting with one-or-more U+2009
   thin-space chars (3 bytes UTF-8 `E2 80 89`), emits a single delete edit
   covering the entire leading run. Same shape as SPC-030 above; different
   needle bytes.

   Count semantic preserved: pre-v27.0.56 counted lines whose FIRST 3 bytes
   equal `E2 80 89`. Severity Info preserved. *)
let r_spc_035 : rule =
  let run s =
    let len = String.length s in
    let edits = ref [] in
    let matched = ref 0 in
    let process_line line_start line_end =
      let trim_start = ref line_start in
      while
        line_end - !trim_start >= 3
        && Char.code s.[!trim_start] = 0xE2
        && Char.code s.[!trim_start + 1] = 0x80
        && Char.code s.[!trim_start + 2] = 0x89
      do
        trim_start := !trim_start + 3
      done;
      if !trim_start > line_start then (
        incr matched;
        edits :=
          Cst_edit.delete ~start_offset:line_start ~end_offset:!trim_start
          :: !edits)
    in
    let cur = ref 0 in
    let i = ref 0 in
    while !i < len do
      if s.[!i] = '\n' then (
        process_line !cur !i;
        cur := !i + 1);
      incr i
    done;
    if !cur < len then process_line !cur len;
    let edits = List.rev !edits in
    if !matched > 0 then
      if edits = [] then
        Some
          (mk_result ~id:"SPC-035" ~severity:Info
             ~message:"Leading thin‑space U+2009 at start of line"
             ~count:!matched)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"SPC-035" ~severity:Info
             ~message:"Leading thin‑space U+2009 at start of line"
             ~count:!matched ~fix:edits)
    else None
  in
  { id = "SPC-035"; run; languages = [] }

(* SPC-010: Two spaces after sentence-ending period. v26.4 §1.3: fix collapses
   the run of spaces between period and capital to a single space. Count is
   computed on the math-stripped source (avoids flagging `\sum. X` style); fix
   offsets are computed on the ORIGINAL source. The fix-set may target spaces
   inside math segments too — that's acceptable: replacing two ASCII spaces with
   one inside math is semantically a no-op (TeX collapses whitespace runs in
   math mode). *)
let r_spc_010 : rule =
  let re = Re_compat.regexp "\\. +[A-Z]" in
  let run s =
    let stripped = strip_math_segments s in
    let rec count_in str i acc =
      try
        let _mr, _ = Re_compat.search_forward re str i in
        let m = Re_compat.matched_string _mr str in
        let nspaces = String.length m - 2 in
        let acc' = if nspaces = 2 then acc + 1 else acc in
        count_in str (Re_compat.match_end _mr) acc'
      with Not_found -> acc
    in
    let cnt = count_in stripped 0 0 in
    if cnt > 0 then (
      (* Recompute offsets on the original. Each match has shape `.
         <run-of-spaces> <capital>`. Collapse the run to a single space by
         deleting (run_len - 1) spaces. *)
      let edits = ref [] in
      let rec edits_in i =
        try
          let _mr, _ = Re_compat.search_forward re s i in
          let mb = Re_compat.match_beginning _mr in
          let me = Re_compat.match_end _mr in
          (* mb points at '.'; spaces start at mb+1; capital at me-1. *)
          let space_start = mb + 1 in
          let space_end = me - 1 in
          let nspaces = space_end - space_start in
          if nspaces = 2 then
            edits :=
              Cst_edit.replace ~start_offset:(space_start + 1)
                ~end_offset:space_end ""
              :: !edits;
          edits_in me
        with Not_found -> ()
      in
      edits_in 0;
      let fix = List.rev !edits in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-010" ~severity:Info
             ~message:"Sentence spacing uses two spaces after period" ~count:cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"SPC-010" ~severity:Info
             ~message:"Sentence spacing uses two spaces after period" ~count:cnt
             ~fix))
    else None
  in
  { id = "SPC-010"; run; languages = [] }

(* SPC-018: No space after sentence-ending period (period+uppercase).

   v27.1.x: fix producer (insert_space). The diagnostic COUNT is computed
   exactly as before — over [strip_math_segments s], so default-mode lint output
   is byte-identical. The fix is computed separately by re-scanning the ORIGINAL
   source [s] for the same `\.[A-Z]` pattern and inserting a single space
   between the period and the uppercase letter (absolute byte offsets). Matches
   inside math/verbatim/comment/url are dropped via the shared exempt set
   ([find_exempt_ranges] / [is_in_exempt_range]); if every edit is exempt we
   fall back to a fixless result. Idempotent: after the insert the bytes read `.
   X`, which no longer matches `\.[A-Z]`. *)
let r_spc_018 : rule =
  let re = Re_compat.regexp "\\.[A-Z]" in
  let run s =
    let s_stripped = strip_math_segments s in
    let rec loop i acc =
      try
        let mr, _ = Re_compat.search_forward re s_stripped i in
        let b = Re_compat.match_beginning mr in
        let acc =
          if is_sentence_end_period s_stripped b then acc + 1 else acc
        in
        loop (Re_compat.match_end mr) acc
      with Not_found -> acc
    in
    let cnt = loop 0 0 in
    if cnt > 0 then
      let exempt = find_exempt_ranges s in
      let rec collect i acc =
        try
          let mr, _ = Re_compat.search_forward re s i in
          let b = Re_compat.match_beginning mr in
          let e = Re_compat.match_end mr in
          let acc =
            if is_in_exempt_range exempt b then acc
            else if not (is_sentence_end_period s b) then acc
            else
              {
                c_edits = [ Cst_edit.insert ~at:(b + 1) " " ];
                c_label = "Insert a space after the sentence-ending period";
              }
              :: acc
          in
          collect e acc
        with Not_found -> List.rev acc
      in
      (* v27.1.16: SPC-018 is a Bucket-C CANDIDATE, not an auto-fix. Even gated
         on [is_sentence_end_period] + the common-word allowlist, "period +
         capital, no space" is IRREDUCIBLY intent-dependent: a
         common-word-stemmed dotted identifier (`main.Py`, `time.Now`,
         `data.Frame`) is lexically identical to a real sentence break, so
         auto-inserting a space would corrupt it. We therefore surface each
         insertion as a reviewable candidate rather than applying it. *)
      let candidates = collect 0 [] in
      if candidates = [] then
        Some
          (mk_result ~id:"SPC-018" ~severity:Info
             ~message:"No space after sentence‑ending period" ~count:cnt)
      else
        Some
          (mk_result_with_candidates ~id:"SPC-018" ~severity:Info
             ~message:"No space after sentence‑ending period" ~count:cnt
             ~candidates)
    else None
  in
  { id = "SPC-018"; run; languages = [] }

(* SPC-022: Tab after bullet in \itemize.

   v27.0.70: fix producer. Replaces the tab in each `\item<TAB>` with a single
   space. Safe-by-construction: a space and a tab are both LaTeX inter-token
   whitespace that terminate the `\item` control word and are then skipped, so
   `\item<TAB>x` and `\item x` parse identically — the replacement is
   semantically equivalent. (A *delete* would be wrong: `\itemx` is the
   undefined control word `\itemx`, so the separator must be kept, just
   normalised to a space.) The count stays `count_substring "\\item\t"`
   (unchanged), so lint output is identical and the fix is purely additive. The
   tab is the 6th byte of the 6-byte needle (after the 5-byte `\item`). *)
let r_spc_022 : rule =
  let needle = "\\item\t" in
  let run s =
    let cnt = count_substring s needle in
    if cnt > 0 then
      let fix =
        List.map
          (fun o ->
            Cst_edit.replace ~start_offset:(o + 5) ~end_offset:(o + 6) " ")
          (find_all_non_overlapping s needle)
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"SPC-022" ~severity:Info
           ~message:"Tab after bullet in \\itemize" ~count:cnt ~fix)
    else None
  in
  { id = "SPC-022"; run; languages = [] }

(* SPC-027: Trailing whitespace inside \url{}.

   v27.0.68: fix producer. Detects each \url{...} whose inner content has
   leading and/or trailing whitespace (space/tab) and deletes those runs.
   Leading and trailing whitespace is never meaningful inside a URL, so the fix
   is safe-by-construction: it is scoped to the bytes strictly between the \url{
   and } delimiters and never touches math or verbatim. The count semantic is
   preserved exactly (one tally per \url{} that has leading OR trailing
   whitespace), so lint output is unchanged and the fix is purely additive.

   Offsets: the regex `\url{...}` matches from the backslash, so the inner
   content begins at [match_beginning + 5] (length of "\url{") and ends at
   [match_end - 1] (the closing brace). The trailing run length is bounded so it
   cannot overlap the leading run when the inner content is all whitespace. *)
let r_spc_027 : rule =
  let re = Re_compat.regexp "\\\\url{\\([^}]*\\)}" in
  let url_prefix_len = 5 (* "\url{" *) in
  let is_ws c = c = ' ' || c = '\t' in
  let run s =
    (* SPC-027 edits INSIDE \url{} on purpose, so it must NOT route through the
       generic exempt constructor (that drops every url edit). But a literal
       \url{} that itself sits inside a verbatim/lstlisting/minted block or
       after a percent comment is source text, not a URL — withhold it via a
       verbatim+comment-ONLY range scan (url ranges deliberately excluded). *)
    let vc_ranges = find_verbatim_comment_ranges s in
    let rec loop i cnt edits =
      try
        let _mr, _ = Re_compat.search_forward re s i in
        let inner = Re_compat.matched_group _mr 1 s in
        let mbeg = Re_compat.match_beginning _mr in
        if is_in_exempt_range vc_ranges mbeg then
          loop (Re_compat.match_end _mr) cnt edits
        else
          let mend = Re_compat.match_end _mr in
          let len = String.length inner in
          let k = ref 0 in
          while !k < len && is_ws inner.[!k] do
            incr k
          done;
          let m = ref 0 in
          while !m < len - !k && is_ws inner.[len - 1 - !m] do
            incr m
          done;
          let inner_start = mbeg + url_prefix_len in
          let inner_end = mend - 1 (* the closing brace *) in
          let edits =
            if !k > 0 then
              Cst_edit.delete ~start_offset:inner_start
                ~end_offset:(inner_start + !k)
              :: edits
            else edits
          in
          let edits =
            if !m > 0 then
              Cst_edit.delete ~start_offset:(inner_end - !m)
                ~end_offset:inner_end
              :: edits
            else edits
          in
          let cnt = if !k > 0 || !m > 0 then cnt + 1 else cnt in
          loop mend cnt edits
      with Not_found -> (cnt, List.rev edits)
    in
    let cnt, fix = loop 0 0 [] in
    if cnt > 0 then
      if fix = [] then
        Some
          (mk_result ~id:"SPC-027" ~severity:Warning
             ~message:"Trailing whitespace inside \\url{}" ~count:cnt)
      else
        (* The audit's low-severity edge — a literal \url{} shown inside a
           verbatim block (or after a percent comment) getting its inner
           whitespace trimmed — is handled above by the
           find_verbatim_comment_ranges guard, which withholds matches in those
           regions while still editing genuine \url{} content in prose. Plain
           constructor here. *)
        Some
          (mk_result_with_fix ~id:"SPC-027" ~severity:Warning
             ~message:"Trailing whitespace inside \\url{}" ~count:cnt ~fix)
    else None
  in
  { id = "SPC-027"; run; languages = [] }

(* SPC-011: Space before newline inside $$…$$ display *)
let r_spc_011 : rule =
  (* v26.5 §7: strip the space/tab run immediately before each newline that lies
     inside a $$…$$ display block. Maintains the existing toggle-on-$$ display
     tracker; emits one delete edit per matched run (one or more contiguous
     spaces/tabs before \n). *)
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    let edits = ref [] in
    let in_display = ref false in
    let i = ref 0 in
    while !i < n - 1 do
      if s.[!i] = '$' && !i + 1 < n && s.[!i + 1] = '$' then (
        in_display := not !in_display;
        i := !i + 2)
      else if
        !in_display && (s.[!i] = ' ' || s.[!i] = '\t') && s.[!i + 1] = '\n'
      then (
        (* Found one ws byte before \n; walk back to find run start so
           multi-byte ws runs collapse in a single edit. *)
        let run_end = !i + 1 in
        let run_start = ref !i in
        while
          !run_start > 0
          &&
          let c = s.[!run_start - 1] in
          c = ' ' || c = '\t'
        do
          decr run_start
        done;
        edits :=
          Cst_edit.replace ~start_offset:!run_start ~end_offset:run_end ""
          :: !edits;
        incr cnt;
        i := !i + 2)
      else incr i
    done;
    if !cnt > 0 then
      let fix = List.rev !edits in
      if fix = [] then
        Some
          (mk_result ~id:"SPC-011" ~severity:Warning
             ~message:"Space before newline inside $$…$$ display" ~count:!cnt)
      else
        Some
          (mk_result_with_fix ~id:"SPC-011" ~severity:Warning
             ~message:"Space before newline inside $$…$$ display" ~count:!cnt
             ~fix)
    else None
  in
  { id = "SPC-011"; run; languages = [] }

(* SPC-020: Tab character inside math mode.

   v27.0.69: fix producer. A literal tab inside math mode is whitespace that TeX
   ignores (inter-atom spacing in math is computed automatically), so deleting
   each such tab has no semantic effect — safe-by-construction. The scanner
   already visits every tab at its absolute offset, so the fix emits a 1-byte
   delete at each counted position. The count semantic is unchanged (same scan,
   same condition), so lint output is identical and the fix is purely additive;
   counted positions and fix positions are the same set, so they cannot
   diverge. *)
let r_spc_020 : rule =
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    let edits = ref [] in
    let in_math = ref false in
    let in_display = ref false in
    let i = ref 0 in
    while !i < n do
      if s.[!i] = '$' then
        if !i + 1 < n && s.[!i + 1] = '$' then (
          in_display := not !in_display;
          i := !i + 2)
        else (
          in_math := not !in_math;
          incr i)
      else (
        if (!in_math || !in_display) && s.[!i] = '\t' then (
          incr cnt;
          edits :=
            Cst_edit.delete ~start_offset:!i ~end_offset:(!i + 1) :: !edits);
        incr i)
    done;
    if !cnt > 0 then
      Some
        (mk_result_with_fix_vcu_exempt ~src:s ~id:"SPC-020" ~severity:Warning
           ~message:"Tab character inside math mode" ~count:!cnt
           ~fix:(List.rev !edits))
    else None
  in
  { id = "SPC-020"; run; languages = [] }

(* SPC-023: Hard space U+00A0 outside French punctuation context *)
let r_spc_023 : rule =
  let run s =
    (* U+00A0 = C2 A0 *)
    let n = String.length s in
    let cnt = ref 0 in
    let cands = ref [] in
    let i = ref 0 in
    while !i < n - 1 do
      if Char.code s.[!i] = 0xC2 && Char.code s.[!i + 1] = 0xA0 then (
        (* Check if adjacent to French punctuation: ; : ! ? « » *)
        let before_french =
          !i >= 1
          && (s.[!i - 1] = ';'
             || s.[!i - 1] = ':'
             || s.[!i - 1] = '!'
             || s.[!i - 1] = '?')
        in
        let after_french =
          !i + 2 < n
          && (s.[!i + 2] = ';'
             || s.[!i + 2] = ':'
             || s.[!i + 2] = '!'
             || s.[!i + 2] = '?')
        in
        (* Also check for guillemets « = C2 AB, » = C2 BB *)
        let before_guill =
          !i >= 2
          && Char.code s.[!i - 2] = 0xC2
          && (Char.code s.[!i - 1] = 0xAB || Char.code s.[!i - 1] = 0xBB)
        in
        let after_guill =
          !i + 3 < n
          && Char.code s.[!i + 2] = 0xC2
          && (Char.code s.[!i + 3] = 0xAB || Char.code s.[!i + 3] = 0xBB)
        in
        if not (before_french || after_french || before_guill || after_guill)
        then (
          incr cnt;
          (* Bucket-C CANDIDATE: replace the 2-byte U+00A0 (C2 A0) with a plain
             ASCII space. Offset is absolute in the ORIGINAL source. *)
          cands :=
            {
              c_edits =
                [
                  Cst_edit.make ~start_offset:!i ~end_offset:(!i + 2)
                    ~replacement:" ";
                ];
              c_label = "Replace hard space U+00A0 with an ordinary space";
            }
            :: !cands);
        i := !i + 2)
      else incr i
    done;
    if !cnt > 0 then
      let candidates = candidates_drop_exempt s (List.rev !cands) in
      if candidates = [] then
        Some
          (mk_result ~id:"SPC-023" ~severity:Info
             ~message:"Hard space U+00A0 outside French punctuation context"
             ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"SPC-023" ~severity:Info
             ~message:"Hard space U+00A0 outside French punctuation context"
             ~count:!cnt ~candidates)
    else None
  in
  { id = "SPC-023"; run; languages = [] }

let rules_spc : rule list =
  [
    r_spc_001;
    r_spc_002;
    r_spc_003;
    r_spc_004;
    r_spc_005;
    r_spc_006;
    r_spc_007;
    r_spc_008;
    r_spc_009;
    r_spc_010;
    r_spc_011;
    r_spc_012;
    r_spc_013;
    r_spc_014;
    r_spc_015;
    r_spc_016;
    r_spc_017;
    r_spc_018;
    r_spc_019;
    r_spc_020;
    r_spc_021;
    r_spc_022;
    r_spc_023;
    r_spc_024;
    r_spc_025;
    r_spc_026;
    r_spc_027;
    r_spc_028;
    r_spc_029;
    r_spc_030;
    r_spc_031;
    r_spc_032;
    r_spc_033;
    r_spc_034;
    r_spc_035;
  ]

(* ── VERB rules: verbatim / code environment checks ────────────────── *)

(* VERB-001: \verb delimiter reused inside same \verb block.

   Bucket-C candidate: pick a NEW delimiter char that does NOT occur in the
   block content and rewrite BOTH delimiters to it, resolving the reuse. The
   candidate carries two 1-byte replace edits (open + close delimiter). If every
   safe delimiter char already occurs in the content, we fall back to a
   LABEL-ONLY candidate (empty edit set) that still surfaces the problem for the
   author. The diagnostic count is unchanged. *)
let r_verb_001 : rule =
  (* Punctuation the author can safely use as a \verb delimiter (non-alnum,
     non-space, non-`*`, and not the argument-brace `{`). Tried in order. *)
  let delim_pool =
    [ '|'; '!'; '+'; '/'; '='; '?'; '.'; ','; ';'; ':'; '@'; '#'; '~'; '^' ]
  in
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    let cands = ref [] in
    let i = ref 0 in
    while !i < n - 5 do
      if
        !i + 5 < n
        && s.[!i] = '\\'
        && s.[!i + 1] = 'v'
        && s.[!i + 2] = 'e'
        && s.[!i + 3] = 'r'
        && s.[!i + 4] = 'b'
        && (!i + 5 >= n
           || s.[!i + 5] <> '*'
              && not
                   (Char.lowercase_ascii s.[!i + 5] >= 'a'
                   && Char.lowercase_ascii s.[!i + 5] <= 'z'))
      then
        let delim_pos =
          if !i + 5 < n && s.[!i + 5] = '*' then !i + 6 else !i + 5
        in
        if delim_pos < n then (
          let delim = s.[delim_pos] in
          let j = ref (delim_pos + 1) in
          let found_end = ref false in
          let has_reuse = ref false in
          while !j < n && not !found_end do
            if s.[!j] = delim then found_end := true
            else if
              s.[!j] = '\\'
              && !j + 4 < n
              && s.[!j + 1] = 'v'
              && s.[!j + 2] = 'e'
              && s.[!j + 3] = 'r'
              && s.[!j + 4] = 'b'
            then has_reuse := true;
            incr j
          done;
          if !has_reuse then (
            incr cnt;
            (* close delimiter (if any) is at !j - 1 once found_end fired *)
            let close_pos = if !found_end then !j - 1 else -1 in
            let content_end = if close_pos >= 0 then close_pos else !j in
            let content =
              String.sub s (delim_pos + 1) (content_end - (delim_pos + 1))
            in
            let occurs c = String.contains content c in
            let newd =
              List.find_opt (fun c -> c <> delim && not (occurs c)) delim_pool
            in
            let cand =
              match (newd, close_pos >= 0) with
              | Some c, true ->
                  {
                    c_edits =
                      [
                        Cst_edit.replace ~start_offset:delim_pos
                          ~end_offset:(delim_pos + 1) (String.make 1 c);
                        Cst_edit.replace ~start_offset:close_pos
                          ~end_offset:(close_pos + 1) (String.make 1 c);
                      ];
                    c_label =
                      Printf.sprintf
                        "Change the \\verb delimiter to '%c' (the current \
                         delimiter is reused inside the content)"
                        c;
                  }
              | _ ->
                  {
                    c_edits = [];
                    c_label =
                      "Choose a \\verb delimiter char that does not appear in \
                       the verbatim content (the current delimiter is reused \
                       inside it)";
                  }
            in
            cands := cand :: !cands);
          i := !j)
        else i := n
      else incr i
    done;
    if !cnt > 0 then
      let candidates = List.rev !cands in
      if candidates = [] then
        Some
          (mk_result ~id:"VERB-001" ~severity:Error
             ~message:"\\verb delimiter reused inside same \\verb block"
             ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"VERB-001" ~severity:Error
             ~message:"\\verb delimiter reused inside same \\verb block"
             ~count:!cnt ~candidates)
    else None
  in
  { id = "VERB-001"; run; languages = [] }

(* VERB-002: Tab inside verbatim *)
let r_verb_002 : rule =
  let envs = [ "verbatim"; "lstlisting"; "minted" ] in
  (* Fix (catalog: convert_tabs): replace each hard tab inside a verbatim /
     lstlisting / minted body with 4 spaces (codebase convention, cf. SPC-003).
     UNLIKE every other producer, VERB-002 deliberately edits verbatim content —
     that is the rule's whole purpose ("tab inside verbatim – discouraged") — so
     it uses plain [mk_result_with_fix], NOT the exempt constructor (which would
     drop the edits). The count is byte-identical to the previous diagnostic: it
     iterates the SAME env-block content via [extract_env_block_ranges] (an
     absolute-offset twin of [extract_env_blocks]). Idempotent: once tabs become
     spaces no tab remains. The verbatim-safety gate explicitly sanctions this
     one tab→spaces transform (see check_verbatim_safety.py). *)
  let run s =
    let cnt = ref 0 in
    let edits = ref [] in
    List.iter
      (fun env ->
        List.iter
          (fun (cs, ce) ->
            for k = cs to ce - 1 do
              if s.[k] = '\t' then (
                incr cnt;
                edits :=
                  Cst_edit.replace ~start_offset:k ~end_offset:(k + 1) "    "
                  :: !edits)
            done)
          (extract_env_block_ranges env s))
      envs;
    if !cnt > 0 then
      Some
        (mk_result_with_fix ~id:"VERB-002" ~severity:Info
           ~message:"Tab inside verbatim – discouraged" ~count:!cnt
           ~fix:(List.rev !edits))
    else None
  in
  { id = "VERB-002"; run; languages = [] }

(* VERB-003: Trailing spaces inside verbatim.

   The rule's PURPOSE is to remove the trailing spaces, so we surface a
   per-flagged-line Bucket-C CANDIDATE that deletes the trailing space/tab run
   at that line end. Like VERB-002 this legitimately targets verbatim content,
   but because it is a CANDIDATE (never applied by --apply-fixes) it does not
   trip the verbatim-safety gate. The candidate offsets come from
   [extract_env_block_ranges] (the absolute-offset twin of
   [extract_env_blocks]); the diagnostic count still uses the substring scan and
   is byte-identical. *)
let r_verb_003 : rule =
  let envs = [ "verbatim"; "lstlisting"; "minted" ] in
  let count_trailing s =
    let cnt = ref 0 in
    List.iter
      (fun env ->
        let blocks = extract_env_blocks env s in
        List.iter
          (fun blk ->
            let lines = String.split_on_char '\n' blk in
            List.iter
              (fun line ->
                let len = String.length line in
                if len > 0 && (line.[len - 1] = ' ' || line.[len - 1] = '\t')
                then incr cnt)
              lines)
          blocks)
      envs;
    !cnt
  in
  let mk_candidates s =
    List.concat_map
      (fun env ->
        List.concat_map
          (fun (cs, ce) ->
            (* Walk the block body [cs, ce), splitting on '\n' exactly like
               String.split_on_char, and for every line with a trailing
               space/tab run emit a candidate deleting that run. *)
            let cands = ref [] in
            let ls = ref cs in
            let i = ref cs in
            let emit le =
              let r = ref le in
              while !r > !ls && (s.[!r - 1] = ' ' || s.[!r - 1] = '\t') do
                decr r
              done;
              if !r < le then
                cands :=
                  {
                    c_edits =
                      [ Cst_edit.delete ~start_offset:!r ~end_offset:le ];
                    c_label = "Remove trailing whitespace inside verbatim";
                  }
                  :: !cands
            in
            while !i < ce do
              if s.[!i] = '\n' then (
                emit !i;
                ls := !i + 1);
              incr i
            done;
            emit ce;
            List.rev !cands)
          (extract_env_block_ranges env s))
      envs
  in
  let run s =
    let cnt = count_trailing s in
    if cnt > 0 then
      let candidates = mk_candidates s in
      if candidates = [] then
        Some
          (mk_result ~id:"VERB-003" ~severity:Info
             ~message:"Trailing spaces inside verbatim" ~count:cnt)
      else
        Some
          (mk_result_with_candidates ~id:"VERB-003" ~severity:Info
             ~message:"Trailing spaces inside verbatim" ~count:cnt ~candidates)
    else None
  in
  { id = "VERB-003"; run; languages = [] }

(* VERB-004: Non-ASCII quotes inside verbatim.

   The rule PURPOSE is to replace the curly quotes with their ASCII forms
   (U+201C/U+201D double-curly -> ASCII double quote, U+2018/U+2019 single-curly
   -> ASCII single quote). Surfaced as a per-occurrence Bucket-C CANDIDATE (like
   VERB-003, it legitimately targets verbatim but, being a candidate, never
   trips the verbatim-safety gate). Absolute offsets from
   [extract_env_block_ranges] mirror the substring count exactly. *)
let r_verb_004 : rule =
  let envs = [ "verbatim"; "lstlisting"; "minted" ] in
  let ascii_of b2 =
    if b2 = 0x9C || b2 = 0x9D then "\"" else "'"
    (* 0x98 / 0x99 *)
  in
  let count_quotes s =
    let cnt = ref 0 in
    List.iter
      (fun env ->
        let blocks = extract_env_blocks env s in
        List.iter
          (fun blk ->
            let n = String.length blk in
            let i = ref 0 in
            while !i < n - 2 do
              let b0 = Char.code blk.[!i] in
              if b0 = 0xE2 && !i + 2 < n then (
                let b1 = Char.code blk.[!i + 1] in
                let b2 = Char.code blk.[!i + 2] in
                if
                  b1 = 0x80 && (b2 = 0x9C || b2 = 0x9D || b2 = 0x98 || b2 = 0x99)
                then incr cnt;
                i := !i + 3)
              else incr i
            done)
          blocks)
      envs;
    !cnt
  in
  let mk_candidates s =
    List.concat_map
      (fun env ->
        List.concat_map
          (fun (cs, ce) ->
            let cands = ref [] in
            let i = ref cs in
            while !i < ce - 2 do
              let b0 = Char.code s.[!i] in
              if b0 = 0xE2 && !i + 2 < ce then (
                let b1 = Char.code s.[!i + 1] in
                let b2 = Char.code s.[!i + 2] in
                if
                  b1 = 0x80 && (b2 = 0x9C || b2 = 0x9D || b2 = 0x98 || b2 = 0x99)
                then
                  cands :=
                    {
                      c_edits =
                        [
                          Cst_edit.replace ~start_offset:!i ~end_offset:(!i + 3)
                            (ascii_of b2);
                        ];
                      c_label =
                        "Replace non-ASCII quote with its ASCII form inside \
                         verbatim";
                    }
                    :: !cands;
                i := !i + 3)
              else incr i
            done;
            List.rev !cands)
          (extract_env_block_ranges env s))
      envs
  in
  let run s =
    let cnt = count_quotes s in
    if cnt > 0 then
      let candidates = mk_candidates s in
      if candidates = [] then
        Some
          (mk_result ~id:"VERB-004" ~severity:Warning
             ~message:"Non‑ASCII quotes inside verbatim" ~count:cnt)
      else
        Some
          (mk_result_with_candidates ~id:"VERB-004" ~severity:Warning
             ~message:"Non‑ASCII quotes inside verbatim" ~count:cnt ~candidates)
    else None
  in
  { id = "VERB-004"; run; languages = [] }

(* VERB-005: Verbatim line > 120 characters *)
let r_verb_005 : rule =
  let run s =
    let envs = [ "verbatim"; "lstlisting"; "minted" ] in
    let cnt = ref 0 in
    List.iter
      (fun env ->
        let blocks = extract_env_blocks env s in
        List.iter
          (fun blk ->
            let lines = String.split_on_char '\n' blk in
            List.iter
              (fun line -> if String.length line > 120 then incr cnt)
              lines)
          blocks)
      envs;
    if !cnt > 0 then
      Some
        (mk_result ~id:"VERB-005" ~severity:Info
           ~message:"Verbatim line > 120 characters" ~count:!cnt)
    else None
  in
  { id = "VERB-005"; run; languages = [] }

(* VERB-006: Inline \verb used for multiline content *)
let r_verb_006 : rule =
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    (* Bucket-C CANDIDATE fix: an inline \verb that spans a newline should
       become a `verbatim` environment. The exact rewrite span (where the
       environment should open/close relative to the surrounding prose) is
       ambiguous, so we offer a LABEL-ONLY candidate (empty edits) for author
       review — the helpers cannot locate an empty-edit candidate to drop it, so
       we gate the \verb opener offset against find_exempt_ranges HERE and emit
       no candidate when the opener is itself inside a comment / verbatim /
       protected region (e.g. `% \verb|...|`).

       NB: an inline \verb IS itself an exempt range (find_verbatim_comment_url
       treats `\verb|..|` as verbatim), and that self-range starts EXACTLY at
       the opener. So we test for a STRICTLY enclosing exempt range ([a <
       opener]): the verb's own self-range (a = opener) is excluded — we still
       want to suggest converting a genuine standalone \verb — while an
       enclosing comment / verbatim environment / math region (which opens
       strictly before the opener) correctly suppresses the candidate. Count is
       untouched. *)
    let exempt = lazy (find_exempt_ranges s) in
    let opener_enclosed opener =
      List.exists (fun (a, b) -> a < opener && opener < b) (Lazy.force exempt)
    in
    let candidates = ref [] in
    let i = ref 0 in
    while !i < n - 5 do
      if
        s.[!i] = '\\'
        && s.[!i + 1] = 'v'
        && s.[!i + 2] = 'e'
        && s.[!i + 3] = 'r'
        && s.[!i + 4] = 'b'
        && (!i + 5 >= n
           || s.[!i + 5] <> '*'
              && not
                   (Char.lowercase_ascii s.[!i + 5] >= 'a'
                   && Char.lowercase_ascii s.[!i + 5] <= 'z'))
      then
        let opener = !i in
        let delim_pos =
          if !i + 5 < n && s.[!i + 5] = '*' then !i + 6 else !i + 5
        in
        if delim_pos < n then (
          let delim = s.[delim_pos] in
          let j = ref (delim_pos + 1) in
          let found_end = ref false in
          let has_newline = ref false in
          while !j < n && not !found_end do
            if s.[!j] = delim then found_end := true
            else if s.[!j] = '\n' then has_newline := true;
            incr j
          done;
          if !has_newline then (
            incr cnt;
            if not (opener_enclosed opener) then
              candidates :=
                {
                  c_edits = [];
                  c_label = "Convert inline \\verb to a verbatim environment";
                }
                :: !candidates);
          i := !j)
        else i := n
      else incr i
    done;
    if !cnt > 0 then
      let candidates = List.rev !candidates in
      if candidates = [] then
        Some
          (mk_result ~id:"VERB-006" ~severity:Error
             ~message:"Inline \\verb used for multiline content" ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"VERB-006" ~severity:Error
             ~message:"Inline \\verb used for multiline content" ~count:!cnt
             ~candidates)
    else None
  in
  { id = "VERB-006"; run; languages = [] }

(* VERB-007: Nested verbatim environment *)
let r_verb_007 : rule =
  let run s =
    let envs = [ "verbatim"; "lstlisting"; "minted" ] in
    let cnt = ref 0 in
    List.iter
      (fun env ->
        let blocks = extract_env_blocks env s in
        List.iter
          (fun blk ->
            List.iter
              (fun inner_env ->
                let tag = "\\begin{" ^ inner_env ^ "}" in
                let tlen = String.length tag in
                let n = String.length blk in
                let i = ref 0 in
                while !i <= n - tlen do
                  if String.sub blk !i tlen = tag then (
                    incr cnt;
                    i := !i + tlen)
                  else incr i
                done)
              envs)
          blocks)
      envs;
    if !cnt > 0 then
      Some
        (mk_result ~id:"VERB-007" ~severity:Error
           ~message:"Nested verbatim environment" ~count:!cnt)
    else None
  in
  { id = "VERB-007"; run; languages = [] }

(* VERB-008: lstlisting uses language=none *)
let r_verb_008 : rule =
  let re = Re_compat.regexp {|\\begin{lstlisting}\[.*language *= *none.*\]|} in
  let run s =
    let cnt = ref 0 in
    let i = ref 0 in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward re s !i in
         incr cnt;
         i := Re_compat.match_end _mr
       done
     with Not_found -> ());
    if !cnt > 0 then
      Some
        (mk_result ~id:"VERB-008" ~severity:Info
           ~message:"`lstlisting` uses language=none" ~count:!cnt)
    else None
  in
  { id = "VERB-008"; run; languages = [] }

(* VERB-009: Missing caption in minted code block *)
let r_verb_009 : rule =
  let _re_listing = Re_compat.regexp_string "\\begin{listing}" in
  let run s =
    let _blocks = extract_env_blocks "minted" s in
    let cnt = ref 0 in
    (* For each \begin{minted}, check if wrapped in listing/figure env *)
    let n = String.length s in
    let tag = "\\begin{minted}" in
    let tlen = String.length tag in
    let i = ref 0 in
    while !i <= n - tlen do
      if String.sub s !i tlen = tag then (
        let context_start = max 0 (!i - 200) in
        let before = String.sub s context_start (!i - context_start) in
        if
          not
            (try
               let _mr, _ = Re_compat.search_forward _re_listing before 0 in
               true
             with Not_found -> false)
        then incr cnt;
        i := !i + tlen)
      else incr i
    done;
    let cnt = !cnt in
    if cnt > 0 then
      Some
        (mk_result ~id:"VERB-009" ~severity:Warning
           ~message:"Missing caption in `minted` code block" ~count:cnt)
    else None
  in
  { id = "VERB-009"; run; languages = [] }

(* VERB-010: Inline code uses back-ticks instead of \verb *)
let r_verb_010 : rule =
  let re = Re_compat.regexp "`[^`\n]+`" in
  let run s =
    let s_text = strip_math_segments s in
    let cnt = ref 0 in
    let i = ref 0 in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward re s_text !i in
         incr cnt;
         i := Re_compat.match_end _mr
       done
     with Not_found -> ());
    (* Bucket-C CANDIDATE fixes: rewrite each `` `code` `` span into
       `\verb<d>code<d>`, choosing a delimiter [d] that does not occur in the
       code. Scanned on the ORIGINAL source (offsets must map back to [s]; the
       count above runs on the math-stripped copy, whose offsets are shifted).
       Each match offset is gated against the exempt set (verbatim / comment /
       url / math) so back-ticks written literally get no suggestion. If no
       delimiter is free, a LABEL-ONLY candidate is emitted. *)
    let candidates =
      let exempt = find_exempt_ranges s in
      let delims = [ '|'; '!'; '/'; '+'; ':'; ';'; '@' ] in
      let cands = ref [] in
      let j = ref 0 in
      (try
         while true do
           let mr, mb = Re_compat.search_forward re s !j in
           let mend = Re_compat.match_end mr in
           (if not (is_in_exempt_range exempt mb) then
              let content = String.sub s (mb + 1) (mend - mb - 2) in
              let c_edits =
                match
                  List.find_opt
                    (fun c -> not (String.contains content c))
                    delims
                with
                | Some d ->
                    [
                      Cst_edit.replace ~start_offset:mb ~end_offset:mend
                        (Printf.sprintf "\\verb%c%s%c" d content d);
                    ]
                | None -> []
              in
              cands :=
                { c_edits; c_label = {|Use \verb for inline code|} } :: !cands);
           j := mend
         done
       with Not_found -> ());
      List.rev !cands
    in
    if !cnt > 0 then
      if candidates = [] then
        Some
          (mk_result ~id:"VERB-010" ~severity:Info
             ~message:{|Inline code uses back‑ticks instead of \verb|}
             ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"VERB-010" ~severity:Info
             ~message:{|Inline code uses back‑ticks instead of \verb|}
             ~count:!cnt ~candidates)
    else None
  in
  { id = "VERB-010"; run; languages = [] }

(* VERB-011: Unknown lstlisting language — detect \begin{lstlisting}[language=X]
   where X is not in the standard set of languages supported by the listings
   package. We extract the language= option value and check against a known
   set. *)
let r_verb_011 : rule =
  let known_languages =
    [
      "abap";
      "acm";
      "acmscript";
      "ada";
      "algol";
      "ant";
      "assembler";
      "awk";
      "bash";
      "basic";
      "c";
      "caml";
      "cil";
      "clean";
      "cobol";
      "comal";
      "command";
      "comsol";
      "csh";
      "delphi";
      "eiffel";
      "elan";
      "elisp";
      "erlang";
      "euphoria";
      "forth";
      "fortran";
      "gcl";
      "gnuplot";
      "go";
      "hansl";
      "haskell";
      "html";
      "idl";
      "inform";
      "java";
      "jvmis";
      "ksh";
      "lingo";
      "lisp";
      "llvm";
      "logo";
      "lua";
      "make";
      "mathematica";
      "matlab";
      "mercury";
      "metapost";
      "miranda";
      "mizar";
      "ml";
      "modula";
      "mupad";
      "nastran";
      "oberon";
      "objective";
      "ocaml";
      "octave";
      "oorexx";
      "oz";
      "pascal";
      "perl";
      "php";
      "pli";
      "plasm";
      "postscript";
      "pov";
      "prolog";
      "promela";
      "pstricks";
      "python";
      "r";
      "reduce";
      "rexx";
      "rsl";
      "ruby";
      "rust";
      "s";
      "sas";
      "scala";
      "scilab";
      "sh";
      "shelxl";
      "simula";
      "sparql";
      "sql";
      "swift";
      "tcl";
      "tex";
      "vbscript";
      "verilog";
      "vhdl";
      "vrml";
      "xml";
      "xslt";
    ]
  in
  let re =
    Re_compat.regexp
      {|\\begin{lstlisting}[ \t\n]*\[[^]]*language[ \t]*=[ \t]*\([A-Za-z+#]*\)|}
  in
  let run s =
    let cnt = ref 0 in
    let i = ref 0 in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward re s !i in
         let lang = String.lowercase_ascii (Re_compat.matched_group _mr 1 s) in
         (* Strip trailing +/# for languages like C++, C#, Objective-C *)
         let lang_base =
           let len = String.length lang in
           let j = ref (len - 1) in
           while !j >= 0 && (lang.[!j] = '+' || lang.[!j] = '#') do
             decr j
           done;
           if !j < len - 1 then String.sub lang 0 (!j + 1) else lang
         in
         if
           not
             (List.exists (fun k -> k = lang || k = lang_base) known_languages)
         then incr cnt;
         i := Re_compat.match_end _mr
       done
     with Not_found -> ());
    if !cnt > 0 then
      Some
        (mk_result ~id:"VERB-011" ~severity:Warning
           ~message:"Unknown `lstlisting` language" ~count:!cnt)
    else None
  in
  { id = "VERB-011"; run; languages = [] }

(* VERB-012: minted block missing autogobble *)
let r_verb_012 : rule =
  let re =
    Re_compat.regexp "\\\\begin{minted}[ \t\n]*\\(\\[[^]]*\\]\\)?[ \t\n]*{"
  in
  let _re_autogobble = Re_compat.regexp_string "autogobble" in
  (* Bucket-C candidate (v27.1.34): add the `autogobble` key to the minted
     OPTION list — never touches the code body (verbatim content stays intact).
     When an `[...]` option block already exists the key is inserted right after
     `[`; otherwise a fresh `[autogobble]` option block is inserted right after
     `\begin{minted}`. A `\begin{minted}` nested inside another protected span
     (a comment or an outer verbatim block) yields NO candidate. Review-only. *)
  let run s =
    let vcu = find_verbatim_comment_url_ranges s in
    let nested pos = List.exists (fun (a, b) -> a < pos && pos < b) vcu in
    let cnt = ref 0 in
    let cands = ref [] in
    let i = ref 0 in
    (try
       while true do
         let _mr, pos = Re_compat.search_forward re s !i in
         let matched = Re_compat.matched_string _mr s in
         if
           not
             (try
                let _mr, _ =
                  Re_compat.search_forward _re_autogobble matched 0
                in
                true
              with Not_found -> false)
         then (
           incr cnt;
           if not (nested pos) then
             let edit =
               match String.index_opt matched '[' with
               | Some br -> Cst_edit.insert ~at:(pos + br + 1) "autogobble, "
               | None -> Cst_edit.insert ~at:(pos + 14) "[autogobble]"
             in
             cands :=
               {
                 c_edits = [ edit ];
                 c_label = "Add autogobble to the minted options";
               }
               :: !cands);
         i := pos + String.length matched
       done
     with Not_found -> ());
    if !cnt > 0 then
      let candidates = List.rev !cands in
      if candidates = [] then
        Some
          (mk_result ~id:"VERB-012" ~severity:Info
             ~message:"`minted` block missing autogobble" ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"VERB-012" ~severity:Info
             ~message:"`minted` block missing autogobble" ~count:!cnt
             ~candidates)
    else None
  in
  { id = "VERB-012"; run; languages = [] }

(* VERB-013: Code line > 120 glyphs — same as VERB-005 but for minted
   specifically *)
let r_verb_013 : rule =
  let run s =
    let blocks = extract_env_blocks "minted" s in
    let cnt = ref 0 in
    List.iter
      (fun blk ->
        let lines = String.split_on_char '\n' blk in
        List.iter (fun line -> if String.length line > 120 then incr cnt) lines)
      blocks;
    if !cnt > 0 then
      Some
        (mk_result ~id:"VERB-013" ~severity:Info
           ~message:"Code line > 120 glyphs" ~count:!cnt)
    else None
  in
  { id = "VERB-013"; run; languages = [] }

(* VERB-015: Verbatim uses catcode changes instead of \verb *)
let r_verb_015 : rule =
  let re = Re_compat.regexp "\\\\catcode[ \t\n]*`" in
  let run s =
    let cnt = ref 0 in
    let i = ref 0 in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward re s !i in
         incr cnt;
         i := Re_compat.match_end _mr
       done
     with Not_found -> ());
    if !cnt > 0 then
      Some
        (mk_result ~id:"VERB-015" ~severity:Warning
           ~message:"Verbatim uses catcode changes instead of \\verb"
           ~count:!cnt)
    else None
  in
  { id = "VERB-015"; run; languages = [] }

(* VERB-016: minted without escapeinside while containing back-ticks *)
let r_verb_016 : rule =
  let _re_escapeinside = Re_compat.regexp_string "escapeinside" in
  (* Bucket-C candidate (v27.1.34): LABEL-ONLY. Adding `escapeinside=<d1><d2>`
     needs a delimiter pair guaranteed absent from the (back-tick-containing)
     code body — an intent- and content-dependent choice that cannot be bounded
     to a safe literal edit here, so no [c_edits] are emitted; the suggestion is
     surfaced for the author. A `\begin{minted}` nested inside another protected
     span (comment / outer verbatim) yields no candidate. Review-only. *)
  let run s =
    let vcu = find_verbatim_comment_url_ranges s in
    let nested pos = List.exists (fun (a, b) -> a < pos && pos < b) vcu in
    let n = String.length s in
    let cnt = ref 0 in
    let cands = ref [] in
    let tag = "\\begin{minted}" in
    let tlen = String.length tag in
    let i = ref 0 in
    while !i <= n - tlen do
      if String.sub s !i tlen = tag then (
        let opener = !i in
        (* Find the options and body *)
        let opts_end = ref (!i + tlen) in
        (* Skip optional [...] *)
        if !opts_end < n && s.[!opts_end] = '[' then (
          while !opts_end < n && s.[!opts_end] <> ']' do
            incr opts_end
          done;
          if !opts_end < n then incr opts_end);
        let opts = String.sub s (!i + tlen) (!opts_end - !i - tlen) in
        let has_escape =
          try
            let _mr, _ = Re_compat.search_forward _re_escapeinside opts 0 in
            true
          with Not_found -> false
        in
        if not has_escape then
          (* Check body for back-ticks *)
          let blocks = extract_env_blocks "minted" (String.sub s !i (n - !i)) in
          match blocks with
          | blk :: _ ->
              if String.contains blk '`' then (
                incr cnt;
                if not (nested opener) then
                  cands :=
                    {
                      c_edits = [];
                      c_label =
                        "Add escapeinside=<d1><d2> to the minted options \
                         (choose delimiters absent from the code)";
                    }
                    :: !cands);
              i := !opts_end
          | [] -> i := !opts_end
        else i := !opts_end)
      else incr i
    done;
    if !cnt > 0 then
      let candidates = List.rev !cands in
      if candidates = [] then
        Some
          (mk_result ~id:"VERB-016" ~severity:Info
             ~message:
               "`minted` without `escapeinside` while containing back‑ticks"
             ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"VERB-016" ~severity:Info
             ~message:
               "`minted` without `escapeinside` while containing back‑ticks"
             ~count:!cnt ~candidates)
    else None
  in
  { id = "VERB-016"; run; languages = [] }

(* VERB-017: minted lacks linenos in code block > 20 lines *)
let r_verb_017 : rule =
  let _re_linenos = Re_compat.regexp_string "linenos" in
  (* Bucket-C candidate (v27.1.34): add the boolean `linenos` key to the minted
     OPTION list — never touches the code body. Inserted after `[` when an
     option block exists, else a fresh `[linenos]` after `\begin{minted}`. A
     nested minted (comment / outer verbatim) yields no candidate.
     Review-only. *)
  let run s =
    let vcu = find_verbatim_comment_url_ranges s in
    let nested pos = List.exists (fun (a, b) -> a < pos && pos < b) vcu in
    let n = String.length s in
    let cnt = ref 0 in
    let cands = ref [] in
    let tag = "\\begin{minted}" in
    let tlen = String.length tag in
    let i = ref 0 in
    while !i <= n - tlen do
      if String.sub s !i tlen = tag then (
        let opener = !i in
        let opts_end = ref (!i + tlen) in
        let has_opts = !opts_end < n && s.[!opts_end] = '[' in
        if has_opts then (
          while !opts_end < n && s.[!opts_end] <> ']' do
            incr opts_end
          done;
          if !opts_end < n then incr opts_end);
        let opts = String.sub s (!i + tlen) (!opts_end - !i - tlen) in
        let has_linenos =
          try
            let _mr, _ = Re_compat.search_forward _re_linenos opts 0 in
            true
          with Not_found -> false
        in
        if not has_linenos then
          let blocks = extract_env_blocks "minted" (String.sub s !i (n - !i)) in
          match blocks with
          | blk :: _ ->
              let lines = String.split_on_char '\n' blk in
              if List.length lines > 20 then (
                incr cnt;
                if not (nested opener) then
                  let edit =
                    if has_opts then
                      Cst_edit.insert ~at:(opener + tlen + 1) "linenos, "
                    else Cst_edit.insert ~at:(opener + tlen) "[linenos]"
                  in
                  cands :=
                    {
                      c_edits = [ edit ];
                      c_label = "Add linenos to the minted options";
                    }
                    :: !cands);
              i := !opts_end
          | [] -> i := !opts_end
        else i := !opts_end)
      else incr i
    done;
    if !cnt > 0 then
      let candidates = List.rev !cands in
      if candidates = [] then
        Some
          (mk_result ~id:"VERB-017" ~severity:Info
             ~message:"`minted` lacks `linenos` in code block > 20 lines"
             ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"VERB-017" ~severity:Info
             ~message:"`minted` lacks `linenos` in code block > 20 lines"
             ~count:!cnt ~candidates)
    else None
  in
  { id = "VERB-017"; run; languages = [] }

let rules_verb : rule list =
  [
    r_verb_001;
    r_verb_002;
    r_verb_003;
    r_verb_004;
    r_verb_005;
    r_verb_006;
    r_verb_007;
    r_verb_008;
    r_verb_009;
    r_verb_010;
    r_verb_011;
    r_verb_012;
    r_verb_013;
    r_verb_015;
    r_verb_016;
    r_verb_017;
  ]

(* ── CJK rules: CJK character and punctuation checks ────────────────── *)

(* CJK-001: Full-width comma U+FF0C in ASCII context.

   v27.0.61: fix producer. Count semantic preserved (all U+FF0C occurrences in
   the source are tallied). Replace edit (3 bytes → 1 byte ",") emitted only
   when the offset is (a) outside math via `find_math_ranges`/`is_in_math_range`
   and (b) surrounded by majority-ASCII bytes via `is_ascii_context`. The
   ASCII-context heuristic suppresses the fix in genuinely-CJK runs of text
   where U+FF0C is the intended typography. Cross-rule: CHAR-016 also fires on
   U+FF0C with no fix-set, so the two emit independent diagnostics and only
   CJK-001's fix lands at the offset (no overlap conflict). *)
(* P0b-CJK: a 3-byte fullwidth punctuation at offset [i] is "adjacent to CJK" if
   a Han-ideograph lead byte (0xE4–0xE9, the SAME range CJK-010 uses for its
   [is_cjk_byte0]) immediately precedes it (its lead byte sits at [i-3]) or
   follows it (the next char's lead byte sits at [i+3]). CJK-001/002 use this to
   DELEGATE their fix: a fullwidth comma/period next to a CJK ideograph is the
   correct fullwidth form — that position is CJK-010's domain (ASCII→fullwidth),
   so converting it back to ASCII would fight CJK-010 and oscillate under
   repeated [--apply-fixes] (the ±32-byte majority window flips when multi-punct
   conversions shift the byte balance). The diagnostic count is unchanged — only
   the fix is withheld at adjacent positions (0-diff lint). Mirrors the
   TYPO-002⇄TYPO-026 numeric-range delegation. *)
let fullwidth_punct_adjacent_to_cjk s i =
  let n = String.length s in
  let cjk b = b >= 0xE4 && b <= 0xE9 in
  (i >= 3 && cjk (Char.code s.[i - 3]))
  || (i + 3 < n && cjk (Char.code s.[i + 3]))

let r_cjk_001 : rule =
  let run s =
    (* U+FF0C = EF BC 8C *)
    let n = String.length s in
    let cnt = ref 0 in
    let fix_edits = ref [] in
    let math = lazy (find_math_ranges s) in
    let i = ref 0 in
    while !i < n - 2 do
      if
        Char.code s.[!i] = 0xEF
        && Char.code s.[!i + 1] = 0xBC
        && Char.code s.[!i + 2] = 0x8C
      then (
        incr cnt;
        if
          (not (is_in_math_range (Lazy.force math) !i))
          && is_ascii_context s !i
          && not (fullwidth_punct_adjacent_to_cjk s !i)
        then
          fix_edits :=
            Cst_edit.replace ~start_offset:!i ~end_offset:(!i + 3) ","
            :: !fix_edits;
        i := !i + 3)
      else incr i
    done;
    if !cnt > 0 then
      let msg = "Full‑width comma U+FF0C in ASCII context" in
      if !fix_edits = [] then
        Some
          (mk_result ~id:"CJK-001" ~severity:Warning ~message:msg ~count:!cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"CJK-001" ~severity:Warning
             ~message:msg ~count:!cnt ~fix:(List.rev !fix_edits))
    else None
  in
  (* OPEN-061: the [zh;ja;ko] tag was SELF-CONTRADICTORY and is removed. This
     rule's own predicate requires [is_ascii_context s !i] — its subject is a
     full-width punctuation mark left by an IME in a document that is NOT CJK.
     Under language gating the tag would suppress it on exactly the documents it
     exists to police, and would leave those bytes unowned: CHAR-016 (languages
     = [], validators_l0.ml:1714) detects the same U+FF0C/U+FF0E and DELEGATES
     the fix here. Four independent audits agreed, and the predicate settles it
     without needing their judgement. *)
  { id = "CJK-001"; run; languages = [] }

(* CJK-002: Full-width period U+FF0E in ASCII context.

   v27.0.61: fix producer. Same shape as CJK-001 — count tallies all U+FF0E
   bytes; the replace edit (3 → 1 byte ".") only fires for offsets outside math
   and surrounded by majority ASCII bytes. *)
let r_cjk_002 : rule =
  let run s =
    (* U+FF0E = EF BC 8E *)
    let n = String.length s in
    let cnt = ref 0 in
    let fix_edits = ref [] in
    let math = lazy (find_math_ranges s) in
    let i = ref 0 in
    while !i < n - 2 do
      if
        Char.code s.[!i] = 0xEF
        && Char.code s.[!i + 1] = 0xBC
        && Char.code s.[!i + 2] = 0x8E
      then (
        incr cnt;
        if
          (not (is_in_math_range (Lazy.force math) !i))
          && is_ascii_context s !i
          && not (fullwidth_punct_adjacent_to_cjk s !i)
        then
          fix_edits :=
            Cst_edit.replace ~start_offset:!i ~end_offset:(!i + 3) "."
            :: !fix_edits;
        i := !i + 3)
      else incr i
    done;
    if !cnt > 0 then
      let msg = "Full‑width period U+FF0E in ASCII context" in
      if !fix_edits = [] then
        Some
          (mk_result ~id:"CJK-002" ~severity:Warning ~message:msg ~count:!cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"CJK-002" ~severity:Warning
             ~message:msg ~count:!cnt ~fix:(List.rev !fix_edits))
    else None
  in
  (* OPEN-061: the [zh;ja;ko] tag was SELF-CONTRADICTORY and is removed. This
     rule's own predicate requires [is_ascii_context s !i] — its subject is a
     full-width punctuation mark left by an IME in a document that is NOT CJK.
     Under language gating the tag would suppress it on exactly the documents it
     exists to police, and would leave those bytes unowned: CHAR-016 (languages
     = [], validators_l0.ml:1714) detects the same U+FF0C/U+FF0E and DELEGATES
     the fix here. Four independent audits agreed, and the predicate settles it
     without needing their judgement. *)
  { id = "CJK-002"; run; languages = [] }

(* CJK-010: Half-width CJK punctuation in full-width context.

   v27.0.62: fix producer. Count semantic preserved (every ASCII comma / period
   / colon / semicolon adjacent to a CJK byte is tallied via the existing
   proximity heuristic). The fix is gated by the stricter `is_extended_context`
   check (strict-majority extended bytes in a ±32-byte window) so an isolated
   ASCII punctuation with one CJK neighbour does NOT get promoted to fullwidth —
   only genuinely CJK-heavy runs receive the replacement.

   Replacement table (each ASCII byte → 3-byte UTF-8 fullwidth equivalent): -
   `,` (0x2C) → `\xEF\xBC\x8C` (U+FF0C) - `.` (0x2E) → `\xEF\xBC\x8E` (U+FF0E) -
   `:` (0x3A) → `\xEF\xBC\x9A` (U+FF1A) - `;` (0x3B) → `\xEF\xBC\x9B` (U+FF1B)

   Cross-rule: CJK-001 fires on U+FF0C and CJK-002 on U+FF0E. After CJK-010's
   fix lands in CJK context, CJK-001/002 will fire (diagnose) at the
   newly-introduced fullwidth positions but emit no fix (their fix is gated by
   `is_ascii_context`, false in the same context). Convergent under repeated
   `--apply-fixes` passes. Math is excluded from the fix (math mode wants ASCII
   punctuation regardless of surrounding script). *)
let r_cjk_010 : rule =
  let is_cjk_byte0 b = b >= 0xE4 && b <= 0xE9 in
  let fullwidth_for = function
    | ',' -> "\xef\xbc\x8c"
    | '.' -> "\xef\xbc\x8e"
    | ':' -> "\xef\xbc\x9a"
    | ';' -> "\xef\xbc\x9b"
    | _ -> assert false
  in
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    let fix_edits = ref [] in
    let math = lazy (find_math_ranges s) in
    for i = 0 to n - 1 do
      let c = s.[i] in
      if c = ',' || c = '.' || c = ':' || c = ';' then
        (* OPEN-065: [is_cjk_byte0] tests a UTF-8 LEAD byte only. Without
           validating that the next two bytes are continuations ([b land 0xC0 =
           0x80]), any latin-1 byte in 0xE4-0xE9 counts as an adjacent Han
           character — measured: a latin-1 bibliography entry "Th\xe4le, C."
           with ZERO CJK in the file fires this rule. Third instance of the same
           shape after ENC-008 (OPEN-059) and the four language-detector scans
           (OPEN-061); see OPEN-065. *)
        let cjk_seq_at j =
          j >= 0
          && j + 2 < n
          && is_cjk_byte0 (Char.code s.[j])
          && Char.code s.[j + 1] land 0xC0 = 0x80
          && Char.code s.[j + 2] land 0xC0 = 0x80
        in
        let adj_cjk = cjk_seq_at (i - 3) || cjk_seq_at (i + 1) in
        if adj_cjk then (
          incr cnt;
          if
            (not (is_in_math_range (Lazy.force math) i))
            && is_extended_context ~candidate_bytes:1 s i
          then
            fix_edits :=
              Cst_edit.replace ~start_offset:i ~end_offset:(i + 1)
                (fullwidth_for c)
              :: !fix_edits)
    done;
    if !cnt > 0 then
      let msg = "Half‑width CJK punctuation in full‑width context" in
      if !fix_edits = [] then
        Some
          (mk_result ~id:"CJK-010" ~severity:Warning ~message:msg ~count:!cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"CJK-010" ~severity:Warning
             ~message:msg ~count:!cnt ~fix:(List.rev !fix_edits))
    else None
  in
  { id = "CJK-010"; run; languages = [ "zh"; "ja"; "ko" ] }

(* CJK-014: Inter-punct U+30FB outside CJK run.

   v27.0.62: fix producer. Count preserved (every U+30FB tallied). The replace
   edit (3 bytes `\xE3\x83\xBB` → 1 ASCII byte `.`) only fires for offsets
   outside math AND in `is_ascii_context`. ASCII period is the
   strict-`replace_ascii` reading of the rule's spec field; a future cycle could
   substitute U+00B7 (Latin middle dot) for closer typographic fidelity but at
   the cost of producing a non-ASCII byte. *)
let r_cjk_014 : rule =
  let run s =
    (* U+30FB = E3 83 BB *)
    let n = String.length s in
    let cnt = ref 0 in
    let fix_edits = ref [] in
    let math = lazy (find_math_ranges s) in
    let i = ref 0 in
    while !i < n - 2 do
      if
        Char.code s.[!i] = 0xE3
        && Char.code s.[!i + 1] = 0x83
        && Char.code s.[!i + 2] = 0xBB
      then (
        incr cnt;
        if
          (not (is_in_math_range (Lazy.force math) !i)) && is_ascii_context s !i
        then
          fix_edits :=
            Cst_edit.replace ~start_offset:!i ~end_offset:(!i + 3) "."
            :: !fix_edits;
        i := !i + 3)
      else incr i
    done;
    if !cnt > 0 then
      let msg = "Inter‑punct U+30FB outside CJK run" in
      if !fix_edits = [] then
        Some (mk_result ~id:"CJK-014" ~severity:Info ~message:msg ~count:!cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"CJK-014" ~severity:Info
             ~message:msg ~count:!cnt ~fix:(List.rev !fix_edits))
    else None
  in
  (* OPEN-061: same self-contradiction as CJK-001/002. This rule is named
     "Inter-punct U+30FB outside CJK run" and gates its fix on
     [is_ascii_context] — its subject is by construction a NON-CJK document, so
     a [zh;ja;ko] tag would suppress it exactly where it fires. No other rule
     owns U+30FB. *)
  { id = "CJK-014"; run; languages = [] }

let rules_cjk : rule list = [ r_cjk_001; r_cjk_002; r_cjk_010; r_cjk_014 ]

(* ── Locale rules: language-specific checks ─────────────────────────── *)

(* FR-007: FR-BE thin NB-space before/after € sign *)
let r_fr_007 : rule =
  (* Detect € preceded/followed by normal space instead of NBSP/thin space *)
  let re = Re_compat.regexp "[ ]\xe2\x82\xac\\|\xe2\x82\xac[ ]" in
  let run s =
    let cnt = ref 0 in
    let i = ref 0 in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward re s !i in
         ignore _mr;
         incr cnt;
         i := Re_compat.match_end _mr
       done
     with Not_found -> ());
    if !cnt > 0 then (
      (* v27.1.11 fix producer. The diagnostic COUNT above is left untouched
         (non-overlapping regex over the ORIGINAL source `s`). The fix is
         computed by an INDEPENDENT byte scan of `s`: replace every ASCII space
         (0x20) that sits directly adjacent to a € (U+20AC = E2 82 AC) with a
         narrow no-break space U+202F (E2 80 AF) — the thin NB-space the rule
         mandates (catalog fix token `insert_nbsp`).

         Scanning both sides (space-before AND space-after €) independently of
         the count's non-overlapping consumption guarantees a SINGLE apply-pass
         repairs every offending space, so the fix is idempotent and convergent:
         U+202F contains no 0x20 byte, hence neither this scan nor the
         diagnostic regex can re-fire at a repaired spot, and no new
         `space+€`/`€+space` pattern is created. `€ €` (one shared space) emits
         exactly one edit (the `||` short-circuits). *)
      let n = String.length s in
      let is_euro_at k =
        k >= 0
        && k + 2 < n
        && Char.code s.[k] = 0xE2
        && Char.code s.[k + 1] = 0x82
        && Char.code s.[k + 2] = 0xAC
      in
      let fix_edits = ref [] in
      for j = 0 to n - 1 do
        if s.[j] = ' ' && (is_euro_at (j - 3) || is_euro_at (j + 1)) then
          fix_edits :=
            Cst_edit.replace ~start_offset:j ~end_offset:(j + 1) "\xe2\x80\xaf"
            :: !fix_edits
      done;
      let msg = {|FR‑BE: thin NB‑space before/after € sign required|} in
      if !fix_edits = [] then
        Some (mk_result ~id:"FR-007" ~severity:Info ~message:msg ~count:!cnt)
      else
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"FR-007" ~severity:Info
             ~message:msg ~count:!cnt ~fix:(List.rev !fix_edits)))
    else None
  in
  { id = "FR-007"; run; languages = [ "fr" ] }

(* FR-008: French ligature œ/Œ mandatory *)
let r_fr_008 : rule =
  (* Detect "oe" where œ is required: coeur, oeuvre, oeuf, oeil, noeud, voeu,
     etc. *)
  let words =
    [
      "coeur";
      "oeuvre";
      "oeuf";
      "oeil";
      "noeud";
      "voeu";
      "soeur";
      "moeurs";
      "foetus";
      "manoeuvre";
    ]
  in
  let run s =
    let s_low = String.lowercase_ascii s in
    let cnt =
      List.fold_left (fun acc w -> acc + count_substring s_low w) 0 words
    in
    if cnt > 0 then (
      (* Bucket-C CANDIDATE fixes: replace the "oe" digraph inside each detected
         word with the ligature, preserving case (uppercase "OE" -> Œ, else œ).
         Offsets are located on the lowercased copy (same length as [s], so they
         map back), but the case decision reads the ORIGINAL bytes. drop_exempt
         drops any occurrence in verbatim/comment/url/math. *)
      let slen = String.length s in
      let cands = ref [] in
      List.iter
        (fun w ->
          let wlen = String.length w in
          let oe_idx =
            let rec find i =
              if i + 1 >= wlen then 0
              else if w.[i] = 'o' && w.[i + 1] = 'e' then i
              else find (i + 1)
            in
            find 0
          in
          let i = ref 0 in
          while !i <= slen - wlen do
            if String.sub s_low !i wlen = w then (
              let oe_off = !i + oe_idx in
              let repl =
                if
                  s.[oe_off] = 'O'
                  && (s.[oe_off + 1] = 'E' || s.[oe_off + 1] = 'e')
                then "\xc5\x92" (* Œ, U+0152 *)
                else "\xc5\x93" (* œ, U+0153 *)
              in
              cands :=
                {
                  c_edits =
                    [
                      Cst_edit.replace ~start_offset:oe_off
                        ~end_offset:(oe_off + 2) repl;
                    ];
                  c_label = {|Use the œ/Œ ligature|};
                }
                :: !cands;
              i := !i + wlen)
            else incr i
          done)
        words;
      let candidates = candidates_drop_exempt s (List.rev !cands) in
      if candidates = [] then
        Some
          (mk_result ~id:"FR-008" ~severity:Warning
             ~message:{|French: ligature œ/Œ mandatory in “cœur”, “œuvre”…|}
             ~count:cnt)
      else
        Some
          (mk_result_with_candidates ~id:"FR-008" ~severity:Warning
             ~message:{|French: ligature œ/Œ mandatory in “cœur”, “œuvre”…|}
             ~count:cnt ~candidates))
    else None
  in
  { id = "FR-008"; run; languages = [ "fr" ] }

(* PT-003: pt-PT ordinal must use º/ª *)
let r_pt_003 : rule =
  (* Detect patterns like 1\textsuperscript{o} or 1\textsuperscript{a} *)
  let re = Re_compat.regexp "[0-9]\\\\textsuperscript{[oa]}" in
  let run s =
    let cnt = ref 0 in
    (* Each match is `<digit>\textsuperscript{<oa>}`; the fixed part
       `\textsuperscript{o}` / `\textsuperscript{a}` is exactly 19 bytes and the
       letter is the byte at [match_beginning + 17] (after `<digit>` and
       `\textsuperscript{`). *)
    let starts = ref [] in
    let i = ref 0 in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward re s !i in
         ignore _mr;
         incr cnt;
         starts := Re_compat.match_beginning _mr :: !starts;
         i := Re_compat.match_end _mr
       done
     with Not_found -> ());
    if !cnt > 0 then
      (* Bucket-C CANDIDATE fixes: replace `\textsuperscript{o}` /
         `\textsuperscript{a}` (19 bytes, following the ASCII digit) with the
         pt-PT ordinal indicator º (U+00BA, `C2 BA`) / ª (U+00AA, `C2 AA`). This
         is a determinate glyph substitution but changes the rendered character,
         so it is surfaced for author review, never auto-applied. The digit
         itself is untouched (the edit starts at digit+1). drop_exempt discards
         any hit inside verbatim/comment/url/math. *)
      let candidates =
        candidates_drop_exempt s
          (List.rev_map
             (fun off ->
               (* letter byte: `<digit>` (1) + `\textsuperscript{` (17) *)
               let letter = s.[off + 18] in
               let repl =
                 if letter = 'o' then "\xc2\xba" (* º, U+00BA *)
                 else "\xc2\xaa" (* ª, U+00AA *)
               in
               {
                 c_edits =
                   [
                     Cst_edit.replace ~start_offset:(off + 1)
                       ~end_offset:(off + 20) repl;
                   ];
                 c_label = {|Use the pt-PT ordinal indicator º/ª|};
               })
             !starts)
      in
      if candidates = [] then
        Some
          (mk_result ~id:"PT-003" ~severity:Info
             ~message:{|pt‑PT: ordinal 1.º/1.ª must use º/ª, not superscript|}
             ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"PT-003" ~severity:Info
             ~message:{|pt‑PT: ordinal 1.º/1.ª must use º/ª, not superscript|}
             ~count:!cnt ~candidates)
    else None
  in
  { id = "PT-003"; run; languages = [ "pt" ] }

(* RU-001: NB-space required before em-dash.

   v27.1.11: fix producer (catalog token `insert_nbsp`). The detector counts,
   via [count_substring], each ASCII space (0x20) immediately preceding an
   em-dash (U+2014 = `E2 80 94`). COUNT is UNCHANGED — [cnt] is still the exact
   [count_substring] tally over the ORIGINAL source `s` (the needle cannot
   self-overlap, so the +4 step of the fix scan visits the same match set).

   The fix REPLACES that one space byte with a NBSP U+00A0 (2 bytes `C2 A0`),
   binding the em-dash to the preceding word. After the fix the byte before the
   em-dash is `A0`, not `20`, so the needle no longer matches at that spot —
   idempotent, and the converge loop reaches a fixpoint.

   Oscillation guard 1 (SPC-033, the ENGLISH inverse): SPC-033 removes a NBSP
   before an em-dash — the exact reverse of this fix. Both run universally
   (unfiltered by language) in the [--apply-fixes] converge loop, so to avoid an
   infinite space→NBSP→space cycle the two are made mutually exclusive BY
   CONTEXT: RU-001 emits its fix only when there is Cyrillic text nearby
   ([has_cyrillic_context]), while SPC-033 suppresses its fix in that same
   Cyrillic context. Complementary gates ⇒ no state where both fire ⇒
   convergent.

   Oscillation guard 2 (SPC-029 / SPC-032, LINE-LEADING NBSP → ASCII space): the
   fix is emitted only when the matched space is preceded by genuine
   non-whitespace content on the same line (treating space/tab and NBSP `C2 A0`
   as whitespace), so the inserted NBSP can never become part of a line's
   leading indentation run.

   Offsets are absolute in `s`; edits inside verbatim/comment/url/math are
   dropped via [mk_result_with_fix_exempt] (count untouched). *)
let r_ru_001 : rule =
  let run s =
    let cnt = count_substring s " \xe2\x80\x94" in
    if cnt > 0 then (
      let n = String.length s in
      (* true iff there is a non-whitespace byte before offset [i] on the same
         line (space/tab and NBSP `C2 A0` count as whitespace). *)
      let preceded_by_content i =
        let rec back j =
          if j < 0 then false
          else
            let c = Char.code s.[j] in
            if c = 0x0A then false (* line start reached *)
            else if c = 0x20 || c = 0x09 then back (j - 1) (* space / tab *)
            else if c = 0xA0 && j >= 1 && Char.code s.[j - 1] = 0xC2 then
              back (j - 2) (* NBSP is whitespace *)
            else true (* real content *)
        in
        back (i - 1)
      in
      let edits = ref [] in
      let i = ref 0 in
      while !i <= n - 4 do
        if
          s.[!i] = ' '
          && Char.code s.[!i + 1] = 0xE2
          && Char.code s.[!i + 2] = 0x80
          && Char.code s.[!i + 3] = 0x94
        then (
          if preceded_by_content !i && has_cyrillic_context s (!i + 1) then
            edits :=
              Cst_edit.replace ~start_offset:!i ~end_offset:(!i + 1) "\xc2\xa0"
              :: !edits;
          i := !i + 4)
        else incr i
      done;
      let edits = List.rev !edits in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"RU-001" ~severity:Info
           ~message:{|RU: NB‑space required before em‑dash|} ~count:cnt
           ~fix:edits))
    else None
  in
  { id = "RU-001"; run; languages = [ "ru" ] }

(* PL-001: NB-space before abbreviations *)
let r_pl_001 : rule =
  (* Detect regular space before Polish abbreviations r., nr, s. *)
  let re = Re_compat.regexp " \\(r\\.\\|nr \\|s\\.\\)" in
  let run s =
    let cnt = ref 0 in
    let starts = ref [] in
    let i = ref 0 in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward re s !i in
         ignore _mr;
         incr cnt;
         starts := Re_compat.match_beginning _mr :: !starts;
         i := Re_compat.match_end _mr
       done
     with Not_found -> ());
    if !cnt > 0 then
      (* v27.1.11 fix producer. Each match begins at a regular ASCII space
         (0x20) immediately before a Polish abbreviation (`r.`, `nr `, `s.`);
         the fix REPLACES that single space byte with a NBSP (0xC2 0xA0), the
         typographically-required non-breaking space. Offsets are on the
         ORIGINAL source [s]; matches are non-overlapping (search resumes at
         match_end), so the 1-byte→2-byte replaces never overlap.

         IDEMPOTENCE / CONVERGENCE: the detector requires a regular space (0x20)
         before the abbreviation. After the fix the byte immediately before the
         abbreviation is 0xA0 (NBSP tail), never 0x20, so the rule cannot
         re-fire at that spot and repeated --apply-fixes passes reach a fixpoint
         in one step. NBSP is not re-targeted back to a regular space by any
         neighbouring producer, so there is no oscillation. The COUNT is
         untouched (every occurrence is still tallied), keeping the diagnostic
         and the release differential byte-identical. *)
      let fix =
        List.fold_left
          (fun acc off ->
            Cst_edit.replace ~start_offset:off ~end_offset:(off + 1) "\xc2\xa0"
            :: acc)
          [] !starts
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"PL-001" ~severity:Info
           ~message:{|PL: NB‑space before abbreviations “r.”, “nr”, “s.”|}
           ~count:!cnt ~fix)
    else None
  in
  { id = "PL-001"; run; languages = [ "pl" ] }

(* CS-001: thin NB-space before °C forbidden *)
let r_cs_001 : rule =
  (* Detect thin space (\,) or NBSP before °C — CS/SK forbids it *)
  let re = Re_compat.regexp "\\\\,\xc2\xb0C\\|\xc2\xa0\xc2\xb0C" in
  let run s =
    let cnt = ref 0 in
    (* v27.1.10 fix producer. Each match begins with a 2-byte space token — `\,`
       (0x5C 0x2C) or NBSP (0xC2 0xA0) — immediately before the °C sequence
       (0xC2 0xB0 0x43); the fix DELETES that whole 2-byte token so the rule
       stops firing there. Offsets are on the ORIGINAL source [s]; matches are
       non-overlapping (search resumes at match_end).

       CONVERGENCE GUARD: the universal producer TYPO-057 does the exact inverse
       for temperatures — it INSERTS `\,` into any `[0-9]°C`. So if CS-001 were
       to delete a `\,` that sits between a DIGIT and °C, the unfiltered
       --apply-fixes fixpoint would oscillate (CS-001 deletes → `20°C` →
       TYPO-057 re-inserts → `20\,°C` → …). We therefore SKIP the fix for
       exactly that one case: a `\,` token whose preceding byte is an ASCII
       digit. Every other token is safe to delete — NBSP is never produced by
       TYPO-057, and a non-digit-preceded `\,` leaves no `[0-9]°C` for TYPO-057
       to re-target. The COUNT is untouched (every occurrence is still tallied),
       so the diagnostic and the release differential are byte-identical; only
       the un-fixable digit-`\,` spot is left diagnose-only. *)
    let starts = ref [] in
    let i = ref 0 in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward re s !i in
         ignore _mr;
         incr cnt;
         starts := Re_compat.match_beginning _mr :: !starts;
         i := Re_compat.match_end _mr
       done
     with Not_found -> ());
    if !cnt > 0 then
      let is_digit c = c >= '0' && c <= '9' in
      let fix =
        List.fold_left
          (fun acc off ->
            (* Skip a `\,` token (lead byte 0x5C) preceded by a digit — the
               TYPO-057 oscillation case. NBSP tokens (lead byte 0xC2) and
               non-digit-preceded `\,` are always safe to delete. *)
            if s.[off] = '\\' && off > 0 && is_digit s.[off - 1] then acc
            else Cst_edit.delete ~start_offset:off ~end_offset:(off + 2) :: acc)
          [] !starts
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"CS-001" ~severity:Info
           ~message:{|CS/SK: thin NB‑space before °C forbidden|} ~count:!cnt
           ~fix)
    else None
  in
  { id = "CS-001"; run; languages = [ "cs" ] }

(* CS-002: date format must be 30.\,1.\,2026 *)
let r_cs_002 : rule =
  (* Detect date patterns like 30.1.2026 without \, *)
  let re = Re_compat.regexp "[0-9]+\\.[0-9]+\\.[0-9][0-9][0-9][0-9]" in
  let re_correct =
    Re_compat.regexp "[0-9]+\\.\\\\,[0-9]+\\.\\\\,[0-9][0-9][0-9][0-9]"
  in
  let run s =
    let has_bare =
      try
        let _mr, _ = Re_compat.search_forward re s 0 in
        ignore _mr;
        true
      with Not_found -> false
    in
    let has_correct =
      try
        let _mr, _ = Re_compat.search_forward re_correct s 0 in
        ignore _mr;
        true
      with Not_found -> false
    in
    if has_bare && not has_correct then (
      (* Bucket-C CANDIDATE fixes: insert a thin non-breaking space `\,` after
         each of the first two dots of a bare `D.M.YYYY` date, yielding the
         CS/SK form `D.\,M.\,YYYY`. The two dot offsets inside each match are
         the determinate insertion points; the digits are untouched. This
         changes spacing (author intent), so it is surfaced for review, never
         auto-applied. drop_exempt discards hits inside
         verbatim/comment/url/math. COUNT stays 1 (unchanged). *)
      let cands = ref [] in
      let i = ref 0 in
      (try
         while true do
           let _mr, mstart = Re_compat.search_forward re s !i in
           ignore _mr;
           let mend = Re_compat.match_end _mr in
           (* Locate the first two dots inside [mstart, mend). *)
           let dots = ref [] in
           let k = ref mstart in
           while !k < mend && List.length !dots < 2 do
             if s.[!k] = '.' then dots := !k :: !dots;
             incr k
           done;
           (match List.rev !dots with
           | [ d1; d2 ] ->
               cands :=
                 {
                   c_edits =
                     [
                       (* insert after the dot; higher offset first is fine, the
                          candidate applier orders a single candidate's edits *)
                       Cst_edit.insert ~at:(d1 + 1) "\\,";
                       Cst_edit.insert ~at:(d2 + 1) "\\,";
                     ];
                   c_label = {|Use the CS/SK date format D.\,M.\,YYYY|};
                 }
                 :: !cands
           | _ -> ());
           i := mend
         done
       with Not_found -> ());
      let candidates = candidates_drop_exempt s (List.rev !cands) in
      if candidates = [] then
        Some
          (mk_result ~id:"CS-002" ~severity:Info
             ~message:"CS/SK: date format must be 30.\\,1.\\,2026" ~count:1)
      else
        Some
          (mk_result_with_candidates ~id:"CS-002" ~severity:Info
             ~message:"CS/SK: date format must be 30.\\,1.\\,2026" ~count:1
             ~candidates))
    else None
  in
  { id = "CS-002"; run; languages = [ "cs" ] }

(* EL-001: Greek oxia vs tonos normalisation *)
let r_el_001 : rule =
  (* Detect Greek oxia accents (U+1F00-1FFF range) that should be tonos
     (U+0384/0385) *)
  (* Check for polytonic accents in 0x1F00-0x1FFF range *)
  (* Each oxia codepoint (a compatibility form) maps to its canonical TONOS
     form. None of the TONOS targets is itself an oxia needle, so a second pass
     finds nothing to rewrite -> idempotent and convergent.

     OPEN-064 (v27.1.65): the detector used to COUNT the whole U+1F00-1FFF
     polytonic block while the fixer only knows this map's 14 codepoints, so a
     correct polytonic text reported N defects and [--apply-fixes-for EL-001]
     returned it BYTE-IDENTICAL. That divergence was deliberate (it kept a
     release differential byte-identical) and it was wrong twice over: psili,
     dasia and perispomeni are NOT defects — they have no tonos equivalent — and
     a 4x64-wide byte window fires on random binary by chance. The count is now
     exactly the set of edits the fixer can produce, which is the general
     invariant [check_fix_diagnostic_agreement] enforces: a rule may not report
     more than it can fix. Offsets come from [blank_exempt s], which preserves
     length and offsets, so neither the count nor the fix can see verbatim,
     comments or a filecontents* payload. *)
  let utf8_of_cp cp =
    let buf = Buffer.create 4 in
    Buffer.add_utf_8_uchar buf (Uchar.of_int cp);
    Buffer.contents buf
  in
  (* (oxia UTF-8 needle, byte length, canonical tonos codepoint). Lowercase
     vowels + capital vowels - the full oxia->tonos NFC map. *)
  let oxia_map =
    [
      (* lowercase: U+1F71->U+03AC, U+1F73->U+03AD, U+1F75->U+03AE,
         U+1F77->U+03AF, U+1F79->U+03CC, U+1F7B->U+03CD, U+1F7D->U+03CE *)
      ("\xe1\xbd\xb1", 3, 0x03AC);
      ("\xe1\xbd\xb3", 3, 0x03AD);
      ("\xe1\xbd\xb5", 3, 0x03AE);
      ("\xe1\xbd\xb7", 3, 0x03AF);
      ("\xe1\xbd\xb9", 3, 0x03CC);
      ("\xe1\xbd\xbb", 3, 0x03CD);
      ("\xe1\xbd\xbd", 3, 0x03CE);
      (* capital: U+1FBB->U+0386, U+1FC9->U+0388, U+1FCB->U+0389,
         U+1FDB->U+038A, U+1FF9->U+038C, U+1FEB->U+038E, U+1FFB->U+038F *)
      ("\xe1\xbe\xbb", 3, 0x0386);
      ("\xe1\xbf\x89", 3, 0x0388);
      ("\xe1\xbf\x8b", 3, 0x0389);
      ("\xe1\xbf\x9b", 3, 0x038A);
      ("\xe1\xbf\xb9", 3, 0x038C);
      ("\xe1\xbf\xab", 3, 0x038E);
      ("\xe1\xbf\xbb", 3, 0x038F);
    ]
  in
  let run s =
    let sx = blank_exempt s in
    let fix =
      List.concat_map
        (fun (needle, nlen, cp) ->
          let repl = utf8_of_cp cp in
          List.map
            (fun off ->
              Cst_edit.replace ~start_offset:off ~end_offset:(off + nlen) repl)
            (find_all_non_overlapping sx needle))
        oxia_map
    in
    match fix with
    | [] -> None
    | _ :: _ ->
        Some
          (mk_result_with_fix_exempt ~src:s ~id:"EL-001" ~severity:Warning
             ~message:{|Greek: oxia vs tonos normalisation|}
             ~count:(List.length fix) ~fix)
  in
  { id = "EL-001"; run; languages = [ "el" ] }

(* RO-001: use Ș/ș (S-comma) not Ş/ş (S-cedilla) *)
let r_ro_001 : rule =
  (* Ş = U+015E = \xc5\x9e, ş = U+015F = \xc5\x9f *)
  (* Also Ţ = U+0162 = \xc5\xa2, ţ = U+0163 = \xc5\xa3 (T-cedilla vs T-comma) *)
  let run s =
    let cnt =
      count_substring s "\xc5\x9e"
      + count_substring s "\xc5\x9f"
      + count_substring s "\xc5\xa2"
      + count_substring s "\xc5\xa3"
    in
    if cnt > 0 then
      (* v27.1.9: fix producer. Replace each cedilla form (2-byte UTF-8) with
         the orthographically-correct comma-below form (also 2-byte UTF-8),
         computed on offsets from the ORIGINAL source s. Each replacement
         removes the counted needle so the rule is idempotent/convergent. *)
      let pairs =
        [
          ("\xc5\x9e", "\xc8\x98");
          (* Ş U+015E -> Ș U+0218 *)
          ("\xc5\x9f", "\xc8\x99");
          (* ş U+015F -> ș U+0219 *)
          ("\xc5\xa2", "\xc8\x9a");
          (* Ţ U+0162 -> Ț U+021A *)
          ("\xc5\xa3", "\xc8\x9b") (* ţ U+0163 -> ț U+021B *);
        ]
      in
      let fix =
        List.concat_map
          (fun (needle, repl) ->
            List.map
              (fun off ->
                Cst_edit.replace ~start_offset:off
                  ~end_offset:(off + String.length needle)
                  repl)
              (find_all_non_overlapping s needle))
          pairs
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"RO-001" ~severity:Warning
           ~message:{|RO: use Ș/ș (S‑comma) not Ş/ş (S‑cedilla)|} ~count:cnt
           ~fix)
    else None
  in
  { id = "RO-001"; run; languages = [ "ro" ] }

(* AR-002: ASCII hyphen in phone numbers — use \arabicdash *)
let r_ar_002 : rule =
  (* Detect ASCII hyphen-minus between digits in Arabic text context *)
  (* Arabic digits: U+0660-0669 = \xd9\xa0-\xd9\xa9 *)
  let run s =
    let len = String.length s in
    let cnt = ref 0 in
    (* v27.1.11: fix producer. For every ASCII hyphen the detector counts (byte
       offset [!i + 2], between two Arabic-Indic digits), replace the single '-'
       byte with the macro "\arabicdash". Offsets are taken from the ORIGINAL
       source [s] (no length-changing transform), and each replacement removes
       the counted '-' — the macro contains no bare '-' in the trigger position,
       so `<digit>\arabicdash<digit>` no longer matches: the rule is
       idempotent/convergent. mk_result_with_fix_exempt withholds the fix (but
       not the count) inside protected regions. *)
    let fix = ref [] in
    let i = ref 0 in
    while !i < len do
      if
        !i + 4 < len
        && Char.code (String.unsafe_get s !i) = 0xd9
        && Char.code (String.unsafe_get s (!i + 1)) >= 0xa0
        && Char.code (String.unsafe_get s (!i + 1)) <= 0xa9
        && String.unsafe_get s (!i + 2) = '-'
        && Char.code (String.unsafe_get s (!i + 3)) = 0xd9
        && Char.code (String.unsafe_get s (!i + 4)) >= 0xa0
        && Char.code (String.unsafe_get s (!i + 4)) <= 0xa9
      then (
        incr cnt;
        fix :=
          Cst_edit.replace ~start_offset:(!i + 2) ~end_offset:(!i + 3)
            "\\arabicdash"
          :: !fix;
        i := !i + 5)
      else i := !i + 1
    done;
    if !cnt > 0 then
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"AR-002" ~severity:Info
           ~message:{|AR: ASCII hyphen in phone numbers—use \arabicdash|}
           ~count:!cnt ~fix:(List.rev !fix))
    else None
  in
  { id = "AR-002"; run; languages = [ "ar" ] }

(* HE-001: apostrophe used instead of geresh U+05F3 *)
let r_he_001 : rule =
  (* Detect ASCII apostrophe ' adjacent to Hebrew letters (U+05D0-05EA =
     \xd7\x90-\xd7\xaa) *)
  let run s =
    let len = String.length s in
    let offsets = ref [] in
    let i = ref 0 in
    while !i < len do
      if
        String.unsafe_get s !i = '\''
        && !i >= 2
        && Char.code (String.unsafe_get s (!i - 2)) = 0xd7
        &&
        let b = Char.code (String.unsafe_get s (!i - 1)) in
        b >= 0x90 && b <= 0xaa
      then (
        offsets := !i :: !offsets;
        i := !i + 1)
      else i := !i + 1
    done;
    let offsets = List.rev !offsets in
    let cnt = List.length offsets in
    if cnt > 0 then
      (* Fix (v27.1.10): replace each ASCII apostrophe (1 byte 0x27) counted in
         Hebrew context with a geresh U+05F3 (2 bytes \xd7\xb3). Offsets are the
         apostrophe positions in the ORIGINAL source [s]; the geresh does not
         satisfy the detector's `'` gate, so the rule no longer fires there
         after applying — idempotent & convergent. Count unchanged. *)
      let fix =
        List.map
          (fun off ->
            Cst_edit.replace ~start_offset:off ~end_offset:(off + 1) "\xd7\xb3")
          offsets
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"HE-001" ~severity:Warning
           ~message:{|HE: apostrophe used instead of geresh U+05F3|} ~count:cnt
           ~fix)
    else None
  in
  { id = "HE-001"; run; languages = [ "he" ] }

(* ZH-001: western '.' — use Chinese '。' *)
let r_zh_001 : rule =
  (* Detect ASCII period after CJK character *)
  (* CJK Unified Ideographs: U+4E00-9FFF, 3-byte UTF-8: \xe4\xb8\x80 -
     \xe9\xbf\xbf *)
  let run s =
    let len = String.length s in
    let cnt = ref 0 in
    let dots = ref [] in
    let i = ref 0 in
    while !i < len do
      if
        !i + 3 < len
        && (let b0 = Char.code (String.unsafe_get s !i) in
            b0 >= 0xe4 && b0 <= 0xe9)
        && (let b1 = Char.code (String.unsafe_get s (!i + 1)) in
            b1 >= 0x80 && b1 <= 0xbf)
        && (let b2 = Char.code (String.unsafe_get s (!i + 2)) in
            b2 >= 0x80 && b2 <= 0xbf)
        && String.unsafe_get s (!i + 3) = '.'
      then (
        incr cnt;
        dots := (!i + 3) :: !dots;
        i := !i + 4)
      else i := !i + 1
    done;
    if !cnt > 0 then
      (* Bucket-C CANDIDATE fixes: replace each ASCII '.' following a CJK
         ideograph with the ideographic full stop 。 (U+3002). This changes the
         rendered glyph, so it depends on author intent (some CJK docs mix
         scripts deliberately) and is surfaced for review, never auto-applied.
         drop_exempt drops any '.' inside verbatim/comment/url/math. *)
      let candidates =
        candidates_drop_exempt s
          (List.rev_map
             (fun off ->
               {
                 c_edits =
                   [
                     Cst_edit.replace ~start_offset:off ~end_offset:(off + 1)
                       "\xe3\x80\x82";
                   ];
                 c_label = {|Use the Chinese period 。 (U+3002)|};
               })
             !dots)
      in
      if candidates = [] then
        Some
          (mk_result ~id:"ZH-001" ~severity:Info
             ~message:{|ZH‑Hans: western '.' – use Chinese ‘。’|} ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"ZH-001" ~severity:Info
             ~message:{|ZH‑Hans: western '.' – use Chinese ‘。’|} ~count:!cnt
             ~candidates)
    else None
  in
  { id = "ZH-001"; run; languages = [ "zh" ] }

(* JA-001: half-width katakana present — use full-width *)
(* JA-001 fix tables (NFKC): every half-width katakana codepoint the detector
   counts (U+FF65..FF9F) maps to its full-width form; a base followed by a
   half-width dakuten (U+FF9E) / handakuten (U+FF9F) composes into the single
   precomposed katakana (e.g. U+FF76 U+FF9E -> U+30AC). Outputs are all 3-byte
   E3-prefixed katakana (or the combining marks U+3099/U+309A for a lone sound
   mark) — none lie in U+FF65..FF9F, so a second pass cannot re-fire
   (idempotent/convergent). No backslash is emitted (no control-word glue). *)
let ja001_fw = function
  | "\xef\xbd\xa5" -> "\xe3\x83\xbb"
  | "\xef\xbd\xa6" -> "\xe3\x83\xb2"
  | "\xef\xbd\xa7" -> "\xe3\x82\xa1"
  | "\xef\xbd\xa8" -> "\xe3\x82\xa3"
  | "\xef\xbd\xa9" -> "\xe3\x82\xa5"
  | "\xef\xbd\xaa" -> "\xe3\x82\xa7"
  | "\xef\xbd\xab" -> "\xe3\x82\xa9"
  | "\xef\xbd\xac" -> "\xe3\x83\xa3"
  | "\xef\xbd\xad" -> "\xe3\x83\xa5"
  | "\xef\xbd\xae" -> "\xe3\x83\xa7"
  | "\xef\xbd\xaf" -> "\xe3\x83\x83"
  | "\xef\xbd\xb0" -> "\xe3\x83\xbc"
  | "\xef\xbd\xb1" -> "\xe3\x82\xa2"
  | "\xef\xbd\xb2" -> "\xe3\x82\xa4"
  | "\xef\xbd\xb3" -> "\xe3\x82\xa6"
  | "\xef\xbd\xb4" -> "\xe3\x82\xa8"
  | "\xef\xbd\xb5" -> "\xe3\x82\xaa"
  | "\xef\xbd\xb6" -> "\xe3\x82\xab"
  | "\xef\xbd\xb7" -> "\xe3\x82\xad"
  | "\xef\xbd\xb8" -> "\xe3\x82\xaf"
  | "\xef\xbd\xb9" -> "\xe3\x82\xb1"
  | "\xef\xbd\xba" -> "\xe3\x82\xb3"
  | "\xef\xbd\xbb" -> "\xe3\x82\xb5"
  | "\xef\xbd\xbc" -> "\xe3\x82\xb7"
  | "\xef\xbd\xbd" -> "\xe3\x82\xb9"
  | "\xef\xbd\xbe" -> "\xe3\x82\xbb"
  | "\xef\xbd\xbf" -> "\xe3\x82\xbd"
  | "\xef\xbe\x80" -> "\xe3\x82\xbf"
  | "\xef\xbe\x81" -> "\xe3\x83\x81"
  | "\xef\xbe\x82" -> "\xe3\x83\x84"
  | "\xef\xbe\x83" -> "\xe3\x83\x86"
  | "\xef\xbe\x84" -> "\xe3\x83\x88"
  | "\xef\xbe\x85" -> "\xe3\x83\x8a"
  | "\xef\xbe\x86" -> "\xe3\x83\x8b"
  | "\xef\xbe\x87" -> "\xe3\x83\x8c"
  | "\xef\xbe\x88" -> "\xe3\x83\x8d"
  | "\xef\xbe\x89" -> "\xe3\x83\x8e"
  | "\xef\xbe\x8a" -> "\xe3\x83\x8f"
  | "\xef\xbe\x8b" -> "\xe3\x83\x92"
  | "\xef\xbe\x8c" -> "\xe3\x83\x95"
  | "\xef\xbe\x8d" -> "\xe3\x83\x98"
  | "\xef\xbe\x8e" -> "\xe3\x83\x9b"
  | "\xef\xbe\x8f" -> "\xe3\x83\x9e"
  | "\xef\xbe\x90" -> "\xe3\x83\x9f"
  | "\xef\xbe\x91" -> "\xe3\x83\xa0"
  | "\xef\xbe\x92" -> "\xe3\x83\xa1"
  | "\xef\xbe\x93" -> "\xe3\x83\xa2"
  | "\xef\xbe\x94" -> "\xe3\x83\xa4"
  | "\xef\xbe\x95" -> "\xe3\x83\xa6"
  | "\xef\xbe\x96" -> "\xe3\x83\xa8"
  | "\xef\xbe\x97" -> "\xe3\x83\xa9"
  | "\xef\xbe\x98" -> "\xe3\x83\xaa"
  | "\xef\xbe\x99" -> "\xe3\x83\xab"
  | "\xef\xbe\x9a" -> "\xe3\x83\xac"
  | "\xef\xbe\x9b" -> "\xe3\x83\xad"
  | "\xef\xbe\x9c" -> "\xe3\x83\xaf"
  | "\xef\xbe\x9d" -> "\xe3\x83\xb3"
  | "\xef\xbe\x9e" -> "\xe3\x82\x99"
  | "\xef\xbe\x9f" -> "\xe3\x82\x9a"
  | s -> s

let ja001_voiced = function
  | "\xef\xbd\xa6" -> Some "\xe3\x83\xba"
  | "\xef\xbd\xb3" -> Some "\xe3\x83\xb4"
  | "\xef\xbd\xb6" -> Some "\xe3\x82\xac"
  | "\xef\xbd\xb7" -> Some "\xe3\x82\xae"
  | "\xef\xbd\xb8" -> Some "\xe3\x82\xb0"
  | "\xef\xbd\xb9" -> Some "\xe3\x82\xb2"
  | "\xef\xbd\xba" -> Some "\xe3\x82\xb4"
  | "\xef\xbd\xbb" -> Some "\xe3\x82\xb6"
  | "\xef\xbd\xbc" -> Some "\xe3\x82\xb8"
  | "\xef\xbd\xbd" -> Some "\xe3\x82\xba"
  | "\xef\xbd\xbe" -> Some "\xe3\x82\xbc"
  | "\xef\xbd\xbf" -> Some "\xe3\x82\xbe"
  | "\xef\xbe\x80" -> Some "\xe3\x83\x80"
  | "\xef\xbe\x81" -> Some "\xe3\x83\x82"
  | "\xef\xbe\x82" -> Some "\xe3\x83\x85"
  | "\xef\xbe\x83" -> Some "\xe3\x83\x87"
  | "\xef\xbe\x84" -> Some "\xe3\x83\x89"
  | "\xef\xbe\x8a" -> Some "\xe3\x83\x90"
  | "\xef\xbe\x8b" -> Some "\xe3\x83\x93"
  | "\xef\xbe\x8c" -> Some "\xe3\x83\x96"
  | "\xef\xbe\x8d" -> Some "\xe3\x83\x99"
  | "\xef\xbe\x8e" -> Some "\xe3\x83\x9c"
  | "\xef\xbe\x9c" -> Some "\xe3\x83\xb7"
  | _ -> None

let ja001_semivoiced = function
  | "\xef\xbe\x8a" -> Some "\xe3\x83\x91"
  | "\xef\xbe\x8b" -> Some "\xe3\x83\x94"
  | "\xef\xbe\x8c" -> Some "\xe3\x83\x97"
  | "\xef\xbe\x8d" -> Some "\xe3\x83\x9a"
  | "\xef\xbe\x8e" -> Some "\xe3\x83\x9d"
  | _ -> None

(* Second pass over the ORIGINAL source: mirrors the detector's byte stepping so
   it only edits detected codepoints. Composes base+mark (6->3 bytes) when a
   precomposed katakana exists, else replaces each 3-byte codepoint on its own.
   Does not touch the count. *)
let ja001_build_fix s =
  let len = String.length s in
  let edits = ref [] in
  let i = ref 0 in
  while !i < len - 2 do
    let b0 = Char.code (String.unsafe_get s !i) in
    if b0 = 0xef then
      let b1 = Char.code (String.unsafe_get s (!i + 1)) in
      let b2 = Char.code (String.unsafe_get s (!i + 2)) in
      if (b1 = 0xbd && b2 >= 0xa5) || (b1 = 0xbe && b2 <= 0x9f) then (
        let base = String.sub s !i 3 in
        let mark =
          if
            !i + 5 < len
            && Char.code (String.unsafe_get s (!i + 3)) = 0xef
            && Char.code (String.unsafe_get s (!i + 4)) = 0xbe
          then Char.code (String.unsafe_get s (!i + 5))
          else 0
        in
        let composed =
          if mark = 0x9e then ja001_voiced base
          else if mark = 0x9f then ja001_semivoiced base
          else None
        in
        match composed with
        | Some repl ->
            edits :=
              Cst_edit.replace ~start_offset:!i ~end_offset:(!i + 6) repl
              :: !edits;
            i := !i + 6
        | None ->
            edits :=
              Cst_edit.replace ~start_offset:!i ~end_offset:(!i + 3)
                (ja001_fw base)
              :: !edits;
            i := !i + 3)
      else i := !i + 3
    else i := !i + 1
  done;
  List.rev !edits

let r_ja_001 : rule =
  (* Half-width katakana: U+FF65-FF9F = \xef\xbd\xa5-\xef\xbe\x9f *)
  let run s =
    let len = String.length s in
    let cnt = ref 0 in
    let i = ref 0 in
    while !i < len - 2 do
      let b0 = Char.code (String.unsafe_get s !i) in
      if b0 = 0xef then (
        let b1 = Char.code (String.unsafe_get s (!i + 1)) in
        let b2 = Char.code (String.unsafe_get s (!i + 2)) in
        (* U+FF65-FF9F: EF BD A5 - EF BE 9F *)
        if (b1 = 0xbd && b2 >= 0xa5) || (b1 = 0xbe && b2 <= 0x9f) then incr cnt;
        i := !i + 3)
      else i := !i + 1
    done;
    if !cnt > 0 then
      let fix = ja001_build_fix s in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"JA-001" ~severity:Warning
           ~message:{|JA: half‑width katakana present—use full‑width|}
           ~count:!cnt ~fix)
    else None
  in
  { id = "JA-001"; run; languages = [ "ja" ] }

(* JA-002: U+FF5E tilde normalise to wave-dash U+301C *)
let r_ja_002 : rule =
  (* U+FF5E fullwidth tilde = \xef\xbd\x9e ; wave-dash U+301C = \xe3\x80\x9c.
     v27.1.9 fix producer: for each U+FF5E, replace its 3 bytes with the 3 bytes
     of U+301C. Count is unchanged (count_substring preserved); the needle
     cannot self-overlap so find_all_non_overlapping yields exactly the same
     offsets the count tallies. Offsets are computed on the ORIGINAL [s];
     mk_result_with_fix_ exempt drops any edit inside
     verbatim/\verb/comment/url/math, and replacing U+FF5E with U+301C
     (different at byte 1: BD vs 80) is idempotent. *)
  let run s =
    let cnt = count_substring s "\xef\xbd\x9e" in
    if cnt > 0 then
      let fix =
        List.map
          (fun off ->
            Cst_edit.replace ~start_offset:off ~end_offset:(off + 3)
              "\xe3\x80\x9c")
          (Validators_l0_typo.find_all_non_overlapping s "\xef\xbd\x9e")
      in
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"JA-002" ~severity:Info
           ~message:{|JA: U+FF5E tilde normalise to wave‑dash U+301C|}
           ~count:cnt ~fix)
    else None
  in
  { id = "JA-002"; run; languages = [ "ja" ] }

(* KO-001: Old-Hangul jamo outside scholarly context *)
let r_ko_001 : rule =
  (* Old Hangul Jamo: archaic ranges *)
  let run s =
    let len = String.length s in
    let cnt = ref 0 in
    let i = ref 0 in
    while !i < len - 2 do
      let b0 = Char.code (String.unsafe_get s !i) in
      if b0 = 0xe1 then (
        let b1 = Char.code (String.unsafe_get s (!i + 1)) in
        let b2 = Char.code (String.unsafe_get s (!i + 2)) in
        (* U+1113-115F: E1 84 93 - E1 85 9F *)
        if
          (b1 = 0x84 && b2 >= 0x93)
          || (b1 = 0x85 && b2 <= 0x9f)
          (* U+1176-11A7: E1 85 B6 - E1 86 A7 *)
          || (b1 = 0x85 && b2 >= 0xb6)
          || (b1 = 0x86 && b2 <= 0xa7)
          (* U+11C3-11FF: E1 87 83 - E1 87 BF *)
          || (b1 = 0x87 && b2 >= 0x83 && b2 <= 0xbf)
        then incr cnt;
        i := !i + 3)
      else if b0 = 0xea then (
        let b1 = Char.code (String.unsafe_get s (!i + 1)) in
        let b2 = Char.code (String.unsafe_get s (!i + 2)) in
        (* U+A960-A97C: EA A5 A0 - EA A5 BC *)
        if b1 = 0xa5 && b2 >= 0xa0 && b2 <= 0xbc then incr cnt;
        i := !i + 3)
      else if b0 = 0xed then (
        let b1 = Char.code (String.unsafe_get s (!i + 1)) in
        let b2 = Char.code (String.unsafe_get s (!i + 2)) in
        (* U+D7B0-D7FF: ED 9E B0 - ED 9F BF *)
        if (b1 = 0x9e && b2 >= 0xb0) || (b1 = 0x9f && b2 >= 0x80 && b2 <= 0xbf)
        then incr cnt;
        i := !i + 3)
      else i := !i + 1
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"KO-001" ~severity:Warning
           ~message:{|KO: Old‑Hangul jamo outside scholarly context|}
           ~count:!cnt)
    else None
  in
  { id = "KO-001"; run; languages = [ "ko" ] }

(* HI-001: ZWJ/ZWNJ misuse next to ख् *)
let r_hi_001 : rule =
  (* ZWJ = U+200D = \xe2\x80\x8d, ZWNJ = U+200C = \xe2\x80\x8c *)
  (* Halant/virama: U+094D = \xe0\xa5\x8d *)
  (* Detect ZWJ/ZWNJ adjacent to halant *)
  (* OPEN-064 (v27.1.65): THE FIX PRODUCER WAS REMOVED, and the predicate below
     is known to be inverted. The two sequences this rule matches -- VIRAMA+ZWJ
     and VIRAMA+ZWNJ -- are not misuse: they are the devices The Unicode
     Standard (ch. 12.1, Devanagari) defines for controlling conjunct formation.
     VIRAMA+ZWJ requests the half-form, which is how Marathi and Nepali write
     the EYELASH RA; VIRAMA+ZWNJ requests the explicit (visible) halant used
     throughout Sanskrit citation forms and dictionary headwords. Deleting the
     joiner therefore silently changed the WORD: measured on an English paper
     quoting Marathi, 146 bytes -> 143, ZWJ present before and absent after.
     That deletion is gone.

     The predicate is NOT inverted here, deliberately. The genuinely inert case
     is the mirror image -- a joiner NOT adjacent to a virama -- but this corpus
     (arXiv math/CS) has ZERO incidence of any of these byte patterns, so a
     replacement predicate could not be validated against real documents, and an
     unvalidated "correction" is exactly what made LANG-003 worse and had to be
     reverted. The rule stays Info-severity noise until an Indology or Marathi
     corpus exists to measure against. *)
  let run s =
    let len = String.length s in
    let cnt = ref 0 in
    let i = ref 0 in
    while !i < len - 5 do
      let b0 = Char.code (String.unsafe_get s !i) in
      if b0 = 0xe0 then
        let b1 = Char.code (String.unsafe_get s (!i + 1)) in
        let b2 = Char.code (String.unsafe_get s (!i + 2)) in
        (* Check for halant U+094D = E0 A5 8D *)
        if b1 = 0xa5 && b2 = 0x8d && !i + 5 < len then
          let c0 = Char.code (String.unsafe_get s (!i + 3)) in
          let c1 = Char.code (String.unsafe_get s (!i + 4)) in
          let c2 = Char.code (String.unsafe_get s (!i + 5)) in
          (* ZWJ E2 80 8D or ZWNJ E2 80 8C *)
          if c0 = 0xe2 && c1 = 0x80 && (c2 = 0x8d || c2 = 0x8c) then (
            incr cnt;
            (* NO FIX. Deleting this joiner destroys mandatory orthography --
               see the note at the head of the rule. *)
            i := !i + 6)
          else i := !i + 3
        else i := !i + 3
      else i := !i + 1
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"HI-001" ~severity:Info
           ~message:{|HI: ZWJ/ZWNJ misuse next to ख्|} ~count:!cnt)
    else None
  in
  { id = "HI-001"; run; languages = [ "hi" ] }

let rules_locale : rule list =
  [
    r_fr_007;
    r_fr_008;
    r_pt_003;
    r_ru_001;
    r_pl_001;
    r_cs_001;
    r_cs_002;
    r_el_001;
    r_ro_001;
    r_ar_002;
    r_he_001;
    r_zh_001;
    r_ja_001;
    r_ja_002;
    r_ko_001;
    r_hi_001;
  ]

(* ── Straggler rules ─────────────────────────────────────────────────── *)

(* CY-001: Cyrillic initials require NB-space "И.\,И." *)
let r_cy_001 : rule =
  (* Detect Cyrillic letter followed by period and regular space before another
     Cyrillic letter — should use NB-space / \, *)
  (* Cyrillic capital letters: U+0410-042F = D0 90-D0 AF *)
  let run s =
    let len = String.length s in
    let cnt = ref 0 in
    let edits = ref [] in
    let i = ref 0 in
    while !i < len - 4 do
      let b0 = Char.code (String.unsafe_get s !i) in
      if b0 = 0xd0 then
        let b1 = Char.code (String.unsafe_get s (!i + 1)) in
        (* Cyrillic capital: D0 90-AF *)
        if b1 >= 0x90 && b1 <= 0xaf && !i + 4 < len then
          if
            String.unsafe_get s (!i + 2) = '.'
            && String.unsafe_get s (!i + 3) = ' '
          then (
            (* Check if next is Cyrillic capital *)
            let n0 = Char.code (String.unsafe_get s (!i + 4)) in
            (if n0 = 0xd0 && !i + 5 < len then
               let n1 = Char.code (String.unsafe_get s (!i + 5)) in
               if n1 >= 0x90 && n1 <= 0xaf then (
                 incr cnt;
                 (* Fix: replace the regular space between the initials with a
                    LaTeX thin non-breaking space "\," (the catalog's
                    insert_nbsp token, matching the message's "И.\,И."). The
                    space is one byte at offset (!i + 3). After the fix that
                    byte is '\\', not ' ', so the detector cannot re-fire here →
                    idempotent/convergent. *)
                 edits :=
                   Cst_edit.replace ~start_offset:(!i + 3) ~end_offset:(!i + 4)
                     "\\,"
                   :: !edits));
            (* The index advances past the capital, the period and the space on
               every path through this branch. It used to advance only when the
               byte after the space was 0xD0, so a Cyrillic capital followed by
               a period, a space and then any other byte never advanced and the
               loop spun forever. The initials Yu. A. followed by an italic
               group in a Russian bibliography comment of arXiv 2506.17069v1
               were enough to hang the linter. Skipping four bytes loses no
               match, because neither '.' nor ' ' can begin a Cyrillic
               capital. *)
            i := !i + 4)
          else i := !i + 2
        else i := !i + 2
      else i := !i + 1
    done;
    if !cnt > 0 then
      Some
        (mk_result_with_fix_exempt ~src:s ~id:"CY-001" ~severity:Info
           ~message:{esc|Cyrillic initials require NB‑space "И.\,И."|esc}
           ~count:!cnt ~fix:(List.rev !edits))
    else None
  in
  { id = "CY-001"; run; languages = [ "ru" ] }

(* DE-006: Swiss DE ß prohibited — use "ss" *)
(* Bucket-C CANDIDATE (not an auto-fix): ß->ss is LOSSY and locale-dependent -
   it is correct ONLY under Swiss (and pre-1996) orthography; in standard German
   ß is required and mapping it to ss would be an error (e.g.
   "Straße"->"Strasse" is Swiss-correct, but "Maß"->"Mass" collides with the
   noun "Mass"). The transformation is intent-dependent and must be reviewed,
   never applied mechanically. Each ß (U+00DF, C3 9F) -> "ss", each ẞ (U+1E9E,
   E1 BA 9E) -> "SS". candidates_drop_exempt gates verbatim/comment/url/math. *)
let r_de_006 : rule =
  let msg = {|Swiss DE: glyph ß is prohibited—use “ss”|} in
  let run s =
    let n = String.length s in
    let cnt = ref 0 in
    let cands = ref [] in
    let i = ref 0 in
    while !i < n do
      if !i + 1 < n && Char.code s.[!i] = 0xC3 && Char.code s.[!i + 1] = 0x9F
      then (
        incr cnt;
        cands :=
          {
            c_edits =
              [ Cst_edit.replace ~start_offset:!i ~end_offset:(!i + 2) "ss" ];
            c_label = {|Replace ß with “ss” (Swiss German orthography)|};
          }
          :: !cands;
        i := !i + 2)
      else if
        !i + 2 < n
        && Char.code s.[!i] = 0xE1
        && Char.code s.[!i + 1] = 0xBA
        && Char.code s.[!i + 2] = 0x9E
      then (
        incr cnt;
        cands :=
          {
            c_edits =
              [ Cst_edit.replace ~start_offset:!i ~end_offset:(!i + 3) "SS" ];
            c_label = {|Replace ẞ with “SS” (Swiss German orthography)|};
          }
          :: !cands;
        i := !i + 3)
      else incr i
    done;
    if !cnt > 0 then
      let candidates = candidates_drop_exempt s (List.rev !cands) in
      let res =
        if candidates = [] then
          mk_result ~id:"DE-006" ~severity:Info ~message:msg ~count:!cnt
        else
          mk_result_with_candidates ~id:"DE-006" ~severity:Info ~message:msg
            ~count:!cnt ~candidates
      in
      Some res
    else None
  in
  { id = "DE-006"; run; languages = [ "de" ] }

(* NL-001: NL digraph IJ/ij — capitalise both at sentence start *)
let r_nl_001 : rule =
  (* Detect 'Ij' at start of sentence (after '. ' or at start) *)
  let run s =
    let cnt = ref 0 in
    (* [j_offs] collects the offset of the lower-case `j` that follows a
       sentence-initial `I`; each is a determinate 1-byte `j` -> `J` capitalise
       of the second letter of the IJ digraph. *)
    let j_offs = ref [] in
    let len = String.length s in
    (* Check at start of string *)
    if len >= 2 && s.[0] = 'I' && s.[1] = 'j' then (
      incr cnt;
      j_offs := 1 :: !j_offs);
    let i = ref 0 in
    while !i < len - 3 do
      if
        (s.[!i] = '.' || s.[!i] = '!' || s.[!i] = '?')
        && s.[!i + 1] = ' '
        && s.[!i + 2] = 'I'
        && s.[!i + 3] = 'j'
      then (
        incr cnt;
        j_offs := (!i + 3) :: !j_offs;
        i := !i + 4)
      else i := !i + 1
    done;
    if !cnt > 0 then
      (* Bucket-C CANDIDATE fixes: capitalise the second letter of the Dutch IJ
         digraph (`Ij` -> `IJ`) by replacing the lone `j` (1 byte) with `J`.
         This is a determinate 1-byte substitution; it changes a letter's case,
         so it is surfaced for author review, never auto-applied. drop_exempt
         discards any hit inside verbatim/comment/url/math. *)
      let candidates =
        candidates_drop_exempt s
          (List.rev_map
             (fun off ->
               {
                 c_edits =
                   [
                     Cst_edit.replace ~start_offset:off ~end_offset:(off + 1)
                       "J";
                   ];
                 c_label = {|Capitalise the IJ digraph (Ij -> IJ)|};
               })
             !j_offs)
      in
      if candidates = [] then
        Some
          (mk_result ~id:"NL-001" ~severity:Info
             ~message:
               {|NL: digraph IJ/ij—capitalise both letters at sentence start|}
             ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"NL-001" ~severity:Info
             ~message:
               {|NL: digraph IJ/ij—capitalise both letters at sentence start|}
             ~count:!cnt ~candidates)
    else None
  in
  { id = "NL-001"; run; languages = [ "nl" ] }

(* NL-002: NL quotes must be uniform *)
let r_nl_002 : rule =
  let run s =
    (* Detect mixing of single-style quotes and German-style quotes *)
    (* Single opening ' U+2018 = E2 80 98 *)
    (* German opening „ U+201E = E2 80 9E *)
    let has_single =
      count_substring s "\xe2\x80\x98" > 0
      || count_substring s "\xe2\x80\x99" > 0
    in
    let has_german =
      count_substring s "\xe2\x80\x9e" > 0
      || count_substring s "\xe2\x80\x9f" > 0
    in
    if has_single && has_german then
      Some
        (mk_result ~id:"NL-002" ~severity:Info
           ~message:{|NL: quotes must be uniform (‘…’ or „…‟)|} ~count:1)
    else None
  in
  { id = "NL-002"; run; languages = [ "nl" ] }

(* PL-002: PL primary quotes, nested guillemets only *)
let r_pl_002 : rule =
  let run s =
    (* Detect use of « » (French guillemets) at top level *)
    (* « = C2 AB, » = C2 BB, „ = E2 80 9E *)
    let has_guill =
      count_substring s "\xc2\xab" > 0 || count_substring s "\xc2\xbb" > 0
    in
    let has_german = count_substring s "\xe2\x80\x9e" > 0 in
    (* If guillemets present but no German quotes, it's wrong *)
    if has_guill && not has_german then
      Some
        (mk_result ~id:"PL-002" ~severity:Info
           ~message:{|PL: primary quotes „…”, nested »…« only|} ~count:1)
    else None
  in
  { id = "PL-002"; run; languages = [ "pl" ] }

(* PT-001: pt-BR pre-2009 spellings forbidden *)
let r_pt_001 : rule =
  let words =
    [
      "ac\xc3\xa7\xc3\xa3o";
      "\xc3\xb3ptimo";
      "direc\xc3\xa7\xc3\xa3o";
      "objec\xc3\xa7\xc3\xa3o";
      "projec\xc3\xa7\xc3\xa3o";
      "colec\xc3\xa7\xc3\xa3o";
      "selec\xc3\xa7\xc3\xa3o";
      "correc\xc3\xa7\xc3\xa3o";
      "protec\xc3\xa7\xc3\xa3o";
    ]
  in
  let run s =
    let s_low = String.lowercase_ascii s in
    let cnt =
      List.fold_left (fun acc w -> acc + count_substring s_low w) 0 words
    in
    if cnt > 0 then
      Some
        (mk_result ~id:"PT-001" ~severity:Warning
           ~message:{|pt‑BR: pre‑2009 spellings “acção”, “óptimo” forbidden|}
           ~count:cnt)
    else None
  in
  { id = "PT-001"; run; languages = [ "pt" ] }

(* RU-002: RU letter ё must be preserved where needed *)
let r_ru_002 : rule =
  (* Common words where ё (D1 91) is often incorrectly replaced by е (D0 B5) *)
  (* We check for known words with е where ё is mandatory *)
  let run s =
    (* Check for ё present — if present the author is ё-aware *)
    let has_yo = count_substring s "\xd1\x91" > 0 in
    if not has_yo then None
    else
      (* Author uses ё somewhere but may have missed some *)
      (* Common mandatory-ё words written with е: всё, ещё, её *)
      let cnt =
        count_substring s "\xd0\xb5\xd1\x89\xd0\xb5"
        (* еще instead of ещё *)
        + count_substring s "\xd0\xb2\xd1\x81\xd0\xb5 "
        (* все instead of всё *)
      in
      if cnt > 0 then
        Some
          (mk_result ~id:"RU-002" ~severity:Info
             ~message:{|RU: letter ё must be preserved where needed|} ~count:cnt)
      else None
  in
  { id = "RU-002"; run; languages = [ "ru" ] }

(* TR-001: TR dotless/dotted I mapping error *)
let r_tr_001 : rule =
  (* Detect mixing of Turkish İ/ı with ASCII I/i in Turkish context *)
  (* Turkish İ U+0130 = C4 B0, Turkish ı U+0131 = C4 B1 *)
  let run s =
    let has_turkish_i = count_substring s "\xc4\xb0" > 0 in
    let has_turkish_dotless = count_substring s "\xc4\xb1" > 0 in
    if has_turkish_i || has_turkish_dotless then (
      (* Check for ASCII I where İ expected or i where ı expected *)
      (* Simple heuristic: if Turkish chars present, flag ASCII I/i near them *)
      let cnt = ref 0 in
      let len = String.length s in
      let i = ref 0 in
      while !i < len - 1 do
        let b0 = Char.code (String.unsafe_get s !i) in
        if b0 = 0xc4 then (
          let b1 = Char.code (String.unsafe_get s (!i + 1)) in
          if b1 = 0xb0 || b1 = 0xb1 then (
            (* Turkish İ/ı found, check adjacent ASCII *)
            (if !i >= 1 then
               let prev = String.unsafe_get s (!i - 1) in
               if prev = 'I' || prev = 'i' then incr cnt);
            if !i + 2 < len then
              let next = String.unsafe_get s (!i + 2) in
              if next = 'I' || next = 'i' then incr cnt);
          i := !i + 2)
        else i := !i + 1
      done;
      if !cnt > 0 then
        Some
          (mk_result ~id:"TR-001" ~severity:Warning
             ~message:{|TR: dotless/dotted I mapping error|} ~count:!cnt)
      else None)
    else None
  in
  { id = "TR-001"; run; languages = [ "tr" ] }

(* ZH-002: ZH-Hant quotes must be 「…」 or 『…』 consistently *)
let r_zh_002 : rule =
  let run s =
    (* 「 = E3 80 8C, 」 = E3 80 8D, 『 = E3 80 8E, 』 = E3 80 8F *)
    let has_cjk_corner =
      count_substring s "\xe3\x80\x8c" > 0
      || count_substring s "\xe3\x80\x8d" > 0
    in
    let has_cjk_white =
      count_substring s "\xe3\x80\x8e" > 0
      || count_substring s "\xe3\x80\x8f" > 0
    in
    (* Also check for western curly quotes mixed in with CJK quotes *)
    let has_western =
      count_substring s "\xe2\x80\x9c" > 0
      || count_substring s "\xe2\x80\x9d" > 0
    in
    if (has_cjk_corner || has_cjk_white) && has_western then
      Some
        (mk_result ~id:"ZH-002" ~severity:Info
           ~message:{|ZH‑Hant: quotes must be 「…」 or 『…』 consistently|} ~count:1)
    else None
  in
  { id = "ZH-002"; run; languages = [ "zh" ] }

(* VERB-014: Code block inside caption *)
let r_verb_014 : rule =
  let run s =
    (* Detect \begin{lstlisting} or \begin{verbatim} or \verb inside \caption *)
    let cnt = ref 0 in
    let len = String.length s in
    (* Find \caption{ and check for code blocks within *)
    let cap = "\\caption{" in
    let cap_len = String.length cap in
    let i = ref 0 in
    while !i < len - cap_len do
      if try String.sub s !i cap_len = cap with Invalid_argument _ -> false
      then (
        (* Find matching close brace, accounting for nesting *)
        let depth = ref 1 in
        let j = ref (!i + cap_len) in
        let found_code = ref false in
        while !j < len && !depth > 0 do
          if s.[!j] = '{' then incr depth else if s.[!j] = '}' then decr depth;
          (* Check for code block markers *)
          if
            !j + 17 < len
            &&
            try String.sub s !j 17 = "\\begin{lstlisting"
            with Invalid_argument _ -> false
          then found_code := true;
          if
            !j + 16 < len
            &&
            try String.sub s !j 16 = "\\begin{verbatim}"
            with Invalid_argument _ -> false
          then found_code := true;
          if
            !j + 5 < len
            &&
            try String.sub s !j 5 = "\\verb" with Invalid_argument _ -> false
          then found_code := true;
          incr j
        done;
        if !found_code then incr cnt;
        i := !j)
      else i := !i + 1
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"VERB-014" ~severity:Warning
           ~message:{|Code block inside caption|} ~count:!cnt)
    else None
  in
  { id = "VERB-014"; run; languages = [] }

(* MATH-064: Use of \eqalign — obsolete *)
let r_math_064 : rule =
  let msg = {esc|Use of \eqalign – obsolete|esc} in
  let run s =
    let cnt = count_substring s "\\eqalign" in
    if cnt > 0 then (
      (* Bucket-C CANDIDATE (best-effort bounded): convert `\eqalign{...}` into
         an `align` environment by brace-matching the body. We skip whitespace
         after `\eqalign` to its opening `{`, brace-match forward (respecting
         escaped braces) to the closing `}`, then rewrite `\eqalign{` →
         `\begin{align}` and the matching `}` → `\end{align}`. The align body
         still needs the author to convert `\cr` → `\\`, which is why this is a
         CANDIDATE and not an auto-applied fix. When the opening brace or its
         match cannot be located the candidate degrades to LABEL-ONLY (empty
         edits). vcu-exempt: the target is a math environment, so we filter with
         [candidates_drop_vcu_exempt] (NOT the full exempt set, which includes
         math and would drop every genuine in-math candidate). *)
      let needle = "\\eqalign" in
      let nlen = String.length needle in
      let n = String.length s in
      let label = {|Use the align environment instead of obsolete \eqalign|} in
      let is_escaped idx =
        let rec cnt_bs back acc =
          if back < 0 then acc
          else if s.[back] = '\\' then cnt_bs (back - 1) (acc + 1)
          else acc
        in
        cnt_bs (idx - 1) 0 land 1 = 1
      in
      let cands = ref [] in
      let i = ref 0 in
      while !i <= n - nlen do
        if String.sub s !i nlen = needle && not (is_escaped !i) then (
          let eq_start = !i in
          let eq_end = !i + nlen in
          (* skip inline whitespace to the opening brace of the body *)
          let bo = ref eq_end in
          while !bo < n && (s.[!bo] = ' ' || s.[!bo] = '\t') do
            incr bo
          done;
          if !bo < n && s.[!bo] = '{' && not (is_escaped !bo) then (
            (* brace-match forward for the closing '}' of the body *)
            let closer = ref (-1) in
            let depth = ref 0 in
            let k = ref (!bo + 1) in
            (try
               while !k < n do
                 (if not (is_escaped !k) then
                    match s.[!k] with
                    | '{' -> incr depth
                    | '}' ->
                        if !depth = 0 then (
                          closer := !k;
                          raise Exit)
                        else decr depth
                    | _ -> ());
                 incr k
               done
             with Exit -> ());
            if !closer >= 0 then
              cands :=
                {
                  c_edits =
                    [
                      Cst_edit.replace ~start_offset:eq_start
                        ~end_offset:(!bo + 1) "\\begin{align}";
                      Cst_edit.replace ~start_offset:!closer
                        ~end_offset:(!closer + 1) "\\end{align}";
                    ];
                  c_label = label;
                }
                :: !cands
            else cands := { c_edits = []; c_label = label } :: !cands)
          else cands := { c_edits = []; c_label = label } :: !cands;
          i := eq_end)
        else incr i
      done;
      let candidates = candidates_drop_vcu_exempt s (List.rev !cands) in
      if candidates = [] then
        Some
          (mk_result ~id:"MATH-064" ~severity:Warning ~message:msg ~count:cnt)
      else
        Some
          (mk_result_with_candidates ~id:"MATH-064" ~severity:Warning
             ~message:msg ~count:cnt ~candidates))
    else None
  in
  { id = "MATH-064"; run; languages = [] }

(* MATH-102: Legacy eqnarray (un-starred) environment present *)
let r_math_102 : rule =
  let msg = {|Legacy eqnarray (un‑starred) environment present|} in
  let run s =
    let cnt = count_substring s "\\begin{eqnarray}" in
    if cnt > 0 then (
      (* Bucket-C CANDIDATE: rename the `eqnarray` environment to `align` in
         both the \begin and its matching \end. `\begin{` is 7 bytes so the name
         starts at pos+7; `\end{` is 5 bytes so the name starts at epos+5;
         `eqnarray` is 8 bytes. vcu-exempt (the target is a math environment, so
         we must not use the full exempt set which includes math). *)
      let begin_tag = "\\begin{eqnarray}" in
      let end_tag = "\\end{eqnarray}" in
      let blen = String.length begin_tag in
      let elen = String.length end_tag in
      let n = String.length s in
      let cands = ref [] in
      let i = ref 0 in
      while !i <= n - blen do
        if String.sub s !i blen = begin_tag then (
          let begin_name_off = !i + 7 in
          let epos =
            let j = ref (!i + blen) in
            let found = ref (-1) in
            while !found < 0 && !j <= n - elen do
              if String.sub s !j elen = end_tag then found := !j else incr j
            done;
            !found
          in
          (if epos >= 0 then
             let end_name_off = epos + 5 in
             cands :=
               {
                 c_edits =
                   [
                     Cst_edit.replace ~start_offset:begin_name_off
                       ~end_offset:(begin_name_off + 8) "align";
                     Cst_edit.replace ~start_offset:end_name_off
                       ~end_offset:(end_name_off + 8) "align";
                   ];
                 c_label = "Use align instead of eqnarray";
               }
               :: !cands);
          i := !i + blen)
        else incr i
      done;
      let candidates = candidates_drop_vcu_exempt s (List.rev !cands) in
      if candidates = [] then
        Some
          (mk_result ~id:"MATH-102" ~severity:Warning ~message:msg ~count:cnt)
      else
        Some
          (mk_result_with_candidates ~id:"MATH-102" ~severity:Warning
             ~message:msg ~count:cnt ~candidates))
    else None
  in
  { id = "MATH-102"; run; languages = [] }

(* MATH-107: Mix of \le and \leqslant within same document.

   Tier 2 Stage 2 decision (V27_2 plan T2-Stage2): NOT migrated to
   [Ast_semantic_state.math_segments]. Despite living in the MATH family this
   rule is a whole-DOCUMENT substring-presence tally — it fires once (count=1)
   iff BOTH `\le` and `\leqslant` appear anywhere in the source — not a
   per-segment count. `\le`/`\leqslant` are only meaningful in math mode, but
   the rule's contract is document-level "did the author use two different
   spellings of ≤ in this file", so restricting the tally to math segments would
   (a) change no realistic outcome (these macros never appear outside math)
   while (b) risking a corpus differential for zero semantic gain. There is
   nothing env/segment-scoped to hang an AST node on: the answer is a single
   boolean pair over the entire byte string. Left on the substring tally by
   design. *)
let r_math_107 : rule =
  let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  (* Offsets of every BARE `\le` (the ≤ macro): `\le` NOT followed by a letter,
     so `\leq`, `\leqslant`, `\left`, ... are excluded. *)
  let bare_le_offsets s =
    let n = String.length s in
    Validators_l0_typo.find_all_non_overlapping s "\\le"
    |> List.filter (fun off -> off + 3 >= n || not (is_letter s.[off + 3]))
  in
  let leqslant_offsets s =
    Validators_l0_typo.find_all_non_overlapping s "\\leqslant"
  in
  let run s =
    let has_le =
      count_substring s "\\le " > 0 || count_substring s "\\le\\" > 0
    in
    let has_leqslant = count_substring s "\\leqslant" > 0 in
    if has_le && has_leqslant then
      let les = bare_le_offsets s in
      let leqs = leqslant_offsets s in
      let n = String.length s in
      (* Normalise to the document-majority spelling (ties -> the shorter
         \le). *)
      let candidates =
        if List.length les >= List.length leqs then
          (* convert each \leqslant -> \le (skip if a letter follows, which
             would glue into a different macro) *)
          List.filter_map
            (fun off ->
              if off + 9 < n && is_letter s.[off + 9] then None
              else
                Some
                  {
                    c_edits =
                      [
                        Cst_edit.replace ~start_offset:off ~end_offset:(off + 9)
                          "\\le";
                      ];
                    c_label =
                      {|Normalise ≤ spelling: \leqslant -> \le (document majority)|};
                  })
            leqs
        else
          (* convert each bare \le -> \leqslant *)
          List.map
            (fun off ->
              {
                c_edits =
                  [
                    Cst_edit.replace ~start_offset:off ~end_offset:(off + 3)
                      "\\leqslant";
                  ];
                c_label =
                  {|Normalise ≤ spelling: \le -> \leqslant (document majority)|};
              })
            les
      in
      let candidates = candidates_drop_vcu_exempt s candidates in
      if candidates = [] then
        Some
          (mk_result ~id:"MATH-107" ~severity:Info
             ~message:{|Mix of \le and \leqslant within same document|} ~count:1)
      else
        Some
          (mk_result_with_candidates ~id:"MATH-107" ~severity:Info
             ~message:{|Mix of \le and \leqslant within same document|} ~count:1
             ~candidates)
    else None
  in
  { id = "MATH-107"; run; languages = [] }

(* L3-008: Expl3 module lacks \ProvidesExplPackage *)
let r_l3_008 : rule =
  let run s =
    let has_expl3 = count_substring s "\\ExplSyntaxOn" > 0 in
    let has_provides = count_substring s "\\ProvidesExplPackage" > 0 in
    if has_expl3 && not has_provides then
      Some
        (mk_result ~id:"L3-008" ~severity:Warning
           ~message:{|Expl3 module lacks \ProvidesExplPackage|} ~count:1)
    else None
  in
  { id = "L3-008"; run; languages = [] }

(* L3-010: \ExplSyntaxOff missing at end of file *)
let r_l3_010 : rule =
  let run s =
    let has_on = count_substring s "\\ExplSyntaxOn" > 0 in
    let has_off = count_substring s "\\ExplSyntaxOff" > 0 in
    if has_on && not has_off then
      Some
        (mk_result ~id:"L3-010" ~severity:Info
           ~message:{|\ExplSyntaxOff missing at end of file|} ~count:1)
    else None
  in
  { id = "L3-010"; run; languages = [] }

(* REF-011: \autoref used without hyperref/cleveref loaded *)
let r_ref_011 : rule =
  let run s =
    (* OPEN-066: detect on the exempt-blanked view, insert at ORIGINAL
       offsets. *)
    let sx = blank_nonlive s in
    let has_autoref = count_substring sx "\\autoref" > 0 in
    let has_hyperref =
      count_substring s "\\usepackage{hyperref}" > 0
      || count_substring s "\\usepackage[" > 0
         && count_substring s "hyperref" > 0
    in
    let has_cleveref =
      count_substring s "\\usepackage{cleveref}" > 0
      || count_substring s "cleveref" > 0
    in
    if has_autoref && (not has_hyperref) && not has_cleveref then
      let count = count_substring sx "\\autoref" in
      let message = {|\autoref used without hyperref/cleveref loaded|} in
      (* Fix: insert \usepackage{hyperref} right after \documentclass. The
         detector only fires when NEITHER hyperref NOR cleveref is present, so
         there is no cleveref to conflict at that load position. After the
         insert count_substring s "\\usepackage{hyperref}" > 0 -> has_hyperref
         holds -> the rule cannot re-fire (idempotent + convergent). Offsets
         come from the ORIGINAL s (mk_usepackage_insert searches s), never a
         length-changing transform. Degrades to diagnose-only for fragments with
         no \documentclass (empty edit list -> plain mk_result). *)
      let fix = mk_usepackage_insert s "hyperref" in
      Some
        (if fix = [] then
           mk_result ~id:"REF-011" ~severity:Error ~message ~count
         else
           mk_result_with_fix ~id:"REF-011" ~severity:Error ~message ~count ~fix)
    else None
  in
  { id = "REF-011"; run; languages = [] }

(* TYPO-050: Inconsistent title-case capitalisation *)
let r_typo_050 : rule =
  (* Detect \section{} and \subsection{} with inconsistent capitalisation *)
  let re_sec =
    Re_compat.regexp
      {|\\section\*?\{[^}]+\}\|\\subsection\*?\{[^}]+\}\|\\chapter\*?\{[^}]+\}|}
  in
  let run s =
    let titles = ref [] in
    let start = ref 0 in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward re_sec s !start in
         let m = Re_compat.matched_string _mr s in
         titles := m :: !titles;
         start := Re_compat.match_end _mr
       done
     with Not_found -> ());
    if List.length !titles < 2 then None
    else
      (* Check if some are title-case and some are sentence-case *)
      let is_title_case t =
        (* Extract content between { and } *)
        let i = try String.index t '{' + 1 with Not_found -> 0 in
        let j = try String.rindex t '}' with Not_found -> String.length t in
        if j <= i then false
        else
          let content = String.sub t i (j - i) in
          let words = String.split_on_char ' ' content in
          let sig_words =
            List.filter
              (fun w ->
                String.length w > 3
                && w.[0] <> '\\'
                && w <> "and"
                && w <> "the"
                && w <> "for"
                && w <> "with")
              words
          in
          List.length sig_words > 0
          && List.for_all
               (fun w ->
                 let c = Char.code w.[0] in
                 c >= 65 && c <= 90)
               sig_words
      in
      let tc_count = List.length (List.filter is_title_case !titles) in
      let total = List.length !titles in
      let sc_count = total - tc_count in
      if tc_count > 0 && sc_count > 0 then
        Some
          (mk_result ~id:"TYPO-050" ~severity:Info
             ~message:{|Inconsistent title‑case capitalisation|} ~count:1)
      else None
  in
  { id = "TYPO-050"; run; languages = [] }

let rules_stragglers : rule list =
  [
    r_cy_001;
    r_de_006;
    r_nl_001;
    r_nl_002;
    r_pl_002;
    r_pt_001;
    r_ru_002;
    r_tr_001;
    r_zh_002;
    r_verb_014;
    r_math_064;
    r_math_102;
    r_math_107;
    (* r_l3_008 and r_l3_010 moved to Validators_l1_expl3 *)
    r_ref_011;
    r_typo_050;
  ]
