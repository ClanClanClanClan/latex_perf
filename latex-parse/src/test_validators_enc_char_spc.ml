(** Unit tests for ENC, CHAR, SPC, and TYPO-062 validator rules. *)

open Latex_parse_lib
open Test_helpers

let () =
  (* ══════════════════════════════════════════════════════════════════════ ENC
     rules
     ══════════════════════════════════════════════════════════════════════ *)

  (* ENC-007: Zero-width space U+200B *)
  run "ENC-007 fires on ZWS" (fun tag ->
      expect (fires "ENC-007" "hello\xe2\x80\x8bworld") (tag ^ ": should fire"));
  run "ENC-007 count=2" (fun tag ->
      expect
        (fires_with_count "ENC-007" "a\xe2\x80\x8bb\xe2\x80\x8bc" 2)
        (tag ^ ": count"));
  run "ENC-007 clean" (fun tag ->
      expect (does_not_fire "ENC-007" "hello world") (tag ^ ": clean"));

  (* ENC-012: C1 control characters U+0080-009F *)
  run "ENC-012 fires on C1" (fun tag ->
      (* U+0085 = NEXT LINE = \xC2\x85 *)
      expect (fires "ENC-012" "text\xc2\x85here") (tag ^ ": should fire"));
  run "ENC-012 fires U+0080" (fun tag ->
      expect (fires "ENC-012" "\xc2\x80") (tag ^ ": U+0080"));
  run "ENC-012 fires U+009F" (fun tag ->
      expect (fires "ENC-012" "\xc2\x9f") (tag ^ ": U+009F"));
  run "ENC-012 does not fire on U+00A0" (fun tag ->
      (* U+00A0 = NBSP = \xC2\xA0, outside the C1 range *)
      expect (does_not_fire "ENC-012" "text\xc2\xa0here") (tag ^ ": U+00A0"));
  run "ENC-012 clean" (fun tag ->
      expect (does_not_fire "ENC-012" "normal ascii text") (tag ^ ": clean"));

  (* ENC-017: Soft hyphen U+00AD *)
  run "ENC-017 fires" (fun tag ->
      expect (fires "ENC-017" "hyphen\xc2\xadated") (tag ^ ": should fire"));
  run "ENC-017 clean" (fun tag ->
      expect (does_not_fire "ENC-017" "no soft hyphens") (tag ^ ": clean"));

  (* ENC-020: Invisible formatting marks LRM/RLM *)
  run "ENC-020 fires on LRM" (fun tag ->
      (* U+200E = LRM = \xe2\x80\x8e *)
      expect (fires "ENC-020" "a\xe2\x80\x8eb") (tag ^ ": LRM"));
  run "ENC-020 fires on RLM" (fun tag ->
      (* U+200F = RLM = \xe2\x80\x8f *)
      expect (fires "ENC-020" "a\xe2\x80\x8fb") (tag ^ ": RLM"));
  run "ENC-020 clean" (fun tag ->
      expect (does_not_fire "ENC-020" "normal text") (tag ^ ": clean"));

  (* ENC-021: Word joiner U+2060 *)
  run "ENC-021 fires" (fun tag ->
      expect (fires "ENC-021" "join\xe2\x81\xa0ed") (tag ^ ": should fire"));
  run "ENC-021 clean" (fun tag ->
      expect (does_not_fire "ENC-021" "no word joiner") (tag ^ ": clean"));

  (* ENC-022: Interlinear annotation U+FFF9-FFFB *)
  run "ENC-022 fires on FFF9" (fun tag ->
      expect (fires "ENC-022" "x\xef\xbf\xb9y") (tag ^ ": U+FFF9"));
  run "ENC-022 fires on FFFA" (fun tag ->
      expect (fires "ENC-022" "x\xef\xbf\xbay") (tag ^ ": U+FFFA"));
  run "ENC-022 fires on FFFB" (fun tag ->
      expect (fires "ENC-022" "x\xef\xbf\xbby") (tag ^ ": U+FFFB"));
  run "ENC-022 clean" (fun tag ->
      expect (does_not_fire "ENC-022" "normal") (tag ^ ": clean"));

  (* ENC-023: Narrow no-break space U+202F *)
  run "ENC-023 fires" (fun tag ->
      expect (fires "ENC-023" "a\xe2\x80\xafb") (tag ^ ": should fire"));
  run "ENC-023 clean" (fun tag ->
      expect (does_not_fire "ENC-023" "plain text") (tag ^ ": clean"));

  (* ENC-024: Bidirectional embeddings U+202A-202E *)
  run "ENC-024 fires on LRE U+202A" (fun tag ->
      expect (fires "ENC-024" "\xe2\x80\xaa") (tag ^ ": U+202A"));
  run "ENC-024 fires on RLE U+202B" (fun tag ->
      expect (fires "ENC-024" "\xe2\x80\xab") (tag ^ ": U+202B"));
  run "ENC-024 fires on PDF U+202C" (fun tag ->
      expect (fires "ENC-024" "\xe2\x80\xac") (tag ^ ": U+202C"));
  run "ENC-024 fires on LRO U+202D" (fun tag ->
      expect (fires "ENC-024" "\xe2\x80\xad") (tag ^ ": U+202D"));
  run "ENC-024 fires on RLO U+202E" (fun tag ->
      expect (fires "ENC-024" "\xe2\x80\xae") (tag ^ ": U+202E"));
  run "ENC-024 count=2" (fun tag ->
      expect
        (fires_with_count "ENC-024" "a\xe2\x80\xaab\xe2\x80\xaec" 2)
        (tag ^ ": count"));
  run "ENC-024 clean" (fun tag ->
      expect (does_not_fire "ENC-024" "normal text") (tag ^ ": clean"));

  (* ══════════════════════════════════════════════════════════════════════ New
     ENC rules (batch 3)
     ══════════════════════════════════════════════════════════════════════ *)

  (* ENC-008: Private-use codepoint U+E000-F8FF *)
  run "ENC-008 fires on PUA char" (fun tag ->
      (* U+E000 = EE 80 80 *)
      expect (fires "ENC-008" "text\xee\x80\x80here") (tag ^ ": U+E000"));
  run "ENC-008 fires on higher PUA" (fun tag ->
      (* U+F000 = EF 80 80 *)
      expect (fires "ENC-008" "\xef\x80\x80") (tag ^ ": U+F000"));
  run "ENC-008 count=2" (fun tag ->
      expect
        (fires_with_count "ENC-008" "\xee\x80\x80\xee\x80\x81" 2)
        (tag ^ ": count=2"));
  run "ENC-008 clean" (fun tag ->
      expect (does_not_fire "ENC-008" "normal text") (tag ^ ": clean"));
  (* OPEN-059. Both branches used to advance on the LEAD BYTE alone, so latin-1
     text counted as private-use codepoints. Measured over all 2,961 corpus
     papers: 5 fires, of which FOUR were this false positive (2506.15641v1,
     2507.00531v1, 2507.06962v2, 2507.08692v1); CHAR-004, which always had the
     continuation guard, correctly abstained on all four. *)
  run "ENC-008 does not fire on latin-1 i-circumflex (0xEE)" (fun tag ->
      expect
        (does_not_fire "ENC-008" "d\xeener en ville")
        (tag ^ ": 0xEE lead byte without continuations"));
  run "ENC-008 does not fire on latin-1 i-diaeresis (0xEF)" (fun tag ->
      expect
        (does_not_fire "ENC-008" "na\xefve")
        (tag ^ ": 0xEF lead byte without continuations"));
  (* OPEN-065. CJK-010's [is_cjk_byte0] tested a UTF-8 LEAD byte only, so any
     latin-1 byte in 0xE4-0xE9 counted as an adjacent Han character. Measured
     over all 2,961 corpus papers: 38 papers fired before, 35 after — the three
     removed (2506.15641v1, 2507.00531v1, 2507.08692v1) are the SAME latin-1
     files that ENC-008's guard cleared, i.e. one set of documents was tripping
     several lead-byte scanners at once. Third instance of the shape after
     ENC-008 and the four language-detector scans. *)
  run "CJK-010 does not fire on latin-1 adjacent to punctuation" (fun tag ->
      expect
        (does_not_fire "CJK-010" "\\bibitem{t} Th\xe4le, C.: tessellations")
        (tag ^ ": 0xE4 lead byte without continuations"));
  run "CJK-010 still fires next to a real Han character" (fun tag ->
      expect
        (fires "CJK-010" "\xe9\x9a\x8f\xe6\x9c\xba, Science Press")
        (tag ^ ": genuine CJK adjacency"));

  run "ENC-008 still fires when the continuations are valid" (fun tag ->
      expect
        (fires "ENC-008" "d\xeener \xee\x80\x80 na\xefve")
        (tag ^ ": a real U+E000 among latin-1 noise"));

  (* ENC-009: Unpaired surrogate code unit U+D800-DFFF *)
  run "ENC-009 fires on surrogate" (fun tag ->
      (* U+D800 = ED A0 80 (invalid in UTF-8) *)
      expect (fires "ENC-009" "text\xed\xa0\x80here") (tag ^ ": U+D800"));
  run "ENC-009 fires on high surrogate" (fun tag ->
      (* U+DFFF = ED BF BF *)
      expect (fires "ENC-009" "\xed\xbf\xbf") (tag ^ ": U+DFFF"));
  run "ENC-009 clean" (fun tag ->
      expect (does_not_fire "ENC-009" "normal text") (tag ^ ": clean"));
  run "ENC-009 clean on valid 3-byte" (fun tag ->
      (* U+E000 = EE 80 80 — this is PUA, not surrogate *)
      expect (does_not_fire "ENC-009" "\xee\x80\x80") (tag ^ ": not surrogate"));

  (* ENC-016: Fullwidth digits U+FF10-FF19 *)
  run "ENC-016 fires on fullwidth 0" (fun tag ->
      (* U+FF10 = EF BC 90 *)
      expect (fires "ENC-016" "text\xef\xbc\x90here") (tag ^ ": fullwidth 0"));
  run "ENC-016 fires on fullwidth 9" (fun tag ->
      (* U+FF19 = EF BC 99 *)
      expect (fires "ENC-016" "\xef\xbc\x99") (tag ^ ": fullwidth 9"));
  run "ENC-016 count=2" (fun tag ->
      expect
        (fires_with_count "ENC-016" "\xef\xbc\x90\xef\xbc\x91" 2)
        (tag ^ ": count=2"));
  run "ENC-016 clean" (fun tag ->
      expect (does_not_fire "ENC-016" "12345") (tag ^ ": ASCII digits ok"));

  (* ══════════════════════════════════════════════════════════════════════ CHAR
     rules
     ══════════════════════════════════════════════════════════════════════ *)

  (* CHAR-005: Control characters U+0000-001F present *)
  run "CHAR-005 fires on NUL" (fun tag ->
      expect (fires "CHAR-005" "text\x00here") (tag ^ ": NUL"));
  run "CHAR-005 fires on STX" (fun tag ->
      expect (fires "CHAR-005" "text\x02here") (tag ^ ": STX"));
  run "CHAR-005 fires on ESC" (fun tag ->
      expect (fires "CHAR-005" "text\x1bhere") (tag ^ ": ESC"));
  run "CHAR-005 count=2" (fun tag ->
      expect (fires_with_count "CHAR-005" "\x01\x02" 2) (tag ^ ": count=2"));
  run "CHAR-005 does not fire on TAB/LF/CR" (fun tag ->
      expect
        (does_not_fire "CHAR-005" "text\t\n\rhere")
        (tag ^ ": TAB/LF/CR excluded"));
  run "CHAR-005 does not fire on bell/BS/FF (own rules)" (fun tag ->
      expect
        (does_not_fire "CHAR-005" "\x07\x08\x0c")
        (tag ^ ": handled by CHAR-006/007/008"));
  run "CHAR-005 clean" (fun tag ->
      expect (does_not_fire "CHAR-005" "normal text") (tag ^ ": clean"));

  (* CHAR-016: CJK fullwidth punctuation *)
  run "CHAR-016 fires on ideographic comma" (fun tag ->
      (* U+3001 = E3 80 81 *)
      expect (fires "CHAR-016" "text\xe3\x80\x81here") (tag ^ ": U+3001"));
  run "CHAR-016 fires on fullwidth comma" (fun tag ->
      (* U+FF0C = EF BC 8C *)
      expect (fires "CHAR-016" "\xef\xbc\x8c") (tag ^ ": U+FF0C"));
  run "CHAR-016 count=2" (fun tag ->
      expect
        (fires_with_count "CHAR-016" "\xe3\x80\x81\xe3\x80\x82" 2)
        (tag ^ ": count=2"));
  run "CHAR-016 clean" (fun tag ->
      expect (does_not_fire "CHAR-016" "text, here.") (tag ^ ": ASCII punct"));

  (* CHAR-019: Unicode minus U+2212 in text mode *)
  run "CHAR-019 fires on minus" (fun tag ->
      (* U+2212 = E2 88 92 *)
      expect (fires "CHAR-019" "5\xe2\x88\x923 in text") (tag ^ ": U+2212"));
  run "CHAR-019 does not fire in math" (fun tag ->
      expect
        (does_not_fire "CHAR-019" "$5\xe2\x88\x923$")
        (tag ^ ": math stripped"));
  run "CHAR-019 count=2" (fun tag ->
      expect
        (fires_with_count "CHAR-019" "\xe2\x88\x92a and \xe2\x88\x92b" 2)
        (tag ^ ": count=2"));
  run "CHAR-019 clean" (fun tag ->
      expect (does_not_fire "CHAR-019" "5-3 normal") (tag ^ ": ASCII minus"));

  (* CHAR-020: Sharp S in uppercase context *)
  run "CHAR-020 fires on uppercase context" (fun tag ->
      (* U+00DF = C3 9F, preceded by uppercase A *)
      expect (fires "CHAR-020" "STRASSE\xc3\x9fE") (tag ^ ": uppercase context"));
  run "CHAR-020 does not fire in lowercase context" (fun tag ->
      expect (does_not_fire "CHAR-020" "stra\xc3\x9fe") (tag ^ ": lowercase ok"));
  run "CHAR-020 clean" (fun tag ->
      expect (does_not_fire "CHAR-020" "normal text") (tag ^ ": no sharp S"));

  (* CHAR-006: Backspace U+0008 *)
  run "CHAR-006 fires" (fun tag ->
      expect (fires "CHAR-006" "ab\x08c") (tag ^ ": should fire"));
  run "CHAR-006 count=3" (fun tag ->
      expect (fires_with_count "CHAR-006" "\x08\x08\x08" 3) (tag ^ ": count"));
  run "CHAR-006 clean" (fun tag ->
      expect (does_not_fire "CHAR-006" "no backspace") (tag ^ ": clean"));

  (* CHAR-007: Bell/alert U+0007 *)
  run "CHAR-007 fires" (fun tag ->
      expect (fires "CHAR-007" "bell\x07here") (tag ^ ": should fire"));
  run "CHAR-007 clean" (fun tag ->
      expect (does_not_fire "CHAR-007" "silence") (tag ^ ": clean"));

  (* CHAR-008: Form feed U+000C *)
  run "CHAR-008 fires" (fun tag ->
      expect (fires "CHAR-008" "page\x0cbreak") (tag ^ ": should fire"));
  run "CHAR-008 clean" (fun tag ->
      expect (does_not_fire "CHAR-008" "no form feed") (tag ^ ": clean"));

  (* CHAR-009: Delete U+007F *)
  run "CHAR-009 fires" (fun tag ->
      expect (fires "CHAR-009" "del\x7fete") (tag ^ ": should fire"));
  run "CHAR-009 clean" (fun tag ->
      expect (does_not_fire "CHAR-009" "normal text") (tag ^ ": clean"));

  (* CHAR-013: Bidirectional isolate chars U+2066-2069 *)
  run "CHAR-013 fires on LRI U+2066" (fun tag ->
      expect (fires "CHAR-013" "\xe2\x81\xa6") (tag ^ ": U+2066"));
  run "CHAR-013 fires on RLI U+2067" (fun tag ->
      expect (fires "CHAR-013" "\xe2\x81\xa7") (tag ^ ": U+2067"));
  run "CHAR-013 fires on FSI U+2068" (fun tag ->
      expect (fires "CHAR-013" "\xe2\x81\xa8") (tag ^ ": U+2068"));
  run "CHAR-013 fires on PDI U+2069" (fun tag ->
      expect (fires "CHAR-013" "\xe2\x81\xa9") (tag ^ ": U+2069"));
  run "CHAR-013 clean" (fun tag ->
      expect (does_not_fire "CHAR-013" "normal text") (tag ^ ": clean"));

  (* CHAR-014: Unicode replacement character U+FFFD *)
  run "CHAR-014 fires" (fun tag ->
      expect (fires "CHAR-014" "bad\xef\xbf\xbdbyte") (tag ^ ": should fire"));
  run "CHAR-014 count=2" (fun tag ->
      expect
        (fires_with_count "CHAR-014" "\xef\xbf\xbd\xef\xbf\xbd" 2)
        (tag ^ ": count"));
  run "CHAR-014 clean" (fun tag ->
      expect (does_not_fire "CHAR-014" "normal text") (tag ^ ": clean"));

  (* CHAR-021: Stray BOM U+FEFF inside paragraph *)
  run "CHAR-021 fires on interior BOM" (fun tag ->
      expect (fires "CHAR-021" "text\xef\xbb\xbfmore") (tag ^ ": should fire"));
  run "CHAR-021 allows BOM at start" (fun tag ->
      (* A single BOM at the very start is legitimate *)
      expect
        (does_not_fire "CHAR-021" "\xef\xbb\xbflegitimate start")
        (tag ^ ": start BOM ok"));
  run "CHAR-021 fires on second BOM even with start BOM" (fun tag ->
      expect
        (fires "CHAR-021" "\xef\xbb\xbfstart\xef\xbb\xbfmiddle")
        (tag ^ ": second BOM fires"));
  run "CHAR-021 clean" (fun tag ->
      expect (does_not_fire "CHAR-021" "no BOM at all") (tag ^ ": clean"));

  (* ══════════════════════════════════════════════════════════════════════ SPC
     rules
     ══════════════════════════════════════════════════════════════════════ *)

  (* SPC-001: Line longer than 120 characters *)
  run "SPC-001 fires on long line" (fun tag ->
      let long = String.make 121 'x' in
      expect (fires "SPC-001" long) (tag ^ ": 121 chars"));
  run "SPC-001 ok at 120" (fun tag ->
      let exact = String.make 120 'x' in
      expect (does_not_fire "SPC-001" exact) (tag ^ ": 120 ok"));
  run "SPC-001 multiline counts" (fun tag ->
      let input =
        "short\n" ^ String.make 130 'a' ^ "\nshort\n" ^ String.make 200 'b'
      in
      expect (fires_with_count "SPC-001" input 2) (tag ^ ": 2 long lines"));

  (* SPC-002: Whitespace-only line *)
  run "SPC-002 fires on space line" (fun tag ->
      expect (fires "SPC-002" "text\n   \nmore") (tag ^ ": spaces"));
  run "SPC-002 fires on tab line" (fun tag ->
      expect (fires "SPC-002" "text\n\t\nmore") (tag ^ ": tab"));
  run "SPC-002 does not fire on empty line" (fun tag ->
      expect (does_not_fire "SPC-002" "text\n\nmore") (tag ^ ": empty line ok"));
  run "SPC-002 clean" (fun tag ->
      expect (does_not_fire "SPC-002" "all content\nhere") (tag ^ ": clean"));

  (* SPC-003: Mixed tab/space indent *)
  run "SPC-003 fires" (fun tag ->
      expect (fires "SPC-003" "\t code") (tag ^ ": tab then space"));
  run "SPC-003 fires reverse" (fun tag ->
      expect (fires "SPC-003" " \tcode") (tag ^ ": space then tab"));
  run "SPC-003 clean tabs only" (fun tag ->
      expect (does_not_fire "SPC-003" "\t\tcode") (tag ^ ": tabs only"));
  run "SPC-003 clean spaces only" (fun tag ->
      expect (does_not_fire "SPC-003" "    code") (tag ^ ": spaces only"));

  (* SPC-004: Bare CR without LF *)
  run "SPC-004 fires on bare CR" (fun tag ->
      expect (fires "SPC-004" "line1\rline2") (tag ^ ": bare CR"));
  run "SPC-004 ok with CRLF" (fun tag ->
      expect (does_not_fire "SPC-004" "line1\r\nline2") (tag ^ ": CRLF ok"));
  run "SPC-004 clean" (fun tag ->
      expect (does_not_fire "SPC-004" "line1\nline2") (tag ^ ": LF only"));

  (* SPC-005: Trailing tab at end of line *)
  run "SPC-005 fires" (fun tag ->
      expect (fires "SPC-005" "text\t\nmore") (tag ^ ": trailing tab"));
  run "SPC-005 fires at EOF" (fun tag ->
      expect (fires "SPC-005" "text\t") (tag ^ ": trailing tab at EOF"));
  run "SPC-005 clean" (fun tag ->
      expect (does_not_fire "SPC-005" "text\nmore") (tag ^ ": clean"));

  (* SPC-006: Indentation mixes spaces and tabs (specifically tab then space) *)
  run "SPC-006 fires on tab-then-space" (fun tag ->
      expect (fires "SPC-006" "\t code") (tag ^ ": tab then space"));
  run "SPC-006 clean on space-then-tab" (fun tag ->
      (* SPC-006 specifically detects space AFTER tab, not space BEFORE tab *)
      expect
        (does_not_fire "SPC-006" "  \tcode")
        (tag ^ ": space-tab ok for 006"));

  (* SPC-012: BOM not at file start *)
  run "SPC-012 fires on interior BOM" (fun tag ->
      expect (fires "SPC-012" "text\xef\xbb\xbfmore") (tag ^ ": interior BOM"));
  run "SPC-012 ok at start" (fun tag ->
      expect
        (does_not_fire "SPC-012" "\xef\xbb\xbffile start")
        (tag ^ ": start BOM ok"));
  run "SPC-012 fires on extra BOM after start" (fun tag ->
      expect
        (fires "SPC-012" "\xef\xbb\xbfstart\xef\xbb\xbfextra")
        (tag ^ ": extra fires"));

  (* SPC-024: Leading spaces on blank line *)
  run "SPC-024 fires" (fun tag ->
      expect (fires "SPC-024" "text\n   \nmore") (tag ^ ": spaces on blank"));
  run "SPC-024 clean" (fun tag ->
      expect (does_not_fire "SPC-024" "text\n\nmore") (tag ^ ": empty line ok"));

  (* SPC-028: Multiple consecutive ~~ (non-breaking spaces) *)
  run "SPC-028 fires" (fun tag ->
      expect (fires "SPC-028" "use~~here") (tag ^ ": double tilde"));
  run "SPC-028 fires triple" (fun tag ->
      expect (fires "SPC-028" "use~~~here") (tag ^ ": triple tilde"));
  run "SPC-028 clean single" (fun tag ->
      expect (does_not_fire "SPC-028" "use~single") (tag ^ ": single ok"));

  (* ══════════════════════════════════════════════════════════════════════
     TYPO-062: Literal backslash in text
     ══════════════════════════════════════════════════════════════════════ *)
  run "TYPO-062 fires on \\\\ in text" (fun tag ->
      expect (fires "TYPO-062" "text \\\\ more") (tag ^ ": should fire"));
  run "TYPO-062 does not fire on \\\\[ at line start" (fun tag ->
      (* \\[2pt] is a linebreak with optional arg; the \\ before [ should not
         fire. However, strip_math_segments sees \[ as display math. So we test
         the pattern in isolation: backslash-backslash-bracket at end. *)
      expect
        (does_not_fire "TYPO-062" "end of line\\\\[2pt]")
        (tag ^ ": \\\\[ ok"));
  run "TYPO-062 does not fire on \\\\*" (fun tag ->
      expect (does_not_fire "TYPO-062" "end of line\\\\*") (tag ^ ": \\\\* ok"));
  run "TYPO-062 does not fire in math" (fun tag ->
      expect
        (does_not_fire "TYPO-062" "$a \\\\ b$")
        (tag ^ ": math mode excluded"));
  run "TYPO-062 clean" (fun tag ->
      expect (does_not_fire "TYPO-062" "no backslashes here") (tag ^ ": clean"));

  (* ══════════════════════════════════════════════════════════════════════
     Additional count verification and edge case tests
     ══════════════════════════════════════════════════════════════════════ *)

  (* ENC-007: count verification *)
  run "ENC-007 count=3" (fun tag ->
      expect
        (fires_with_count "ENC-007" "\xe2\x80\x8b\xe2\x80\x8b\xe2\x80\x8b" 3)
        (tag ^ ": three ZWS"));

  (* ENC-017: count for multiple soft hyphens *)
  run "ENC-017 count=2" (fun tag ->
      expect
        (fires_with_count "ENC-017" "hy\xc2\xadphen\xc2\xadated" 2)
        (tag ^ ": count=2"));

  (* ENC-021: count for multiple word joiners *)
  run "ENC-021 count=2" (fun tag ->
      expect
        (fires_with_count "ENC-021" "\xe2\x81\xa0a\xe2\x81\xa0b" 2)
        (tag ^ ": count=2"));

  (* CHAR-006: boundary — only backspace, not other control chars *)
  run "CHAR-006 does not fire on tab" (fun tag ->
      expect
        (does_not_fire "CHAR-006" "text\there")
        (tag ^ ": tab is not backspace"));

  (* CHAR-007: boundary — bell only *)
  run "CHAR-007 count=2" (fun tag ->
      expect (fires_with_count "CHAR-007" "\x07\x07" 2) (tag ^ ": count=2"));

  (* CHAR-009: boundary — only DEL, not other high ASCII *)
  run "CHAR-009 count=2" (fun tag ->
      expect (fires_with_count "CHAR-009" "\x7f\x7f" 2) (tag ^ ": count=2"));

  (* CHAR-021: BOM at very start = ok, anywhere else = fires *)
  run "CHAR-021 count for 2 interior BOMs" (fun tag ->
      expect
        (fires_with_count "CHAR-021"
           "\xef\xbb\xbfstart\xef\xbb\xbfmid\xef\xbb\xbfend" 2)
        (tag ^ ": 2 interior BOMs"));

  (* SPC-001: very long line with multiple normal lines *)
  run "SPC-001 count=1 for one long line" (fun tag ->
      let input = "short\n" ^ String.make 130 'x' ^ "\nshort" in
      expect (fires_with_count "SPC-001" input 1) (tag ^ ": count=1"));

  (* SPC-002: count verification *)
  run "SPC-002 count=2 for two ws lines" (fun tag ->
      expect
        (fires_with_count "SPC-002" "text\n   \nmore\n  \t  \nend" 2)
        (tag ^ ": count=2"));

  (* SPC-003: boundary — tab only indent should NOT fire *)
  run "SPC-003 does not fire on pure tab indent" (fun tag ->
      expect (does_not_fire "SPC-003" "\t\tcode") (tag ^ ": pure tabs ok"));

  (* SPC-004: count for multiple bare CRs *)
  run "SPC-004 count=2" (fun tag ->
      expect (fires_with_count "SPC-004" "a\rb\rc" 2) (tag ^ ": count=2"));

  (* SPC-005: count for multiple trailing tab lines *)
  run "SPC-005 count=2" (fun tag ->
      expect (fires_with_count "SPC-005" "a\t\nb\t\nc" 2) (tag ^ ": count=2"));

  (* SPC-012: count for multiple interior BOMs *)
  run "SPC-012 count for 2 interior BOMs" (fun tag ->
      expect
        (fires_with_count "SPC-012"
           "\xef\xbb\xbfstart\xef\xbb\xbfmid\xef\xbb\xbfend" 2)
        (tag ^ ": count=2"));

  (* v27.0.46: SPC-012's fix emission was retracted as redundant with ENC-002.
     The diagnostic still fires (count-only), but the auto-fix is owned
     exclusively by ENC-002. Test now asserts (a) SPC-012 emits no fix edits,
     and (b) ENC-002 still emits the canonical interior-BOM-delete fix that
     preserves any leading BOM. *)
  run "v27.0.46: SPC-012 no longer emits fix; ENC-002 owns it" (fun tag ->
      let src = "\xef\xbb\xbfstart\xef\xbb\xbfmid" in
      let spc_edits = fix_edits "SPC-012" src in
      let enc_edits = fix_edits "ENC-002" src in
      let applied =
        match enc_edits with
        | [ edit ] -> Cst_edit.apply_single src edit
        | _ -> ""
      in
      expect
        (List.length spc_edits = 0
        && List.length enc_edits = 1
        && applied = "\xef\xbb\xbfstartmid")
        (tag ^ ": SPC-012 no fix; ENC-002 fix preserves leading BOM"));

  (* v26.3 §3 item E (deferred batch): ENC-002 fix mirrors SPC-012; test
     multi-interior-BOM apply with apply_all. *)
  run "ENC-002 fix deletes every interior BOM" (fun tag ->
      let src = "\xef\xbb\xbfa\xef\xbb\xbfb\xef\xbb\xbfc" in
      let edits = fix_edits "ENC-002" src in
      let applied =
        match Cst_edit.apply_all src edits with Ok out -> out | Error _ -> ""
      in
      expect
        (List.length edits = 2 && applied = "\xef\xbb\xbfabc")
        (tag ^ ": 2 interior BOMs gone, leading kept"));

  (* SPC-028: count for ~~~ (3 tildes = 2 occurrences of ~~) *)
  run "SPC-028 count for ~~~" (fun tag ->
      expect
        (fires_with_count "SPC-028" "use~~~here" 2)
        (tag ^ ": triple tilde count=2"));

  (* ══════════════════════════════════════════════════════════════════════ Edge
     cases
     ══════════════════════════════════════════════════════════════════════ *)

  (* Empty input triggers nothing *)
  run "empty input" (fun tag ->
      let results = Validators.run_all "" in
      let enc_char_spc =
        List.filter
          (fun (r : Validators.result) ->
            let id = r.id in
            (String.length id >= 4 && String.sub id 0 4 = "ENC-")
            || (String.length id >= 5 && String.sub id 0 5 = "CHAR-")
            || (String.length id >= 4 && String.sub id 0 4 = "SPC-")
            || id = "TYPO-062")
          results
      in
      expect (enc_char_spc = []) (tag ^ ": no ENC/CHAR/SPC on empty"));

  (* Clean LaTeX triggers no ENC/CHAR/SPC rules *)
  run "clean LaTeX" (fun tag ->
      let src =
        "\\documentclass{article}\n\
         \\begin{document}\n\
         Hello, world!\n\
         \\end{document}\n"
      in
      let results = Validators.run_all src in
      let enc_char_spc =
        List.filter
          (fun (r : Validators.result) ->
            let id = r.id in
            (String.length id >= 4 && String.sub id 0 4 = "ENC-")
            || (String.length id >= 5 && String.sub id 0 5 = "CHAR-")
            || (String.length id >= 4 && String.sub id 0 4 = "SPC-"))
          results
      in
      expect (enc_char_spc = []) (tag ^ ": clean LaTeX"));

  (* ══════════════════════════════════════════════════════════════════════ New
     ENC rules (batch 4)
     ══════════════════════════════════════════════════════════════════════ *)

  (* ENC-005: Invalid UTF-8 continuation byte *)
  run "ENC-005 fires on orphan continuation byte" (fun tag ->
      expect (fires "ENC-005" "text\x80more") (tag ^ ": orphan 0x80"));
  run "ENC-005 fires on truncated 2-byte" (fun tag ->
      expect (fires "ENC-005" "text\xc3") (tag ^ ": truncated 2-byte"));
  run "ENC-005 fires on bad continuation" (fun tag ->
      expect (fires "ENC-005" "text\xc3\x00more") (tag ^ ": bad continuation"));
  run "ENC-005 clean valid UTF-8" (fun tag ->
      expect (does_not_fire "ENC-005" "caf\xc3\xa9") (tag ^ ": valid 2-byte"));

  (* ENC-006: Overlong UTF-8 encoding sequence *)
  run "ENC-006 fires on overlong 2-byte" (fun tag ->
      (* C0 80 = overlong NUL *)
      expect (fires "ENC-006" "text\xc0\x80more") (tag ^ ": C0 80 overlong"));
  run "ENC-006 fires on C1 encoding" (fun tag ->
      expect (fires "ENC-006" "\xc1\x80") (tag ^ ": C1 xx overlong"));
  run "ENC-006 fires on 3-byte overlong" (fun tag ->
      (* E0 80 80 = overlong for U+0000 *)
      expect (fires "ENC-006" "\xe0\x80\x80") (tag ^ ": 3-byte overlong"));
  run "ENC-006 clean" (fun tag ->
      expect (does_not_fire "ENC-006" "normal ASCII text") (tag ^ ": ASCII ok"));

  (* ENC-018: Non-breaking hyphen U+2011 *)
  run "ENC-018 fires on nb-hyphen in text" (fun tag ->
      expect (fires "ENC-018" "well\xe2\x80\x91known") (tag ^ ": U+2011 in text"));
  run "ENC-018 count=2" (fun tag ->
      expect
        (fires_with_count "ENC-018" "a\xe2\x80\x91b c\xe2\x80\x91d" 2)
        (tag ^ ": count=2"));
  run "ENC-018 clean" (fun tag ->
      expect
        (does_not_fire "ENC-018" "normal-hyphen")
        (tag ^ ": ASCII hyphen ok"));

  (* ENC-019: Duplicate combining accents *)
  run "ENC-019 fires on double acute" (fun tag ->
      (* e + combining acute + combining acute = e\xCC\x81\xCC\x81 *)
      expect (fires "ENC-019" "e\xcc\x81\xcc\x81") (tag ^ ": double acute"));
  run "ENC-019 clean single accent" (fun tag ->
      expect (does_not_fire "ENC-019" "e\xcc\x81") (tag ^ ": single accent ok"));
  run "ENC-019 clean different accents" (fun tag ->
      (* e + acute + grave = different, should not fire *)
      expect
        (does_not_fire "ENC-019" "e\xcc\x81\xcc\x80")
        (tag ^ ": different accents ok"));

  (* ENC-019 fix (v27.1.13 ENC019-DUPACCENT anchor): delete the DUPLICATE
     combining mark, keep the first. Whole 2-byte UTF-8 sequence removed. *)
  run "ENC-019 fix deletes duplicate acute, keeps one" (fun tag ->
      (* e + acute + acute -> e + acute *)
      let src = "e\xcc\x81\xcc\x81" in
      let applied = apply_fix "ENC-019" src in
      expect (applied = "e\xcc\x81") (tag ^ ": one acute survives"));
  run "ENC-019 fix count preserved on double acute" (fun tag ->
      expect
        (fires_with_count "ENC-019" "e\xcc\x81\xcc\x81" 1)
        (tag ^ ": count=1 unchanged by fix-set"));
  run "ENC-019 fix on triple acute keeps single mark" (fun tag ->
      (* e + acute + acute + acute: fix deletes every duplicate mark, leaving
         exactly one acute. (Duplicate edits from the detector's combining-lead
         rescan are collapsed by dedup_identical / disjoint apply.) *)
      let src = "e\xcc\x81\xcc\x81\xcc\x81" in
      let applied = apply_fix "ENC-019" src in
      expect (applied = "e\xcc\x81") (tag ^ ": triple collapses to single acute"));
  run "ENC-019 fix idempotent/convergent (2nd pass no-op)" (fun tag ->
      (* adversarial: letter-adjacent base 'a' + duplicate acute + letter 'b' *)
      let src = "a\xcc\x81\xcc\x81b" in
      let pass1 = apply_fix "ENC-019" src in
      let pass2 = apply_fix "ENC-019" pass1 in
      expect
        (pass1 = "a\xcc\x81b" && pass2 = pass1 && does_not_fire "ENC-019" pass1)
        (tag ^ ": converges, detector cannot re-fire"));
  run "ENC-019 fix on 2-byte base (a-grave + dup tilde)" (fun tag ->
      (* U+00E0 (C3 A0) base + combining tilde CC 83 twice -> keep one *)
      let src = "\xc3\xa0\xcc\x83\xcc\x83x" in
      let applied = apply_fix "ENC-019" src in
      expect (applied = "\xc3\xa0\xcc\x83x") (tag ^ ": 2-byte base handled"));

  (* ══════════════════════════════════════════════════════════════════════ New
     CHAR rules (batch 4)
     ══════════════════════════════════════════════════════════════════════ *)

  (* CHAR-010: Right-to-left mark U+200F *)
  run "CHAR-010 fires on RTL mark" (fun tag ->
      expect (fires "CHAR-010" "text\xe2\x80\x8fmore") (tag ^ ": U+200F"));
  run "CHAR-010 count=2" (fun tag ->
      expect
        (fires_with_count "CHAR-010" "\xe2\x80\x8f and \xe2\x80\x8f" 2)
        (tag ^ ": count=2"));
  run "CHAR-010 clean" (fun tag ->
      expect (does_not_fire "CHAR-010" "normal text") (tag ^ ": no RTL mark"));

  (* CHAR-011: Left-to-right mark U+200E *)
  run "CHAR-011 fires on LTR mark" (fun tag ->
      expect (fires "CHAR-011" "text\xe2\x80\x8emore") (tag ^ ": U+200E"));
  run "CHAR-011 clean" (fun tag ->
      expect (does_not_fire "CHAR-011" "normal text") (tag ^ ": no LTR mark"));

  (* CHAR-012: Zero-width joiner U+200D *)
  run "CHAR-012 fires on ZWJ" (fun tag ->
      expect (fires "CHAR-012" "text\xe2\x80\x8dmore") (tag ^ ": U+200D"));
  run "CHAR-012 count=2" (fun tag ->
      expect
        (fires_with_count "CHAR-012" "\xe2\x80\x8d \xe2\x80\x8d" 2)
        (tag ^ ": count=2"));
  run "CHAR-012 clean" (fun tag ->
      expect (does_not_fire "CHAR-012" "normal text") (tag ^ ": no ZWJ"));

  (* precondition_of_rule_id dispatches correctly *)
  run "layer dispatch ENC" (fun tag ->
      expect
        (Validators.precondition_of_rule_id "ENC-007" = L0)
        (tag ^ ": ENC -> L0"));
  run "layer dispatch CHAR" (fun tag ->
      expect
        (Validators.precondition_of_rule_id "CHAR-006" = L0)
        (tag ^ ": CHAR -> L0"));
  run "layer dispatch SPC" (fun tag ->
      expect
        (Validators.precondition_of_rule_id "SPC-001" = L0)
        (tag ^ ": SPC -> L0"))

(* ══════════════════════════════════════════════════════════════════════
   2026-11-27 belt work, design utf8: ENC-001/005/006/009 share one decoder
   (Utf8_wf) and PARTITION its findings; ENC-003/004 count only bytes inside
   ill-formed units. Design feff (reconciliation R2): ENC-002 Warning, SPC-012
   and CHAR-021 Info, all three still firing.
   ══════════════════════════════════════════════════════════════════════ *)
let () =
  let four = [ "ENC-001"; "ENC-005"; "ENC-006"; "ENC-009" ] in
  let fired_four src =
    List.filter_map
      (fun (r : Validators.result) ->
        if List.mem r.id four then Some (r.id, r.count) else None)
      (Validators.run_all src)
  in
  (* 4. Each ill-formed single-unit row: exactly one of the four fires, with
     count 1, and it is the mapped id. *)
  List.iter
    (fun (src, id) ->
      run
        ("partition " ^ String.escaped src)
        (fun tag ->
          let got = fired_four src in
          expect
            (got = [ (id, 1) ])
            (Printf.sprintf "%s: want [%s:1], got [%s]" tag id
               (String.concat "; "
                  (List.map (fun (i, c) -> Printf.sprintf "%s:%d" i c) got)))))
    [
      ("\x80", "ENC-005");
      ("\xbf", "ENC-005");
      ("\xc0", "ENC-001");
      ("\xc0\x41", "ENC-001");
      ("\xc0\x80", "ENC-006");
      ("\xc1\xbf", "ENC-006");
      ("\xc2", "ENC-005");
      ("\xc2\x41", "ENC-005");
      ("\xc2\xc2\x80", "ENC-005");
      ("\xe0", "ENC-005");
      ("\xe0\x41", "ENC-005");
      ("\xe0\x20", "ENC-005");
      ("\xe0\x80", "ENC-005");
      ("\xe0\x80\x41", "ENC-005");
      ("\xe0\x9f\xbf", "ENC-006");
      ("\xe0\xa0", "ENC-005");
      ("\xed\xa0", "ENC-005");
      ("\xed\xbb\x20", "ENC-005");
      ("\xed\xa0\x80", "ENC-009");
      ("\xed\xbf\xbf", "ENC-009");
      ("\xf0", "ENC-005");
      ("\xf0\x8f\xbf", "ENC-005");
      ("\xf0\x8f\xbf\xbf", "ENC-006");
      ("\xf4\x90\x80\x80", "ENC-001");
      ("\xf4\x90\x80", "ENC-005");
      ("\xf4\xbf\xbf\xbf", "ENC-001");
      ("\xf5", "ENC-001");
      ("\xf5\x80", "ENC-001");
      ("\xf5\x80\x80\x80", "ENC-001");
      ("\xf7\xbf\xbf\xbf", "ENC-001");
      ("\xf8", "ENC-001");
      ("\xfc", "ENC-001");
      ("\xfe", "ENC-001");
      ("\xff", "ENC-001");
      ("\xe9\x20", "ENC-005");
      ("\xe9\x93\x6f", "ENC-005");
      ("\xe9\x96\x20", "ENC-005");
      ("caf\xe9", "ENC-005");
      ("\xc3\xa9\xa9", "ENC-005");
      ("\xe2\x80\x78", "ENC-005");
    ];
  (* ... and each well-formed row: none of the four fires. *)
  List.iter
    (fun src ->
      run
        ("well-formed " ^ String.escaped src)
        (fun tag -> expect (fired_four src = []) tag))
    [
      "\x00";
      "\x7f";
      "\xc2\x80";
      "\xdf\xbf";
      "\xe0\xa0\x80";
      "\xe0\xbf\xbf";
      "\xe1\x80\x80";
      "\xec\xbf\xbf";
      "\xed\x80\x80";
      "\xed\x9f\xbf";
      "\xee\x80\x80";
      "\xef\xbf\xbf";
      "\xef\xbb\xbf";
      "\xf0\x90\x80\x80";
      "\xf0\x9f\x98\x80";
      "\xf1\x80\x80\x80";
      "\xf3\xbf\xbf\xbf";
      "\xf4\x8f\xbf\xbf";
      "\xc3\xa9";
      "\xe2\x80\x93";
      "\xe9\x93\x94";
    ];
  run "ENC-012 still fires on C2 80-9F (well-formed)" (fun tag ->
      expect (fires "ENC-012" "\xc2\x80" && fires "ENC-012" "\xc2\x9f") tag);
  (* Probes b13/b14/b18e: complete above-max shapes were READY; pdflatex fails
     "Unicode character (U+110000)" / "Invalid UTF-8 byte F5" / "F7", rc 1
     [M-local]. *)
  run "ENC-001 fires on F4 90 80 80, F5 80 80 80, F7 BF BF BF" (fun tag ->
      expect
        (fires_with_count "ENC-001" "a \xf4\x90\x80\x80 b" 1
        && fires_with_count "ENC-001" "a \xf5\x80\x80\x80 b" 1
        && fires_with_count "ENC-001" "a \xf7\xbf\xbf\xbf b" 1)
        tag);

  (* 5. ENC-001 vs ENC-014: the offset-0 UTF-16 BOM belongs to ENC-014. *)
  run "UTF-16 BOM: ENC-014 fires, ENC-001 does not" (fun tag ->
      expect
        (fires "ENC-014" "\xff\xfedata"
        && does_not_fire "ENC-001" "\xff\xfedata")
        tag);
  run "FF FE not at offset 0: ENC-001 count 2, no ENC-014" (fun tag ->
      expect
        (fires_with_count "ENC-001" "x\xff\xfe" 2
        && does_not_fire "ENC-014" "x\xff\xfe")
        tag);

  (* 6. ENC-003 and ENC-004 count only bytes inside ill-formed units. *)
  run "ENC-003 counts both quotes after Latin-1 letters" (fun tag ->
      (* the old scan skipped 2 bytes after each E9: count 0 *)
      expect (fires_with_count "ENC-003" "caf\xe9 \x93ok\xe9 \x94" 2) tag);
  (* 2026-11-28 (final fix round, review regression F6): only a stray
     continuation is a lone legacy character; a byte inside a cut, overlong,
     surrogate or above-max unit is not counted (as at baseline) *)
  run "ENC-003 does not count a quote inside a truncated unit" (fun tag ->
      expect (does_not_fire "ENC-003" "\xe9\x93o") tag);
  run "ENC-003/004 silent on a CESU-8 surrogate pair, ENC-009 fires" (fun tag ->
      let s =
        "Emoji as CESU-8: \xed\xa0\xbd\xed\xb8\x80 and \xed\xa0\x93 here."
      in
      expect
        (does_not_fire "ENC-003" s
        && does_not_fire "ENC-004" s
        && fires "ENC-009" s)
        tag);
  run "ENC-003 does not fire on well-formed U+94D4" (fun tag ->
      expect (does_not_fire "ENC-003" "\xe9\x93\x94") tag);
  let edits_of id src =
    match find_result id src with
    | Some { fix = Some es; _ } ->
        List.map
          (fun (e : Cst_edit.t) ->
            (e.start_offset, e.end_offset, e.replacement))
          es
    | _ -> []
  in
  run "ENC-004 stray dash after a Latin-1 letter: one edit" (fun tag ->
      (* probe l16 shape: the old scan swallowed the 96 *)
      expect
        (fires_with_count "ENC-004" "caf\xe9 \x96 b" 1
        && edits_of "ENC-004" "caf\xe9 \x96 b" = [ (5, 6, "\xe2\x80\x93") ])
        tag);
  run "ENC-004 byte inside a truncated unit: not counted" (fun tag ->
      (* O6 as narrowed by the check, and the final fix round: only a stray byte
         is re-read as cp1252 *)
      expect (does_not_fire "ENC-004" "\xe9\x96 b") tag);
  run "ENC-004 truncated UTF-8 en dash: not counted, no euro edit" (fun tag ->
      (* probe f01: a \xe2\x80 x is a cut en dash, not a cp1252 euro sign *)
      expect (does_not_fire "ENC-004" "a \xe2\x80 x") tag);
  run "ENC-004 byte inside an overlong unit: not counted" (fun tag ->
      expect (does_not_fire "ENC-004" "\xc1\x80") tag);
  run "ENC-004 bytes of an above-max unit: not counted (s_f5)" (fun tag ->
      expect (does_not_fire "ENC-004" "a \xf5\x80\x80\x80 b") tag);
  run "ENC-004 does not fire on well-formed C3 96" (fun tag ->
      expect (does_not_fire "ENC-004" "\xc3\x96") tag);

  (* 7. ENC-006 candidates and ENC-009 on complete shapes only. *)
  let cand_replacements src =
    match find_result "ENC-006" src with
    | Some r ->
        List.concat_map
          (fun (c : Validators.candidate_fix) ->
            List.map (fun (e : Cst_edit.t) -> e.replacement) c.c_edits)
          r.candidate_fixes
    | None -> [ "<did not fire>" ]
  in
  run "ENC-006 candidate for E0 81 81 is A" (fun tag ->
      expect (cand_replacements "x\xe0\x81\x81y" = [ "A" ]) tag);
  run "ENC-006 candidate for F0 80 80 AF is /" (fun tag ->
      expect (cand_replacements "x\xf0\x80\x80\xafy" = [ "/" ]) tag);
  run "ENC-006 no candidate when the value is a surrogate" (fun tag ->
      expect
        (fires_with_count "ENC-006" "x\xf0\x8d\xa0\x80y" 1
        && cand_replacements "x\xf0\x8d\xa0\x80y" = [])
        tag);
  run "E0 then space: ENC-005, not ENC-006" (fun tag ->
      (* probe l17 (Latin-1 a-grave then a space): rc 1 [M-local] *)
      expect
        (does_not_fire "ENC-006" "voil\xe0 tout"
        && fires "ENC-005" "voil\xe0 tout")
        tag);
  run "ED BB then space: ENC-005, not ENC-009" (fun tag ->
      (* probe l18: rc 1 [M-local] *)
      expect
        (does_not_fire "ENC-009" "\xed\xbb x" && fires "ENC-005" "\xed\xbb x")
        tag);
  run "ENC-009 counts both halves of a CESU-8 pair" (fun tag ->
      expect (fires_with_count "ENC-009" "a\xed\xa0\xbd\xed\xb8\x80b" 2) tag);

  (* feff (R2): severities; all three keep firing on run_all. *)
  run "SPC-012 and CHAR-021 are Info" (fun tag ->
      let sev id =
        match find_result id "text\xef\xbb\xbfmore" with
        | Some r -> Some r.severity
        | None -> None
      in
      expect
        (sev "SPC-012" = Some Validators.Info
        && sev "CHAR-021" = Some Validators.Info)
        tag);
  run "U+FEFF trio on run_all: Warning + Info + Info, count 2, fix" (fun tag ->
      let src = "a\xef\xbb\xbfb\xef\xbb\xbfc" in
      let got id =
        match find_result id src with
        | Some r -> Some (r.severity, r.count)
        | None -> None
      in
      expect
        (got "ENC-002" = Some (Validators.Warning, 2)
        && got "SPC-012" = Some (Validators.Info, 2)
        && got "CHAR-021" = Some (Validators.Info, 2)
        && apply_fix "ENC-002" src = "abc")
        tag);
  run "U+FEFF trio on BOM + second FEFF: count 1 each" (fun tag ->
      let src = "\xef\xbb\xbf\xef\xbb\xbfx" in
      expect
        (fires_with_count "ENC-002" src 1
        && fires_with_count "SPC-012" src 1
        && fires_with_count "CHAR-021" src 1
        && apply_fix "ENC-002" src = "\xef\xbb\xbfx")
        tag);
  run "U+FEFF trio silent on a leading BOM only" (fun tag ->
      let src = "\xef\xbb\xbfonly start" in
      expect
        (does_not_fire "ENC-002" src
        && does_not_fire "SPC-012" src
        && does_not_fire "CHAR-021" src)
        tag)

let () = finalise "enc-char-spc"
