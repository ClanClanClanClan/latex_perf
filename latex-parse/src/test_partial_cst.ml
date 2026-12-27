(** Tests for WS5 partial document semantics. *)

open Latex_parse_lib
open Test_helpers

let mk_loc offset =
  { Parser_l2.line = 1; col = offset; offset; end_offset = offset }

let () =
  (* ── classify tests ────────────────────────────────────────────── *)
  run "no errors: Complete" (fun tag ->
      let pd = Partial_cst.classify "Hello world.\n\nSecond para." [] in
      expect (pd.confidence = Partial_cst.Complete) (tag ^ ": complete"));

  run "one error: Broken" (fun tag ->
      let src = "First paragraph.\n\nBroken {{{ here.\n\nThird paragraph." in
      let errors = [ ("Unclosed brace", mk_loc 25) ] in
      let pd = Partial_cst.classify src errors in
      expect (pd.confidence = Partial_cst.Broken) (tag ^ ": broken"));

  run "trust zones created" (fun tag ->
      let src = "Good para one.\n\nBad para {.\n\nGood para three." in
      let errors = [ ("Unclosed brace", mk_loc 20) ] in
      let pd = Partial_cst.classify src errors in
      expect (List.length pd.trust_zones >= 2) (tag ^ ": >= 2 zones"));

  run "error-free zones are Complete" (fun tag ->
      let src = "Good first.\n\nBroken {{.\n\nGood third." in
      let errors = [ ("Unclosed brace", mk_loc 18) ] in
      let pd = Partial_cst.classify src errors in
      let complete_zones =
        List.filter
          (fun z ->
            (z : Partial_cst.trust_zone).confidence = Partial_cst.Complete)
          pd.trust_zones
      in
      expect (complete_zones <> []) (tag ^ ": has Complete zones"));

  run "error zone is Broken" (fun tag ->
      let src = "Good first.\n\nBroken {{.\n\nGood third." in
      let errors = [ ("Unclosed brace", mk_loc 18) ] in
      let pd = Partial_cst.classify src errors in
      let broken_zones =
        List.filter
          (fun z ->
            (z : Partial_cst.trust_zone).confidence = Partial_cst.Broken)
          pd.trust_zones
      in
      expect (broken_zones <> []) (tag ^ ": has Broken zone"));

  run "holes match errors" (fun tag ->
      let errors = [ ("Error A", mk_loc 5); ("Error B", mk_loc 30) ] in
      let pd =
        Partial_cst.classify "Some text here.\n\nMore text there." errors
      in
      expect (List.length pd.holes = 2) (tag ^ ": 2 holes"));

  run "empty source: Complete" (fun tag ->
      let pd = Partial_cst.classify "" [] in
      expect (pd.confidence = Partial_cst.Complete) (tag ^ ": complete"));

  run "single paragraph all broken" (fun tag ->
      let pd =
        Partial_cst.classify "all one paragraph" [ ("Error", mk_loc 5) ]
      in
      expect (pd.confidence = Partial_cst.Broken) (tag ^ ": broken"));

  (* ── damage_radius tests ───────────────────────────────────────── *)
  run "damage_radius: error in second paragraph" (fun tag ->
      let src = "First paragraph.\n\nSecond paragraph.\n\nThird paragraph." in
      let start, end_ = Partial_cst.damage_radius ~error_pos:25 src in
      expect (start <= 25 && end_ >= 25) (tag ^ ": contains error pos");
      expect (start > 0) (tag ^ ": doesn't start at 0");
      expect (end_ < String.length src) (tag ^ ": doesn't cover all"));

  run "damage_radius: error at start" (fun tag ->
      let src = "Bad start.\n\nGood second." in
      let start, _ = Partial_cst.damage_radius ~error_pos:0 src in
      expect (start = 0) (tag ^ ": starts at 0"));

  (* ── confidence_to_string tests ────────────────────────────────── *)
  run "confidence_to_string" (fun tag ->
      expect
        (Partial_cst.confidence_to_string Complete = "complete")
        (tag ^ ": complete");
      expect
        (Partial_cst.confidence_to_string Partial = "partial")
        (tag ^ ": partial");
      expect
        (Partial_cst.confidence_to_string Broken = "broken")
        (tag ^ ": broken"));

  (* ── error_recovery tests ──────────────────────────────────────── *)
  run "find_recovery_points: paragraph break" (fun tag ->
      let src = "Error here.\n\nRecovery point." in
      let points = Error_recovery.find_recovery_points src 5 in
      expect (points <> []) (tag ^ ": found points");
      expect
        (List.exists (fun p -> p.Error_recovery.kind = "paragraph") points)
        (tag ^ ": paragraph break"));

  run "find_recovery_points: section command" (fun tag ->
      let src = "Error.\n\\section{Recovery}" in
      let points = Error_recovery.find_recovery_points src 3 in
      expect
        (List.exists (fun p -> p.Error_recovery.kind = "section") points)
        (tag ^ ": section"));

  run "is_repaired: fewer errors" (fun tag ->
      let old_errors = [ ("A", mk_loc 5); ("B", mk_loc 10) ] in
      let new_errors = [ ("A", mk_loc 5) ] in
      expect
        (Error_recovery.is_repaired ~old_errors ~new_errors)
        (tag ^ ": repaired"));

  run "is_repaired: same errors" (fun tag ->
      let errors = [ ("A", mk_loc 5) ] in
      expect
        (not (Error_recovery.is_repaired ~old_errors:errors ~new_errors:errors))
        (tag ^ ": not repaired"));

  run "is_repaired: more errors" (fun tag ->
      let old_errors = [ ("A", mk_loc 5) ] in
      let new_errors = [ ("A", mk_loc 5); ("B", mk_loc 10) ] in
      expect
        (not (Error_recovery.is_repaired ~old_errors ~new_errors))
        (tag ^ ": not repaired"));

  (* ── partial_context tests ─────────────────────────────────────── *)
  run "partial_context: set/get/clear" (fun tag ->
      let pd = Partial_cst.classify "test" [] in
      Partial_context.set pd;
      let has = Partial_context.get () <> None in
      Partial_context.clear ();
      let no = Partial_context.get () = None in
      expect has (tag ^ ": set");
      expect no (tag ^ ": cleared"));

  (* ── PRT validator tests (run_all now auto-sets partial context) ── *)
  run "PRT-001 fires on source with mismatched env" (fun tag ->
      let src =
        "\\begin{itemize}\n\\end{enumerate}\n"
        ^ string_of_int (Random.int 999999)
      in
      let results = Validators.run_all src in
      let has_prt =
        List.exists (fun (r : Validators.result) -> r.id = "PRT-001") results
      in
      expect has_prt (tag ^ ": PRT-001 fires"));

  run "PRT-001 silent on clean source" (fun tag ->
      let src = "Hello world. " ^ string_of_int (Random.int 999999) in
      let results = Validators.run_all src in
      let has_prt =
        List.exists (fun (r : Validators.result) -> r.id = "PRT-001") results
      in
      expect (not has_prt) (tag ^ ": PRT-001 silent"))

(* ══════════════════════════════════════════════════════════════════════
   2026-11-27 belt work, design prt (REVISED): the readiness parse that T0 and
   PRT-001 read ([Validators.readiness_parse_errors]) against the default parse
   ([Parser_l2.parse_located] without [?readiness], unchanged). The sources are
   the constructed probes of ~/.cache/lp-belt-2026-11-27/ {design,check}/prt/p/
   (inlined) and impl/prt/p/; "compiles"/"fails" is laptop pdflatex (TeX Live
   2026), not the pinned oracle.
   ══════════════════════════════════════════════════════════════════════ *)
let () =
  let p03 =
    "\\documentclass{article}\n\\begin{document}\n$x % $\ny$\n\\end{document}\n"
  in
  let p03b =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text $a + b % comment with $ sign\n\
    \ + c$ and $d$.\n\n\
     \\end{document}\n"
  in
  let p06 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text $x % $\n\
     \\end{document}\n"
  in
  let p10 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text \\( x % \\)\n\
     \\end{document}\n"
  in
  let p11 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\begin{equation} x % \\end{equation}\n\
     y \\end{equation}\n\n\
     \\end{document}\n"
  in
  let p63 =
    "\\documentclass{article}\n\
     \\usepackage{amsmath}\n\
     \\begin{document}\n\
     \\begin{align} a % \\end{align}\n\
    \ b \\end{align}\n\
     \\end{document}\n"
  in
  let p56 =
    "\\documentclass{article}\n\
     \\usepackage{tikz}\n\
     \\begin{document}\n\
     \\begin{tikzpicture} % \\end{tikzpicture}\n\
     \\draw (0,0)--(1,1);\n\
     \\end{tikzpicture}\n\
     \\end{document}\n"
  in
  let p12 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text $a\\verb|%|b$ more $c$.\n\n\
     \\end{document}\n"
  in
  let p13 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text $a \\% b$.\n\n\
     \\end{document}\n"
  in
  let p15 =
    "\\documentclass{article}\n\
     \\usepackage{url}\n\
     \\begin{document}\n\
     \\url{http://x.org/a%20b} text $x$.\n\
     \\end{document}\n"
  in
  let p03c =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text $\\frac{a}{b % }\n\
     }$ end.\n\n\
     \\end{document}\n"
  in
  let p07 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     $$ x % $$\n\
     y $$\n\n\
     \\end{document}\n"
  in
  let p09 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\[ x % \\]\n\
     y \\]\n\n\
     \\end{document}\n"
  in
  let p16b =
    "\\documentclass{article}\r\\begin{document}\rText.\r% \
     c\r$x$\r\\end{document}\r"
  in
  let p08 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text $$ x % $$\n\
     \\end{document}\n"
  in
  let p14 =
    "\\documentclass{article}\n\
     \\usepackage{url}\n\
     \\begin{document}\n\
     \\url{http://x.org/a%20b} text $x\n\
     \\end{document}\n"
  in
  let p16 =
    "\\documentclass{article}\r\\begin{document}\rText.\r% \
     c\r$x\r\\end{document}\r"
  in
  let c08 =
    "\\documentclass{article}\r\n\
     \\begin{document}\r\n\
     Text $x % $\r\n\
     y$ more.\r\n\
     \\end{document}\r\n"
  in
  let c49 =
    "\\documentclass{article}\n\
     \\usepackage[latin1]{inputenc}\n\
     \\begin{document}\n\
     Text $x % \xe9 $\n\
     y$ more.\n\
     \\end{document}\n"
  in
  let c09 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\begin{equation}\n\
     a % \\end{equation}\n\
     \\end{document}\n"
  in
  let c06 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text\n\
     $$ a % $$\n\
     b\n\
     \\end{itemize}\n\
     \\end{document}\n"
  in
  let c07 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text\n\
     $$ a % $$\n\
     b\n\
     \\begin{itemize}\n\
     \\item x\n\
     \\end{document}\n"
  in
  let p64 =
    "\\documentclass{article}\n\
     \\usepackage{shortvrb}\n\
     \\MakeShortVerb{\\|}\n\
     \\begin{document}\n\
     Text $x % $\n\
     y$ and |a|.\n\
     \\end{document}\n"
  in
  let c03 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text $a ^^5c% $ b\n\
     c$ more.\n\
     \\end{document}\n"
  in
  let c04 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text $a ^^5c% $ b.\n\
     More text.\n\
     \\end{document}\n"
  in
  let c10 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Some text here.\n\
     \\iffalse \\url{x%\\fi}\n\
     \\fi\n\
     \\begin{itemize}\n\
     \\end{document}\n"
  in
  let c11 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Some text here.\n\
     \\iffalse \\verb|%\\fi $|\n\
     \\fi\n\
     \\begin{itemize}\n\
     $\n\
     \\end{document}\n"
  in
  let c15 =
    "\\documentclass{article}\n\
     \\newif\\ifmine\n\
     \\begin{document}\n\
     Some text here.\n\
     \\iffalse $ \\ifmine \\fi $ \\fi\n\
     \\begin{itemize}\n\
     text $x\n\
     \\end{document}\n"
  in
  let c35 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Some text here.\n\
     \\iffalse\n\
     \\begin{verbatim}\n\
     x % \\fi\n\
     \\end{verbatim}\n\
     \\fi\n\
     More.\n\
     \\end{document}\n"
  in
  let c36 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Some text here.\n\
     \\iffalse\n\
     \\begin{verbatim}\n\
     \\fi\n\
     \\end{verbatim}\n\
     \\fi\n\
     More.\n\
     \\end{document}\n"
  in
  let c16 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Some text here.\n\
     \\iffalse $ \\if@twocolumn \\fi $ \\fi\n\
     \\begin{itemize}\n\
     text $x\n\
     \\end{document}\n"
  in
  let c18 =
    "\\documentclass{article}\n\
     \\let\\iffontchar\\relax\n\
     \\begin{document}\n\
     Some text here.\n\
     \\iffalse \\iffontchar \\fi \\begin{itemize} \\fi\n\
     \\end{document}\n"
  in
  let c19 =
    "\\documentclass{article}\n\
     \\makeatletter\n\
     \\newcommand{\\iffalse@x}{}\n\
     \\begin{document}\n\
     Some text here.\n\
     \\iffalse@x \\begin{itemize} \\fi\n\
     \\end{document}\n"
  in
  let p22 =
    "\\documentclass{article}\n\
     \\newif\\ifdraft\n\
     \\begin{document}\n\
     Text.\n\n\
     \\iffalse\n\
     \\ifdraft x\\fi\n\
     \\begin{itemize}\n\
     \\fi\n\n\
     More.\n\
     \\end{document}\n"
  in
  let c12 =
    "\\documentclass{article}\n\
     \\usepackage{listings}\n\
     \\begin{document}\n\
     \\lstinline|aaaaaaaaaa\\iffalse| and\n\
     \\begin{itemize}\n\
     \\verb|\\fi|\n\
     \\end{document}\n"
  in
  let c13 =
    "\\documentclass{article}\n\
     \\def\\dropif#1\\iffalse#2\\stop{#2}\n\
     \\begin{document}\n\
     \\dropif aaaaaaaaaa\\iffalse\\begin{itemize}\\fi\\stop\n\
     \\end{document}\n"
  in
  let c65 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\begin{itemize}\n\
     \\item [aaaaaaaaaa\\iffalse] \\begin{enumerate}\\fi\n\
     \\item x\n\
     \\end{itemize}\n\
     \\end{document}\n"
  in
  let c26 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Some text\\\\ [aaaaaaaaaa\\iffalse\\begin{itemize}\\fi]\n\
     more.\n\
     \\end{document}\n"
  in
  let c20 =
    "\\documentclass{article}\n\
     \\usepackage[utf8]{inputenc}\n\
     \\newcommand{\\twoargs}[2]{#1}\n\
     \\DeclareUnicodeCharacter{2192}{\\twoargs}\n\
     \\begin{document}\n\
     Some text here.\n\
     \xe2\x86\x92a\\iffalse\\begin{itemize}\\fi\n\
     \\end{document}\n"
  in
  let c21 =
    "\\documentclass{article}\n\
     \\def~#1#2{#1}\n\
     \\begin{document}\n\
     Some text here.\n\
     ~a\\iffalse\\begin{itemize}\\fi\n\
     \\end{document}\n"
  in
  let c14b =
    "\\documentclass{article}\n\
     \\usepackage{amsthm}\n\
     \\usepackage{comment}\n\
     \\excludecomment{proof}\n\
     \\begin{document}\n\
     Text.\n\
     \\begin{proof}\n\
     Some ordinary words here.\n\
     \\iffalse\n\
     \\end{proof}\n\
     \\begin{itemize}\n\
     \\begin{proof}\n\
     \\fi\n\
     \\end{proof}\n\
     \\end{document}\n"
  in
  let c31 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\textbf{aaaaaaaaaa % }\n\
     \\iffalse\\begin{itemize}\\fi}\n\
     \\begin{enumerate}\n\
     \\end{document}\n"
  in
  let c29 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\textbf{aaaaaaaaaa % }\n\
     \\iffalse\\begin{itemize}\\fi}\n\
     \\end{document}\n"
  in
  let c17 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Some text here.\n\
     \\iffalse \\begin{itemize} \\fi \\fi\n\
     \\end{document}\n"
  in
  let c25 =
    "\\documentclass{article}\r\\begin{document}\rSome text \
     here.\r\\iffalse\r\\begin{itemize}\r\\fi\r\\end{document}\r"
  in
  let c27 =
    "\\documentclass{article}\n\
     \\usepackage[utf8]{inputenc}\n\
     \\begin{document}\n\
     Caf\xc3\xa9 \xc3\xa9t\xc3\xa9 na\xc3\xafve r\xc3\xa9sum\xc3\xa9.\n\
     \\iffalse\\begin{itemize}\\fi\n\
     \\end{document}\n"
  in
  let c45 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\begin{figure}[h]\n\
     \\iffalse\\begin{itemize}\\fi\n\
     \\caption{A}\n\
     \\end{figure}\n\
     \\end{document}\n"
  in
  let c50 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\section{A}\\label{s}\\iffalse\\begin{itemize}\\fi\n\
     Text.\n\
     \\end{document}\n"
  in
  let c56 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Some text\\\\\\iffalse\\begin{itemize}\\fi\n\
     more.\n\
     \\end{document}\n"
  in
  let c57 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Rate 50\\%\\iffalse\\begin{itemize}\\fi\n\
     more.\n\
     \\end{document}\n"
  in
  let p01 =
    "\\documentclass{article}\\begin{document}\\iffalse\\begin{itemize}\\fi\\end{document}\n"
  in
  let p04 =
    "\\documentclass{article}\\begin{document}x\\iffalse\\begin{itemize}\\fi\\end{document}\n"
  in
  let p05 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text.\n\n\
     \\iffalse\n\
     \\begin{itemize}\n\
     \\item old\n\
     \\fi\n\n\
     More.\n\
     \\end{document}\n"
  in
  let p20 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text.\n\n\
     \\iffalse\n\
     \\ifx\\a\\b\n\
     \\begin{itemize}\n\
     \\fi\n\
     \\begin{enumerate}\n\
     \\fi\n\n\
     More.\n\n\
     \\end{document}\n"
  in
  let p21 =
    "\\documentclass{article}\n\
     \\usepackage{ifthen}\n\
     \\begin{document}\n\
     Text.\n\n\
     \\iffalse\n\
     \\ifthenelse{1=1}{a}{b}\n\
     \\begin{itemize}\n\
     \\fi\n\n\
     More.\n\
     \\end{document}\n"
  in
  let p23 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text.\n\n\
     \\iffalse\n\
     \\loop\\ifnum0=1 \\repeat\n\
     \\begin{itemize}\n\
     \\fi\n\n\
     More.\n\n\
     \\end{document}\n"
  in
  let p28 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\section{Intro}\n\
     \\iffalse\n\
     \\begin{itemize}\n\
     \\fi\n\
     Text.\n\n\
     \\end{document}\n"
  in
  let p29 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\begin{itemize}\n\
     \\item a\n\
     \\iffalse\n\
     \\begin{enumerate}\n\
     \\fi\n\
     \\item b\n\
     \\end{itemize}\n\n\
     \\end{document}\n"
  in
  let p34 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text.\n\n\
     \\iffalse\n\
     \\end{document}\n\
     \\fi\n\n\
     More.\n\n\
     \\end{document}\n"
  in
  let p36 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text.\n\n\
     \\iffalse\n\
     \\begin{verbatim}\n\
     \\fi\n\n\
     More.\n\n\
     \\end{document}\n"
  in
  let p37 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text.\n\n\
     \\iffalse\n\
     $x and \\verb\n\
     \\fi\n\n\
     More.\n\n\
     \\end{document}\n"
  in
  let p38 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text.\n\
     % note\n\
     \\iffalse\n\
     \\begin{itemize} % \\fi here\n\
     \\fi\n\n\
     More.\n\n\
     \\end{document}\n"
  in
  let p59 =
    "\\documentclass{article}\n\
     \\title{T}\\author{A}\n\
     \\begin{document}\n\
     \\maketitle\n\
     \\iffalse\n\
     \\begin{itemize}\n\
     \\fi\n\
     Text.\n\
     \\end{document}\n"
  in
  let p62 =
    "\\documentclass{article}\n\
     \\newtheorem{thm}{Theorem}\n\
     \\begin{document}\n\
     \\begin{thm}\n\
     Claim.\n\
     \\iffalse\n\
     \\begin{itemize}\n\
     \\fi\n\
     \\end{thm}\n\
     \\end{document}\n"
  in
  let p17 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text.\n\n\
     \\iffalse\n\
     \\begin{itemize}\n\
     \\item old\n\n\
     \\end{document}\n"
  in
  let p18 =
    "\\documentclass{article}\n\
     \\newcommand\\gobble[1]{}\n\
     \\begin{document}\n\
     Text.\n\
     \\gobble\\iffalse\n\
     \\begin{itemize}\n\
     \\item old\n\
     \\fi\n\
     \\end{document}\n"
  in
  let p19 =
    "\\documentclass{article}\n\
     \\newcommand\\two[2]{}\n\
     \\begin{document}\n\
     Text.\n\
     \\two{x}\\iffalse\n\
     \\begin{itemize}\n\
     \\item old\n\
     \\fi\n\
     \\end{document}\n"
  in
  let p24 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text.\n\n\
     \\iffalse\n\
     \\begin{itemize}\n\
     \\else\n\
     Live.\n\
     \\fi\n\n\
     More.\n\n\
     \\end{document}\n"
  in
  let p25 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text {\\iffalse\\begin{itemize}\\fi} more.\n\n\
     \\end{document}\n"
  in
  let p27 =
    "\\documentclass{article}\n\
     \\let\\myfi\\fi\n\
     \\begin{document}\n\
     Text.\n\n\
     \\iffalse\n\
     \\begin{itemize}\n\
     \\myfi\n\
     Live.\n\
     \\fi\n\n\
     More.\n\
     \\end{document}\n"
  in
  let p31 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\section[short]\\iffalse\n\
     \\begin{itemize}\n\
     \\fi\n\
     Text.\n\n\
     \\end{document}\n"
  in
  let p32 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\section*\\iffalse\n\
     \\begin{itemize}\n\
     \\fi\n\
     Text.\n\n\
     \\end{document}\n"
  in
  let p33 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text.\n\n\
     \\iffalse\n\
     \\verb|\\fi| \\begin{itemize}\n\
     \\fi\n\n\
     More.\n\n\
     \\end{document}\n"
  in
  let p39 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text.\n\n\
     \\iffalse\n\
     \\begin{itemize}\n\
     \\fi\n\n\
     \\begin{enumerate}\n\
     \\item x\n\n\
     \\end{document}\n"
  in
  let p40 =
    "\\documentclass{article}\n\
     \\let\\foo\\iffalse\n\
     \\begin{document}\n\
     Text.\n\
     \\ifx\\foo\\iffalse\n\
     \\begin{itemize}\n\
     \\fi\n\
     \\end{document}\n"
  in
  let p60 =
    "\\documentclass{article}\n\
     \\newcommand{\\myintro}{Intro.}\n\
     \\begin{document}\n\
     \\myintro\n\
     \\iffalse\n\
     \\begin{itemize}\n\
     \\fi\n\
     Text.\n\
     \\end{document}\n"
  in
  let p61 =
    "\\documentclass{article}\n\
     \\usepackage{shortvrb}\n\
     \\MakeShortVerb{\\|}\n\
     \\begin{document}\n\
     Text |x|.\n\n\
     \\iffalse\n\
     \\begin{itemize}\n\
     \\fi\n\n\
     More.\n\
     \\end{document}\n"
  in
  let i03 =
    "\\documentclass{article}\n\
     \\usepackage{listings}\n\
     \\begin{document}\n\
     \\lstinline|$| % $\n\
     \\begin{itemize}\n\
     $\n\
     \\end{document}\n"
  in
  let i04 =
    "\\documentclass{article}\n\
     \\usepackage{url}\n\
     \\begin{document}\n\
     Some text here.\n\
     \\iffalse \\url{x\\fi}\n\
     \\begin{itemize}\n\
     \\end{document}\n"
  in
  let i06 =
    "\\documentclass{article}\n\
     \\usepackage{url}\n\
     \\begin{document}\n\
     Text\\footnote{see \\url{a%b}} $x % $\n\
     y$ more.\n\
     \\end{document}\n"
  in
  let i07 =
    "\\documentclass{article}\n\
     \\usepackage{url}\n\
     \\begin{document}\n\
     See \\url{x}\\iffalse\\begin{itemize}\\fi\n\
     Text.\n\
     \\end{document}\n"
  in
  let i08 =
    "\\documentclass{article}\n\
     \\usepackage{hyperref}\n\
     \\begin{document}\n\
     See \\href{http://a.b}\\iffalse\\begin{itemize}\\fi\n\
     Text.\n\
     \\end{document}\n"
  in
  let i09 =
    "\\documentclass{article}\n\
     \\usepackage{comment}\n\
     \\begin{document}\n\
     \\begin{comment}\n\
     $x % $\n\
     \\end{comment}\n\
     Text $y\n\
     \\end{document}\n"
  in
  let i10 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Some text here.\n\
     \\iffalse\\begin{itemize}\\fi \\else\n\
     \\end{document}\n"
  in
  let i11 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\begin{verbatim*}\n\
     $x % $\n\
     \\end{verbatim*}\n\
     Text $y\n\
     \\end{document}\n"
  in
  let i13 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Some text\\\\[2pt]\\iffalse\\begin{itemize}\\fi\n\
     more.\n\
     \\end{document}\n"
  in
  let i15 =
    "\\documentclass{article}\n\
     \\newcommand{\\x}[1]{y}\n\
     \\begin{document}\n\
     \\newcommand{\\z}{w}\\iffalse\\begin{itemize}\\fi\n\
     Text.\n\
     \\end{document}\n"
  in
  let i17 =
    "\\documentclass{article}\n\
     \\usepackage{url}\n\
     \\begin{document}\n\
     Text\\footnote{see \\url{a.b}} $x % $\n\
     y$ more.\n\
     \\end{document}\n"
  in
  let i18 =
    "\\documentclass{article}\n\
     \\usepackage{url}\n\
     \\begin{document}\n\
     See \\url{a%b} and $x % $\n\
     y$ more.\n\
     \\end{document}\n"
  in
  let i19 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text\\footnote{\\verb|%|} $x % $\n\
     y$ more.}\n\
     \\end{document}\n"
  in
  let i20 =
    "\\documentclass{article}\n\
     \\usepackage{amsmath}\n\
     \\usepackage{url}\n\
     \\begin{document}\n\
     \\begin{align}\n\
     a \\text{\\url{x%y}} % \\end{align}\n\
     \\end{align}\n\
     \\end{document}\n"
  in
  (* readiness parse messages, default-mode messages *)
  let rd ?probe s =
    List.map fst (Validators.readiness_parse_errors ?probe ~source:s ())
  in
  let df s = List.map fst (snd (Parser_l2.parse_located s)) in
  let show l = "[" ^ String.concat "; " l ^ "]" in
  let is_ l want tag =
    expect (l = want)
      (Printf.sprintf "%s: got %s, want %s" tag (show l) (show want))
  in
  let nonempty l tag =
    expect (l <> []) (tag ^ ": want a non-empty error list, got []")
  in
  let same s tag =
    let a = rd s and b = df s in
    expect (a = b)
      (Printf.sprintf "%s: readiness %s <> default %s" tag (show a) (show b))
  in
  let certified s =
    match Validators.readiness_config ~source:s () with
    | None -> 0
    | Some cfg -> (Parser_l2.readiness_stats cfg s).rs_certified
  in
  let um = "Unclosed inline math $" in
  (* a document around a body fragment, with a paragraph of text first so that
     the window is decided inside the body *)
  let doc ?(pre = "") body =
    "\\documentclass{article}\n"
    ^ pre
    ^ "\\begin{document}\n"
    ^ body
    ^ "\n\\end{document}\n"
  in
  let para = "Some ordinary words in this paragraph.\n\n" in

  (* ── A': comments inside the math scans ───────────────────────── *)
  run "rd A' p03/p03b: a commented $ inside $..$ is not math" (fun tag ->
      is_ (rd p03) [] (tag ^ " p03 readiness");
      is_ (df p03) [ um ] (tag ^ " p03 default (unchanged)");
      is_ (rd p03b) [] (tag ^ " p03b readiness");
      is_ (df p03b) [ um ] (tag ^ " p03b default"));
  run "rd A' p06/p10: a comment hiding the closer is now an error" (fun tag ->
      (* p06, p10: laptop pdflatex fails, "Missing $ inserted" [M-local] *)
      is_ (rd p06) [ um ] (tag ^ " p06 readiness");
      is_ (df p06) [] (tag ^ " p06 default");
      is_ (rd p10) [ "Unclosed paren math \\(" ] (tag ^ " p10 readiness");
      is_ (df p10) [] (tag ^ " p10 default"));
  run "rd A' p11/p63/p56: a commented \\end{..} in a math env or tikz"
    (fun tag ->
      is_ (rd p11) [] (tag ^ " p11 readiness");
      expect
        (List.mem "Expected \\end{document} but got \\end{equation}" (df p11))
        (tag ^ " p11 default " ^ show (df p11));
      is_ (rd p63) [] (tag ^ " p63 readiness");
      expect
        (List.mem "Expected \\end{document} but got \\end{align}" (df p63))
        (tag ^ " p63 default " ^ show (df p63));
      is_ (rd p56) [] (tag ^ " p56 readiness"));
  run "rd A' guards: \\verb, \\%, \\url, braces, $$, \\[" (fun tag ->
      List.iter
        (fun (n, s) ->
          is_ (rd s) [] (tag ^ " " ^ n ^ " readiness");
          is_ (df s) [] (tag ^ " " ^ n ^ " default"))
        [
          ("p12", p12);
          ("p13", p13);
          ("p15", p15);
          ("p03c", p03c);
          ("p07", p07);
          ("p09", p09);
          ("p16b", p16b);
          (* p08: the $$ scan stays raw (A1), no new $$ error (D6 rejected);
             laptop pdflatex fails: a pre-existing false READY *)
          ("p08", p08);
        ];
      (* p14: the % inside \url is live (C-36 direction 1) *)
      is_ (rd p14) [ um ] (tag ^ " p14 readiness");
      is_ (df p14) [ um ] (tag ^ " p14 default"));
  run "rd A'(b) p16: a comment ends at CR" (fun tag ->
      (* p16: CR-only line ends; laptop pdflatex fails, Missing $ *)
      is_ (rd p16) [ um ] (tag ^ " p16 readiness");
      is_ (df p16) [] (tag ^ " p16 default"));
  run "rd A' c08/c49: CRLF and latin1 comment bytes" (fun tag ->
      (* both compile on laptop pdflatex *)
      is_ (rd c08) [] (tag ^ " c08 readiness");
      nonempty (df c08) (tag ^ " c08 default");
      is_ (rd c49) [] (tag ^ " c49 readiness");
      nonempty (df c49) (tag ^ " c49 default"));
  run "rd A' c09: a commented \\end{equation} hides the only end" (fun tag ->
      (* c09: laptop pdflatex fails, Missing $ inserted *)
      is_ (rd c09) [ "Unclosed environment: equation" ] (tag ^ " readiness");
      is_ (df c09) [] (tag ^ " default"));
  run "rd A1 c06/c07: the $$ scan stays raw" (fun tag ->
      same c06 (tag ^ " c06");
      is_ (rd c06)
        [ "Expected \\end{document} but got \\end{itemize}" ]
        (tag ^ " c06 readiness");
      same c07 (tag ^ " c07");
      is_ (rd c07)
        [ "Expected \\end{itemize} but got \\end{document}" ]
        (tag ^ " c07 readiness"));
  run "rd gates: p64 breaker, c03/c04 ^^ (A2)" (fun tag ->
      same p64 (tag ^ " p64");
      same c03 (tag ^ " c03");
      is_ (rd c03) [ um ] (tag ^ " c03 readiness");
      same c04 (tag ^ " c04");
      is_ (rd c04) [] (tag ^ " c04 readiness"));
  run "rd A2 units: \\dospecials, \\@makeother, \\url|..|, \\mintinline"
    (fun tag ->
      let body = "Text $x % $\ny$ more." in
      List.iter
        (fun (n, pre) ->
          let s = doc ~pre body in
          same s (tag ^ " " ^ n);
          is_ (rd s) [ um ] (tag ^ " " ^ n ^ " readiness"))
        [
          ("dospecials", "\\def\\a{\\dospecials}\n");
          ("makeother", "\\def\\a{\\@makeother\\%}\n");
          ("url-delim", "\\usepackage{url}\\def\\a{\\url|a%b|}\n");
          ("mintinline", "\\def\\a{\\mintinline{c}{x}}\n");
        ]);
  run "rd closure probe: a breaker in the probe suppresses readiness"
    (fun tag ->
      let s = doc "Text $x % $\ny$ more." in
      is_ (rd s) [] (tag ^ " root alone");
      is_
        (rd ~probe:(s ^ "\\MakeShortVerb{\\|}\n") s)
        [ um ]
        (tag ^ " with a breaker in the probe"));

  (* ── B: the forward scan ──────────────────────────────────────── *)
  run "rd B forward: c10/c11/c15 keep an error, c35 skips" (fun tag ->
      (* all three fail on laptop pdflatex *)
      nonempty (rd c10) (tag ^ " c10");
      nonempty (rd c11) (tag ^ " c11");
      nonempty (rd c15) (tag ^ " c15");
      (* c35 compiles: the % inside the dead verbatim is a comment *)
      is_ (rd c35) [] (tag ^ " c35"));
  run "rd B forward c36: the live \\end{verbatim} after the span" (fun tag ->
      (* c36: laptop pdflatex fails, \begin{document} ended by \end{verbatim};
         baseline READY (a false READY) *)
      is_ (rd c36)
        [ "Expected \\end{document} but got \\end{verbatim}" ]
        (tag ^ " readiness");
      is_ (df c36) [] (tag ^ " default"));
  run "rd B forward: c16/c18/c19 abort (readiness = default)" (fun tag ->
      same c16 (tag ^ " c16 \\if@");
      same c18 (tag ^ " c18 redefined primitive conditional");
      same c19 (tag ^ " c19 \\iffalse@x"));
  run "rd B forward: \\newif names are counted" (fun tag ->
      (* p22 stays NOT certified: walking left from the \iffalse the window
         reaches the preamble and meets \ifdraft (the argument of \newif), which
         is not in table A; p22 compiles on laptop pdflatex, a false NOT-READY
         left on the safe side of the window *)
      nonempty (rd p22) (tag ^ " p22 (window)");
      (* impl/prt/p/i01: the same with text in the paragraph: certified
         (compiles) *)
      let i01 =
        doc ~pre:"\\newif\\ifdraft\n"
          (para ^ "\\iffalse\n\\ifdraft x\\fi\n\\begin{itemize}\n\\fi\n\nMore.")
      in
      is_ (rd i01) [] (tag ^ " i01");
      expect (certified i01 = 1) (tag ^ " i01 certified");
      (* i02: no \newif: \ifdraft is an unknown conditional, abort *)
      let i02 =
        doc
          (para ^ "\\iffalse\n\\ifdraft x\\fi\n\\begin{itemize}\n\\fi\n\nMore.")
      in
      nonempty (rd i02) (tag ^ " i02");
      expect (certified i02 = 0) (tag ^ " i02 not certified"));
  run "rd B forward units" (fun tag ->
      let skip body = doc (para ^ body) in
      let certified_ok n s =
        is_ (rd s) [] (tag ^ " " ^ n);
        expect (certified s = 1) (tag ^ " " ^ n ^ " certified")
      in
      let refused n s =
        nonempty (rd s) (tag ^ " " ^ n);
        expect (certified s = 0) (tag ^ " " ^ n ^ " not certified")
      in
      (* a %-comment ends the line in dead text whatever precedes it *)
      certified_ok "verb-pct-fi"
        (skip "\\iffalse \\verb|%\\fi|\n\\begin{itemize}\n\\fi");
      certified_ok "url-pct-fi"
        (skip "\\iffalse \\url{a%\\fi}\n}\\begin{itemize}\n\\fi");
      certified_ok "verbatim-pct-fi"
        (skip
           "\\iffalse\n\
            \\begin{verbatim}\n\
            x % \\fi\n\
            \\end{verbatim}\n\
            \\begin{itemize}\n\
            \\fi");
      refused "if-at" (skip "\\iffalse \\if@x \\fi \\begin{itemize} \\fi");
      refused "fi-at" (skip "\\iffalse \\begin{itemize} \\fi@ \\fi");
      refused "ifpdf" (skip "\\iffalse \\ifpdf x\\fi \\begin{itemize} \\fi");
      certified_ok "iff" (skip "\\iffalse $a\\iff b$ \\begin{itemize} \\fi");
      refused "endcomment-level1"
        (skip "\\iffalse \\ifx a b \\endcomment \\fi \\begin{itemize} \\fi");
      certified_ok "repeat-level1"
        (skip "\\iffalse \\loop\\ifnum0=1 \\repeat \\begin{itemize} \\fi");
      refused "repeat-level0" (skip "\\iffalse \\begin{itemize} \\repeat \\fi");
      refused "or-level0" (skip "\\iffalse \\begin{itemize} \\or \\fi");
      refused "else-level0" (skip "\\iffalse \\begin{itemize} \\else x\\fi");
      (* C4: the skipped span must be brace-balanced in TeX's skip-mode
         reading *)
      expect
        (certified (skip "\\iffalse x{ \\begin{itemize} \\fi }") = 0)
        (tag ^ " unbalanced span not certified");
      refused "ifx-at-undercount"
        (skip "\\iffalse\\ifx@a\\fi\\begin{itemize}\\fi");
      (* ^^ trips the A2 gate: the whole parse is the default one *)
      let hh = skip "\\iffalse ^^41 \\begin{itemize} \\fi" in
      same hh (tag ^ " hathat");
      nonempty (rd hh) (tag ^ " hathat error kept");
      let outer =
        doc ~pre:"\\outer\\def\\foo{x}\n"
          (para ^ "\\iffalse \\begin{itemize} \\fi")
      in
      refused "outer" outer;
      let clet =
        doc ~pre:"\\expandafter\\let\\csname x\\endcsname\\fi\n"
          (para ^ "\\iffalse \\begin{itemize} \\fi")
      in
      refused "computed-let-fi" clet);

  (* ── B: the window and the guards ─────────────────────────────── *)
  run "rd B guards: readiness = default" (fun tag ->
      (* each fails on laptop pdflatex; each is refused by one guard *)
      List.iter
        (fun (n, s) ->
          same s (tag ^ " " ^ n);
          expect (certified s = 0) (tag ^ " " ^ n ^ " not certified"))
        [
          ("c12 T in \\lstinline (C0)", c12);
          ("c13 delimited \\def", c13);
          ("c65 bracket scope", c65);
          ("c26 bracket scope", c26);
          ("c20 utf8_active", c20);
          ("c21 tilde_active", c21);
          ("c14b \\excludecomment", c14b);
          ("c31 G1 desync", c31);
          ("c29 G1 desync", c29);
        ];
      (* c17: certified, then G2 re-parses without (B) *)
      same c17 (tag ^ " c17 G2");
      match Validators.readiness_config ~source:c17 () with
      | None -> expect false (tag ^ " c17 config")
      | Some cfg ->
          let st = Parser_l2.readiness_stats cfg c17 in
          expect st.rs_reparsed (tag ^ " c17 re-parsed"));
  run "rd B bracket scope units" (fun tag ->
      let item body =
        doc
          ("\\begin{itemize}\n"
          ^ body
          ^ "\\begin{enumerate}\\fi\n\\item y\n\\end{itemize}")
      in
      nonempty (rd (item "\\item[{a]b} \\iffalse")) (tag ^ " braced ]");
      is_ (rd (item "\\item[a] x \\iffalse")) [] (tag ^ " closed [a]");
      let bof =
        doc ~pre:"\\newcommand{\\f}[1][x]{}\n"
          "Text [a\n\n\
           More text in a new paragraph.\n\
           \\iffalse\\begin{itemize}\\fi"
      in
      nonempty (rd bof) (tag ^ " opt_scope_bof");
      let para_reset =
        doc
          "Text [a\n\n\
           More text in a new paragraph.\n\
           \\iffalse\\begin{itemize}\\fi"
      in
      is_ (rd para_reset) [] (tag ^ " paragraph scope"));
  run "rd B window FAILS" (fun tag ->
      let w pre_t = doc (para ^ pre_t ^ "\\iffalse\\begin{itemize}\\fi") in
      List.iter
        (fun (n, s) ->
          nonempty (rd s) (tag ^ " " ^ n);
          expect (certified s = 0) (tag ^ " " ^ n ^ " not certified"))
        [
          ( "gobble",
            doc ~pre:"\\newcommand\\gobble[1]{}\n"
              (para ^ "\\gobble\\iffalse\\begin{itemize}\\fi") );
          ("section-opt", w "\\section[a]");
          ("section-star", w "\\section*");
          ("accent", w "\\'");
          ("at-gobble", w "\\@gobble");
          ("x-at", w "x@");
          ("e-acute", w "\xc3\xa9");
          ( "minipage-noarg",
            doc "\\begin{minipage}\\iffalse\\begin{itemize}\\fi\\end{minipage}"
          );
          ( "user-env",
            doc ~pre:"\\newenvironment{foo}{}{}\n"
              "\\begin{foo}\\iffalse\\begin{itemize}\\fi\\end{foo}" );
          ( "renewed-section",
            doc ~pre:"\\renewcommand{\\section}[2]{}\n"
              (para ^ "\\section{A}\\iffalse\\begin{itemize}\\fi") );
        ]);
  run "rd B window CERTIFIES" (fun tag ->
      List.iter
        (fun (n, s) ->
          is_ (rd s) [] (tag ^ " " ^ n);
          nonempty (df s) (tag ^ " " ^ n ^ " default"))
        [
          ( "section-label",
            doc "\\section{A}\\label{s}\\iffalse\\begin{itemize}\\fi" );
          ( "maketitle",
            doc ~pre:"\\title{T}\n" "\\maketitle\\iffalse\\begin{itemize}\\fi"
          );
          ("begin-document", doc "\\iffalse\\begin{itemize}\\fi");
          ( "minipage-width",
            doc
              "\\begin{minipage}{3cm}\\iffalse\\begin{itemize}\\fi\\end{minipage}"
          );
          ("text-blank-line", doc "Text.\n\n\\iffalse\\begin{itemize}\\fi");
          ( "chain",
            doc "\\iffalse a\\begin{itemize}\\fi\\iffalse b\\begin{itemize}\\fi"
          );
        ]);
  run "rd B positives (readiness [], default non-empty)" (fun tag ->
      (* each compiles on laptop pdflatex (p01 and p02 give rc 0 but no PDF:
         owner decision D3) *)
      List.iter
        (fun (n, s) ->
          is_ (rd s) [] (tag ^ " " ^ n);
          nonempty (df s) (tag ^ " " ^ n ^ " default"))
        [
          ("c25", c25);
          ("c27", c27);
          ("c45", c45);
          ("c50", c50);
          ("c56", c56);
          ("c57", c57);
          ("p01", p01);
          ("p04", p04);
          ("p05", p05);
          ("p20", p20);
          ("p21", p21);
          ("p23", p23);
          ("p28", p28);
          ("p29", p29);
          ("p34", p34);
          ("p36", p36);
          ("p37", p37);
          ("p38", p38);
          ("p59", p59);
          ("p62", p62);
        ]);
  run "rd B negatives (readiness non-empty)" (fun tag ->
      (* p25, p60 and p61 compile on laptop pdflatex (false NOT-READY on the
         safe side of the boundary); the others fail *)
      List.iter
        (fun (n, s) -> nonempty (rd s) (tag ^ " " ^ n))
        [
          ("p17", p17);
          ("p18", p18);
          ("p19", p19);
          ("p24", p24);
          ("p25", p25);
          ("p27", p27);
          ("p31", p31);
          ("p32", p32);
          ("p33", p33);
          ("p39", p39);
          ("p40", p40);
          ("p60", p60);
          ("p61", p61);
        ]);

  (* ── G1 and the url family: the impl probes of impl/prt/p ──────── *)
  run "rd G1: url, verb and verbatim-like ranges" (fun tag ->
      (* i06: a '%' inside a \url inside \footnote's argument is a TeX comment
         (fails, File ended while scanning use of \@footnotetext); the walker
         reads it as url text, so the parse desyncs at that url *)
      same i06 (tag ^ " i06 url-% in an argument");
      nonempty (rd i06) (tag ^ " i06 error kept");
      (* i17: a url without '%' in an argument keeps A' (compiles) *)
      is_ (rd i17) [] (tag ^ " i17");
      nonempty (df i17) (tag ^ " i17 default");
      (* i18: a url holding '%' at top level desyncs too (compiles: a false
         NOT-READY on the safe side) *)
      same i18 (tag ^ " i18");
      (* i19: \verb inside an argument (fails) *)
      same i19 (tag ^ " i19");
      (* i20: url-% inside a collected align body (fails) *)
      same i20 (tag ^ " i20");
      (* i03: a math opener inside \lstinline (fails); i09: the comment
         environment; i11: verbatim* (both fail): the walker's verbatim range is
         read live by Parser_l2, the main-loop guard desyncs *)
      same i03 (tag ^ " i03");
      nonempty (rd i03) (tag ^ " i03 error kept");
      same i09 (tag ^ " i09");
      same i11 (tag ^ " i11"));
  run "rd B impl probes" (fun tag ->
      (* i04: \url{x\fi} in dead text leaves a live '}' (fails, Too many }'s):
         C4 refuses the span *)
      expect (certified i04 = 0) (tag ^ " i04 not certified");
      nonempty (rd i04) (tag ^ " i04 error kept");
      (* i07: a url range is one unit (compiles) *)
      is_ (rd i07) [] (tag ^ " i07");
      expect (certified i07 = 1) (tag ^ " i07 certified");
      (* i08: \href{u} still owes its text argument (fails) *)
      expect (certified i08 = 0) (tag ^ " i08 not certified");
      nonempty (rd i08) (tag ^ " i08");
      (* i10: an Extra \else after a certified span: G2 (fails) *)
      nonempty (rd i10) (tag ^ " i10");
      (* i13: \\[2pt] then \iffalse; i15: \newcommand{\z}{w} then \iffalse (both
         compile) *)
      is_ (rd i13) [] (tag ^ " i13");
      is_ (rd i15) [] (tag ^ " i15"));

  (* ── PRT-001 reads the readiness parse ────────────────────────── *)
  let prt_sev s =
    List.find_map
      (fun (r : Validators.result) ->
        if r.id = "PRT-001" then Some r.severity else None)
      (Validators.run_all s)
  in
  run "PRT-001 on the readiness parse" (fun tag ->
      expect (prt_sev p03 = None) (tag ^ ": p03 silent");
      expect (prt_sev p04 = None) (tag ^ ": p04 silent");
      expect (prt_sev p06 = Some Validators.Error) (tag ^ ": p06 Error");
      expect (prt_sev c09 = Some Validators.Error) (tag ^ ": c09 Error"))

let () = finalise "partial-cst"
