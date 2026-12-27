(** Unit tests for DELIM validator rules (L1 delimiter matching). DELIM-001
    through DELIM-011. *)

open Latex_parse_lib
open Test_helpers

let () =
  (* ══════════════════════════════════════════════════════════════════════
     DELIM-001: Unmatched delimiters { } after expansion
     ══════════════════════════════════════════════════════════════════════ *)
  (* OPEN-010 (2026-09-02): DELIM-001 is DIRECTION- and POSITION-aware. A
     bare-group net-positive surplus is TeX's silently-closed end-group
     (measured: 38/40 real papers compile, zero brace-caused failures) and no
     longer fires; net-negative and fatal-POSITION surpluses (runaway macro
     argument, unclosed math group) still do. *)
  run "DELIM-001 silent on bare-group surplus (OPEN-010)" (fun tag ->
      expect
        (does_not_fire "DELIM-001" "hello { world")
        (tag ^ ": bare { is a silently closed group"));
  run "DELIM-001 fires on extra close brace" (fun tag ->
      expect (fires "DELIM-001" "hello } world") (tag ^ ": extra }"));
  run "DELIM-001 silent on nested bare surplus" (fun tag ->
      expect
        (does_not_fire "DELIM-001" "{{ text }")
        (tag ^ ": {{ text } is one silently closed group"));
  run "DELIM-001 fires on runaway macro argument (OPEN-010 pin)" (fun tag ->
      expect
        (fires "DELIM-001" "\\textbf{ never closed")
        (tag ^ ": argument-position surplus is Runaway argument, fatal"));
  run "DELIM-001 fires on unclosed math group (OPEN-010 pin)" (fun tag ->
      expect
        (fires "DELIM-001" "$a_{1$ and more text")
        (tag ^ ": surplus open inside math is error-halt"));
  run "DELIM-001 fires on second-argument surplus" (fun tag ->
      expect
        (fires "DELIM-001" "\\frac{a}{ oops")
        (tag ^ ": {-after-} is argument position"));
  run "DELIM-001 silent on whitelisted argless macro then group" (fun tag ->
      expect
        (does_not_fire "DELIM-001" "\\medskip{ x"
        && does_not_fire "DELIM-001" "\\fi{ x"
        && does_not_fire "DELIM-001" "\\tableofcontents{ x")
        (tag ^ ": measured rescue shapes stay silent"));
  run "DELIM-001 fires on net-negative count" (fun tag ->
      expect
        (fires_with_count "DELIM-001" "a } b } c {" 1)
        (tag ^ ": net -1 fires with count 1"));
  run "DELIM-001 clean: balanced braces" (fun tag ->
      expect
        (does_not_fire "DELIM-001" "\\textbf{hello} and {world}")
        (tag ^ ": balanced"));
  run "DELIM-001 clean: escaped braces" (fun tag ->
      expect
        (does_not_fire "DELIM-001" "a \\{ b \\} c")
        (tag ^ ": escaped braces ignored"));
  run "DELIM-001 clean: empty" (fun tag ->
      expect (does_not_fire "DELIM-001" "") (tag ^ ": empty"));

  (* ══════════════════════════════════════════════════════════════════════
     DELIM-002: Extra closing } detected
     ══════════════════════════════════════════════════════════════════════ *)
  run "DELIM-002 fires on leading close" (fun tag ->
      expect (fires "DELIM-002" "} hello") (tag ^ ": leading }"));
  run "DELIM-002 fires on double close" (fun tag ->
      expect (fires "DELIM-002" "{text}} rest") (tag ^ ": double close"));
  run "DELIM-002 count=2" (fun tag ->
      expect (fires_with_count "DELIM-002" "}} text" 2) (tag ^ ": count=2"));
  run "DELIM-002 clean: balanced" (fun tag ->
      expect (does_not_fire "DELIM-002" "{a} {b} {c}") (tag ^ ": balanced"));
  run "DELIM-002 clean: nested balanced" (fun tag ->
      expect (does_not_fire "DELIM-002" "{{a} {b}}") (tag ^ ": nested balanced"));

  (* ══════════════════════════════════════════════════════════════════════
     DELIM-003: Unmatched \left without \right
     ══════════════════════════════════════════════════════════════════════ *)
  run "DELIM-003 fires on left without right" (fun tag ->
      expect (fires "DELIM-003" "$\\left( x + y$") (tag ^ ": left without right"));
  run "DELIM-003 count=2" (fun tag ->
      expect
        (fires_with_count "DELIM-003" "$\\left( \\left[ x \\right] y$" 1)
        (tag ^ ": count=1 (one unmatched left)"));
  run "DELIM-003 clean: matched pair" (fun tag ->
      expect
        (does_not_fire "DELIM-003" "$\\left( x \\right)$")
        (tag ^ ": matched pair"));
  run "DELIM-003 clean: no math" (fun tag ->
      expect (does_not_fire "DELIM-003" "hello world") (tag ^ ": no math"));

  (* ══════════════════════════════════════════════════════════════════════
     DELIM-004: Unmatched \right without \left
     ══════════════════════════════════════════════════════════════════════ *)
  run "DELIM-004 fires on right without left" (fun tag ->
      expect
        (fires "DELIM-004" "$x + y \\right)$")
        (tag ^ ": right without left"));
  run "DELIM-004 clean: matched pair" (fun tag ->
      expect
        (does_not_fire "DELIM-004" "$\\left( x \\right)$")
        (tag ^ ": matched pair"));
  run "DELIM-004 clean: no math" (fun tag ->
      expect (does_not_fire "DELIM-004" "just text") (tag ^ ": no math"));

  (* ══════════════════════════════════════════════════════════════════════
     DELIM-005: Mismatched parenthesis sizing
     ══════════════════════════════════════════════════════════════════════ *)
  run "DELIM-005 fires on big vs Bigg mismatch" (fun tag ->
      expect
        (fires "DELIM-005" "$\\big\\left( x \\Bigg\\right)$")
        (tag ^ ": big vs Bigg"));
  run "DELIM-005 clean: consistent sizing" (fun tag ->
      expect
        (does_not_fire "DELIM-005" "$\\big\\left( x \\big\\right)$")
        (tag ^ ": consistent big"));
  run "DELIM-005 clean: no sizing" (fun tag ->
      expect
        (does_not_fire "DELIM-005" "$\\left( x \\right)$")
        (tag ^ ": no sizing commands"));

  (* ══════════════════════════════════════════════════════════════════════
     DELIM-006: \big delimiters in inline math
     ══════════════════════════════════════════════════════════════════════ *)
  run "DELIM-006 fires on \\big in $...$" (fun tag ->
      expect
        (fires "DELIM-006" "Inline $\\big( x \\big)$ text")
        (tag ^ ": big in inline"));
  run "DELIM-006 fires on \\bigl in \\(...\\)" (fun tag ->
      expect
        (fires "DELIM-006" "Inline \\(\\bigl( x \\bigr)\\) text")
        (tag ^ ": bigl in \\(\\)"));
  run "DELIM-006 clean: \\big in display \\[...\\]" (fun tag ->
      expect
        (does_not_fire "DELIM-006" "Display \\[\\big( x \\big)\\]")
        (tag ^ ": big in display ok"));
  run "DELIM-006 clean: no big commands" (fun tag ->
      expect (does_not_fire "DELIM-006" "$x + y$") (tag ^ ": no big commands"));

  (* ══════════════════════════════════════════════════════════════════════
     DELIM-007: Unmatched \langle / \rangle
     ══════════════════════════════════════════════════════════════════════ *)
  run "DELIM-007 fires on unmatched langle" (fun tag ->
      expect
        (fires "DELIM-007" "$\\langle x, y$")
        (tag ^ ": langle without rangle"));
  run "DELIM-007 fires on unmatched rangle" (fun tag ->
      expect
        (fires "DELIM-007" "$x, y \\rangle$")
        (tag ^ ": rangle without langle"));
  run "DELIM-007 count=2" (fun tag ->
      expect
        (fires_with_count "DELIM-007" "$\\langle a \\langle b \\rangle$" 1)
        (tag ^ ": count=1 (one extra langle)"));
  run "DELIM-007 clean: matched pair" (fun tag ->
      expect
        (does_not_fire "DELIM-007" "$\\langle x, y \\rangle$")
        (tag ^ ": matched pair"));
  run "DELIM-007 clean: no angle brackets" (fun tag ->
      expect (does_not_fire "DELIM-007" "$x + y$") (tag ^ ": no angles"));

  (* ══════════════════════════════════════════════════════════════════════
     DELIM-008: Empty \left. ... \right. pair
     ══════════════════════════════════════════════════════════════════════ *)
  run "DELIM-008 fires on left. right." (fun tag ->
      expect (fires "DELIM-008" "$\\left. \\right.$") (tag ^ ": left. right."));
  run "DELIM-008 clean: left( right." (fun tag ->
      expect
        (does_not_fire "DELIM-008" "$\\left( x \\right.$")
        (tag ^ ": left( right. ok (one-sided)"));
  run "DELIM-008 clean: no invisible delimiters" (fun tag ->
      expect
        (does_not_fire "DELIM-008" "$\\left( x \\right)$")
        (tag ^ ": normal delimiters"));

  (* ══════════════════════════════════════════════════════════════════════
     DELIM-009: Nested delimiter type mismatch
     ══════════════════════════════════════════════════════════════════════ *)
  run "DELIM-009 fires on {(})" (fun tag ->
      expect (fires "DELIM-009" "${ ( } )$") (tag ^ ": { ( } ) mismatch"));
  run "DELIM-009 fires on (]" (fun tag ->
      expect (fires "DELIM-009" "$( x ]$") (tag ^ ": ( closed with ]"));
  run "DELIM-009 clean: proper nesting" (fun tag ->
      expect (does_not_fire "DELIM-009" "${ ( x ) }$") (tag ^ ": proper nesting"));
  run "DELIM-009 clean: single type" (fun tag ->
      expect (does_not_fire "DELIM-009" "${x}$") (tag ^ ": single type"));

  (* ══════════════════════════════════════════════════════════════════════
     DELIM-010: Display math uses \big instead of \Big
     ══════════════════════════════════════════════════════════════════════ *)
  run "DELIM-010 fires on \\big in \\[...\\]" (fun tag ->
      expect
        (fires "DELIM-010" "\\[\\big( x \\big)\\]")
        (tag ^ ": big in display math"));
  run "DELIM-010 fires on \\big in equation env" (fun tag ->
      expect
        (fires "DELIM-010" "\\begin{equation}\\big( x \\big)\\end{equation}")
        (tag ^ ": big in equation"));
  run "DELIM-010 clean: \\Big in display" (fun tag ->
      expect
        (does_not_fire "DELIM-010" "\\[\\Big( x \\Big)\\]")
        (tag ^ ": Big in display ok"));
  run "DELIM-010 clean: no sizing" (fun tag ->
      expect (does_not_fire "DELIM-010" "\\[x + y\\]") (tag ^ ": no sizing"));

  (* ══════════════════════════════════════════════════════════════════════
     DELIM-011: \middle without \left...\right pair
     ══════════════════════════════════════════════════════════════════════ *)
  run "DELIM-011 fires on middle without left/right" (fun tag ->
      expect
        (fires "DELIM-011" "$x \\middle| y$")
        (tag ^ ": middle without pair"));
  run "DELIM-011 clean: middle inside left/right" (fun tag ->
      expect
        (does_not_fire "DELIM-011" "$\\left\\{ x \\middle| y \\right\\}$")
        (tag ^ ": middle inside pair"));
  run "DELIM-011 clean: no middle" (fun tag ->
      expect (does_not_fire "DELIM-011" "$x + y$") (tag ^ ": no middle"));

  (* ══════════════════════════════════════════════════════════════════════
     Cross-cutting edge cases
     ══════════════════════════════════════════════════════════════════════ *)
  run "empty input: no DELIM rules fire" (fun tag ->
      let results = Validators.run_all "" in
      let delim_fires =
        List.filter
          (fun (r : Validators.result) ->
            String.length r.id >= 6 && String.sub r.id 0 6 = "DELIM-")
          results
      in
      expect (delim_fires = []) (tag ^ ": no fires on empty"));

  run "clean LaTeX: no DELIM rules fire" (fun tag ->
      let src =
        "\\documentclass{article}\n\
         \\begin{document}\n\
         Hello $x + y = z$ world.\n\
         \\end{document}"
      in
      let results = Validators.run_all src in
      let delim_fires =
        List.filter
          (fun (r : Validators.result) ->
            String.length r.id >= 6 && String.sub r.id 0 6 = "DELIM-")
          results
      in
      expect (delim_fires = []) (tag ^ ": no fires on clean doc"));

  run "all 11 DELIM rules registered" (fun tag ->
      (* Verify each rule fires on trigger input *)
      expect (fires "DELIM-001" "\\textbf{") (tag ^ ": DELIM-001");
      expect (fires "DELIM-002" "}") (tag ^ ": DELIM-002");
      expect (fires "DELIM-003" "$\\left($") (tag ^ ": DELIM-003");
      expect (fires "DELIM-004" "$\\right)$") (tag ^ ": DELIM-004");
      expect (fires "DELIM-007" "$\\langle$") (tag ^ ": DELIM-007");
      expect (fires "DELIM-008" "$\\left. \\right.$") (tag ^ ": DELIM-008");
      expect (fires "DELIM-009" "$( ]$") (tag ^ ": DELIM-009");
      expect (fires "DELIM-011" "$\\middle|$") (tag ^ ": DELIM-011"));

  run "precondition_of_rule_id: DELIM -> L1" (fun tag ->
      expect
        (Validators.precondition_of_rule_id "DELIM-001" = Validators.L1)
        (tag ^ ": DELIM-001 is L1");
      expect
        (Validators.precondition_of_rule_id "DELIM-011" = Validators.L1)
        (tag ^ ": DELIM-011 is L1"));

  (* ══════════════════════════════════════════════════════════════════════
     CONTROL-WORD BOUNDARY (v27.1.63)

     DELIM-003/004/011 counted \left and \right with count_substring, which has
     no notion of where a control word ends. \rightarrow therefore counted as
     \right and \leftarrow as \left, so $A \rightarrow B$ was rejected while
     pdflatex exits 0 — verified against pdfTeX 3.141592653-2.6-1.40.29. On a
     70-paper real-corpus sample this one defect drove 20 of 39 over-rejections.

     The doubled-escape cases are the OTHER direction: in [$a \\left( b
     \right)$] the [\\] is a line break and [left] is ordinary text, so there is
     a genuine unmatched \right. count_substring found "\left" inside "\\left",
     scored the segment balanced, and stayed silent — a FALSE-READY. pdflatex:
     exit 1, "! Extra \right.", no PDF.
     ══════════════════════════════════════════════════════════════════════ *)
  List.iter
    (fun cw ->
      run
        ("DELIM-003/004 clean: \\" ^ cw ^ " is not \\left or \\right")
        (fun tag ->
          let src = "$A \\" ^ cw ^ " B$" in
          expect (does_not_fire "DELIM-003" src) (tag ^ ": DELIM-003 silent");
          expect (does_not_fire "DELIM-004" src) (tag ^ ": DELIM-004 silent")))
    [
      "rightarrow";
      "leftarrow";
      "leftrightarrow";
      "Rightarrow";
      "Leftarrow";
      "Leftrightarrow";
      "longrightarrow";
      "longleftarrow";
      "rightharpoonup";
      "leftharpoonup";
      "rightleftharpoons";
      "rightsquigarrow";
      "leftroot";
    ];

  run "DELIM-003/004 clean: arrows do not perturb a matched pair" (fun tag ->
      expect
        (does_not_fire "DELIM-003" "$\\left( a \\rightarrow b \\right)$")
        (tag ^ ": DELIM-003 silent");
      expect
        (does_not_fire "DELIM-004" "$\\left( a \\rightarrow b \\right)$")
        (tag ^ ": DELIM-004 silent"));

  run "DELIM-003 still fires when an arrow is present" (fun tag ->
      expect
        (fires "DELIM-003" "$\\left( a \\rightarrow b$")
        (tag ^ ": genuine unmatched \\left"));

  run "DELIM-004 fires on a doubled escape (was a false-READY)" (fun tag ->
      (* pdflatex: exit 1, "! Extra \right.", no output PDF. *)
      expect
        (fires "DELIM-004" "$a \\\\left( b \\right)$")
        (tag ^ ": \\\\ is a line break, so `left` is text"));

  run "DELIM-011 clean: \\middleware is not \\middle" (fun tag ->
      expect
        (does_not_fire "DELIM-011" "$x \\middleware y$")
        (tag ^ ": control word boundary"));

  (* Combined: document with multiple delimiter issues *)
  run "combined: multiple DELIM rules fire" (fun tag ->
      let src =
        "Text \\emph{ unclosed.\n$\\left( no right$\n$\\langle missing$\n"
      in
      expect (fires "DELIM-001" src) (tag ^ ": DELIM-001 fires");
      expect (fires "DELIM-003" src) (tag ^ ": DELIM-003 fires");
      expect (fires "DELIM-007" src) (tag ^ ": DELIM-007 fires"))

(* ══════════════════════════════════════════════════════════════════════
   2026-11-27 belt work: DELIM-003/004/011 read [Lr_walk], an exact walk of
   TeX's \left / \right / \middle conditions (design math as revised by its
   check, ~/.cache/lp-belt-2026-11-27/{design,check}/math). Every expectation is
   a probe there, graded on laptop pdflatex (TeX Live 2026), not on the pinned
   oracle. "+" below means preamble + body of a document.
   ══════════════════════════════════════════════════════════════════════ *)
type lr_expect = F of string | S of string | N of string * int | E of string

let lr_doc ?(pre = "") body =
  "\\documentclass{article}\n"
  ^ pre
  ^ "\n\\begin{document}\n"
  ^ body
  ^ "\n\\end{document}\n"

let lr_check name src exps =
  run name (fun tag ->
      List.iter
        (fun e ->
          match e with
          | F id -> expect (fires id src) (tag ^ ": " ^ id ^ " fires")
          | S id -> expect (does_not_fire id src) (tag ^ ": " ^ id ^ " silent")
          | N (id, n) ->
              expect
                (fires_with_count id src n)
                (Printf.sprintf "%s: %s count %d" tag id n)
          | E id -> (
              match find_result id src with
              | Some r ->
                  expect
                    (r.Validators.severity = Validators.Error)
                    (tag ^ ": " ^ id ^ " is an Error")
              | None -> expect false (tag ^ ": " ^ id ^ " fires")))
        exps)

let d3 = "DELIM-003"
and d4 = "DELIM-004"
and d11 = "DELIM-011"

let () =
  (* base 1-3: comments and verbatim-like text are never analysed (s01, s02,
     s03, s05, s06; s01 compiles, s02/s03 fail) *)
  lr_check "lr base1 comment" {q|% see $\left($ here|q} [ S d3 ];
  lr_check "lr base2 $$ left" {q|$$\left( x$$|q} [ F d3 ];
  lr_check "lr base2 $$ right" {q|$$x\right)$$|q} [ F d4 ];
  lr_check "lr base3 verb" {q|\verb|$\left($||q} [ S d3 ];
  lr_check "lr base3 verbatim" "\\begin{verbatim}\n$\\left( x$\n\\end{verbatim}"
    [ S d3 ];
  lr_check "lr base3 comment env"
    "\\begin{comment}\n$\\left( x$\n\\end{comment}" [ S d3 ];
  lr_check "lr base3 filecontents"
    "\\begin{filecontents}{a.tex}\n$\\left( x$\n\\end{filecontents}" [ S d3 ];
  (* base 4-5: alignment cells (s07, s11-s24, s42, s57, s103-s105, s119-s121) *)
  lr_check "lr base4 eqnarray*"
    {q|\begin{eqnarray*}\left( x &=& y\end{eqnarray*}|q} [ F d3 ];
  List.iter
    (fun (nm, src) -> lr_check ("lr base5 " ^ nm) src [ F d3; F d4 ])
    [
      ("align &", {q|\begin{align}\left( a & b \right)\end{align}|q});
      ("align \\\\", {q|\begin{align}\left( a \\ b \right)\end{align}|q});
      ("gather", {q|\begin{gather}\left( a \\ b \right)\end{gather}|q});
      ("multline*", {q|\begin{multline*}\left( a \\ b \right)\end{multline*}|q});
      ("flalign", {q|\begin{flalign}\left( a & b \right)\end{flalign}|q});
      ("alignat", {q|\begin{alignat}{2}\left( a & b \right)\end{alignat}|q});
      ("eqnarray", {q|\begin{eqnarray}\left( a & b \right)\end{eqnarray}|q});
      ( "split",
        {q|\begin{equation}\begin{split}\left( a \\ b \right)\end{split}\end{equation}|q}
      );
      ("aligned", {q|$\begin{aligned}\left( a \\ b \right)\end{aligned}$|q});
      ("array &", {q|$\begin{array}{cc}\left( a & b \right)\end{array}$|q});
      ("array \\\\", {q|$\begin{array}{c}\left( a \\ b \right)\end{array}$|q});
      ("pmatrix", {q|$\begin{pmatrix}\left( a & b \right)\end{pmatrix}$|q});
      ( "smallmatrix",
        {q|$\begin{smallmatrix}\left( a & b \right)\end{smallmatrix}$|q} );
      ("cases &", {q|$\begin{cases}\left( a & b \right)\end{cases}$|q});
      ("cases \\\\", {q|$\begin{cases}\left( a \\ b \right)\end{cases}$|q});
      ( "subarray",
        {q|$\sum_{\begin{subarray}{c}\left( a \\ b \right)\end{subarray}} x$|q}
      );
      ("substack", {q|$\sum_{\substack{\left( a \\ b \right)}} x$|q});
      ( "intertext",
        {q|\begin{align}\left( a \intertext{and} b \right)\end{align}|q} );
      ("\\\\*", {q|\begin{align}\left( a \\* b \right)\end{align}|q});
      ("\\\\[2pt]", {q|\begin{align}\left( a \\[2pt] b \right)\end{align}|q});
      ("nonumber", {q|\begin{align}\left( a \nonumber \\ b \right)\end{align}|q});
    ];
  (* base 6: what compiles stays silent *)
  List.iter
    (fun (nm, src) -> lr_check ("lr base6 " ^ nm) src [ S d3; S d4 ])
    [
      ( "per-row null delimiters",
        {q|\begin{align}a &= \left( b \right. \\ &\quad \left. c \right)\end{align}|q}
      );
      ( "\\\\ in equation",
        {q|\begin{equation}\left( a \\ b \right)\end{equation}|q} );
      ("\\\\ in \\[", {q|\[ \left( a \\ b \right) \]|q});
      ( "array inside",
        {q|$\left( \begin{array}{cc} a & b \\ c & d \end{array} \right)$|q} );
      ( "split inside",
        {q|\begin{equation}\left( \begin{split} a &= b \\ c &= d \end{split} \right)\end{equation}|q}
      );
      ( "brace case",
        {q|\begin{align*} f &= \left\{ \begin{array}{ll} 1 & x>0 \\ 0 & \text{else} \end{array} \right. \end{align*}|q}
      );
      ("evaluated at", {q|$\left. \frac{df}{dx} \right|_{x=0}$|q});
    ];
  (* base 7: group crossings (s26b, s27, s96, s97, s43, s73b, s44b) *)
  List.iter
    (fun (nm, src) -> lr_check ("lr base7 " ^ nm) src [ F d3; F d4 ])
    [
      ("brace", {q|${\left( x} \right)$|q});
      ("frac", {q|$\frac{\left( a}{b \right)}$|q});
      ("mathbf", {q|$\mathbf{\left( x} \right)$|q});
      ("script", {q|$x^{\left( a} \right)$|q});
      ("begingroup", {q|$\begingroup \left( x \endgroup \right)$|q});
      ("bgroup", {q|$\bgroup \left( x \egroup \right)$|q});
      ( "user env",
        lr_doc ~pre:{q|\newenvironment{foo}{}{}|q}
          {q|$\begin{foo}\left( x \end{foo}\right)$|q} );
    ];
  (* base 8-9 *)
  lr_check "lr base8 right in comment" "$\\left( x % \\right)\n$" [ F d3 ];
  lr_check "lr base8 extra right in comment" "$\\left( x \\right)% \\right)\n$"
    [ S d3; S d4 ];
  lr_check "lr base9 null pair" {q|$\left. x \right|$|q} [ S d3; S d4 ];
  lr_check "lr base9 null open" {q|$\left. x$|q} [ F d3 ];
  (* base 10: DELIM-011 at Error (s30b-s30d, s56, s95, s118 fail) *)
  List.iter
    (fun (nm, src) -> lr_check ("lr base10 " ^ nm) src [ F d11; E d11 ])
    [
      ("bare", {q|$a \middle| b$|q});
      ("after pair", {q|$\left( a \right) \middle| b$|q});
      ("in brace", {q|$\left( {a \middle| b} \right)$|q});
      ("braced middle", {q|$\left( a {\middle|} b \right)$|q});
      ("in frac", {q|$\left( \frac{a \middle| b}{c} \right)$|q});
      ("next cell", {q|\begin{align}\left( a \right. & \middle| b\end{align}|q});
    ];
  (* base 11: DELIM-011 silent (s30a, s39, s67, s92, s93, c08, m41, g01) *)
  List.iter
    (fun (nm, src) -> lr_check ("lr base11 " ^ nm) src [ S d11 ])
    [
      ("two middles", {q|$\left( a \middle| b \middle| c \right)$|q});
      ("nested", {q|$\left( \left[ a \right] \middle| b \right)$|q});
      ("null delims", {q|$\left. a \middle/ b \right.$|q});
      ("ensuremath", {q|$\left( a \ensuremath{\middle|} b \right)$|q});
      ( "Set macro",
        lr_doc ~pre:{q|\newcommand{\Set}[1]{\left\{#1\right\}}|q}
          {q|$\Set{x \middle| x>0}$|q} );
      ( "paren macro",
        lr_doc ~pre:{q|\newcommand{\paren}[1]{\left(#1\right)}|q}
          {q|$\paren{a \middle| b}$|q} );
      ( "paired delimiter",
        lr_doc
          ~pre:
            {q|\usepackage{mathtools}\DeclarePairedDelimiter{\abs}{\lvert}{\rvert}|q}
          {q|$\abs*{a \middle| b}$|q} );
      ( "physics qty",
        lr_doc ~pre:{q|\usepackage{physics}|q} {q|$\qty( a \middle| b )$|q} );
      ( "column spec",
        lr_doc ~pre:{q|\usepackage{array}|q}
          {q|$\begin{array}{>{\left(}c<{\right)}} a \middle| b \end{array}$|q}
      );
    ];
  (* base 12: boxes and $ inside boxes (OPEN-049; s31c, s116, m42, s61) *)
  lr_check "lr base12 mbox inner $" {q|$\left( a \mbox{ if $x>0$ } \right)$|q}
    [ S d3; S d4 ];
  lr_check "lr base12 text $$" {q|$\left( \text{$$x$$} \right)$|q}
    [ S d3; S d4 ];
  lr_check "lr base12 hbox to" {q|$\left( a \hbox to 2cm{$b$} \right)$|q}
    [ S d3; S d4 ];
  lr_check "lr base12 text inner left" {q|$\text{$\left($} \right)$|q}
    [ F d3; F d4 ];
  lr_check "lr base12 hbox nested" {q|$\hbox{$\left( x$}$|q} [ F d3 ];
  (* base 13: definitions and macros *)
  lr_check "lr base13 unused def"
    (lr_doc ~pre:{q|\newcommand{\foo}{$\left( x$}|q} "x")
    [ S d3 ];
  lr_check "lr base13 alias"
    (lr_doc ~pre:{q|\newcommand{\lb}{\left(}|q} {q|$\lb x \right)$|q})
    [ S d3; S d4 ];
  lr_check "lr base13 let alias"
    (lr_doc ~pre:{q|\let\lb\left|q} {q|$\lb( x \right)$|q})
    [ S d3; S d4 ];
  lr_check "lr base13 def paren open"
    (lr_doc ~pre:{q|\def\({\left(}\def\){\right)}|q} {q|$\( a$|q})
    [ F d3 ];
  lr_check "lr base13 def paren pair"
    (lr_doc ~pre:{q|\def\({\left(}\def\){\right)}|q}
       {q|$\( a \) + \left( b \right)$|q})
    [ S d3; S d4 ];
  lr_check "lr base13 rp expanded"
    (lr_doc ~pre:{q|\newcommand{\rp}{\right)\,}|q} {q|$\left( x \rp$|q})
    [ S d3; S d4 ];
  lr_check "lr base13 csname def"
    (lr_doc ~pre:{q|\expandafter\def\csname myrp\endcsname{\right)}|q}
       {q|$\left( x \myrp$|q})
    [ S d3; S d4 ];
  lr_check "lr base13 be alias open"
    (lr_doc
       ~pre:
         {q|\newcommand{\be}{\begin{equation}}\newcommand{\ee}{\end{equation}}|q}
       {q|\be \left( x \ee|q})
    [ F d3 ];
  lr_check "lr base13 be alias closed"
    (lr_doc
       ~pre:
         {q|\newcommand{\be}{\begin{equation}}\newcommand{\ee}{\end{equation}}|q}
       {q|\be \left( x \right) \ee|q})
    [ S d3; S d4 ];
  lr_check "lr base13 alias env"
    (lr_doc ~pre:{q|\newenvironment{eq}{\begin{equation}}{\end{equation}}|q}
       {q|\begin{eq}\left( a\end{eq}|q})
    [ F d3 ];
  lr_check "lr base13 ignore arg"
    (lr_doc ~pre:{q|\newcommand{\ignore}[1]{}|q} {q|\ignore{$\left( x$}|q})
    [ S d3 ];
  (* 2026-11-28 (final fix round, review false_ready F1): where the walk
     abstains, the rule falls back to the pre-change per-segment count, so the
     cases below get the BASELINE verdict again. Where the document compiles
     that is the baseline's false NOT-READY returning (the honest price of
     "undecided is not clean"); probes final/p/lr_*, laptop pdflatex. *)
  lr_check "lr base13 delimited in math (G11: baseline, compiles)"
    (lr_doc ~pre:{q|\def\foo#1.{}|q} {q|$\foo \left( x . y$|q})
    [ F d3 ];
  lr_check "lr base13 delimited in text (G11: baseline, compiles)"
    (lr_doc ~pre:{q|\def\pt(#1,#2){}|q} {q|\pt(a,$\left( x$)|q})
    [ F d3 ];
  (* base 14: conditionals (s36, m07, m09, m08, s108, m23, m36) *)
  lr_check "lr base14 iffalse" {q|\iffalse $\left( x$ \fi|q} [ S d3 ];
  lr_check "lr base14 iftrue else" {q|\iftrue $a$ \else $\left( b$ \fi|q}
    [ S d3 ];
  lr_check "lr base14 newif in dead"
    (lr_doc ~pre:{q|\newif\ifdraft|q} {q|\iffalse \ifdraft $\left($ \fi \fi|q})
    [ S d3 ];
  lr_check "lr base14 live in math (segment abstains: baseline, compiles)"
    {q|$\left( a \ifnum1=1 \right) \else \right] \fi$|q} [ S d3; F d4 ];
  lr_check "lr base14 ifthenelse branch"
    (lr_doc ~pre:{q|\usepackage{ifthen}|q}
       {q|\ifthenelse{1=1}{$a$}{$\left( b$}|q})
    [ S d3 ];
  lr_check "lr base14 ifthenelse in math (segment abstains: baseline, compiles)"
    {q|$\ifthenelse{1=1}{\left(}{\left[} x \right)$|q} [ F d3; S d4 ];
  lr_check "lr base14 unknown if in dead (G8: baseline, compiles)"
    {q|\iffalse \ifweird $\left($ \fi|q} [ F d3 ];
  (* base 15 *)
  lr_check "lr base15 ensuremath in math" {q|$\ensuremath{\left(} x \right)$|q}
    [ S d3; S d4 ];
  lr_check "lr base15 ensuremath in text" {q|Text \ensuremath{\left( x} more|q}
    [ F d3 ];
  (* base 16: the walk stops at \end{document}; titles (s55, s106, s107) *)
  lr_check "lr base16 after end"
    "\\begin{document}x\\end{document}\n$\\left( x$" [ S d3 ];
  lr_check "lr base16 title no maketitle"
    (lr_doc ~pre:{q|\title{$\left( x$}|q} "Text.")
    [ S d3 ];
  lr_check "lr base16 title maketitle"
    (lr_doc ~pre:{q|\title{$\left( x$}|q} "\\maketitle\nText.")
    [ F d3 ];
  (* base 17: tabular cells *)
  lr_check "lr base17 tabular cell"
    {q|\begin{tabular}{cc} $\left( a & b \right)$ \end{tabular}|q} [ F d3 ];
  lr_check "lr base17 column spec math"
    (lr_doc ~pre:{q|\usepackage{array}|q}
       {q|\begin{tabular}{>{$}c<{$}} \left( x \right) \end{tabular}|q})
    [ S d3; S d4 ];
  (* base 18: mleftright (s114, m25) *)
  lr_check "lr base18 mleft mright" {q|$\mleft( x \mright)$|q} [ S d3; S d4 ];
  lr_check "lr base18 mleft right" {q|$\mleft( x \right)$|q} [ F d3 ];
  lr_check "lr base18 mright alone" {q|$x \mright)$|q} [ F d4 ];
  (* 2026-11-28 (review false_ready F1, probe c05): \mleftright does not close a
     \left: "Missing \right. inserted", rc 1. The walk abstains; the fallback
     fires, as the baseline did. *)
  lr_check "lr base18 mleftright cmd (c05 fails)" {q|\mleftright $\left( x$|q}
    [ F d3 ];
  lr_check "lr base18 mleftright cmd, closed (c05c compiles)"
    {q|\mleftright $\left( x \right)$|q} [ S d3; S d4 ];
  (* base 19: packages and catcodes (c18, m17, g02) *)
  lr_check "lr base19 nath (G5: baseline)"
    (lr_doc ~pre:{q|\usepackage{nath}|q} {q|$\left( x$|q})
    [ F d3 ];
  lr_check "lr base19 beamer overlay"
    "\\documentclass{beamer}\n\
     \\begin{document}\n\
     \\begin{frame}\n\
     $\\only<1>{\\left(} x \\only<1>{\\right)}$\n\
     \\end{frame}\n\
     \\end{document}\n"
    [ S d3; S d4 ];
  lr_check "lr base19 catcode (G1: baseline)"
    (lr_doc ~pre:{q|\catcode`\$=12|q} {q|$\left($|q})
    [ F d3 ];
  (* G1 (a comment-blanking breaker) leaves the whole document undecided: the
     verbatim case compiles and is the baseline's false NOT-READY; the breaker
     elsewhere with a live unclosed \left fails (c71, c01: "Missing \right.
     inserted", rc 1) and must not pass. *)
  lr_check "lr base19 fancyvrb env (G1: baseline, compiles)"
    (lr_doc
       ~pre:
         {q|\usepackage{fancyvrb}\DefineVerbatimEnvironment{code}{Verbatim}{}|q}
       "\\begin{code}\n$\\left( x$\n\\end{code}")
    [ F d3 ];
  lr_check "lr base19 fancyvrb env, live left outside (c71 fails)"
    (lr_doc
       ~pre:
         {q|\usepackage{fancyvrb}\DefineVerbatimEnvironment{code}{Verbatim}{}|q}
       "\\begin{code}\nx\n\\end{code}\nText $\\left( x$ more.")
    [ F d3 ];
  lr_check "lr base19 Verb breaker, live left (c01 fails)"
    (lr_doc ~pre:{q|\usepackage{fancyvrb}|q}
       "Code \\Verb|x| here.\nText $\\left( x$ more.")
    [ F d3 ];
  lr_check "lr base19 Verb breaker, closed (c01c compiles)"
    (lr_doc ~pre:{q|\usepackage{fancyvrb}|q}
       "Code \\Verb|x| here.\nText $\\left( x \\right)$ more.")
    [ S d3; S d4 ];
  (* G4 is positional: a tainted macro used BEFORE the bad formula leaves the
     rest undecided (c30b fails: "Missing \right. inserted", rc 1) *)
  lr_check "lr base19 ifmmode macro used before (c30b fails)"
    (lr_doc
       ~pre:{q|\newcommand\vect[1]{\ifmmode\mathbf{#1}\else\textbf{#1}\fi}|q}
       {q|$\vect{v}$ and $\left( x$ here.|q})
    [ F d3 ];
  lr_check "lr base19 ifmmode macro used before, closed (c30f compiles)"
    (lr_doc
       ~pre:{q|\newcommand\vect[1]{\ifmmode\mathbf{#1}\else\textbf{#1}\fi}|q}
       {q|$\vect{v}$ and $\left( x \right)$ here.|q})
    [ S d3; S d4 ];
  lr_check "lr base19 DELIM-004 after a tainted macro (c73 fails)"
    (lr_doc
       ~pre:{q|\newcommand\vect[1]{\ifmmode\mathbf{#1}\else\textbf{#1}\fi}|q}
       {q|$\vect{v}$ and $x \right)$ here.|q})
    [ F d4 ];
  (* an \end{document} TeX does not execute does not stop the walk (review
     false_ready F4, c77: "Missing \right. inserted", rc 1) *)
  lr_check "lr base16 gobbled end (c77 fails)"
    (lr_doc ~pre:{q|\makeatletter|q} {q|\@gobble\end{document} $\left( x$|q})
    [ F d3 ];
  lr_check "lr base16 end in a live conditional (c80)"
    (lr_doc ~pre:{q|\newif\ifshort|q}
       {q|Main text. \ifshort\end{document}\fi
Appendix $\left( x$ here.|q})
    [ F d3 ];
  (* base 20: text-box events *)
  lr_check "lr base20 text box" {q|$\text{\left(} x$|q} [ F d3 ];
  lr_check "lr base20 tag" {q|\begin{equation} x \tag{\left(} \end{equation}|q}
    [ F d3 ];
  (* base 21: counts *)
  lr_check "lr base21 count one" {q|$\left( \left[ x \right] y$|q} [ N (d3, 1) ];
  lr_check "lr base21 cell counts"
    {q|\begin{align}\left( a & b \right)\end{align}|q}
    [ N (d3, 1); N (d4, 1) ];
  (* ── revised design (REV n), probes x01-x65 of check/math ── *)
  let ams = "\\usepackage{amsmath}" in
  lr_check "lr T1 ams \\\\ newline [ (x01)"
    (lr_doc ~pre:ams
       "\\begin{align}\n\
       \ f &= g \\\\\n\
       \ [0, 1) \\ni t &\\mapsto \\left( x[t] + 1 \\right)\n\
        \\end{align}")
    [ S d3; S d4; S d11 ];
  List.iter
    (fun (nm, pre, body) ->
      lr_check ("lr T2 " ^ nm) (lr_doc ~pre body) [ S d3; S d4; S d11 ])
    [
      ( "cases (x04)",
        ams,
        "$\\begin{cases} a & b \\\\\n\
        \ [0, 1) \\ni \\left( x[t] \\right) & c\\end{cases}$" );
      ( "aligned (x36)",
        ams,
        "$\\begin{aligned} f &= g \\\\\n\
        \ [0, 1) &\\ni \\left( x[t] \\right)\\end{aligned}$" );
      ( "multline (x53)",
        ams,
        "\\begin{multline} f = g \\\\\n\
        \ [0, 1) \\ni \\left( x[t] \\right)\\end{multline}" );
      ( "dcases (x60)",
        "\\usepackage{mathtools}",
        "$\\begin{dcases} a & b \\\\\n\
        \ [0, 1) \\ni \\left( x[t] \\right) & c\\end{dcases}$" );
      ( "pmatrix (x62)",
        ams,
        "$\\begin{pmatrix} a & b \\\\\n\
        \ [0, \\left( b] \\right) & c\\end{pmatrix}$" );
      ( "gathered (x64)",
        ams,
        "$\\begin{gathered} f = g \\\\\n\
        \ [0, 1) \\ni \\left( x[t] \\right)\\end{gathered}$" );
    ];
  lr_check "lr T3 middle (x58)"
    (lr_doc ~pre:ams
       "\\begin{align}\n\
       \ f &= g \\\\\n\
       \ [0, 1) \\ni t &\\mapsto \\left( x[t] \\middle| y \\right)\n\
        \\end{align}")
    [ S d4; S d11 ];
  lr_check "lr T4 hidden open (x02)"
    (lr_doc ~pre:ams
       "\\begin{align}\n\
       \ f &= g \\\\\n\
       \ [0, 1) &\\ni \\left( x\n\
        \\end{align}\n\
        see [2].\n\n\
        More.")
    [ F d3 ];
  lr_check "lr T5 [2pt] (x35)"
    (lr_doc ~pre:ams
       "\\begin{align}\n\
       \ a &= \\left( b \\right) \\\\[2pt]\n\
       \ c &= d\n\
        \\end{align}")
    [ S d3; S d4 ];
  lr_check "lr T6 comment-joined [ (x57b)"
    (lr_doc ~pre:ams
       "\\begin{align}\n a &= b \\\\%\n  [x, \\left( c] \\right)\n\\end{align}")
    [ S d4 ];
  lr_check "lr T7 gather takes no [ (x05)"
    (lr_doc ~pre:ams
       "\\begin{gather}\n\
        [0,1) \\ni x\n\
        \\end{gather}\n\
        see [2].\n\n\
        Later $\\left( y$ here.")
    [ F d3 ];
  lr_check "lr T8 $%newline$ is $$ (x06)" "Text\n$%\n$\\left( x$$\nmore."
    [ F d3 ];
  let given = {q|\newcommand{\given}{\,\middle|\,}|q} in
  lr_check "lr T9 given expanded (x38)"
    (lr_doc ~pre:given
       "Broken $\\left( y$ here.\n\nLater $\\left( a \\given b \\right)$.")
    [ N (d3, 1); S d11 ];
  lr_check "lr T10 given first (x55)"
    (lr_doc ~pre:given
       "Later $\\left( a \\given b \\right)$.\n\nBroken $\\left( y$ here.")
    [ F d3 ];
  lr_check "lr T11 given bare"
    (lr_doc ~pre:given "$a \\given b$")
    [ F d11; E d11 ];
  lr_check "lr T12 ifthenelse in dead (x40)"
    (lr_doc ~pre:{q|\usepackage{ifthen}|q}
       "\\iffalse \\ifthenelse{1=1}{a}{b} \\fi\nBroken $\\left( y$ here.")
    [ F d3 ];
  lr_check "lr T12 G8 before"
    "Broken $\\left( y$ here.\n\n\\iffalse \\ifweird \\fi\nText." [ F d3 ];
  (* 2026-11-28: the \left after the G8 trigger fails (\ifweird is undefined, so
     the \fi ends the \iffalse): it used to be pinned silent *)
  lr_check "lr T12 G8 after (fails)"
    "\\iffalse \\ifweird \\fi\nBroken $\\left( y$ here." [ F d3 ];
  lr_check "lr T13 use before body def (x11)"
    (lr_doc
       "$\\lb x \\right)$\n\n\\newcommand{\\lb}{\\left(}\n$\\lb y \\right)$")
    [ N (d4, 1) ];
  lr_check "lr T14 def in group (x12)"
    (lr_doc "{\\newcommand{\\lb}{\\left(}}\n$\\lb x \\right)$")
    [ F d4 ];
  lr_check "lr T15 def in iffalse (x41)"
    (lr_doc "\\iffalse \\newcommand{\\lb}{\\left(} \\fi\n$\\lb x \\right)$")
    [ F d4 ];
  lr_check "lr T16 preamble alias"
    (lr_doc ~pre:{q|\newcommand{\lb}{\left(}|q} "$\\lb x \\right)$")
    [ S d3; S d4 ];
  List.iter
    (fun (nm, pre, body) ->
      lr_check ("lr " ^ nm) (lr_doc ~pre body) [ S d3; S d4 ])
    [
      ( "T17 NewCommandCopy (x15)",
        {q|\NewCommandCopy\lb\left|q},
        {q|$\lb( x \right)$|q} );
      ( "T18 LetLtxMacro (x16)",
        {q|\usepackage{letltxmacro}\LetLtxMacro\rp\right|q},
        {q|$\left( x \rp)$|q} );
      ( "T19 cslet (x17)",
        {q|\usepackage{etoolbox}\cslet{lb}\left|q},
        {q|$\lb( x \right)$|q} );
      ( "T20 expandafter let",
        {q|\expandafter\let\csname lb\endcsname\left|q},
        {q|$\lb( x \right)$|q} );
      ( "T21 let mathopen (x65)",
        {q|\let\mopen\(\let\mclose\)|q},
        {q|See \mbox{\mopen\left( x \right)\mclose} and $\text{\mopen\left( y \right)\mclose}$.|q}
      );
    ];
  lr_check "lr T22 let mathopen open"
    (lr_doc ~pre:{q|\let\mopen\(|q} {q|\mbox{\mopen\left( x}|q})
    [ F d3 ];
  lr_check "lr T23 endinput line (x21)"
    "\\documentclass{article}\n\
     \\begin{document}\n\
     $\\left( x \\endinput \\right)$ \\end{document}\n"
    [ S d3 ];
  lr_check "lr T24 endinput then newline"
    "\\documentclass{article}\n\
     \\begin{document}\n\
     $\\left( x \\endinput\n\
     \\right)$\n\
     \\end{document}"
    [ F d3 ];
  lr_check "lr T25 left mright (x09)"
    (lr_doc ~pre:{q|\usepackage{mleftright}|q} {q|$\left( x \mright)$|q})
    [ F d4 ];
  lr_check "lr T26 mleft middle mright (x44)"
    {q|$\mleft( a \middle| b \mright)$|q} [ S d3; S d4; S d11 ];
  lr_check "lr T27 bm (x10)"
    (lr_doc ~pre:{q|\usepackage{bm}|q} {q|$\bm{\left(} x \bm{\right)}$|q})
    [ S d3; S d4 ];
  lr_check "lr T28 bm partial"
    (lr_doc ~pre:{q|\usepackage{bm}|q} {q|$\bm{\left( a} b \right)$|q})
    [ S d3; S d4 ];
  lr_check "lr T29 boldsymbol"
    {q|$\boldsymbol{\left(} x \boldsymbol{\right)}$|q} [ F d3; F d4 ];
  lr_check "lr T30 pdfbookmark (x13)"
    (lr_doc ~pre:{q|\usepackage{hyperref}|q}
       "\\pdfbookmark[1]{$\\left( x$}{bm1}\nText.")
    [ S d3 ];
  lr_check "lr T31 delimiter macro (x45: abstains, baseline, compiles)"
    (lr_doc ~pre:{q|\newcommand{\emptyp}{(\right)}|q} {q|$\left\emptyp x$|q})
    [ F d3 ];
  lr_check "lr T32 one-token delimiter macro"
    (lr_doc ~pre:{q|\newcommand{\lb}{\lbrace}|q} {q|$\left\lb x$|q})
    [ F d3 ];
  lr_check "lr T33 last title (x22)"
    (lr_doc ~pre:"\\title{$\\left( x$}\n\\title{Good}" "\\maketitle")
    [ S d3 ];
  lr_check "lr T34 emptied maketitle (x23)"
    (lr_doc ~pre:{q|\title{$\left( x$}\renewcommand{\maketitle}{}|q}
       "\\maketitle")
    [ S d3 ];
  lr_check "lr T35 body title (x52)"
    (lr_doc "\\title{$\\left( x$}\n\\maketitle")
    [ F d3 ];
  lr_check "lr T36 listing env (x31)"
    (lr_doc ~pre:{q|\newenvironment{listing}{}{}|q}
       "\\begin{listing}\n$\\left( x$\n\\end{listing}")
    [ F d3 ];
  lr_check "lr T37 alltt (x30)"
    (lr_doc ~pre:{q|\usepackage{alltt}|q}
       "\\begin{alltt}\n\\(\\left( x\\)\n\\end{alltt}")
    [ F d3 ];
  lr_check "lr T37 alltt specials (x67)"
    (lr_doc ~pre:{q|\usepackage{alltt}|q}
       "\\begin{alltt}\n$x$ 50% \\textbf{a}\n\\end{alltt}")
    [ S d3; S d4 ];
  lr_check "lr T38 verb in argument (x49)"
    {q|$\left( x \mbox{\verb|\right)|} \right)$|q} [ F d4 ];
  lr_check "lr T38 verb in group (x68)"
    (lr_doc {q|{\small \verb|\right)|} $a$|q})
    [ S d4 ];
  lr_check "lr T39 comment mid-line end (x18: abstains, baseline, compiles)"
    (lr_doc ~pre:{q|\usepackage{comment}|q}
       "\\begin{comment}\n\
        blah \\end{comment} $\\left( x$\n\
        \\end{comment}\n\
        Text.")
    [ F d3 ];
  lr_check "lr T40 url delimiter (x32)"
    (lr_doc ~pre:{q|\usepackage{url}|q} {q|See \url|$\left($| now.|q})
    [ S d3 ];
  lr_check "lr T41 verb in iffalse (x34)"
    "\\iffalse \\verb|\\fi| $\\left( x$ \\fi\nText." [ F d3 ];
  lr_check "lr T42 hathat (x07: abstains, baseline, compiles)"
    {q|$^^5cleft( x \right)$|q} [ F d4 ];
  (* KNOWN FALSE READY, a labelled residual pin (baseline READY too): ^^25 is a
     '%', so the \right) is commented out and the document fails; the walk
     abstains and the old per-segment count sees a balanced pair *)
  lr_check "lr T42 hathat comment (x08 RESIDUAL: fails, silent as at baseline)"
    "$\\left( x ^^25 \\right)$\n$y$" [ S d3; S d4 ];
  lr_check "lr T43 $$ in tabular c (x25, abstains)"
    {q|\begin{tabular}{c} $$\left( x\right)$$ \end{tabular}|q} [ S d3; S d4 ];
  lr_check "lr T44 $$ in tabular p (x61)"
    {q|\begin{tabular}{p{4cm}} $$\left( x \right)$$ \end{tabular}|q}
    [ S d3; S d4 ];
  lr_check "lr T45 unknown before middle" {q|$\foo a \middle| b$|q} [ S d11 ];
  lr_check "lr T45 middle" {q|$a \middle| b$|q} [ F d11 ];
  lr_check "lr T46 middle after pair" {q|$\left( a \right) \middle| b$|q}
    [ F d11; E d11 ]

let () = finalise "delim"
