(** Unit tests for [Compile_contract]. *)

open Latex_parse_lib
open Test_helpers

let tmp_dir =
  let d = Filename.temp_file "test_compile_contract_" "" in
  Sys.remove d;
  Unix.mkdir d 0o755;
  d

let write_file name content =
  let path = Filename.concat tmp_dir name in
  let oc = open_out path in
  output_string oc content;
  close_out oc;
  path

let cleanup_dir () =
  Array.iter
    (fun f -> try Sys.remove (Filename.concat tmp_dir f) with _ -> ())
    (Sys.readdir tmp_dir);
  try Unix.rmdir tmp_dir with _ -> ()

let mk_profile ~tex_path =
  Build_profile.create ~tex_path ~base_dir:(Filename.dirname tex_path)

let () =
  (* Happy path: minimal project, default profile, no declared features *)
  run "Ready on minimal valid project" (fun tag ->
      let path =
        write_file "ok.tex"
          "\\documentclass{article}\n\\begin{document}\n\\end{document}\n"
      in
      match Project_model.of_root path with
      | Error _ -> expect false (tag ^ ": setup failed")
      | Ok proj -> (
          let profile = mk_profile ~tex_path:path in
          match Compile_contract.check_ready_to_compile proj profile with
          | Compile_contract.Ready -> expect true (tag ^ ": Ready")
          | NotReady rs ->
              expect false
                (tag
                ^ ": unexpected NotReady: "
                ^ String.concat "; "
                    (List.map Compile_contract.reason_to_string rs))));

  (* T3: declaring opentype_fonts on pdflatex should fail *)
  run "T3 catches opentype on pdflatex" (fun tag ->
      let path = write_file "bad_font.tex" "\\documentclass{article}\n" in
      match
        Project_model.of_root
          ~declared_features:[ Project_model.Opentype_fonts ]
          path
      with
      | Error _ -> expect false (tag ^ ": setup failed")
      | Ok proj -> (
          let profile = mk_profile ~tex_path:path in
          match Compile_contract.check_ready_to_compile proj profile with
          | NotReady rs ->
              let has_t3 =
                List.exists
                  (function
                    | Compile_contract.T3_profile_incompatible _ -> true
                    | _ -> false)
                  rs
              in
              expect has_t3 (tag ^ ": T3 reason present")
          | Ready -> expect false (tag ^ ": should reject")));

  (* T3: opentype_fonts on xelatex should pass *)
  run "T3 accepts opentype on xelatex" (fun tag ->
      let path =
        write_file "ok_xe.tex"
          "\\documentclass{article}\n\\begin{document}\n\\end{document}\n"
      in
      match
        Project_model.of_root ~engine:Project_model.Xelatex
          ~declared_features:[ Project_model.Opentype_fonts ]
          path
      with
      | Error _ -> expect false (tag ^ ": setup failed")
      | Ok proj -> (
          let profile = mk_profile ~tex_path:path in
          match Compile_contract.check_ready_to_compile proj profile with
          | Ready -> expect true (tag ^ ": Ready on xelatex+opentype")
          | NotReady _ -> expect false (tag ^ ": should pass")));

  (* T3: lua_scripting on pdflatex fails *)
  run "T3 catches lua_scripting on pdflatex" (fun tag ->
      let path = write_file "bad_lua.tex" "\\documentclass{article}\n" in
      match
        Project_model.of_root
          ~declared_features:[ Project_model.Lua_scripting ]
          path
      with
      | Error _ -> expect false (tag ^ ": setup failed")
      | Ok proj -> (
          let profile = mk_profile ~tex_path:path in
          match Compile_contract.check_ready_to_compile proj profile with
          | NotReady _ -> expect true (tag ^ ": rejected")
          | Ready -> expect false (tag ^ ": should reject")));

  (* T2: missing include file *)
  run "T2 catches missing include" (fun tag ->
      let path =
        write_file "missing_inc.tex"
          "\\documentclass{article}\n\\input{never_exists}\n"
      in
      match Project_model.of_root path with
      | Error _ -> expect false (tag ^ ": setup failed")
      | Ok proj -> (
          let profile = mk_profile ~tex_path:path in
          match Compile_contract.check_ready_to_compile proj profile with
          | NotReady rs ->
              let has_t2 =
                List.exists
                  (function
                    | Compile_contract.T2_project_not_closed _ -> true
                    | _ -> false)
                  rs
              in
              expect has_t2 (tag ^ ": T2 reason present")
          | Ready -> expect false (tag ^ ": should reject")));

  (* T4: a duplicate \label must NOT reject (OPEN-008).

     This assertion is INVERTED rather than deleted. It used to require a T4
     rejection; the same fixture must now come back Ready. Keeping the fixture
     and flipping the expectation is what stops the polarity being reintroduced
     by someone who reads the old intent and "restores" it — a deleted test
     documents nothing.

     Ground truth, pinned oracle pdfTeX 3.141592653-2.6-1.40.29, BOTH protocols:
     a document with two \label{same} gives rc 0 and produces a PDF; the log
     says "LaTeX Warning: Label `same' multiply defined." A warning. *)
  run "T4 duplicate labels do NOT reject" (fun tag ->
      (* The document must be OTHERWISE VALID, or the assertion below proves
         nothing. The previous fixture was a bare "\\documentclass{article}",
         which is structurally fatal on its own ("no \\end{document}") — so the
         old test passed on a COMPOUND rejection and never isolated the
         duplicate-label premise at all. Strengthening the assertion is what
         exposed that. *)
      let tex_path =
        write_file "dup.tex"
          "\\documentclass{article}\n\\begin{document}\nx\n\\end{document}\n"
      in
      let aux_path =
        write_file "dup.aux"
          {|\newlabel{foo}{{1}{1}{X}{y}{}}
\newlabel{foo}{{2}{2}{Y}{z}{}}
|}
      in
      match Project_model.of_root tex_path with
      | Error _ -> expect false (tag ^ ": setup failed")
      | Ok proj ->
          let profile = mk_profile ~tex_path in
          let res =
            Compile_contract.check_ready_to_compile ~aux_path proj profile
          in
          (* Assert COMPUTED values; never a bare [expect true] in the success
             branch. That asserts nothing — it only records that the branch was
             reached — and check_code_quality.py ratchets the shape for exactly
             that reason. It caught the first version of this test. *)
          let is_ready =
            match res with
            | Compile_contract.Ready -> true
            | NotReady _ -> false
          in
          let has_t4 =
            match res with
            | Compile_contract.Ready -> false
            | NotReady rs ->
                List.exists
                  (function
                    | Compile_contract.T4_semantic_incoherent _ -> true
                    | _ -> false)
                  rs
          in
          expect is_ready
            (tag ^ ": a duplicate label is a pdflatex WARNING, not a reject");
          expect (not has_t4)
            (tag ^ ": a T4 reason is present — the polarity has come back"));

  (* reason_to_string sanity *)
  run "reason_to_string is informative" (fun tag ->
      let r =
        Compile_contract.T3_profile_incompatible
          { feature = "lua_scripting"; profile = "pdflatex" }
      in
      let s = Compile_contract.reason_to_string r in
      let contains sub =
        let ls = String.length s and lsub = String.length sub in
        let rec go i =
          if i + lsub > ls then false
          else if String.sub s i lsub = sub then true
          else go (i + 1)
        in
        go 0
      in
      expect (contains "T3") (tag ^ ": mentions T3");
      expect (contains "lua_scripting") (tag ^ ": mentions feature"));

  (* ── T0/T5 de-stub tests (v27.1.52) ────────────────────────────── *)
  let has_reason pred rs = List.exists pred rs in
  let is_t0 = function
    | Compile_contract.T0_parse_fails _ | Compile_contract.T0_lp_foreign _ ->
        true
    | _ -> false
  in
  let is_foreign = function
    | Compile_contract.T0_lp_foreign _ -> true
    | _ -> false
  in
  let is_t5 = function
    | Compile_contract.T5_rule_violations _ -> true
    | _ -> false
  in
  let check ~name ~content ?source expect_ready extra =
    run name (fun tag ->
        let path = write_file (name ^ ".tex") content in
        match Project_model.of_root path with
        | Error _ -> expect false (tag ^ ": setup failed")
        | Ok proj -> (
            let profile = mk_profile ~tex_path:path in
            let result =
              Compile_contract.check_ready_to_compile ?source proj profile
            in
            match (result, expect_ready) with
            | Compile_contract.Ready, true -> expect true (tag ^ ": Ready")
            | Ready, false ->
                expect false (tag ^ ": expected NOT-READY but got Ready")
            | NotReady rs, false -> extra tag rs
            | NotReady rs, true ->
                expect false
                  (tag
                  ^ ": expected Ready but got NotReady: "
                  ^ String.concat "; "
                      (List.map Compile_contract.reason_to_string rs))))
  in

  (* READY for a clean LP-Core document (T0 + T5 genuinely pass). *)
  check ~name:"cc_clean"
    ~content:
      "\\documentclass{article}\n\\begin{document}\nHello.\n\\end{document}\n"
    true (fun _ _ -> ());

  (* NOT-READY for an unbalanced brace: the L2 parser does NOT flag this, so it
     must be caught by T5 (DELIM-001), proving T5 actually runs the
     validators. *)
  check ~name:"cc_brace"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\textbf{hello\n\
       \\end{document}\n" false (fun tag rs ->
      expect (has_reason is_t5 rs) (tag ^ ": T5 flags unbalanced brace"));

  (* NOT-READY for a genuine parse failure (unclosed inline math): caught by T0,
     proving T0 actually runs Parser_l2. *)
  check ~name:"cc_math"
    ~content:
      "\\documentclass{article}\n\\begin{document}\n$x = 1\n\\end{document}\n"
    false (fun tag rs ->
      expect (has_reason is_t0 rs) (tag ^ ": T0 flags unclosed math");
      expect
        (not (has_reason is_foreign rs))
        (tag ^ ": a parse failure is not reported as Foreign"));

  (* NOT-READY for an LP-Foreign construct (\write18 shell-escape): caught by T0
     via the language-profile gate. *)
  check ~name:"cc_foreign"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\write18{rm -rf /}\n\
       \\end{document}\n" false (fun tag rs ->
      expect (has_reason is_t0 rs) (tag ^ ": T0 flags LP-Foreign construct");
      (* ADR-012 (M0): an LP-Foreign document is reported as FOREIGN, not as a
         parse failure. *)
      expect (has_reason is_foreign rs)
        (tag ^ ": the reason is the Foreign constructor");
      expect
        (not
           (List.exists
              (function
                | Compile_contract.T0_parse_fails _ -> true | _ -> false)
              rs))
        (tag ^ ": an LP-Foreign document is not reported as a parse failure"));

  (* Stubbed-Ready regression guard: if T0/T5 ever silently regress to no-ops,
     BOTH the brace doc and the foreign doc would spuriously report Ready.
     Assert directly on the ~source path (bypassing disk) that they do not. *)
  run "cc_regression T0/T5 are not no-op stubs" (fun tag ->
      let path = write_file "cc_reg.tex" "\\documentclass{article}\n" in
      match Project_model.of_root path with
      | Error _ -> expect false (tag ^ ": setup failed")
      | Ok proj -> (
          let profile = mk_profile ~tex_path:path in
          let foreign_src =
            "\\documentclass{article}\n\\immediate\\write18{ls}\n"
          in
          let brace_src = "\\documentclass{article}\n\\textbf{oops\n" in
          let r_foreign =
            Compile_contract.check_ready_to_compile ~source:foreign_src proj
              profile
          in
          let r_brace =
            Compile_contract.check_ready_to_compile ~source:brace_src proj
              profile
          in
          (match r_foreign with
          | Compile_contract.NotReady rs ->
              expect (has_reason is_t0 rs)
                (tag ^ ": T0 not a stub (foreign rejected)")
          | Ready ->
              expect false (tag ^ ": T0 REGRESSED to a stub (foreign->Ready)"));
          match r_brace with
          | Compile_contract.NotReady rs ->
              expect (has_reason is_t5 rs)
                (tag ^ ": T5 not a stub (brace rejected)")
          | Ready ->
              expect false (tag ^ ": T5 REGRESSED to a stub (brace->Ready)")));

  (* SINGLE-SOURCE guard (v27.1.60 audit hardening): t5_check / t5_check_fast
     must classify compile-blocking ids via [Validators.is_compile_blocking],
     the single source of truth — NOT a private duplicate that would make a
     future id-level promotion a silent no-op. We can only observe the predicate
     indirectly (the local was deleted), so we assert
     [Validators.is_compile_blocking] itself behaves as the contract requires
     over a representative sample that includes an id-level (not merely
     prefix-level) entry. *)
  run "is_compile_blocking single-source agreement" (fun tag ->
      let sample =
        [
          (* prefix-level compile-blocking families *)
          ("DELIM-001", true);
          ("ENC-004", true);
          ("PRT-001", true);
          (* An id-level entry. The predicate is an explicit ID LIST as of
             v27.1.63, no longer a prefix test, so this pins membership rather
             than a naming convention. *)
          ("DELIM-010", true);
          (* DELIM-011 stays in the list and is an Error since 2026-11-27 (belt
             work, design math D1 with REV 2 and REV 17). *)
          ("DELIM-011", true);
          (* DELIM-007 is the id the list was introduced to DROP. An unmatched
             \langle is not a TeX error — \langle is an ordinary math delimiter,
             so [$\langle x$] typesets — and it was measured firing on 11 real
             arXiv papers that pdflatex compiles, 9 of them carrying it as their
             ONLY blocking reason. It remains a catalogue rule; it is simply not
             part of the verdict. *)
          ("DELIM-007", false);
          (* An id that does NOT exist but carries a compile-blocking PREFIX.
             Under the old predicate this was `true` purely by string shape,
             which is how a third-party extension rule could name itself into
             the compile verdict (Track R's R-CHANNEL hole). It must be
             false. *)
          ("DELIM-999", false);
          ("ENC-999", false);
          (* ENC-002 left on 2026-11-27: U+FEFF is not a compile predicate (belt
             work, design feff: it compiles in text, math, keys, comments and
             verbatim; its failures are failures of the construct it sits
             in). *)
          ("ENC-002", false);
          (* non-blocking: completeness/style faults pdflatex compiles
             through *)
          ("DOC-001", false);
          ("TYPO-001", false);
          ("MATH-014", false);
          ("STYLE-023", false);
        ]
      in
      List.iter
        (fun (id, want) ->
          expect
            (Validators.is_compile_blocking id = want)
            (tag ^ ": is_compile_blocking " ^ id))
        sample);

  (* ══════════════════════════════════════════════════════════════════════
     2026-11-27 belt work: the T5 read region of the ENC belt (design utf8 D4 as
     revised by its check) and ENC-002 leaving the belt (design feff). Every
     case runs on the fast AND the full path. Probe names refer to
     ~/.cache/lp-belt-2026-11-27/{design,check}/{utf8,feff}/probes.tsv; "rc" is
     laptop pdflatex (TeX Live 2026), not the pinned oracle.
     ══════════════════════════════════════════════════════════════════════ *)
  let t5_ids rs =
    List.concat_map
      (function Compile_contract.T5_rule_violations ids -> ids | _ -> [])
      rs
  in
  let enc_ids rs =
    List.filter
      (fun i -> String.length i > 4 && String.sub i 0 4 = "ENC-")
      (t5_ids rs)
  in
  let show rs =
    String.concat "; " (List.map Compile_contract.reason_to_string rs)
  in
  let check2 ~name ?(files = []) ~content expect_ready extra =
    List.iter (fun (f, c) -> ignore (write_file f c)) files;
    let path = write_file (name ^ ".tex") content in
    List.iter
      (fun fast ->
        run
          (name ^ if fast then " [fast]" else " [full]")
          (fun tag ->
            match Project_model.of_root path with
            | Error _ -> expect false (tag ^ ": setup failed")
            | Ok proj -> (
                let profile = mk_profile ~tex_path:path in
                match
                  ( Compile_contract.check_ready_to_compile ~fast proj profile,
                    expect_ready )
                with
                | Compile_contract.Ready, true -> expect true (tag ^ ": Ready")
                | Ready, false ->
                    expect false (tag ^ ": expected NOT-READY but got Ready")
                | NotReady rs, false -> extra tag rs
                | NotReady rs, true ->
                    expect false
                      (tag ^ ": expected Ready but got NotReady: " ^ show rs))))
      [ true; false ]
  in
  (* the ENC ids of T5 are exactly [want] *)
  let enc_is want tag rs =
    expect
      (enc_ids rs = want)
      (Printf.sprintf "%s: ENC ids of T5 = [%s], want [%s] (%s)" tag
         (String.concat ";" (enc_ids rs))
         (String.concat ";" want) (show rs))
  in
  let any_reason _tag _rs = () in
  let d = "\\documentclass{article}\n\\begin{document}\n" in
  let dc = "\\documentclass{article}\n" and bd = "\\begin{document}\n" in

  (* C1, C2: complete above-max shapes (b14, b13: rc 1). *)
  check2 ~name:"cc_utf8_c1_f5"
    ~content:(d ^ "a \xf5\x80\x80\x80 b\n\\end{document}\n")
    false (enc_is [ "ENC-001" ]);
  check2 ~name:"cc_utf8_c2_f490"
    ~content:(d ^ "a \xf4\x90\x80\x80 b\n\\end{document}\n")
    false (enc_is [ "ENC-001" ]);
  (* C3-C5: the dead tail after the final \end{document} (x05, x06, b19: rc
     0). *)
  check2 ~name:"cc_utf8_c3_tail_ff"
    ~content:(d ^ "a\n\\end{document}\n\xff\n")
    true any_reason;
  check2 ~name:"cc_utf8_c4_tail_sameline"
    ~content:(d ^ "a\n\\end{document} \xff\n")
    true any_reason;
  check2 ~name:"cc_utf8_c5_tail_lead_eof"
    ~content:(d ^ "a\n\\end{document}\n\xc3")
    true any_reason;
  (* C6: the only \end{document} before the FF is commented out (x07: rc 1). *)
  check2 ~name:"cc_utf8_c6_commented_eod"
    ~content:(d ^ "a\n%\\end{document}\n\xff\n\\end{document}\n")
    false (enc_is [ "ENC-001" ]);
  (* C7: a backslash only inside a tail comment (z09: rc 0). *)
  check2 ~name:"cc_utf8_c7_tail_comment_bs"
    ~content:(d ^ "a\n\\end{document}\n% see \\foo\n\xff\n")
    true any_reason;
  (* C8, C9: a control sequence or ^^ in the tail (they used to keep the raw
     verdict, which on a compiling document is a false NOT-READY, not a "safe
     fallback"). 2026-11-27, delim group (design eod): C8 used to pin NOT-READY.
     The stop locator [Validators_common.tex_stop] proves pdfTeX stops at that
     \end{document}, so the \relax and the FF after it are never read: probe
     impl/delim/p/i01_tail_relax_ff, laptop pdflatex rc 0 with a PDF. It is now
     READY. C9: 2026-11-28 (final fix round, review regression c9_tail_hathat:
     laptop pdflatex rc 0 with a PDF) the ^^ view converts only what TeX reads,
     and the harmful ^^5c sits in the tail after the proved stop: READY (it was
     pinned NOT-READY as a "safe fallback", a false NOT-READY). *)
  check2 ~name:"cc_utf8_c8_tail_relax"
    ~content:(d ^ "a\n\\end{document}\n\\relax \xff\n")
    true any_reason;
  check2 ~name:"cc_utf8_c9_tail_hathat"
    ~content:(d ^ "a\n\\end{document}\n^^5c \xff\n")
    true any_reason;
  (* C10, C11: the last \end{document} is inside a definition body (z03, z11: rc
     1). *)
  check2 ~name:"cc_utf8_c10_eod_in_newcommand"
    ~content:(d ^ "x\n\\newcommand\\foo{\\end{document}}\xff\n")
    false (enc_is [ "ENC-001" ]);
  check2 ~name:"cc_utf8_c11_eod_in_def_arg"
    ~content:
      "\\documentclass{article}\n\
       \\newcommand\\finish[1]{#1\\end{document}}\n\
       \\begin{document}\n\
       x\n\
       \\finish{\xff}\n"
    false any_reason;
  (* C12, C13: \verb and verbatim stay live (x02, x03b: rc 1). *)
  check2 ~name:"cc_utf8_c12_verb_ff"
    ~content:(d ^ "\\verb|\xff|\n\\end{document}\n")
    false (enc_is [ "ENC-001" ]);
  check2 ~name:"cc_utf8_c13_verbatim_80"
    ~content:
      (d ^ "\\begin{verbatim}\nx\x80y\n\\end{verbatim}\n\\end{document}\n")
    false (enc_is [ "ENC-005" ]);
  (* C14: the existing comment filter (x01, x01b: rc 0). *)
  check2 ~name:"cc_utf8_c14_comment"
    ~content:(d ^ "a % \xff \x80 \xc0\xaf\nb\n\\end{document}\n")
    true any_reason;
  (* C15: a latin1 ROOT stays NOT-READY until Phase 2 (OPEN-045 status quo; l02
     compiles, rc 0 — a recorded false NOT-READY). *)
  check2 ~name:"cc_utf8_c15_latin1_root"
    ~content:
      "\\documentclass{article}\n\
       \\usepackage[latin1]{inputenc}\n\
       \\begin{document}\n\
       caf\xe9\n\
       \\end{document}\n"
    false any_reason;
  (* C16 / C23b: an FF in an \input child (x10: rc 1, "Invalid UTF-8 byte
     FF"). *)
  check2 ~name:"cc_utf8_c16_child_ff"
    ~files:[ ("x10child.tex", "child \xff text\n") ]
    ~content:(d ^ "a \\input{x10child} b\n\\end{document}\n")
    false (enc_is [ "ENC-001" ]);
  (* C23c: a child ending in a lead byte (x11: rc 1, "File ended while scanning
     use of \UTFviii@two@octets@combine"). *)
  check2 ~name:"cc_utf8_c23c_child_trunc_eof"
    ~files:[ ("x11child.tex", "child text \xc3") ]
    ~content:(d ^ "a \\input{x11child} b\n\\end{document}\n")
    false (enc_is [ "ENC-005" ]);
  (* C17: a parameter macro can capture the final literal \end{document} and
     typeset the tail (t01: rc 1) — tex_stop refuses the stop, so the raw
     verdict stands. *)
  check2 ~name:"cc_utf8_c17_swap_ff"
    ~content:
      (dc
      ^ "\\newcommand\\swap[3]{#3#1{#2}}\n"
      ^ bd
      ^ "x\n\\swap\\end{document}\xff\n")
    false (enc_is [ "ENC-001" ]);
  (* C17b: the ASCII control compiles (t01c: rc 0). *)
  check2 ~name:"cc_utf8_c17b_swap_ascii"
    ~content:
      (dc
      ^ "\\newcommand\\swap[3]{#3#1{#2}}\n"
      ^ bd
      ^ "x\n\\swap\\end{document}Z\n")
    true any_reason;
  (* C18: under the comment breakers (short verb) there is no cut (p01: rc
     1). *)
  check2 ~name:"cc_utf8_c18_shortverb"
    ~content:
      (dc
      ^ "\\usepackage{shortvrb}\n\\MakeShortVerb{\\|}\n"
      ^ bd
      ^ "x |\\end{document}|\xff\n")
    false (enc_is [ "ENC-001" ]);
  (* C19: ^^25 is a '%': the final \end{document} is commented out (t10: rc
     1). *)
  check2 ~name:"cc_utf8_c19_hathat25_eod"
    ~content:(dc ^ bd ^ "x\n^^25\\end{document}\n\xff\n")
    false any_reason;
  (* C20: ^^5c% is \%, so the FF after it is live (c01: rc 1). *)
  check2 ~name:"cc_utf8_c20_hathat5c_pct"
    ~content:(d ^ "a^^5c% \xff b\n\\end{document}\n")
    false (enc_is [ "ENC-001" ]);
  (* C21: pdfTeX decodes after ^^ conversion (h01, h03: rc 1; h02: rc 0). *)
  check2 ~name:"cc_utf8_c21a_hathat_ff"
    ~content:(d ^ "a ^^ff b\n\\end{document}\n")
    false (enc_is [ "ENC-001" ]);
  check2 ~name:"cc_utf8_c21b_hathat_c3a9"
    ~content:(d ^ "a ^^c3^^a9 b\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_utf8_c21c_hathat_c3"
    ~content:(d ^ "a ^^c3 b\n\\end{document}\n")
    false (enc_is [ "ENC-005" ]);
  (* C22: a latin1 project never has its children scanned (k01: rc 0). *)
  check2 ~name:"cc_utf8_c22_latin1_child"
    ~files:[ ("k01child.tex", "caf\xe9 na\xefve\n") ]
    ~content:
      "\\documentclass{article}\n\
       \\usepackage[T1]{fontenc}\n\
       \\usepackage[latin1]{inputenc}\n\
       \\begin{document}\n\
       \\input{k01child}\n\
       \\end{document}\n"
    true any_reason;
  (* C23a: text after a child's \endinput is never read (k02: rc 0). *)
  check2 ~name:"cc_utf8_c23a_child_endinput"
    ~files:[ ("k02child.tex", "child text\n\\endinput\n\xff junk\n") ]
    ~content:(d ^ "x \\input{k02child} y\n\\end{document}\n")
    true any_reason;
  (* C24 (O3b): local .cls/.sty files are not scanned (k03, k04: rc 0). *)
  check2 ~name:"cc_utf8_c24a_local_cls"
    ~files:
      [ ("k03cls.cls", "\\LoadClass{article}\n\\endinput\nNotes: caf\xe9\n") ]
    ~content:"\\documentclass{k03cls}\n\\begin{document}\nx\n\\end{document}\n"
    true any_reason;
  check2 ~name:"cc_utf8_c24b_local_sty"
    ~files:[ ("k04sty.sty", "\\def\\kfour{\xff}\n") ]
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{k04sty}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n"
    true any_reason;
  (* The regime gate reads only an inputenc option list: class options such as
     [11pt] do not switch child scanning off (an FF in a child fails, x10). *)
  check2 ~name:"cc_utf8_child_docclass_options_ff"
    ~files:[ ("kd1child.tex", "child \xff text\n") ]
    ~content:
      "\\documentclass[11pt,a4paper]{article}\n\
       \\usepackage[utf8]{inputenc}\n\
       \\begin{document}\n\
       a \\input{kd1child} b\n\
       \\end{document}\n"
    false (enc_is [ "ENC-001" ]);
  (* A GLOBAL latin1 class option does not reach inputenc ("Unused global
     option(s)"), so a latin1 child still fails (probe impl/enc g01: laptop
     pdflatex rc 1, "Invalid UTF-8 byte sequence"): the child is scanned. *)
  check2 ~name:"cc_utf8_child_docclass_latin1"
    ~files:[ ("g01child.tex", "caf\xe9 na\xefve\n") ]
    ~content:
      "\\documentclass[latin1]{article}\n\
       \\usepackage{inputenc}\n\
       \\begin{document}\n\
       \\input{g01child}\n\
       \\end{document}\n"
    false (enc_is [ "ENC-005" ]);
  (* C25: CRLF line ends (t07: rc 0). *)
  check2 ~name:"cc_utf8_c25_crlf_tail"
    ~content:
      "\\documentclass{article}\r\n\
       \\begin{document}\r\n\
       a\r\n\
       \\end{document}\r\n\
       \xff\r\n"
    true any_reason;
  (* C27: \let\foo\end{document}<FF> fails (t03: rc 1). It was a KNOWN FALSE
     READY of the last-backslash cut (the O5 residual); that cut is gone
     (2026-11-28, review false_ready F3) and tex_stop refuses the shape, so the
     raw verdict stands. *)
  check2 ~name:"cc_utf8_c27_let_eod_residual"
    ~content:(dc ^ bd ^ "x\n\\let\\foo\\end{document}\xff\n")
    false (enc_is [ "ENC-001" ]);
  (* Residual pins: KNOWN FALSE READY that a byte decoder cannot see. w01: a
     well-formed character as an unbraced macro argument (rc 1, "Invalid UTF-8
     byte sequence"); e01: UTF-8 bytes under a latin1 declaration (rc 1,
     "Keyboard character used is undefined"), Phase 2 (O4). *)
  check2 ~name:"cc_utf8_w01_unbraced_arg_residual"
    ~content:(d ^ "a \\textbf \xc3\xa9 b\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_utf8_e01_latin1_utf8_residual"
    ~content:
      "\\documentclass{article}\n\
       \\usepackage[T1]{fontenc}\n\
       \\usepackage[latin1]{inputenc}\n\
       \\begin{document}\n\
       a \xe2\x80\x93 b\n\
       \\end{document}\n"
    true any_reason;

  (* ── feff: U+FEFF compiles in these shapes (p01, p03/p04, p17b, p16: rc 0) *)
  let feff = "\xef\xbb\xbf" in
  let p01 = d ^ "Hello wo" ^ feff ^ "rld.\n\\end{document}\n" in
  check2 ~name:"cc_feff_text" ~content:p01 true any_reason;
  check2 ~name:"cc_feff_preamble_math"
    ~content:
      ("\\documentclass{article}\n"
      ^ feff
      ^ "\n\\usepackage{amsmath}\n\\begin{document}\nText $a"
      ^ feff
      ^ "+b$.\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_feff_bom_then_feff"
    ~content:
      (feff
      ^ feff
      ^ "\\documentclass{article}\n\\begin{document}\nHello.\n\\end{document}\n"
      )
    true any_reason;
  check2 ~name:"cc_feff_after_end"
    ~content:(d ^ "Hello.\n\\end{document}\n" ^ feff ^ "\n")
    true any_reason;
  check2 ~name:"cc_feff_iffalse"
    ~content:
      (d
      ^ "Text.\n\\iffalse \\textbf"
      ^ feff
      ^ "{x} \\hspace{1"
      ^ feff
      ^ "cm} \\fi\nMore.\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_feff_crlf"
    ~content:
      ("\\documentclass{article}\r\n\\begin{document}\r\nHello wo"
      ^ feff
      ^ "rld.\r\n\\end{document}\r\n")
    true any_reason;
  let eof_same_line = d ^ "Hello.\n\\end{document}" ^ feff in
  check2 ~name:"cc_feff_eof_same_line" ~content:eof_same_line true any_reason;
  check2 ~name:"cc_feff_after_end_fatal_shape"
    ~content:(d ^ "Hello.\n\\end{document}" ^ feff ^ "\\textbf" ^ feff ^ "{x}\n")
    true any_reason;
  check2 ~name:"cc_feff_bom_crlf_after_end"
    ~content:
      (feff
      ^ "\\documentclass{article}\r\n\
         \\begin{document}\r\n\
         Hello.\r\n\
         \\end{document}\r\n"
      ^ feff
      ^ "\r\n")
    true any_reason;
  check2 ~name:"cc_feff_verbatim_star"
    ~content:
      (d
      ^ "\\begin{verbatim*}\na "
      ^ feff
      ^ " b\n\\end{verbatim*}\n\\end{document}\n")
    true any_reason;
  (* the belt is still alive next to a U+FEFF (p25: rc 1, "Invalid UTF-8 byte
     FF") *)
  check2 ~name:"cc_feff_belt_alive"
    ~content:(d ^ "Hello wo" ^ feff ^ "rld \xff here.\n\\end{document}\n")
    false
    (fun tag rs ->
      expect
        (List.mem "ENC-001" (t5_ids rs) && not (List.mem "ENC-002" (t5_ids rs)))
        (tag ^ ": T5 has ENC-001 and not ENC-002: " ^ show rs));
  (* q49: \begin<FEFF>{itemize} fails (rc 1); T0 and PRT-001 still hold it. *)
  check2 ~name:"cc_feff_begin_brace"
    ~content:
      (d
      ^ "\\begin"
      ^ feff
      ^ "{itemize}\n\\item x\n\\end{itemize}\n\\end{document}\n")
    false
    (fun tag rs ->
      expect
        (List.exists
           (function Compile_contract.T0_parse_fails _ -> true | _ -> false)
           rs
        && List.mem "PRT-001" (t5_ids rs)
        && not (List.mem "ENC-002" (t5_ids rs)))
        (tag ^ ": T0 + PRT-001, no ENC-002: " ^ show rs));
  (* q38: a lone EF before a U+FEFF fails (rc 1). The feff check expected
     ENC-001 here (baseline [ENC-001; ENC-002; ENC-005]); under the utf8
     partition the lone EF is a TRUNCATED unit, which is ENC-005's. *)
  check2 ~name:"cc_feff_lead_byte_neighbour"
    ~content:(d ^ "Hello \xef" ^ feff ^ "world.\n\\end{document}\n")
    false
    (fun tag rs ->
      expect
        (List.mem "ENC-005" (t5_ids rs) && not (List.mem "ENC-002" (t5_ids rs)))
        (tag ^ ": T5 has ENC-005 and not ENC-002: " ^ show rs));

  (* D2: the non-blocking U+FEFF advisory. *)
  run "feff_note counts and locates interior U+FEFF" (fun tag ->
      let cmt = d ^ "Hi. % a" ^ feff ^ "b\n\\end{document}\n" in
      let lead =
        feff
        ^ "\\documentclass{article}\n\\begin{document}\nHi.\n\\end{document}\n"
      in
      expect
        (Compile_contract.feff_note p01 = Some (1, 3)
        && Compile_contract.feff_note cmt = None
        && Compile_contract.feff_note lead = None
        && Compile_contract.feff_note eof_same_line = Some (1, 4)
        && Compile_contract.feff_note ("x\n" ^ feff ^ feff ^ "y\n") = Some (2, 2)
        )
        tag);
  run "feff advisory carries no T-digit and no -ddd token" (fun tag ->
      match Compile_contract.feff_advisory p01 with
      | None -> expect false (tag ^ ": no advisory")
      | Some line ->
          let n = String.length line in
          let is_digit c = c >= '0' && c <= '9' in
          let bad = ref false in
          for i = 0 to n - 1 do
            if line.[i] = 'T' && i + 1 < n && is_digit line.[i + 1] then
              bad := true;
            if
              line.[i] = '-'
              && i + 3 < n
              && is_digit line.[i + 1]
              && is_digit line.[i + 2]
              && is_digit line.[i + 3]
            then bad := true
          done;
          expect (not !bad) (tag ^ ": " ^ line));

  (* 2026-11-28 (final fix round): the last-backslash dead-tail cuts are gone
     (review false_ready F3); the harmful-^^ classifier that replaced "any ^^ is
     a breaker" (review false_not_ready F1). *)
  List.iter
    (fun (label, s, i, want) ->
      run ("harmful_hathat_at: " ^ label) (fun tag ->
          expect (Utf8_wf.harmful_hathat_at s i = want) tag))
    [
      ("^^J (LF)", "a^^Jb", 1, false);
      ("^^I (TAB)", "a^^Ib", 1, false);
      ("^^e9", "a^^e9b", 1, false);
      ("^^ff", "a^^ff", 1, false);
      ("^^5c (backslash)", "a^^5c%", 1, true);
      ("^^25 (percent)", "a^^25x", 1, true);
      ("^^e is a percent too", "a^^e x", 1, true);
      ("^^65 (letter e)", "\\iffals^^65 x", 7, true);
      ("^^M (CR)", "a^^Mb", 1, true);
      ("^^@ (NUL)", "a^^@b", 1, true);
      ("^^7b (brace)", "a^^7bb", 1, true);
      ("uppercase hex is ^^F then F", "a^^FF", 1, true);
    ];
  run "harmful_hathat: inside a comment it is skipped" (fun tag ->
      let s = "a % ^^5c\nb" in
      expect
        (not
           (Utf8_wf.harmful_hathat s
              ~skip:(Validators_common.find_verbatim_comment_url_ranges s)))
        tag);
  (* tex_stop proves the stop past a harmless ^^ (review k05 shape) *)
  run "tex_stop: \\typeout{^^J} does not refuse" (fun tag ->
      let s =
        dc
        ^ "\\typeout{^^Jhello^^J}\n"
        ^ bd
        ^ "Some text here, and more words in it.\n\\end{document}\n\xff\n"
      in
      match Validators_common.tex_stop ~children:[] s with
      | Ok _ -> expect true tag
      | Error m -> expect false (tag ^ ": " ^ m));
  run "tex_stop: ^^5c refuses" (fun tag ->
      let s = d ^ "x ^^5c\n\\end{document}\n" in
      expect (Result.is_error (Validators_common.tex_stop ~children:[] s)) tag);
  run "tex_stop_directives: an \\input inside \\iffalse is not executed"
    (fun tag ->
      let s =
        d ^ "\\input{a}\n\\iffalse\n\\input{b}\n\\fi\nx\n\\end{document}\n"
      in
      match Validators_common.tex_stop_directives ~children:[] s with
      | Ok (_, dirs) ->
          let ia = String.length d in
          expect (dirs = [ ia ])
            (Printf.sprintf "%s: dirs [%s]" tag
               (String.concat "," (List.map string_of_int dirs)))
      | Error m -> expect false (tag ^ ": " ^ m));

  (* ══════════════════════════════════════════════════════════════════════
     2026-11-27 belt work, delim group. (1) design eod as revised by its check:
     DELIM-001/002 and the mid-file ENC ids are re-run on the bytes before the
     point where pdfTeX stops reading the root. (2) design math as revised by
     its check: DELIM-003/004/011 from [Lr_walk], plus the closure filter. Every
     case is a probe of ~/.cache/lp-belt-2026-11-27/{design,check}/ {eod,math}/p
     and runs on the fast and the full path; "laptop pdflatex" is TeX Live 2026,
     not the pinned oracle.
     ══════════════════════════════════════════════════════════════════════ *)
  let t5_lists want tag rs =
    let ids = t5_ids rs in
    expect
      (List.for_all (fun i -> List.mem i ids) want)
      (Printf.sprintf "%s: T5 lists [%s] (got %s)" tag (String.concat ";" want)
         (show rs))
  in
  (* e01b_iffileexists_true: a false READY of the original design, kept
     NOT-READY; laptop pdflatex: no rc=1 ! Too many }'s. [TAILREAD] *)
  check2 ~name:"cc_eod_e01b"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\IfFileExists{article.cls} y\\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e02_root2arg_letter: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! Too many }'s. [TAILREAD] *)
  check2 ~name:"cc_eod_e02"
    ~content:
      "\\documentclass{article}\n\
       \\newcommand{\\foo}[2]{}\n\
       \\begin{document}\n\
       x\n\
       \\foo y\\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e03_root4arg_groups: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! Too many }'s. [TAILREAD] *)
  check2 ~name:"cc_eod_e03"
    ~content:
      "\\documentclass{article}\n\
       \\newcommand{\\foo}[4]{}\n\
       \\begin{document}\n\
       x\n\
       \\foo{a}\\textbf{b}\\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e04_section_optarg: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! Argument of \@sect has an extra }. *)
  check2 ~name:"cc_eod_e04"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\section[a \\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n\
       ]{b}\n\
       \\end{document}\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e04b_rootopt_pending: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! Argument of \\foo has an extra }. *)
  check2 ~name:"cc_eod_e04b"
    ~content:
      "\\documentclass{article}\n\
       \\newcommand{\\foo}[1][x]{#1}\n\
       \\begin{document}\n\
       x\n\
       \\foo[a \\end{document}\n\
       \\typeout{TAILREAD}\n\
       }]\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e05_hbox_bgroup: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! Missing } inserted. *)
  check2 ~name:"cc_eod_e05"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\hbox\\bgroup y\n\
       \\end{document}\n\
       \\typeout{TAILREAD}\n\
       \\egroup}\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e06_display_dollars: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! Missing $ inserted. *)
  check2 ~name:"cc_eod_e06"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       $$ y\n\
       \\end{document}\n\
       \\typeout{TAILREAD}\n\
       $$}\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e07_minipage_cmd: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! You can't use `\end' in internal vertical
     mode. *)
  check2 ~name:"cc_eod_e07"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\minipage{3cm} y\n\
       \\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e08_fc_sameline_end: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! Too many }'s. [TAILREAD] *)
  check2 ~name:"cc_eod_e08"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\begin{filecontents}{e08data.txt}\n\
       abc\n\
       \\end{filecontents}\\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n\
       \\end{document}\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e09_child_pending: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! File ended while scanning use of \textbf . *)
  check2 ~name:"cc_eod_e09"
    ~files:[ ("e09kid.tex", "y \\textbf") ]
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\input{e09kid}\\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e10_child_minipage: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! LaTeX Error: \begin{minipage} on input line 1
     ended by \end{document}. *)
  check2 ~name:"cc_eod_e10"
    ~files:[ ("e10kid.tex", "\\begin{minipage}{3cm} y\n") ]
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\input{e10kid}\n\
       \\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e11_child_redef_argless: a false READY of the original design, kept
     NOT-READY; laptop pdflatex: no rc=1 ! Too many }'s. [TAILREAD] *)
  check2 ~name:"cc_eod_e11"
    ~files:[ ("e11kid.tex", "\\renewcommand{\\clearpage}[1]{}\n") ]
    ~content:
      "\\documentclass{article}\n\
       \\input{e11kid}\n\
       \\begin{document}\n\
       x\n\
       \\clearpage\\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e12_input_space_child: a false READY of the original design, kept
     NOT-READY; laptop pdflatex: no rc=1 ! LaTeX Error: \begin{minipage} on
     input line 1 ended by \end{document}. *)
  check2 ~name:"cc_eod_e12"
    ~files:[ ("e12kid.tex", "\\begin{minipage}{3cm} y\n") ]
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\input {e12kid}\n\
       \\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e12b_input_space_redef: a false READY of the original design, kept
     NOT-READY; laptop pdflatex: no rc=1 ! Too many }'s. [TAILREAD] *)
  check2 ~name:"cc_eod_e12b"
    ~files:[ ("e12bkid.tex", "\\renewcommand{\\clearpage}[1]{}\n") ]
    ~content:
      "\\documentclass{article}\n\
       \\input {e12bkid}\n\
       \\begin{document}\n\
       x\n\
       \\clearpage\\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e13b_url_newcommand: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! File ended while scanning use of \url. *)
  check2 ~name:"cc_eod_e13b"
    ~content:
      "\\documentclass{article}\n\
       \\newcommand{\\url}[1]{#1}\n\
       \\begin{document}\n\
       x \\url{a%}\n\
       \\end{document}\n\
       \\typeout{TAILREAD}\n\
       {\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e15_environ_verbatim: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! File ended while scanning use of \@xverbatim. *)
  check2 ~name:"cc_eod_e15"
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{environ}\\NewEnviron{foo}{\\BODY}\n\
       \\begin{document}\n\
       x\n\
       \\begin{foo}\n\
       \\begin{verbatim}\n\
       v\n\
       \\end{verbatim}\n\
       \\end{foo}\n\
       \\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e16_let_dollar: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! Missing $ inserted. *)
  check2 ~name:"cc_eod_e16"
    ~content:
      "\\documentclass{article}\n\
       \\let\\m=$ \\let\\n=$\n\
       \\begin{document}\n\
       x \\m y\n\
       \\end{document}\n\
       \\typeout{TAILREAD}\n\
       $}\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e17_figure_cmd: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! You can't use `\end' in internal vertical
     mode. *)
  check2 ~name:"cc_eod_e17"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\figure y\n\
       \\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e18_csname_minipage: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! You can't use `\end' in internal vertical
     mode. *)
  check2 ~name:"cc_eod_e18"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\csname minipage\\endcsname{3cm} y\n\
       \\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e20_body_gobble: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! Too many }'s. [TAILREAD] *)
  check2 ~name:"cc_eod_e20"
    ~content:
      "\\documentclass{article}\n\
       \\makeatletter\\newcommand{\\fin}{\\@gobbletwo x}\\makeatother\n\
       \\begin{document}\n\
       x\n\
       \\fin\\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e22_href_pending: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! Missing \endcsname inserted. *)
  check2 ~name:"cc_eod_e22"
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{hyperref}\n\
       \\begin{document}\n\
       x\n\
       \\href{http://a.b/}\\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* e23_gobble_verbatim: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! Incomplete \iffalse; all text was ignored after
     line 6. *)
  check2 ~name:"cc_eod_e23"
    ~content:
      "\\documentclass{article}\n\
       \\newcommand{\\gobble}[1]{}\n\
       \\begin{document}\n\
       x\n\
       \\gobble\\begin{verbatim}\n\
       \\iffalse\n\
       \\end{verbatim}\n\
       y\n\
       \\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* f12_kern_digit: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! Illegal unit of measure (pt inserted). *)
  check2 ~name:"cc_eod_f12"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\\kern 1\\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* f25_xparse_b_env: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=1 ! File ended while scanning use of \@xverbatim. *)
  check2 ~name:"cc_eod_f25"
    ~content:
      "\\documentclass{article}\n\
       \\NewDocumentEnvironment{foo}{+b}{#1}{}\n\
       \\begin{document}\n\
       x\n\
       \\begin{foo}\n\
       \\begin{verbatim}\n\
       v\n\
       \\end{verbatim}\n\
       \\end{foo}\n\
       \\end{document}\n\
       \\typeout{TAILREAD}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* g08_empty_body: a false READY of the original design, kept NOT-READY;
     laptop pdflatex: no rc=0 *)
  check2 ~name:"cc_eod_g08"
    ~content:"\\documentclass{article}\n\\begin{document}\n\\end{document}\n}\n"
    false (t5_lists [ "DELIM-001" ]);
  (* r01_undefined_cmd_tail: a false READY of the original design, kept
     NOT-READY; laptop pdflatex: no rc=1 ! Undefined control sequence. *)
  check2 ~name:"cc_eod_r01"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\undefinedcmd x\n\
       \\end{document}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* b01_body_close: a brace fault before the stop; laptop pdflatex: no rc=1 !
     Too many }'s. *)
  check2 ~name:"cc_eod_b01"
    ~content:
      "\\documentclass{article}\n\\begin{document}\nx}\n\\end{document}\n" false
    (t5_lists [ "DELIM-001" ]);
  (* x01_comment_end_ff: the FF before the real stop stays in the prefix; laptop
     pdflatex: no rc=1 ! LaTeX Error: Invalid UTF-8 byte 'FF. *)
  check2 ~name:"cc_eod_x01"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       %\\end{document}\n\
       a \xff b\n\
       \\end{document}\n"
    false (t5_lists [ "ENC-001" ]);
  (* x02_iffalse_end_ff: the FF before the real stop stays in the prefix; laptop
     pdflatex: no rc=1 ! LaTeX Error: Invalid UTF-8 byte 'FF. *)
  check2 ~name:"cc_eod_x02"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\iffalse\n\
       \\end{document}\n\
       \\fi\n\
       a \xff b\n\
       \\end{document}\n"
    false (t5_lists [ "ENC-001" ]);
  (* x04_verbatim_end_ff: the FF before the real stop stays in the prefix;
     laptop pdflatex: no rc=1 ! LaTeX Error: Invalid UTF-8 byte 'FF. *)
  check2 ~name:"cc_eod_x04"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\begin{verbatim}\n\
       \\end{document}\n\
       \\end{verbatim}\n\
       a \xff b\n\
       \\end{document}\n"
    false (t5_lists [ "ENC-001" ]);
  (* x14_gobble_ff: the FF before the real stop stays in the prefix; laptop
     pdflatex: no rc=1 ! LaTeX Error: Invalid UTF-8 byte 'FF. *)
  check2 ~name:"cc_eod_x14"
    ~content:
      "\\documentclass{article}\n\
       \\newcommand{\\gob}[1]{}\n\
       \\begin{document}\n\
       x\\gob\\end{document}\n\
       a \xff b\n\
       \\end{document}\n"
    false (t5_lists [ "ENC-001" ]);
  (* x15_comment_mid_ff: the FF before the real stop stays in the prefix; laptop
     pdflatex: no rc=1 ! LaTeX Error: Invalid UTF-8 byte 'FF. *)
  check2 ~name:"cc_eod_x15"
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{comment}\n\
       \\begin{document}\n\
       x\n\
       \\begin{comment}\n\
       foo \\end{comment} bar\n\
       \\end{document}\n\
       \\end{comment}\n\
       a \xff b\n\
       \\end{document}\n"
    false (t5_lists [ "ENC-001" ]);
  (* c15_comment_midline: comment.sty mid-line end: no cut; laptop pdflatex: no
     rc=1 ! Too many }'s. *)
  check2 ~name:"cc_eod_c15"
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{comment}\n\
       \\begin{document}\n\
       x\n\
       \\begin{comment}\n\
       foo \\end{comment} bar\n\
       \\end{document}\n\
       \\end{comment}\n\
       }\n\
       \\end{document}\n"
    false (t5_lists [ "DELIM-001" ]);
  (* m01_math_open_tail: math open at the stop: no cut; laptop pdflatex: no rc=1
     ! Missing $ inserted. *)
  check2 ~name:"cc_eod_m01"
    ~content:
      "\\documentclass{article}\n\\begin{document}\nx $y \\end{document}\n$}\n"
    false (t5_lists [ "DELIM-001" ]);
  (* m05_be_unclosed: a macro-opened environment: no cut; laptop pdflatex: no
     rc=1 ! Missing $ inserted. *)
  check2 ~name:"cc_eod_m05"
    ~content:
      "\\documentclass{article}\n\
       \\newcommand{\\be}{\\begin{equation}}\n\
       \\begin{document}\n\
       x \\be y\n\
       \\end{document}\n\
       }\n"
    false (t5_lists [ "DELIM-001" ]);
  (* c13_textbf_open: the fatal runaway argument stays fatal; laptop pdflatex:
     no rc=1 ! File ended while scanning use of \textbf . *)
  check2 ~name:"cc_eod_c13"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\textbf{oops\\end{document}\n"
    false (t5_lists [ "DELIM-001" ]);
  (* a01_tail_close: bytes after the stop are not read; laptop pdflatex: yes *)
  check2 ~name:"cc_eod_a01"
    ~content:
      "\\documentclass{article}\n\\begin{document}\nx\n\\end{document}\n}\n"
    true any_reason;
  (* a11_sameline_close: bytes after the stop are not read; laptop pdflatex:
     yes *)
  check2 ~name:"cc_eod_a11"
    ~content:
      "\\documentclass{article}\n\\begin{document}\nx\n\\end{document}}\n" true
    any_reason;
  (* a05_tail_ff: bytes after the stop are not read; laptop pdflatex: yes *)
  check2 ~name:"cc_eod_a05"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       a \xff b\n"
    true any_reason;
  (* a06_tail_c080: bytes after the stop are not read; laptop pdflatex: yes *)
  check2 ~name:"cc_eod_a06"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       a \xc0\x80 b\n"
    true any_reason;
  (* a07_tail_eda080: bytes after the stop are not read; laptop pdflatex: yes *)
  check2 ~name:"cc_eod_a07"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       a \xed\xa0\x80 b\n"
    true any_reason;
  (* a08_tail_bom: bytes after the stop are not read; laptop pdflatex: yes *)
  check2 ~name:"cc_eod_a08"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       a \xef\xbb\xbf b\n"
    true any_reason;
  (* a09_tail_c285: bytes after the stop are not read; laptop pdflatex: yes *)
  check2 ~name:"cc_eod_a09"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       a \xc2\x85 b\n"
    true any_reason;
  (* c07_space_end: bytes after the stop are not read; laptop pdflatex: yes *)
  check2 ~name:"cc_eod_c07"
    ~content:
      "\\documentclass{article}\n\\begin{document}\nx\n\\end {document}\n}\n"
    true any_reason;
  (* c21_cr_only: bytes after the stop are not read; laptop pdflatex: yes *)
  check2 ~name:"cc_eod_c21"
    ~content:
      "\\documentclass{article}\r\\begin{document}\rx\r\\end{document}\r}\r"
    true any_reason;
  (* c39_endenv_pred: bytes after the stop are not read; laptop pdflatex: yes *)
  check2 ~name:"cc_eod_c39"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\begin{center}x\\end{center}\n\
       \\end{document}\n\
       }\n"
    true any_reason;
  (* x67_input_body: bytes after the stop are not read; laptop pdflatex: yes *)
  check2 ~name:"cc_eod_x67"
    ~files:[ ("body.tex", "\\newcommand{\\hi}{hello}\n\\hi\\ world.\n") ]
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\input{body}\n\
       \\end{document}\n\
       }\n"
    true any_reason;
  (* f03_utf8_pred: bytes after the stop are not read; laptop pdflatex: yes *)
  check2 ~name:"cc_eod_f03"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       caf\xc3\xa9\\end{document}\n\
       }\n"
    true any_reason;
  (* f15_percent_pred: bytes after the stop are not read; laptop pdflatex:
     yes *)
  check2 ~name:"cc_eod_f15"
    ~content:
      "\\documentclass{article}\n\\begin{document}\n100\\%\\end{document}\n}\n"
    true any_reason;
  (* c13b_textbf_tail: bytes after the stop are not read; laptop pdflatex: yes
     ((\end occurred inside a group at level 1)) *)
  check2 ~name:"cc_eod_c13b"
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\textbf{oops \\end{document}\n\
       }\n"
    true any_reason;
  (* x01_ams_cr_space_bracket: amsmath \\\\ + newline + [ is content; laptop
     pdflatex: yes *)
  check2 ~name:"cc_math_x01"
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{amsmath}\n\
       \\begin{document}\n\
       \\begin{align}\n\
      \  f &= g \\\\\n\
      \  [0, 1) \\ni t &\\mapsto \\left( x[t] + 1 \\right)\n\
       \\end{align}\n\
       \\end{document}\n"
    true any_reason;
  (* x02_ams_cr_space_bracket_hide: the unclosed \\left is not hidden in a
     bracket skip; laptop pdflatex: no rc=1 ! Extra }, or forgotten \right. *)
  check2 ~name:"cc_math_x02"
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{amsmath}\n\
       \\begin{document}\n\
       \\begin{align}\n\
      \  f &= g \\\\\n\
      \  [0, 1) &\\ni \\left( x\n\
       \\end{align}\n\
       see [2].\n\n\
       More text.\n\
       \\end{document}\n"
    false (t5_lists [ "DELIM-003" ]);
  (* x05_gather_opt_g10: gather takes no [..]; laptop pdflatex: no rc=1 !
     Missing \right. inserted. *)
  check2 ~name:"cc_math_x05"
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{amsmath}\n\
       \\begin{document}\n\
       \\begin{gather}\n\
       [0,1) \\ni x\n\
       \\end{gather}\n\
       see [2].\n\n\
       Later $\\left( y$ here.\n\
       \\end{document}\n"
    false (t5_lists [ "DELIM-003" ]);
  (* x38_given_regress: \\given expands; the broken formula is still caught;
     laptop pdflatex: no rc=1 ! Missing \right. inserted. *)
  check2 ~name:"cc_math_x38"
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{amsmath}\n\
       \\newcommand{\\given}{\\,\\middle|\\,}\n\
       \\begin{document}\n\
       Broken $\\left( y$ here.\n\n\
       Later $\\left( a \\given b \\right)$.\n\
       \\end{document}\n"
    false (t5_lists [ "DELIM-003" ]);
  (* x42_input_child_after_use: a child \\input after the use does not exonerate
     it; laptop pdflatex: no rc=1 ! Undefined control sequence. *)
  check2 ~name:"cc_math_x42"
    ~files:[ ("lrm.tex", "\\newcommand{\\lb}{\\left(}\n") ]
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{amsmath}\n\
       \\begin{document}\n\
       $\\lb x \\right)$\n\
       \\input{lrm}\n\
       $\\lb y \\right)$\n\
       \\end{document}\n"
    false (t5_lists [ "DELIM-004" ]);
  (* m38_input_macros: a child macro before the use: closure filter; laptop
     pdflatex: yes *)
  check2 ~name:"cc_math_m38"
    ~files:[ ("m38macros.tex", "\\newcommand{\\lb}{\\left(}\n") ]
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{amsmath}\n\
       \\input{m38macros}\n\
       \\begin{document}\n\
       $\\lb x \\right)$\n\
       \\end{document}\n"
    true any_reason;
  (* x21_endinput_same_line: \\endinput finishes its line; laptop pdflatex:
     yes *)
  check2 ~name:"cc_math_x21"
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{amsmath}\n\
       \\begin{document}\n\
       $\\left( x \\endinput \\right)$ \\end{document}\n"
    true any_reason;
  (* x10_bm_cross: bm opens no group; laptop pdflatex: yes *)
  check2 ~name:"cc_math_x10"
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{amsmath}\n\
       \\usepackage{bm}\n\
       \\begin{document}\n\
       $\\bm{\\left(} x \\bm{\\right)}$\n\
       \\end{document}\n"
    true any_reason;
  (* x65_let_mathopen_textbox: \\let to \\( inside a box; laptop pdflatex:
     yes *)
  check2 ~name:"cc_math_x65"
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{amsmath}\n\
       \\let\\mopen\\(\n\
       \\let\\mclose\\)\n\
       \\begin{document}\n\
       See \\mbox{\\mopen\\left( x \\right)\\mclose} and \
       $\\text{\\mopen\\left( y \\right)\\mclose}$.\n\
       \\end{document}\n"
    true any_reason;
  (* the designer's base math cases *)
  check2 ~name:"cc_lr_comment"
    ~content:(d ^ "Text % see $\\left($ here\nmore.\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_lr_ddisplay"
    ~content:(d ^ "$$\\left( x$$\n\\end{document}\n")
    false (t5_lists [ "DELIM-003" ]);
  check2 ~name:"cc_lr_middle"
    ~content:(d ^ "$\\left( a \\right) \\middle| b$\n\\end{document}\n")
    false (t5_lists [ "DELIM-011" ]);
  check2 ~name:"cc_lr_cells"
    ~content:
      (dc
      ^ "\\usepackage{amsmath}\n"
      ^ bd
      ^ "\\begin{align}\\left( a & b \\right)\\end{align}\n\\end{document}\n")
    false
    (t5_lists [ "DELIM-003"; "DELIM-004" ]);
  check2 ~name:"cc_lr_nullfix"
    ~content:
      (dc
      ^ "\\usepackage{amsmath}\n"
      ^ bd
      ^ "\\begin{align}a &= \\left( b \\right. \\\\ &\\quad \\left. c \
         \\right)\\end{align}\n\
         \\end{document}\n")
    true any_reason;
  check2 ~name:"cc_lr_closure"
    ~files:[ ("lrmacros.tex", "\\newcommand{\\lb}{\\left(}\n") ]
    ~content:
      (dc ^ "\\input{lrmacros}\n" ^ bd ^ "$\\lb x \\right)$\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_lr_after_end"
    ~content:(d ^ "x\n\\end{document}\n$\\left( x$\n")
    true any_reason;
  (* 2026-11-28 (final fix round, review false_ready F1/F2): under a
     comment-blanking breaker the walk is undecided and the baseline count
     stands. This verbatim case compiles: a KNOWN false NOT-READY, the baseline
     one (dropping the ids instead passed c01, c07, c70, c71: rc 1). *)
  check2 ~name:"cc_lr_breaker"
    ~content:
      (dc
      ^ "\\usepackage{fancyvrb}\\DefineVerbatimEnvironment{code}{Verbatim}{}\n"
      ^ bd
      ^ "\\begin{code}\n$\\left( x$\n\\end{code}\n\\end{document}\n")
    false (t5_lists [ "DELIM-003" ]);
  (* x42 through the CLI's closure: \input{lrm} AFTER the first use *)
  check2 ~name:"cc_lr_closure_after_use"
    ~files:[ ("lrm.tex", "\\newcommand{\\lb}{\\left(}\n") ]
    ~content:
      (d
      ^ "$\\lb x \\right)$\n\\input{lrm}\n$\\lb y \\right)$\n\\end{document}\n"
      )
    false (t5_lists [ "DELIM-004" ]);

  (* ══════════════════════════════════════════════════════════════════════
     2026-11-28 final fix round: the review findings, both directions. Probe
     directories ~/.cache/lp-belt-2026-11-27/review/{false_ready,
     false_not_ready,regression}/; "compiles"/"fails" is laptop pdflatex (TeX
     Live 2026), not the pinned oracle.
     ══════════════════════════════════════════════════════════════════════ *)
  let am = "\\documentclass{article}\n\\usepackage{amsmath,amssymb}\n" in
  (* false_ready F2: the closure filter keeps the root's lr ids when the closure
     is undecided (c07, c70, c72 fail: "Missing \right. inserted") *)
  check2 ~name:"cc_fix_c07_child_breaker_left"
    ~files:[ ("c07sec.tex", "Code \\Verb|x| here.\n") ]
    ~content:
      (dc
      ^ "\\usepackage{fancyvrb}\n"
      ^ bd
      ^ "\\input{c07sec}\nText $\\left( x$ more.\n\\end{document}\n")
    false (t5_lists [ "DELIM-003" ]);
  check2 ~name:"cc_fix_c70_local_cls_makeother"
    ~files:
      [
        ( "c70art.cls",
          "\\NeedsTeXFormat{LaTeX2e}\n\
           \\ProvidesClass{c70art}\n\
           \\LoadClass{article}\n\
           {\\@makeother\\% \\gdef\\pct{%}}\n" );
      ]
    ~content:
      "\\documentclass{c70art}\n\
       \\begin{document}\n\
       Text $\\left( x$ more.\n\
       \\end{document}\n"
    false (t5_lists [ "DELIM-003" ]);
  check2 ~name:"cc_fix_c72_child_ifmmode_macro"
    ~files:
      [
        ( "c72macros.tex",
          "\\newcommand\\vect[1]{\\ifmmode\\mathbf{#1}\\else\\textbf{#1}\\fi}\n"
        );
      ]
    ~content:
      (dc
      ^ "\\input{c72macros}\n"
      ^ bd
      ^ "Let $\\vect{v}$ be.\n\nText $\\left( x$ more.\n\\end{document}\n")
    false (t5_lists [ "DELIM-003" ]);
  (* regression F2: an \includeonly may exclude the child that defines \lb
     (lr_includeonly fails: "Undefined control sequence") *)
  check2 ~name:"cc_fix_lr_includeonly"
    ~files:
      [
        ("lrioa.tex", "Chapter A text.\n");
        ("lriob.tex", "\\newcommand{\\lb}{\\left(}\nChapter B.\n");
      ]
    ~content:
      "\\documentclass{report}\n\
       \\includeonly{lrioa}\n\
       \\begin{document}\n\
       \\include{lriob}\n\
       \\include{lrioa}\n\
       Root $\\lb x \\right)$ text.\n\
       \\end{document}\n"
    false (t5_lists [ "DELIM-004" ]);
  (* false_ready F1 through the CLI path: a breaker elsewhere (c01 fails) *)
  check2 ~name:"cc_fix_c01_verb_left"
    ~content:
      (dc
      ^ "\\usepackage{fancyvrb}\n"
      ^ bd
      ^ "Code \\Verb|x| here.\nText $\\left( x$ more.\n\\end{document}\n")
    false (t5_lists [ "DELIM-003" ]);
  (* false_ready F3: the last-backslash tail cut is gone (a11, a12, i05 fail:
     "Invalid UTF-8 byte FF"; their ASCII controls compile) *)
  check2 ~name:"cc_fix_a11_gobble_ff"
    ~content:
      (dc
      ^ "\\newcommand\\gobble[1]{}\n\\let~\\enddocument\n"
      ^ bd
      ^ "Hello.\n\\gobble\\end{document} \xff~\n")
    false (enc_is [ "ENC-001" ]);
  check2 ~name:"cc_fix_a12_kernel_gobble_ff"
    ~content:
      (dc
      ^ "\\let~\\enddocument\n\\makeatletter\n"
      ^ bd
      ^ "Hello.\n\\@gobble\\end{document} \xff~\n")
    false (enc_is [ "ENC-001" ]);
  check2 ~name:"cc_fix_i05_iffileexists_ff"
    ~content:(d ^ "\\IfFileExists{article.cls} y\\end{document}\n\xff\n")
    false (enc_is [ "ENC-001" ]);
  (* false_not_ready F1 / regression F3: a harmless ^^ breaks nothing, and the
     ^^ view converts only what TeX reads (all compile) *)
  check2 ~name:"cc_fix_k01_cls_typeout_c1_comment"
    ~files:
      [
        ( "k01jour.cls",
          "\\NeedsTeXFormat{LaTeX2e}\n\
           \\ProvidesClass{k01jour}\n\
           \\LoadClass{article}\n\
           \\typeout{^^JThis is k01jour^^J}\n" );
      ]
    ~content:
      "\\documentclass{k01jour}\n\
       \\usepackage{amsmath,amssymb}\n\
       \\begin{document}\n\
       %%Note: \xc2\x85 \xc2\x96 template comment\n\
       Text.\n\
       \\end{document}\n"
    true any_reason;
  check2 ~name:"cc_fix_c01_typeout_latin1_comment"
    ~content:
      (am
      ^ "\\typeout{^^JHello^^J}\n"
      ^ bd
      ^ "Text. % caf\xe9\nMore.\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_c02_hathat_in_comment"
    ~content:
      (am ^ bd ^ "Text. % write ^^e9 for e-acute\nMore.\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_k02_sty_typeout_latin1_comment"
    ~files:[ ("k02sty.sty", "\\ProvidesPackage{k02sty}\n\\typeout{^^J}\n") ]
    ~content:
      (am
      ^ "\\usepackage{k02sty}\n"
      ^ bd
      ^ "Text. % Fran\xe7ois\nMore.\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_hh_cmt"
    ~content:(d ^ "Text here. % see ^^ff here\nMore text.\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_hh_tail"
    ~content:(d ^ "Text here.\n\\end{document}\nnotes ^^ff\n")
    true any_reason;
  (* false_not_ready F2-F4, regression F2: a child is scanned only where TeX
     provably reads it, and only what it provably expands (all compile) *)
  let latin1 = "Old Caf\xe9 na\xefve.\n" in
  check2 ~name:"cc_fix_c04_includeonly_excluded"
    ~files:[ ("fxc04a.tex", latin1); ("fxc04b.tex", "New chapter.\n") ]
    ~content:
      (am
      ^ "\\includeonly{fxc04b}\n"
      ^ bd
      ^ "\\include{fxc04a}\n\\include{fxc04b}\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_c09_iffalse_input"
    ~files:[ ("fxc09.tex", latin1) ]
    ~content:
      (am ^ bd ^ "\\iffalse\n\\input{fxc09}\n\\fi\nText.\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_c11_unused_macro_input"
    ~files:[ ("fxc11.tex", latin1) ]
    ~content:
      (am
      ^ "\\newcommand{\\appx}{\\input{fxc11}}\n"
      ^ bd
      ^ "Text.\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_e18_input_after_end"
    ~files:[ ("fxe18.tex", latin1) ]
    ~content:(am ^ bd ^ "Text.\n\\end{document}\n\\input{fxe18}\n")
    true any_reason;
  check2 ~name:"cc_fix_c05_child_endinput_notes"
    ~files:
      [
        ( "fxc05.tex",
          "Chapter text.\n\\endinput\n\\section{Old notes}\n" ^ latin1 );
      ]
    ~content:(am ^ bd ^ "\\input{fxc05}\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_c06_cp1251_child"
    ~files:[ ("fxc06.tex", "\xcf\xf0\xe8\xe2\xe5\xf2 \xec\xe8\xf0.\n") ]
    ~content:
      (am
      ^ "\\usepackage[T2A]{fontenc}\n\
         \\usepackage[cp1251]{inputenc}\n\
         \\usepackage[russian]{babel}\n"
      ^ bd
      ^ "\\input{fxc06}\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_c08_inputenx_child"
    ~files:[ ("fxc08.tex", latin1) ]
    ~content:
      (am
      ^ "\\usepackage[T1]{fontenc}\n\\usepackage[latin1]{inputenx}\n"
      ^ bd
      ^ "\\input{fxc08}\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_e07_option_list_comment_breaks"
    ~files:[ ("fxe07.tex", latin1) ]
    ~content:
      (am
      ^ "\\usepackage[T1]{fontenc}\n\\usepackage[%\n  latin1%\n]{inputenc}\n"
      ^ bd
      ^ "\\input{fxe07}\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_e01_passoptions_latin1"
    ~files:[ ("fxe01.tex", latin1) ]
    ~content:
      (am
      ^ "\\PassOptionsToPackage{latin1}{inputenc}\n\
         \\usepackage[T1]{fontenc}\n\
         \\usepackage{inputenc}\n"
      ^ bd
      ^ "\\input{fxe01}\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_c13_child_iffalse"
    ~files:[ ("fxc13.tex", "Text.\n\\iffalse\n" ^ latin1 ^ "\\fi\nMore.\n") ]
    ~content:(am ^ bd ^ "\\input{fxc13}\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_c12_child_comment_env"
    ~files:
      [
        ( "fxc12.tex",
          "Text.\n\\begin{comment}\n" ^ latin1 ^ "\\end{comment}\nMore.\n" );
      ]
    ~content:
      (am ^ "\\usepackage{comment}\n" ^ bd ^ "\\input{fxc12}\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_e19_child_unused_macro"
    ~files:
      [ ("fxe19.tex", "\\newcommand{\\old}{Old Caf\xe9 na\xefve}\nText.\n") ]
    ~content:(am ^ bd ^ "\\input{fxe19}\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_m03_child_detokenize"
    ~files:[ ("fxm03.tex", "\\typeout{\\detokenize{Caf\xe9 na\xefve}}Text.\n") ]
    ~content:(am ^ bd ^ "\\input{fxm03}\n\\end{document}\n")
    true any_reason;
  check2 ~name:"cc_fix_child_cmt_breaker"
    ~files:
      [
        ( "fxccb.tex",
          "Chapter text.\n% note: caf\xe9 old latin1 comment\nMore.\n" );
      ]
    ~content:
      (dc
      ^ "\\usepackage{fancyvrb}\n"
      ^ bd
      ^ "Code \\Verb|x| here.\n\\input{fxccb}\n\\end{document}\n")
    true any_reason;
  (* KNOWN FALSE READY, a labelled residual pin (baseline READY too): the child
     gobbles its own \endinput, so the FF after it is read (d07 fails). The
     child scan stops at the first command that may discard its argument. *)
  check2 ~name:"cc_fix_d07_child_gobble_endinput_RESIDUAL"
    ~files:[ ("fxd07.tex", "Text.\n\\gobble\\endinput\n\xff\n") ]
    ~content:
      (dc
      ^ "\\newcommand\\gobble[1]{}\n"
      ^ bd
      ^ "\\input{fxd07}\n\\end{document}\n")
    true any_reason;
  (* TeX finishes the line that holds \endinput (review d05: an FF after it on
     the same line fails, "Invalid UTF-8 byte FF"). The probe d05 itself stays
     READY: tex_stop refuses a child that ends with \endinput inside the R1
     window, so no child is scanned (baseline READY too). *)
  check2 ~name:"cc_fix_d05_child_endinput_same_line_ff"
    ~files:
      [ ("fxd05.tex", "Text.\n\\endinput \xff and then some more words.\n") ]
    ~content:(d ^ "\\input{fxd05}\n\\end{document}\n")
    false (enc_is [ "ENC-001" ]);
  (* ... and where TeX does read it, the child fails (d02, d04: "Invalid UTF-8
     byte FF"; x10 above) *)
  check2 ~name:"cc_fix_d02_commented_latin1_child_ff"
    ~files:[ ("fxd02.tex", "Text \xff here.\n") ]
    ~content:
      (dc
      ^ "%\\usepackage[latin1]{inputenc}\n"
      ^ bd
      ^ "\\input{fxd02}\n\\end{document}\n")
    false (enc_is [ "ENC-001" ]);
  check2 ~name:"cc_fix_d04_verb_inputencoding_child_ff"
    ~files:[ ("fxd04.tex", "Text \xff here.\n") ]
    ~content:
      (d
      ^ "Use \\verb|\\inputencoding| carefully.\n\
         \\input{fxd04}\n\
         \\end{document}\n")
    false (enc_is [ "ENC-001" ]);
  check2 ~name:"cc_fix_utf8_inputenc_child_latin1"
    ~files:[ ("fxu8.tex", latin1) ]
    ~content:
      (dc
      ^ "\\usepackage[utf8]{inputenc}\n"
      ^ bd
      ^ "\\input{fxu8}\n\\end{document}\n")
    false (enc_is [ "ENC-005" ]);

  (* ══════════════════════════════════════════════════════════════════════
     2026-11-27 belt work, design prt (REVISED): T0 and PRT-001 read the
     readiness parse ([Validators.readiness_parse_errors]). Each case runs on
     the fast AND the full path, which must give the SAME reason list; and on
     every case a PRT-001 in T5 comes with a T0 reason (PRT-001 is
     verdict-redundant with T0). Probes: ~/.cache/lp-belt-2026-11-27/
     {design,check}/prt/p/; "compiles"/"fails" is laptop pdflatex (TeX Live
     2026), not the pinned oracle.
     ══════════════════════════════════════════════════════════════════════ *)
  let c03 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text $a ^^5c% $ b\n\
     c$ more.\n\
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
  let c16 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Some text here.\n\
     \\iffalse $ \\if@twocolumn \\fi $ \\fi\n\
     \\begin{itemize}\n\
     text $x\n\
     \\end{document}\n"
  in
  let c17 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Some text here.\n\
     \\iffalse \\begin{itemize} \\fi \\fi\n\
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
  let c26 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Some text\\\\ [aaaaaaaaaa\\iffalse\\begin{itemize}\\fi]\n\
     more.\n\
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
  let c65 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\begin{itemize}\n\
     \\item [aaaaaaaaaa\\iffalse] \\begin{enumerate}\\fi\n\
     \\item x\n\
     \\end{itemize}\n\
     \\end{document}\n"
  in
  let c09 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\begin{equation}\n\
     a % \\end{equation}\n\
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
  let p16 =
    "\\documentclass{article}\r\\begin{document}\rText.\r% \
     c\r$x\r\\end{document}\r"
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
  let c04 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     Text $a ^^5c% $ b.\n\
     More text.\n\
     \\end{document}\n"
  in
  let c08 =
    "\\documentclass{article}\r\n\
     \\begin{document}\r\n\
     Text $x % $\r\n\
     y$ more.\r\n\
     \\end{document}\r\n"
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
  let c45 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\begin{figure}[h]\n\
     \\iffalse\\begin{itemize}\\fi\n\
     \\caption{A}\n\
     \\end{figure}\n\
     \\end{document}\n"
  in
  let c49 =
    "\\documentclass{article}\n\
     \\usepackage[latin1]{inputenc}\n\
     \\begin{document}\n\
     Text $x % \xe9 $\n\
     y$ more.\n\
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
  let p03 =
    "\\documentclass{article}\n\\begin{document}\n$x % $\ny$\n\\end{document}\n"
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
  let p11 =
    "\\documentclass{article}\n\
     \\begin{document}\n\
     \\begin{equation} x % \\end{equation}\n\
     y \\end{equation}\n\n\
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
  let i03 =
    "\\documentclass{article}\n\
     \\usepackage{listings}\n\
     \\begin{document}\n\
     \\lstinline|$| % $\n\
     \\begin{itemize}\n\
     $\n\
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
  let i17 =
    "\\documentclass{article}\n\
     \\usepackage{url}\n\
     \\begin{document}\n\
     Text\\footnote{see \\url{a.b}} $x % $\n\
     y$ more.\n\
     \\end{document}\n"
  in
  let check_rd ~name ?(files = []) ~content expect_ready =
    List.iter (fun (f, c) -> ignore (write_file f c)) files;
    let path = write_file (name ^ ".tex") content in
    run (name ^ " [fast=full]") (fun tag ->
        match Project_model.of_root path with
        | Error _ -> expect false (tag ^ ": setup failed")
        | Ok proj ->
            let profile = mk_profile ~tex_path:path in
            let reasons fast =
              match
                Compile_contract.check_ready_to_compile ~fast proj profile
              with
              | Compile_contract.Ready -> []
              | NotReady rs -> rs
            in
            let rf = reasons true and rl = reasons false in
            expect
              (show rf = show rl)
              (Printf.sprintf "%s: fast [%s] <> full [%s]" tag (show rf)
                 (show rl));
            expect
              (rf = [] = expect_ready)
              (Printf.sprintf "%s: want %s, got [%s]" tag
                 (if expect_ready then "Ready" else "NotReady")
                 (show rf));
            let has_t0 =
              List.exists
                (function
                  | Compile_contract.T0_parse_fails _ -> true | _ -> false)
                rf
            in
            expect
              ((not (List.mem "PRT-001" (t5_ids rf))) || has_t0)
              (tag ^ ": PRT-001 without a T0 reason: " ^ show rf))
  in
  (* NOT-READY: each fails on laptop pdflatex *)
  List.iter
    (fun (n, c) -> check_rd ~name:("cc_prt_" ^ n) ~content:c false)
    [
      ("c03", c03);
      ("c06", c06);
      ("c07", c07);
      ("c10", c10);
      ("c11", c11);
      ("c12", c12);
      ("c13", c13);
      ("c14b", c14b);
      ("c15", c15);
      ("c16", c16);
      ("c17", c17);
      ("c18", c18);
      ("c19", c19);
      ("c20", c20);
      ("c21", c21);
      ("c26", c26);
      ("c31", c31);
      ("c65", c65);
      ("c09", c09);
      ("c36", c36);
      ("p06", p06);
      ("p10", p10);
      ("p16", p16);
      ("p17", p17);
      ("p18", p18);
      ("p39", p39);
    ];
  (* READY: each compiles on laptop pdflatex *)
  List.iter
    (fun (n, c) -> check_rd ~name:("cc_prt_" ^ n) ~content:c true)
    [
      ("c04", c04);
      ("c08", c08);
      ("c25", c25);
      ("c27", c27);
      ("c35", c35);
      ("c45", c45);
      ("c49", c49);
      ("c50", c50);
      ("c56", c56);
      ("c57", c57);
      ("p03", p03);
      ("p04", p04);
      ("p05", p05);
      ("p11", p11);
      ("p28", p28);
    ];
  (* impl/prt/p probes: i03 (math opener in \lstinline), i06 (url-% in an
     argument), i08 (\href owes its text) fail; i07 (url unit) and i17 (url
     without % in an argument) compile *)
  List.iter
    (fun (n, c, r) -> check_rd ~name:("cc_prt_" ^ n) ~content:c r)
    [
      ("i03", i03, false);
      ("i06", i06, false);
      ("i08", i08, false);
      ("i07", i07, true);
      ("i17", i17, true);
    ];
  (* c32: a '%' made catcode 12 in an \input child (hex form, not LP-Foreign in
     a child); A2 sees \catcode in the closure, the parse stays the historical
     one (laptop pdflatex fails, Missing $ inserted) *)
  check_rd ~name:"cc_prt_c32"
    ~files:[ ("c32child.tex", "\\catcode\"25=12\n") ]
    ~content:
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\input{c32child}\n\
       Text $a % $ b\n\
       c$ more.\n\
       \\end{document}\n"
    false;
  (* the closure gate: a \MakeShortVerb in an \input child suppresses the
     comment channel of the parse (fail-closed, as OPEN-042) *)
  check_rd ~name:"cc_prt_shortverb_child"
    ~files:[ ("svchild.tex", "\\MakeShortVerb{\\|}\n") ]
    ~content:
      "\\documentclass{article}\n\
       \\usepackage{shortvrb}\n\
       \\begin{document}\n\
       \\input{svchild}\n\
       Text $x % $\n\
       y$ more.\n\
       \\end{document}\n"
    false;
  (* p36/p37: T0 and PRT-001 leave, the structural-fatal reason stays (another
     gate's false NOT-READY; both compile on laptop pdflatex) *)
  List.iter
    (fun (n, c) ->
      let path = write_file ("cc_prt_" ^ n ^ ".tex") c in
      run
        ("cc_prt_" ^ n ^ " [structural only]")
        (fun tag ->
          match Project_model.of_root path with
          | Error _ -> expect false (tag ^ ": setup failed")
          | Ok proj -> (
              match
                Compile_contract.check_ready_to_compile proj
                  (mk_profile ~tex_path:path)
              with
              | Compile_contract.Ready -> expect false (tag ^ ": Ready")
              | NotReady rs ->
                  expect
                    (List.for_all
                       (function
                         | Compile_contract.T_structural_fatal _ -> true
                         | _ -> false)
                       rs)
                    (tag ^ ": only the structural-fatal reason: " ^ show rs))))
    [ ("p36", p36); ("p37", p37) ];

  (* Belt guard (design feff A6/R2): no compile-blocking id takes part in a
     conflicts_with edge, and the U+FEFF trio carries no edge. *)
  run "no conflicts_with edge touches a compile-blocking id" (fun tag ->
      let blocking = Validators.compile_blocking_ids in
      let own_ok =
        List.for_all
          (fun id ->
            match Rule_contract_loader.find_opt id with
            | Some c -> c.Rule_contract_loader.conflicts_with = []
            | None -> true)
          blocking
      in
      let others_ok =
        List.for_all
          (fun (c : Rule_contract_loader.contract) ->
            not (List.exists (fun i -> List.mem i blocking) c.conflicts_with))
          (Rule_contract_loader.load ())
      in
      let trio_ok =
        List.for_all
          (fun id ->
            match Rule_contract_loader.find_opt id with
            | Some c -> c.Rule_contract_loader.conflicts_with = []
            | None -> false)
          [ "ENC-002"; "SPC-012"; "CHAR-021" ]
      in
      expect (own_ok && others_ok && trio_ok) tag);

  cleanup_dir ();
  finalise "compile-contract"
