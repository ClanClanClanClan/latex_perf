(** Pre-compile readiness contract. See [compile_contract.mli]. *)

type reason =
  | T0_parse_fails of { file : string; message : string }
  | T0_lp_foreign of { file : string; constructs : string }
  | T1_expansion_fails of string
  | T2_project_not_closed of [ `Cycle_in_build_graph | `Missing_file of string ]
  | T3_profile_incompatible of { feature : string; profile : string }
  | T4_semantic_incoherent of
      [ `Duplicate_labels of string list | `Missing_bib_entries of string list ]
  | T5_rule_violations of string list
  | T_structural_fatal of string list
  | T_input_too_large of int
  | T_artefact_fatal of { file : string; message : string }

type ready_check_result = Ready | NotReady of reason list

(* Feature→profile compatibility table. Mirrors the data in
   specs/v26/compilation_profiles.yaml but encoded here for runtime access
   without a yaml dep. *)
let feature_compatible (feature : Project_model.declared_feature)
    (engine : Project_model.engine_profile) : bool =
  let open Project_model in
  match (feature, engine) with
  (* UTF8_inputenc works everywhere except ptex_uptex (uses its own enc) *)
  | UTF8_inputenc, Ptex_uptex -> false
  | UTF8_inputenc, _ -> true
  (* UTF8_direct: xe/lua, AND pdflatex -- pdfTeX has defaulted to UTF-8 INPUT
     DECODING since TeX Live 2018, so raw UTF-8 with no inputenc compiles.
     MEASURED at the pin (pdfTeX 3.141592653-2.6-1.40.29): rc 0, and pdftotext
     recovers the accented text. This row said `false` and the engine
     contradicted it. ⚠ DECODING, not REPERTOIRE: pdflatex accepts UTF-8 BYTES,
     not every CHARACTER. Measured at the same pin, a Cyrillic body dies rc 1
     with "! LaTeX Error: Unicode character (U+041F)". Repertoire failures are
     carried by Japanese_cjk / has_raw_cjk, not by this row. Kept false for
     Ptex_uptex, which was not measured. *)
  | UTF8_direct, (Xelatex | Lualatex | Pdflatex) -> true
  | UTF8_direct, _ -> false
  (* Unicode math requires unicode-aware engine *)
  | Unicode_math, (Xelatex | Lualatex) -> true
  | Unicode_math, _ -> false
  (* OpenType fonts need xelatex or lualatex *)
  | Opentype_fonts, (Xelatex | Lualatex) -> true
  | Opentype_fonts, _ -> false
  (* Lua scripting: only lualatex *)
  | Lua_scripting, Lualatex -> true
  | Lua_scripting, _ -> false
  (* Japanese CJK. The "only ptex_uptex in v26.2 scope" note that used to sit
     here was a SCOPE limitation, not a fact about LaTeX, and in
     BuildProfileSound.v it had hardened into a Qed'd theorem NAME
     (japanese_cjk_requires_ptex) carrying no scope qualifier. MEASURED at the
     pin: xeCJK + Japanese under xelatex exits 0 (3,680-byte PDF); luatexja +
     Japanese under lualatex exits 0 (4,936-byte PDF). The Lualatex row was also
     SELF-CONTRADICTORY -- detect_body_features infers Japanese_cjk FROM
     luatexja, a LuaLaTeX-only package, and this table then refused it ON
     LuaLaTeX. Pdflatex stays false: it needs CJKutf8-style support, and xeCJK
     (what our own CJK-004 producer injected) ABORTS under pdflatex. *)
  | Japanese_cjk, (Ptex_uptex | Xelatex | Lualatex) -> true
  | Japanese_cjk, _ -> false
  (* Everything else is universally supported in v26.2 *)
  | _, _ -> true

let t3_check (proj : Project_model.t) : reason list =
  let engine = proj.Project_model.engine in
  List.filter_map
    (fun feat ->
      if feature_compatible feat engine then None
      else
        Some
          (T3_profile_incompatible
             {
               feature = Project_model.feature_to_string feat;
               profile = Project_model.engine_to_string engine;
             }))
    proj.Project_model.declared_features

let t2_check (proj : Project_model.t) : reason list =
  let g = Build_graph.of_project proj in
  let missing =
    List.filter_map
      (fun (f : Project_model.file_entry) ->
        (* v27.1.62 (R7-4): a DIRECTORY satisfies [Sys.file_exists] but kpathsea
           cannot \input it — pdflatex fatals "File not found". Require a
           non-directory (regular file / symlink-to-file). Guarded so
           [is_directory] is only reached when the path exists. *)
        if Sys.file_exists f.path && not (Sys.is_directory f.path) then None
        else Some f.path)
      (Project_model.all_files proj)
  in
  let rs =
    if missing = [] then []
    else List.map (fun p -> T2_project_not_closed (`Missing_file p)) missing
  in
  (* [Build_graph.is_acyclic] only sees ARTEFACT edges (tex→aux→pdf), which are
     acyclic by construction. An \input/\include CYCLE (a→b→a) closes through a
     child the single-level [of_root] never scans, so it needs a recursive
     source-level pass. pdflatex fatals on such a cycle ("TeX capacity exceeded
     [text input levels]"). R7-4. *)
  let root_path = (Project_model.root_file proj).path in
  if
    (not (Build_graph.is_acyclic g))
    || Project_model.has_include_cycle root_path
  then T2_project_not_closed `Cycle_in_build_graph :: rs
  else rs

(* T4 IS NO LONGER A BLOCKING PREMISE (OPEN-008).

   [t4_check] reported exactly ONE condition — duplicate \label names read from
   the .aux — and a duplicate label is NOT a compile failure. Measured against
   the pinned oracle (pdfTeX 3.141592653-2.6-1.40.29) under BOTH protocols:

   \section{One}\label{same} \section{Two}\label{same} \ref{same}
   -interaction=nonstopmode -halt-on-error -> rc 0, PDF produced
   -interaction=nonstopmode -> rc 0, PDF produced log: LaTeX Warning: Label
   `same' multiply defined.

   A WARNING. The check was rejecting documents pdflatex accepts: on the
   200-paper real corpus (corpora/real_roots) T4 was the ONLY blocking reason
   for NINE documents and all nine compile.

   The deeper reason it was never licensed: [project_wf_dec_sound] is
   ONE-DIRECTIONAL. dec = true IMPLIES compile_safe; dec = false implies
   NOTHING. So an unmet nodup premise never justified a REJECTION — it only
   failed to justify a certification. Treating "the model cannot certify this"
   as "this will not compile" is the inversion this removes.

   The [T4_semantic_incoherent] constructor and its renderer are KEPT: they are
   exported in the .mli, and the aux-coherence idea is sound if it is ever aimed
   at something pdflatex actually rejects. Nothing constructs it today.
   `Missing_bib_entries was ALWAYS unreachable — no code ever built it. *)

(* T0 (v27.1.52): parser acceptance + language-profile gate, run against the
   real root source. Two independent failure modes, both genuine:

   1. LP-Foreign: [Language_profile.classify_source] demotes the document to the
   LP-Foreign tier (e.g. \write18/shell-escape, \directlua, arbitrary \catcode
   surgery). Such constructs leave the supported subset entirely, so no
   compile-readiness promise can be made — NOT-READY.

   2. Parse failure: [Parser_l2.parse_located] records a hard structural error
   (unclosed inline/display/paren math, unclosed environment, \end without a
   matching \begin, unclosed \verb, nesting-depth blow-up). The LAST such
   error's message + byte offset is surfaced verbatim (List.rev below; this
   comment said "first" until 2026-11-27). Since 2026-11-27 (belt work, design
   prt) the parse is [Validators.readiness_parse_errors]: comments inside math
   scans and executed \iffalse..\fi spans are read as TeX reads them, under
   fail-closed gates.

   Scope honesty: the L2 recursive-descent parser is error-RECOVERING, so a
   [parse_located] with zero errors means "no error the parser detected", not
   "provably well-formed". Structural faults the parser does not itself flag —
   most notably an unbalanced brace group, which it silently closes at EOF — are
   caught by T5 (DELIM-001) instead. T0 and T5 are therefore complementary. *)
(* T0 core, parametrised by the parse error list so callers can supply a parse
   they already performed (the fast kernel parses exactly once and shares the
   result between T0 and T5's PRT context). [parse_errors] is only consulted on
   the LP_Core/LP_Extended branch — on LP_Foreign we short-circuit before any
   parse would be needed. *)
(* The view the readiness contract CLASSIFIES. Extracted so every consumer of
   the tier uses one definition: C-41 was exactly a case where two callers
   disagreed about which view the tier came from, and a commented-out foreign
   construct then silenced the whole compile-blocking belt. *)
let classification_view ?probe ~(source : string) () : string =
  let sources =
    match probe with
    | Some p when p != source -> [ source; p ]
    | _ -> [ source ]
  in
  if Validators_common.comment_blanking_breakers sources then source
  else Validators_common.blank_line_comments source

let t0_check_with_errors ?probe ~(source : string)
    ~(parse_errors : (string * Parser_l2.loc) list) (proj : Project_model.t) :
    reason list =
  let file = (Project_model.root_file proj).path in
  (* OPEN-042: LP-Foreign classification is a raw-regex scan, so a COMMENTED
     foreign construct ("% \\immediate\\openout...", measured compiling paper)
     classified the document out of the supported subset. Classify on the
     comment-blanked view under the same fail-closed multi-source breaker gate
     as every comment channel; line numbers survive (blanking is
     length-preserving, EOLs kept). Measured frame delta: exactly ONE document
     flips, the target. *)
  let classify_view = classification_view ?probe ~source () in
  match Language_profile.classify_source classify_view with
  | Language_profile.LP_Foreign, feats ->
      let describe (f : Unsupported_feature.t) =
        Printf.sprintf "%s (line %d)" f.message f.line
      in
      (* ADR-012 (M0). This used to be reported as a PARSE failure, which it is
         not: the document parses, but it uses a construct outside every
         supported tier. It now has its own constructor, rendered as its own
         FOREIGN verdict. The reason line keeps its leading T0 token, because
         diff_real_roots.py and regrade_sample.py read that token. *)
      let constructs =
        match feats with
        | [] -> "document uses LP-Foreign constructs (unsupported subset)"
        | fs -> String.concat "; " (List.map describe fs)
      in
      [ T0_lp_foreign { file; constructs } ]
  | (LP_Core | LP_Extended), _ -> (
      match List.rev parse_errors with
      | [] -> []
      | (msg, (loc : Parser_l2.loc)) :: _ ->
          [
            T0_parse_fails
              {
                file;
                message =
                  Printf.sprintf "%s (line %d, offset %d)" msg loc.line
                    loc.offset;
              };
          ])

let t0_check ?probe ~(source : string) (proj : Project_model.t) : reason list =
  (* 2026-11-27 (belt work, design prt): the readiness parse (comments inside
     math and executed \iffalse spans skipped, fail-closed gates over the root
     and the closure [probe]), OPEN-010 exoneration included — the same list the
     fast path shares with T5. *)
  let parse_errors = Validators.readiness_parse_errors ?probe ~source () in
  t0_check_with_errors ?probe ~source ~parse_errors proj

(* T1: not runtime-checked at this layer. Bounded-macro-registry determinism /
   acyclicity is enforced by [User_macro_registry] at analysis time; a dedicated
   T1 runtime probe is v26.3+ territory. Kept as a no-op so the readiness result
   never silently claims a T1 property it did not verify. *)
let t1_check (_ : Project_model.t) : reason list = []

(* T5 (v27.1.52): rule safety — run the full validator set on the real source
   and flag any COMPILE-BLOCKING diagnostic that fired at [Error] severity.

   "Compile-blocking" is deliberately NARROWER than "Error severity": many
   Error-level rules are completeness/style faults that pdflatex compiles
   through anyway (e.g. DOC-001 "missing \maketitle"). Flagging every Error
   would make a clean article NOT-READY. The compile-blocking set is the rule
   families whose firing corresponds to a structural fault the engine cannot
   recover from:

   - DELIM-* mismatched / extra / stray braces & delimiters - ENC-* invalid byte
   / encoding faults that break tokenization - PRT-* parse-reliability rules
   (fire only when the L2 parser itself recorded a hard error, i.e. the T0 parse
   surface)

   Any Error result whose id begins with one of these prefixes is reported. This
   set is intentionally conservative: a false NOT-READY (over-flagging) is safe;
   a false READY on a genuinely broken document is not.

   NOTE (differential validation, scripts/tools/diff_compile_check.sh):
   DELIM-001 ("Unmatched delimiters { … }") over-triggers on a BARE unclosed
   open group ([{x\end{document}]), which pdflatex auto-closes and compiles — a
   false NOT-READY. It was tempting to exclude DELIM-001, BUT the same rule also
   fires on an unclosed group swallowed by a MACRO ARGUMENT
   ([\textbf{oops\end{document}]), which genuinely FAILS (the \end{document} is
   consumed into the argument). DELIM-001 cannot cheaply distinguish the two,
   and a false READY on the fatal case is the dangerous direction — so DELIM-001
   STAYS compile-blocking. The bare-[{x] over-rejection is an accepted SAFE
   false-NOT-READY.

   SINGLE SOURCE OF TRUTH (v27.1.60 audit hardening): the compile-blocking
   predicate lives in [Validators.is_compile_blocking] (backed by
   [Validators.compile_blocking_ids] — an explicit id list since v27.1.63, not a
   prefix test, so a rule can no longer name itself into the compile verdict).
   We delegate to it rather than keep a private copy, so any future id-level
   compile-blocking promotion or demotion there is picked up here automatically
   instead of being a silent no-op. *)

(* ── The T5 READ REGION of the ENC belt ──────────────────────────────────

   OPEN-042: the MID-FILE Error-ENC rules (ENC-001/005/006/009/012) are byte
   scans, so bytes inside a %-comment counted as live: the measured class is a
   Springer template whose OWN "%%Note:" comment carries C1 control bytes —
   pdflatex ignores them, the CLI rejected. For any of those ids that fired,
   re-run JUST those rules on the comment-blanked view
   ([Validators_common.blank_line_comments]) and drop the ids that vanish —
   under the SAME fail-closed multi-source breaker gate as every comment channel
   ([comment_blanking_breakers] over root + closure; any breaker keeps the raw
   verdicts). ENC-014 (offset-0 BOM) is structurally exempt: a BOM cannot sit
   inside a comment.

   2026-11-27 (belt work, design utf8 D4 as revised by its check) and 2026-11-28
   (final fix round, reviews false_ready F3/F5, false_not_ready F1-F5,
   regression F2-F4).

   ENC-002 left the list: U+FEFF is not a compile predicate (design feff).

   A HARMFUL ^^ sequence (outside the verbatim, comment and url ranges, with a
   decoded byte that can change escapes, comments, groups, names or lines:
   [Utf8_wf.harmful_hathat]) in root or closure is an ENC breaker: ^^5c is a
   backslash, so "^^5c%" is "\%" and the bytes after it are live (probe c01). A
   harmless one (^^J in \typeout, ^^e9 in text, any ^^ inside a comment,
   verbatim or url) is not: TeX never reduces ^^ inside a comment, and the
   harmless bytes change nothing a comment scan models (review k01, c01, c02).

   The tail after the executed \end{document} is cut ONLY where
   [Validators_common.tex_stop] proves the stop ([filter_after_tex_stop] below).
   The earlier last-backslash cut accepted shapes tex_stop refuses, and some of
   them fail (review a11-a16: \gobble\end{document} with an FF after it), so it
   is gone: where the stop is unproved the raw tail verdict stands, as at
   baseline.

   [\input]/[\include]/[\import] children (owner decision O3) are scanned only
   where TeX provably reads them, and only what it provably expands; anywhere
   else no child id is added, which is the baseline behaviour (baseline READY):

   - no comment-blanking breaker and no harmful ^^ in root or closure;

   - a proved UTF-8 regime ([utf8_regime_proven]): no input-encoding setup other
   than [utf8]{inputenc} anywhere in root or closure (review F3: a legacy list
   missed latin10, cp1251, inputenx, \PassOptionsToPackage);

   - the root's directive is one [tex_stop_directives] proves executed (depth 0,
   outside every conditional, before the stop: review F2, \iffalse, unused macro
   bodies, after \end{document}); a direct child of the root, never a local
   .sty/.cls (O3b); an \include child only when every \includeonly lists it
   literally;

   - the comment-blanked child up to its first HAZARD ([child_hazard]): a
   conditional, a definition, a non-expanding primitive, a stop or file word, an
   environment outside a known typesetting list, an at-sign command, or a root
   macro that may discard its argument (review F4: \iffalse, comment
   environments, unused macros, \detokenize in a child compile).

   Residual, shared with the root rules: a package command that discards its
   argument (todonotes' \todo under [disable]) is read as typesetting it.

   The ^^ view: pdfTeX decodes the stream AFTER ^^ conversion, so "a ^^ff b"
   fails while its raw bytes are ASCII (h01, h03). The ids of the same rules on
   the ^^-converted view of what TeX reads (comments blanked, the tail after a
   proved stop blanked) are added (owner decision O9). Under the breakers the
   whole raw view is converted (fail-closed, as the raw ids). Residual: a ^^
   that gives an ASCII control (^^A, ^^?) is no UTF-8 finding (an Error rule for
   controls is outside the eleven rules; ASCII-control residual).

   Ids found in children or in a ^^ view are appended after the root's, once
   each, in [Validators.compile_blocking_ids] order. Both T5 paths run this same
   code, so fast==full parity holds. *)
let enc_midfile_ids = [ "ENC-001"; "ENC-005"; "ENC-006"; "ENC-009"; "ENC-012" ]

let harmful_hathat_in (s : string) : bool =
  Utf8_wf.has_hathat s
  && Utf8_wf.harmful_hathat s
       ~skip:(Validators_common.find_verbatim_comment_url_ranges s)

let enc_breakers (sources : string list) : bool =
  Validators_common.comment_blanking_breakers sources
  || List.exists harmful_hathat_in sources

(* The Error compile-blocking ids of [Validators_l0.rules_enc_utf8] run directly
   on [s] (no parse, no shared context). *)
let enc_utf8_ids (s : string) : string list =
  List.filter_map
    (fun (r : Validators_common.rule) ->
      match r.run s with
      | Some res
        when res.Validators_common.severity = Validators_common.Error
             && Validators.is_compile_blocking res.Validators_common.id ->
          Some res.Validators_common.id
      | _ -> None)
    Validators_l0.rules_enc_utf8

(* D7: the ids on the ^^-converted view of [view], when it holds "^^". No ^^ is
   reduced inside the verbatim, \verb and url ranges. Without breakers only what
   TeX reads is converted: comments blanked, and the bytes from [cut] on (a
   proved stop) blanked. Under breakers the raw view is converted. *)
let hathat_ids ~(breakers : bool) ?cut (view : string) : string list =
  if not (Utf8_wf.has_hathat view) then []
  else
    let n = String.length view in
    let skip =
      List.filter
        (fun (a, _) -> a < n && view.[a] <> '%')
        (Validators_common.find_verbatim_comment_url_ranges view)
    in
    let live =
      if breakers then view
      else
        let b = Validators_common.blank_line_comments view in
        match cut with Some c -> Validators_common.blank_from b c | None -> b
    in
    if not (Utf8_wf.has_hathat live) then []
    else enc_utf8_ids (Utf8_wf.hathat_view live ~skip)

let vcu_blank (src : string) : string =
  let b = Bytes.of_string src in
  List.iter
    (fun (a, e) ->
      for k = a to e - 1 do
        if k >= 0 && k < Bytes.length b then
          match Bytes.get b k with '\n' | '\r' -> () | _ -> Bytes.set b k ' '
      done)
    (Validators_common.find_verbatim_comment_url_ranges src);
  Bytes.unsafe_to_string b

let contains (s : string) (sub : string) : bool =
  let n = String.length s and m = String.length sub in
  let rec go i =
    i + m <= n && (Validators_common.sub_eq s i sub || go (i + 1))
  in
  m > 0 && go 0

let is_ws c = c = ' ' || c = '\t' || c = '\n' || c = '\r'

(* The child regime gate, inverted (exclude rather than approximate): [true] iff
   no file of [files] sets up an input encoding other than UTF-8, on the
   verbatim-, comment- and url-blanked view (a commented-out or \verb'd
   declaration does not count: review d02, d04). Every "inputenc" must be in the
   name list of a \usepackage{..} or \RequirePackage{..} with no option list or
   with options exactly "utf8"; \inputencoding, \UseRawInputEncoding,
   \DeclareInputText, \DeclareInputMath, inputenx, luainputenc, selinput, CJK,
   utf8x and ucs all deny. A class option does not reach inputenc (impl/enc g01:
   "Unused global option(s)"). A package from the TeX tree that loads a legacy
   encoding is not seen (residual). *)
let utf8_regime_proven (files : string list) : bool =
  let deny =
    [
      "\\inputencoding";
      "\\UseRawInputEncoding";
      "\\DeclareInputText";
      "\\DeclareInputMath";
      "inputenx";
      "luainputenc";
      "selinput";
      "CJK";
      "utf8x";
      "{ucs";
      ",ucs";
      "ucs}";
      "ucs,";
    ]
  in
  let file_ok raw =
    let b = vcu_blank raw in
    let n = String.length b in
    let occ_ok k =
      (* b[k, k+8) = "inputenc" *)
      let stop_set c = c = '{' || c = '}' || c = '\\' || c = '[' || c = ']' in
      let j = ref (k - 1) in
      while !j >= 0 && not (stop_set b.[!j]) do
        decr j
      done;
      let e = ref (k + 8) in
      while !e < n && not (stop_set b.[!e]) do
        incr e
      done;
      !j >= 0
      && b.[!j] = '{'
      && !e < n
      && b.[!e] = '}'
      &&
      let q = ref (!j - 1) in
      while !q >= 0 && is_ws b.[!q] do
        decr q
      done;
      let ends_at r w =
        let l = String.length w in
        r + 1 >= l && String.sub b (r + 1 - l) l = w
      in
      let loader r = ends_at r "\\usepackage" || ends_at r "\\RequirePackage" in
      if !q >= 0 && b.[!q] <> ']' then
        (* no local option list: the UTF-8 default stands *)
        loader !q
      else
        !q >= 0
        &&
        let p = ref (!q - 1) in
        while !p >= 0 && not (stop_set b.[!p]) do
          decr p
        done;
        !p >= 0
        && b.[!p] = '['
        &&
        let opts = String.sub b (!p + 1) (!q - !p - 1) in
        let opts =
          String.concat ""
            (String.split_on_char ' '
               (String.map (fun c -> if is_ws c then ' ' else c) opts))
        in
        opts = "utf8"
        &&
        let r = ref (!p - 1) in
        while !r >= 0 && is_ws b.[!r] do
          decr r
        done;
        loader !r
    in
    (not (List.exists (contains b) deny))
    &&
    let rec go i =
      if i + 8 > n then true
      else if Validators_common.sub_eq b i "inputenc" then occ_ok i && go (i + 8)
      else go (i + 1)
    in
    go 0
  in
  List.for_all file_ok files

let is_sty_or_cls (path : string) : bool =
  let l = String.lowercase_ascii path in
  Filename.check_suffix l ".sty" || Filename.check_suffix l ".cls"

(* The literal \includeonly lists of [files]: [None] when there is no live
   \includeonly; [Some names] for one literal list; [Some []] (nothing is
   provably included) for several, or a list that is not literal. *)
let includeonly_names (files : string list) : string list option =
  let found = ref [] and bad = ref false in
  List.iter
    (fun raw ->
      let b = vcu_blank raw in
      let n = String.length b in
      let pat = "\\includeonly" in
      let m = String.length pat in
      let i = ref 0 in
      while !i + m <= n do
        if Validators_common.sub_eq b !i pat then (
          let j = ref (!i + m) in
          while !j < n && is_ws b.[!j] do
            incr j
          done;
          if !j < n && b.[!j] = '{' then
            match String.index_from_opt b (!j + 1) '}' with
            | Some e ->
                let body = String.sub b (!j + 1) (e - !j - 1) in
                let names =
                  List.map String.trim (String.split_on_char ',' body)
                  |> List.filter (fun x -> x <> "")
                in
                let lit x =
                  String.for_all
                    (fun c ->
                      (c >= 'a' && c <= 'z')
                      || (c >= 'A' && c <= 'Z')
                      || (c >= '0' && c <= '9')
                      || String.contains "_-./" c)
                    x
                in
                if List.for_all lit names then found := names :: !found
                else bad := true
            | None -> bad := true
          else bad := true;
          i := !i + m)
        else incr i
      done)
    files;
  match (!found, !bad) with
  | [], false -> None
  | [ l ], false -> Some l
  | _ -> Some []

(* ── the child hazard prefix ── *)

let child_hazard_words =
  [
    (* conditionals: also every name starting with "if" *)
    "else";
    "fi";
    "or";
    "unless";
    (* definitions and assignments *)
    "def";
    "gdef";
    "edef";
    "xdef";
    "let";
    "futurelet";
    "global";
    "long";
    "outer";
    "protected";
    "newcommand";
    "renewcommand";
    "providecommand";
    "DeclareRobustCommand";
    "newenvironment";
    "renewenvironment";
    "provideenvironment";
    "NewDocumentCommand";
    "RenewDocumentCommand";
    "ProvideDocumentCommand";
    "DeclareDocumentCommand";
    "NewExpandableDocumentCommand";
    "RenewExpandableDocumentCommand";
    "ProvideExpandableDocumentCommand";
    "DeclareExpandableDocumentCommand";
    "NewDocumentEnvironment";
    "RenewDocumentEnvironment";
    "ProvideDocumentEnvironment";
    "DeclareDocumentEnvironment";
    "NewEnviron";
    "RenewEnviron";
    "newif";
    "newtoks";
    "toks";
    "toksdef";
    "chardef";
    "mathchardef";
    "countdef";
    "dimendef";
    "skipdef";
    "catcode";
    "lccode";
    "uccode";
    "mathcode";
    "everypar";
    "everymath";
    "everydisplay";
    "everyhbox";
    "everyvbox";
    "everycr";
    "everyeof";
    "makeatletter";
    "ExplSyntaxOn";
    "excludecomment";
    "includecomment";
    "specialcomment";
    "comment";
    "endcomment";
    (* primitives that do not expand their tokens *)
    "detokenize";
    "string";
    "meaning";
    "unexpanded";
    "noexpand";
    "scantokens";
    "csname";
    "endcsname";
    (* stops and file input *)
    "endinput";
    "enddocument";
    "stop";
    "dump";
    "bye";
    "input";
    "include";
    "import";
    "subimport";
    "includeonly";
    "InputIfFileExists";
    "IfFileExists";
  ]

let child_safe_envs_l =
  [
    "equation";
    "equation*";
    "eqnarray";
    "eqnarray*";
    "displaymath";
    "math";
    "align";
    "align*";
    "gather";
    "gather*";
    "multline";
    "multline*";
    "flalign";
    "flalign*";
    "alignat";
    "alignat*";
    "split";
    "aligned";
    "gathered";
    "cases";
    "matrix";
    "pmatrix";
    "bmatrix";
    "Bmatrix";
    "vmatrix";
    "Vmatrix";
    "smallmatrix";
    "subequations";
    "center";
    "flushleft";
    "flushright";
    "itemize";
    "enumerate";
    "description";
    "quote";
    "quotation";
    "verse";
    "figure";
    "figure*";
    "table";
    "table*";
    "minipage";
    "tabular";
    "tabular*";
    "array";
    "proof";
    "abstract";
    "thebibliography";
    "verbatim";
    "verbatim*";
    "lstlisting";
  ]

(* The names a definition in [files] may make discard (or not expand) its
   argument: every \let / \futurelet / \def-family name whose parameter text is
   not plain #1..#k with each #j used, every xparse command, and every
   \newcommand-family name with an unused #j or a body holding a hazard word, an
   at-sign command or such a name (fixpoint). [None]: a definition name could
   not be read (then no child is scanned). Also the \newtheorem names, which
   typeset their bodies. *)
let child_user_names (files : string list) :
    ((string, unit) Hashtbl.t * (string, unit) Hashtbl.t) option =
  let hz = Hashtbl.create 16 and thms = Hashtbl.create 8 in
  let bodies = ref [] in
  let unreadable = ref false in
  let is_letter c =
    (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '@'
  in
  List.iter
    (fun raw ->
      let b = vcu_blank raw in
      let n = String.length b in
      let skipws i =
        let i = ref i in
        while !i < n && is_ws b.[!i] do
          incr i
        done;
        !i
      in
      (* a control sequence name at [i] (at a backslash), possibly in braces *)
      let read_name i =
        let i = skipws i in
        let braced = i < n && b.[i] = '{' in
        let i = if braced then skipws (i + 1) else i in
        if i + 1 < n && b.[i] = '\\' then (
          let j = ref (i + 1) in
          if is_letter b.[!j] then
            while !j < n && is_letter b.[!j] do
              incr j
            done
          else incr j;
          let nm = String.sub b (i + 1) (!j - i - 1) in
          let e = if braced then skipws !j else !j in
          if braced then if e < n && b.[e] = '}' then Some (nm, e + 1) else None
          else Some (nm, e))
        else None
      in
      let group_end i =
        (* b.[i] = '{' -> index after the matching '}' *)
        let d = ref 0 and k = ref i and r = ref None in
        while !r = None && !k < n do
          (match b.[!k] with
          | '\\' -> incr k
          | '{' -> incr d
          | '}' ->
              decr d;
              if !d = 0 then r := Some (!k + 1)
          | _ -> ());
          incr k
        done;
        !r
      in
      let i = ref 0 in
      while !i < n do
        if b.[!i] = '\\' && !i + 1 < n && is_letter b.[!i + 1] then (
          let j = ref (!i + 1) in
          while !j < n && is_letter b.[!j] do
            incr j
          done;
          let w = String.sub b (!i + 1) (!j - !i - 1) in
          (match w with
          | "let" | "futurelet" -> (
              match read_name !j with
              | Some (nm, _) -> Hashtbl.replace hz nm ()
              | None -> unreadable := true)
          | "def" | "gdef" | "edef" | "xdef" -> (
              match read_name !j with
              | Some (nm, e) -> (
                  let q = ref e in
                  while !q < n && b.[!q] <> '{' do
                    incr q
                  done;
                  let pt =
                    String.concat ""
                      (String.split_on_char ' ' (String.sub b e (!q - e)))
                  in
                  let k = String.length pt / 2 in
                  let plain =
                    String.length pt mod 2 = 0
                    && List.for_all
                         (fun x ->
                           pt.[2 * x] = '#'
                           && pt.[(2 * x) + 1] = Char.chr (49 + x))
                         (List.init k Fun.id)
                  in
                  match if !q < n then group_end !q else None with
                  | Some ge when plain ->
                      bodies := (nm, k, String.sub b !q (ge - !q)) :: !bodies
                  | _ -> Hashtbl.replace hz nm ())
              | None -> unreadable := true)
          | "newcommand" | "renewcommand" | "providecommand"
          | "DeclareRobustCommand" -> (
              let st = if !j < n && b.[!j] = '*' then !j + 1 else !j in
              match read_name st with
              | Some (nm, e) -> (
                  let q = ref (skipws e) in
                  let ar = ref 0 and ok = ref true in
                  (if !q < n && b.[!q] = '[' then
                     match String.index_from_opt b !q ']' with
                     | Some r ->
                         (match
                            int_of_string_opt
                              (String.trim (String.sub b (!q + 1) (r - !q - 1)))
                          with
                         | Some a -> ar := a
                         | None -> ok := false);
                         q := skipws (r + 1);
                         if !q < n && b.[!q] = '[' then (
                           (* an optional argument: #1 may be its default *)
                           Hashtbl.replace hz nm ();
                           match String.index_from_opt b !q ']' with
                           | Some r2 -> q := skipws (r2 + 1)
                           | None -> ok := false)
                     | None -> ok := false);
                  match
                    if !ok && !q < n && b.[!q] = '{' then group_end !q else None
                  with
                  | Some ge ->
                      bodies := (nm, !ar, String.sub b !q (ge - !q)) :: !bodies
                  | None -> Hashtbl.replace hz nm ())
              | None -> unreadable := true)
          | "NewDocumentCommand" | "RenewDocumentCommand"
          | "ProvideDocumentCommand" | "DeclareDocumentCommand"
          | "NewExpandableDocumentCommand" | "RenewExpandableDocumentCommand"
          | "ProvideExpandableDocumentCommand"
          | "DeclareExpandableDocumentCommand" -> (
              match read_name !j with
              | Some (nm, _) -> Hashtbl.replace hz nm ()
              | None -> unreadable := true)
          | "newtheorem" -> (
              let st = if !j < n && b.[!j] = '*' then !j + 1 else !j in
              let q = skipws st in
              if q < n && b.[q] = '{' then
                match String.index_from_opt b q '}' with
                | Some r ->
                    Hashtbl.replace thms
                      (String.trim (String.sub b (q + 1) (r - q - 1)))
                      ()
                | None -> ())
          | _ -> ());
          i := !j)
        else incr i
      done)
    files;
  if !unreadable then None
  else
    let body_bad (_, k, body) =
      List.exists
        (fun x -> not (contains body (Printf.sprintf "#%d" x)))
        (List.init k (fun x -> x + 1))
      || contains body "\\@"
      || contains body "\\if"
      || List.exists
           (fun w -> contains body ("\\" ^ w))
           [
             "fi";
             "else";
             "detokenize";
             "string";
             "meaning";
             "unexpanded";
             "noexpand";
             "scantokens";
             "csname";
             "endinput";
             "begin{comment}";
             "comment";
             "end";
           ]
    in
    List.iter
      (fun ((nm, _, _) as d) -> if body_bad d then Hashtbl.replace hz nm ())
      !bodies;
    let changed = ref true and rounds = ref 0 in
    while !changed && !rounds < 32 do
      changed := false;
      incr rounds;
      List.iter
        (fun (nm, _, body) ->
          if not (Hashtbl.mem hz nm) then
            if
              Hashtbl.fold
                (fun h () acc -> acc || contains body ("\\" ^ h))
                hz false
            then (
              Hashtbl.replace hz nm ();
              changed := true))
        !bodies
    done;
    Some (hz, thms)

(* The first hazard of the child [raw] (on its vcu-blanked view), or its length
   when there is none. *)
let child_hazard ~(user : (string, unit) Hashtbl.t)
    ~(thms : (string, unit) Hashtbl.t) (raw : string) : int =
  let b = vcu_blank raw in
  let n = String.length b in
  (* a verbatim-like range other than verbatim / lstlisting / \verb / \lstinline
     / url (the comment environment, minted, alltt, ...) may not be typeset: a
     hazard at its start *)
  let range_hazard =
    List.fold_left
      (fun acc (a, _) ->
        if a < n && raw.[a] = '\\' && Validators_common.sub_eq raw a "\\begin"
        then (
          let j = ref (a + 6) in
          while !j < n && is_ws raw.[!j] do
            incr j
          done;
          let name =
            if !j < n && raw.[!j] = '{' then
              match String.index_from_opt raw !j '}' with
              | Some e -> String.trim (String.sub raw (!j + 1) (e - !j - 1))
              | None -> ""
            else ""
          in
          if List.mem name [ "verbatim"; "verbatim*"; "lstlisting" ] then acc
          else min acc a)
        else acc)
      n
      (Validators_common.find_verbatim_comment_url_ranges raw)
  in
  let words = Hashtbl.create 97 in
  List.iter (fun w -> Hashtbl.replace words w ()) child_hazard_words;
  let safe = Hashtbl.create 64 in
  List.iter (fun w -> Hashtbl.replace safe w ()) child_safe_envs_l;
  let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let env_name i =
    let i = ref i in
    while !i < n && is_ws b.[!i] do
      incr i
    done;
    if !i < n && b.[!i] = '{' then
      match String.index_from_opt b !i '}' with
      | Some e -> Some (String.trim (String.sub b (!i + 1) (e - !i - 1)))
      | None -> None
    else None
  in
  (* the first hazard in [from, limit), or [limit] *)
  let scan from limit =
    let res = ref limit in
    let i = ref from in
    while !res = limit && !i < limit do
      if b.[!i] = '\\' && !i + 1 < n then
        if is_letter b.[!i + 1] then (
          let j = ref (!i + 1) in
          while !j < n && is_letter b.[!j] do
            incr j
          done;
          let w = String.sub b (!i + 1) (!j - !i - 1) in
          let hazard =
            (!j < n && b.[!j] = '@')
            || (String.length w >= 2 && String.sub w 0 2 = "if")
            || Hashtbl.mem words w
            || Hashtbl.mem user w
            || (w = "begin"
               &&
               match env_name !j with
               | Some e -> not (Hashtbl.mem safe e || Hashtbl.mem thms e)
               | None -> true)
            || w = "end"
               &&
               match env_name !j with
               | Some "document" | None -> true
               | Some _ -> false
          in
          if hazard then res := !i else i := !j)
        else if b.[!i + 1] = '@' then res := !i
        else i := !i + 2
      else incr i
    done;
    !res
  in
  let h = scan 0 n in
  (* REV 9: TeX finishes the line that holds an \endinput, so that line is read
     up to its end (or an earlier hazard on it): review d05 *)
  let h =
    if
      h + 9 <= n
      && Validators_common.sub_eq b h "\\endinput"
      && (h + 9 >= n || not (is_letter b.[h + 9]))
    then (
      let e = ref (h + 9) in
      while !e < n && b.[!e] <> '\n' && b.[!e] <> '\r' do
        incr e
      done;
      scan (h + 9) !e)
    else h
  in
  min h range_hazard

(* The root's ENC ids after the comment filter. The tail after the stop is cut
   by [filter_after_tex_stop] only. *)
let filter_comment_dead_enc ~(source : string) ~(breakers : bool)
    (ids : string list) : string list =
  let is_enc i = List.mem i enc_midfile_ids in
  if not (List.exists is_enc ids) then ids
  else if breakers then ids
  else
    let view = Validators_common.blank_line_comments source in
    if view == source then ids
    else
      let re = Validators.run_subset ~keep:is_enc view in
      let still id =
        List.exists
          (fun (r : Validators.result) ->
            r.id = id && r.severity = Validators.Error)
          re
      in
      List.filter (fun i -> (not (is_enc i)) || still i) ids

(* A direct child of the root, for the ENC child scan: the directive offset in
   the root, its kind ("input", "include", "import"), its raw argument, its path
   and contents. *)
type enc_kid = {
  k_pos : int;
  k_kind : string;
  k_arg : string;
  k_path : string;
  k_text : string;
}

(* The ids the children and the ^^ views add. [files] are the closure files
   other than the root (local .sty/.cls included); [stop] is
   [tex_stop_directives] of the root, [None] when unproved or not run. *)
let enc_extra_ids ~(source : string) ~(breakers : bool) ~(files : string list)
    ~(stop : (int * int list) option) ~(kids : enc_kid list) : string list =
  let root_hh = hathat_ids ~breakers ?cut:(Option.map fst stop) source in
  let kid_ids =
    match stop with
    | None -> []
    | Some (_, dirs) -> (
        if breakers || kids = [] || not (utf8_regime_proven (source :: files))
        then []
        else
          match child_user_names (source :: files) with
          | None -> []
          | Some (user, thms) ->
              let only = includeonly_names (source :: files) in
              List.concat_map
                (fun k ->
                  let included () =
                    k.k_kind <> "include"
                    ||
                    match only with
                    | None -> true
                    | Some l ->
                        let a = String.trim k.k_arg in
                        let a =
                          if Filename.check_suffix a ".tex" then
                            Filename.chop_suffix a ".tex"
                          else a
                        in
                        List.mem a l
                  in
                  if
                    is_sty_or_cls k.k_path
                    || (not (List.mem k.k_pos dirs))
                    || not (included ())
                  then []
                  else
                    let cut = child_hazard ~user ~thms k.k_text in
                    let v =
                      Validators_common.blank_from
                        (Validators_common.blank_line_comments k.k_text)
                        cut
                    in
                    enc_utf8_ids v @ hathat_ids ~breakers:false v)
                kids)
  in
  root_hh @ kid_ids

let t5_enc_region ~(source : string) ~(probe : string option)
    ~(stop_children : string list option) ~(files : string list)
    ~(kids : enc_kid list) (ids : string list) : string list =
  let sources =
    match probe with
    | Some p when p != source -> [ source; p ]
    | _ -> [ source ]
  in
  (* [tex_stop] refuses a harmful ^^ before its stop, in the root and in every
     closure file, so a proved stop leaves only harmful ^^ in the dead tail,
     which TeX never reads (review regression c9_tail_hathat) *)
  let cbb = Validators_common.comment_blanking_breakers sources in
  let stop =
    if cbb then None
    else
      match stop_children with
      | None -> None
      | Some children -> (
          (* For the directive proof only, a child's bytes of 0x80 and above
             read as a letter: a valid UTF-8 character takes no token beyond its
             own bytes, and an invalid one that TeX reads is an error, so the
             run fails whatever the proof concludes after it. Not when Unicode
             characters are (re)defined, which can give them arguments. *)
          let unidefs =
            List.exists
              (fun t ->
                contains t "DeclareUnicodeCharacter"
                || contains t "newunicodechar")
              (source :: files)
          in
          let children =
            if unidefs then children
            else
              List.map
                (String.map (fun c -> if Char.code c >= 0x80 then 'x' else c))
                children
          in
          match Validators_common.tex_stop_directives ~children source with
          | Ok r -> Some r
          | Error _ -> None)
  in
  let breakers = cbb || (stop = None && enc_breakers sources) in
  let root = filter_comment_dead_enc ~source ~breakers ids in
  let extra = enc_extra_ids ~source ~breakers ~files ~stop ~kids in
  let extra =
    List.filter
      (fun id -> List.mem id extra && not (List.mem id root))
      Validators.compile_blocking_ids
  in
  root @ extra

(* ── eod: bytes after the point where TeX stops reading the root ───────────
   2026-11-27 belt work, design eod as revised by its check (R1-R11; design
   ~/.cache/lp-belt-2026-11-27/design/eod/design.txt and
   check/eod/revised_design.txt). DELIM-001/002 and the mid-file ENC Error rules
   read every byte of the root, so a '}' or an FF after the executed
   \end{document} made a compiling document NOT-READY (probes a01, a05-a09, c07,
   st1: rc 0). [Validators_common.tex_stop] proves, under trust base K', the
   offset c at which pdfTeX stops reading the root; the affected ids are then
   re-run on [source[0, c)] (the ENC ids on its comment-blanked view) and kept
   only if they still fire there.

   It only removes ids, and only those three groups; it keeps the ids unchanged
   when a closure file could not be re-read ([stop_children = None]), when the
   comment-blanking breakers fire on root or closure, or when the locator is
   undecided. The rules themselves are unchanged, so lint output still reports
   bytes after \end{document} (owner decision 6). It runs BEFORE
   [t5_enc_region], so ENC ids that region adds for children and ^^ views are
   never removed here. *)
let eod_affected_ids = "DELIM-001" :: "DELIM-002" :: enc_midfile_ids

let filter_after_tex_stop ~(source : string) ~(probe : string option)
    ~(stop_children : string list option) (ids : string list) : string list =
  if not (List.exists (fun i -> List.mem i eod_affected_ids) ids) then ids
  else
    match stop_children with
    | None -> ids
    | Some children -> (
        let sources =
          match probe with
          | Some p when p != source -> [ source; p ]
          | _ -> [ source ]
        in
        if Validators_common.comment_blanking_breakers sources then ids
        else
          match Validators_common.tex_stop ~children source with
          | Error _ -> ids
          | Ok c ->
              let prefix = String.sub source 0 (min c (String.length source)) in
              let fired keep view =
                Validators.run_subset ~parse_errors:[] ~keep view
                |> List.filter_map (fun (r : Validators.result) ->
                       if r.severity = Validators.Error then Some r.id else None)
              in
              let delim =
                fired (fun i -> i = "DELIM-001" || i = "DELIM-002") prefix
              in
              let enc =
                fired
                  (fun i -> List.mem i enc_midfile_ids)
                  (Validators_common.blank_line_comments prefix)
              in
              List.filter
                (fun i ->
                  (not (List.mem i eod_affected_ids))
                  || List.mem i delim
                  || List.mem i enc)
                ids)

(* ── math: the \left / \right closure filter ─────────────────────────────
   2026-11-27 belt work, design math section 9 as replaced by REV 6. T5 runs
   DELIM-003/004/011 on the root alone, so a macro defined in an \input child is
   unknown to them (probe m38: \newcommand{\lb}{\left(} in a child and $\lb x
   \right)$ in the root compile, rc 0, laptop pdflatex). When the closure has
   more than the root, walk the SPLICED closure (each resolvable child inlined
   at its directive, as [read_closure_source] builds it) with definitions taking
   effect where TeX executes them, count only the events located in the root's
   segments, and keep an lr id only if its kind still has an event there. A
   child \input AFTER a use does not exonerate that use (x42: "Undefined control
   sequence", rc 1). It only removes ids.

   2026-11-28 (final fix round, review false_ready F2): it removes an id only
   when the closure walk DECIDED the whole spliced closure. Under a
   comment-blanking breaker in root or closure (owner decision D6 as revised:
   keep, not drop), when the closure walk abstains over root text that holds a
   \left, \right or \middle word ([Lr_walk.result_in_ranges] returns the
   abstained spans), or when an \includeonly may exclude the child that holds
   the definition (review regression F2, lr_includeonly: "Undefined control
   sequence", rc 1), the root's ids stand unchanged. *)
let lr_ids = [ "DELIM-003"; "DELIM-004"; "DELIM-011" ]

(* [true] iff "\includeonly" occurs in [s] outside its verbatim, comment and url
   ranges *)
let has_live_includeonly (s : string) : bool =
  let pat = "\\includeonly" in
  let m = String.length pat and n = String.length s in
  let rec first i =
    if i + m > n then None
    else if Validators_common.sub_eq s i pat then Some i
    else first (i + 1)
  in
  match first 0 with
  | None -> false
  | Some _ ->
      let ranges = Validators_common.find_verbatim_comment_url_ranges s in
      let rec go i =
        i + m <= n
        && (Validators_common.sub_eq s i pat
            && not (List.exists (fun (a, e) -> a <= i && i < e) ranges)
           || go (i + 1))
      in
      go 0

let filter_lr_closure ~(source : string)
    ~(closure_segs : (string * string) list) (ids : string list) : string list =
  if not (List.exists (fun i -> List.mem i lr_ids) ids) then ids
  else
    match closure_segs with
    | [] | [ _ ] -> ids
    | segs ->
        let p = String.concat "\n" (List.map snd segs) in
        if
          Validators_common.comment_blanking_breakers [ source; p ]
          || has_live_includeonly p
        then ids
        else
          let roots = ref [] and ats = ref [] and off = ref 0 in
          List.iter
            (fun (key, text) ->
              let len = String.length text in
              (if key = "<root>" then roots := (!off, !off + len) :: !roots
               else
                 let l = String.lowercase_ascii key in
                 if
                   Filename.check_suffix l ".sty"
                   || Filename.check_suffix l ".cls"
                 then ats := (!off, !off + len) :: !ats);
              off := !off + len + 1)
            segs;
          let r = Lr_walk.result_in_ranges ~ranges:!roots ~atletter:!ats p in
          (* an abstained span that meets the root text holding a \left, \right
             or \middle word leaves the root undecided there: keep *)
          let undecided =
            List.exists
              (fun (x, e) ->
                List.exists
                  (fun (ra, re) ->
                    let a = max x ra and b = min e re in
                    a < b
                    &&
                    let t = String.sub p a (b - a) in
                    contains t "left"
                    || contains t "right"
                    || contains t "middle")
                  !roots)
              r.Lr_walk.abst
          in
          if undecided then ids
          else
            let c = r.Lr_walk.counts in
            List.filter
              (fun i ->
                match i with
                | "DELIM-003" -> c.Lr_walk.unclosed_left > 0
                | "DELIM-004" -> c.Lr_walk.extra_right > 0
                | "DELIM-011" -> c.Lr_walk.extra_middle > 0
                | _ -> true)
              ids

(* A3 (design feff as revised by its check): the non-blocking U+FEFF advisory.
   ENC-002 left the belt, so --compile-check no longer names an invisible U+FEFF
   anywhere, even where it is the real cause of a NOT-READY (probe q49:
   \begin<FEFF>{itemize}). [feff_note source] is the count and first line of the
   U+FEFF (EF BB BF) at offsets above 0 of the ROOT source, on the
   comment-blanked view unless the comment breakers fire. It never changes a
   verdict. *)
let feff_note (source : string) : (int * int) option =
  let view =
    if Validators_common.comment_blanking_breakers [ source ] then source
    else Validators_common.blank_line_comments source
  in
  let n = String.length view in
  let count = ref 0 and first = ref (-1) in
  let i = ref 1 in
  while !i + 3 <= n do
    if Validators_common.sub_eq view !i "\xef\xbb\xbf" then (
      incr count;
      if !first < 0 then first := !i;
      i := !i + 3)
    else incr i
  done;
  if !count = 0 then None
  else
    let line = ref 1 in
    for k = 0 to !first - 1 do
      match view.[k] with
      | '\n' -> incr line
      | '\r' -> if k + 1 >= n || view.[k + 1] <> '\n' then incr line
      | _ -> ()
    done;
    Some (!count, !line)

(* The rendered advisory line. It must carry no rule id and no T-plus-digit
   token: diff_real_roots.py scrapes \b(T\d|[A-Z]{2,8}-\d{3})\b over the whole
   output and would record such a token as a BLOCKING reason. *)
let feff_advisory (source : string) : string option =
  match feff_note source with
  | None -> None
  | Some (count, line) ->
      Some
        (Printf.sprintf
           "  advisory (non-blocking): %d invisible U+FEFF character(s), first \
            at line %d — harmless in running text, fatal inside names, macro \
            arguments, alignment rows, dimensions, listings and some other \
            constructs; --apply-fixes-all deletes them (the default \
            --apply-fixes does not)"
           count line)

let t5_check ?probe ?(children = []) ?(kids = [])
    ~(stop_children : string list option)
    ~(closure_segs : (string * string) list) ~(source : string)
    (_ : Project_model.t) : reason list =
  (* 2026-11-27 (design prt): PRT-001's context is the readiness parse with the
     closure probe, which the source-keyed run_all cache cannot represent *)
  let results =
    Validators.run_all_with_parse_errors
      ~parse_errors:(Validators.readiness_parse_errors ?probe ~source ())
      source
  in
  let blocking =
    List.filter_map
      (fun (r : Validators.result) ->
        if r.severity = Validators.Error && Validators.is_compile_blocking r.id
        then Some r.id
        else None)
      results
  in
  let blocking = filter_after_tex_stop ~source ~probe ~stop_children blocking in
  let blocking =
    t5_enc_region ~source ~probe ~stop_children ~files:(List.map snd children)
      ~kids blocking
  in
  let blocking = filter_lr_closure ~source ~closure_segs blocking in
  match blocking with [] -> [] | ids -> [ T5_rule_violations ids ]

(* FAST T5 (v27.1.59): run ONLY the compile-blocking rules via
   [Validators.run_compile_blocking] instead of all ~641 rules, then keep the
   same Error-severity + prefix filter. This is verdict-identical to [t5_check]
   for the compile-blocking set (see [Validators.run_subset]'s equivalence
   argument): the subset reproduces the one piece of shared context those rules
   read (Partial_context, from the SHARED single parse we thread in via
   [parse_errors]), and _resolve_conflicts never affects this subset. Reason
   constructors/messages are byte-identical to the full path. *)
let t5_check_fast ?probe ?(children = []) ?(kids = [])
    ~(stop_children : string list option)
    ~(closure_segs : (string * string) list) ~(source : string)
    ~(parse_errors : (string * Parser_l2.loc) list) (_ : Project_model.t) :
    reason list =
  let results = Validators.run_compile_blocking ~parse_errors source in
  let blocking =
    List.filter_map
      (fun (r : Validators.result) ->
        if r.severity = Validators.Error && Validators.is_compile_blocking r.id
        then Some r.id
        else None)
      results
  in
  let blocking = filter_after_tex_stop ~source ~probe ~stop_children blocking in
  let blocking =
    t5_enc_region ~source ~probe ~stop_children ~files:(List.map snd children)
      ~kids blocking
  in
  let blocking = filter_lr_closure ~source ~closure_segs blocking in
  match blocking with [] -> [] | ids -> [ T5_rule_violations ids ]

(* Structural-fatal compile-gate (v27.1.60): precise, comment/verbatim-aware
   detectors that fire IFF pdflatex genuinely fails with no output PDF on the
   targeted deterministic-structural conditions (double super/subscript in math,
   misplaced alignment tab &, no \documentclass, \usepackage after
   \begin{document}). Pure function of the source, so it is byte-identical on
   the fast and full branches (fast==full parity holds trivially). This is the
   soundness spine of --compile-check: catching these closes the false-READY
   holes (e.g. $a^b^c$) that the imprecise ADVISORY lint rules could not. *)
let structural_fatal_check ~(source : string) ~(closure_source : string)
    ~(self_collision : string option) : reason list =
  let reasons =
    Compile_gate_checks.structural_fatal_reasons source
    @ (match self_collision with Some m -> [ m ] | None -> [])
    (* The thmtools shared-counter detector (OPEN-002) runs on the
       CLOSURE-RESOLVED source, because the load and the declarations routinely
       live in different files. It is kept OUT of [structural_fatal_reasons] so
       it runs exactly once, on the right string; on a single-file project the
       closure source IS the root source, so nothing changes there. *)
    @ (match
         Compile_gate_checks.thmtools_counter_collision_fatal closure_source
       with
      | Some m -> [ m ]
      | None -> [])
    @
    (* The tabu text-mode detector (OPEN-031) also runs on the closure:
       2507.10809v1's five text-mode envs live in an \input child (C-32). *)
    match Compile_gate_checks.tabu_textmode_fatal closure_source with
    | Some m -> [ m ]
    | None -> []
  in
  match reasons with [] -> [] | reasons -> [ T_structural_fatal reasons ]

(* Closure-resolved source: the root with each LIVE `\input{..}`/`\include{..}`
   replaced in place by its child's contents, recursively. Built for detectors
   whose pattern spans files (the thmtools load in `preamble.tex`, the
   declarations in the root — 6 of the OPEN-002 rule's first-derivation false
   negatives were exactly this shape).

   SOUND BY DEGRADATION, in the same sense as [has_include_cycle]: comments/
   verbatim/urls are blanked before scanning for directives (a commented `%
   \input foo` — the tcilatex trap — must not splice), an unresolvable or
   non-existent child leaves the directive text in place, a visited-set stops
   cycles, and fuel bounds pathological fan-out. Every failure mode collapses to
   "less inlining", which for the consuming detector means UNDER-detection — the
   status-quo false-READY, never a phantom fire.

   ZERO IO on single-file projects: if the blanked root contains no live
   directive, the root string is returned untouched — so the benchmarked
   readiness paths, whose inputs are single files, never pay for this. *)
(* The closure walk, generalised (v27.1.64, SC detector): one pre-order pass
   yielding SEGMENTS of (file_key, raw_text) in TeX's reading order, consumed
   two ways — concatenated into the spliced string for the thmtools detector
   ([read_closure_source], unchanged public behaviour), and scanned per-file for
   the self-collision detector ([closure_self_collision]).

   Splices, in addition to the original live `\input{..}`/`\include{..}`: *
   LOCAL `.sty` loaded by `\usepackage`/`\RequirePackage` (comma lists honoured
   — only names with a local `<name>.sty` splice; the DIRECTIVE TEXT IS KEPT and
   the file content inserted after it, so other names in the same list, and
   position-sensitive consumers, are unaffected); * a LOCAL `.cls` named by
   `\documentclass`. 4 of the SC rule's 10 corpus true positives are reachable
   only through a local .sty (icml2025.sty's `\RequirePackage{algorithm}`), and
   4 residual `\c@` fatals of the thmtools detector are cls/sty-mediated — this
   closes both.

   Same soundness-by-degradation as before: directives found on a
   comment-blanked mask (a commented `% \input foo` cannot splice), visited set,
   fuel (files/depth), unresolvable child leaves the text alone; every failure
   mode is less inlining = under-detection. Fast path unchanged: a root with no
   live directive costs zero IO. *)
let closure_segments ?edges (proj : Project_model.t) ~(root_src : string) :
    (string * string) list =
  (* [edges] (2026-11-28 final fix round): when given, every file directive that
     splices a child is recorded as (parent key, directive offset in the parent,
     kind, raw argument, child path); kind is "input", "include", "import" or
     "package" (a local .sty/.cls) *)
  let edge key pos kind raw path =
    match edges with
    | Some l -> l := (key, pos, kind, raw, path) :: !l
    | None -> ()
  in
  let max_files = 48 and max_depth = 6 in
  let base_dir = Filename.dirname (Project_model.root_file proj).path in
  let visited = Hashtbl.create 8 in
  let files_read = ref 0 in
  let blank src =
    let b = Bytes.of_string src in
    List.iter
      (fun (a, e) ->
        for k = a to e - 1 do
          if k >= 0 && k < Bytes.length b then Bytes.set b k ' '
        done)
      (Validators_common.find_verbatim_comment_url_ranges src);
    Bytes.unsafe_to_string b
  in
  let read_file p =
    try
      let ic = open_in_bin p in
      Fun.protect
        ~finally:(fun () -> close_in_noerr ic)
        (fun () -> Some (really_input_string ic (in_channel_length ic)))
    with Sys_error _ -> None
  in
  let resolve_with exts raw =
    let raw = String.trim raw in
    if raw = "" || String.contains raw '\\' then None
    else
      let cands =
        if List.exists (fun e -> Filename.check_suffix raw e) exts then [ raw ]
        else List.map (fun e -> raw ^ e) exts
      in
      List.find_map
        (fun c ->
          let p = Filename.concat base_dir c in
          if Sys.file_exists p && not (Sys.is_directory p) then Some p else None)
        cands
  in
  let segs = ref [] in
  let push key text = if text <> "" then segs := (key, text) :: !segs in
  let claim path =
    if (not (Hashtbl.mem visited path)) && !files_read < max_files then (
      Hashtbl.replace visited path ();
      incr files_read;
      read_file path)
    else None
  in
  (* Read a brace group on the MASK starting at '{' at [j]; returns (raw_inner,
     past). Flat — a nested '{' inside a filename is not LaTeX. *)
  let group_at src masked j =
    let n = String.length masked in
    if j >= n || masked.[j] <> '{' then None
    else
      let k = ref (j + 1) in
      while !k < n && masked.[!k] <> '}' do
        incr k
      done;
      if !k >= n then None
      else Some (String.sub src (j + 1) (!k - j - 1), !k + 1)
  in
  let rec walk depth key src =
    if depth > max_depth then push key src
    else
      let masked = blank src in
      let n = String.length masked in
      let last = ref 0 in
      let i = ref 0 in
      while !i < n do
        let pos = !i in
        let starts pfx =
          let pl = String.length pfx in
          pos + pl <= n && String.sub masked pos pl = pfx
        in
        (* replace-style: \input{x} / \include{x} *)
        let replace_cl =
          if starts "\\input{" then Some 7
          else if starts "\\include{" then Some 9
          else None
        in
        (* TWO-GROUP replace-style: the `import` package's [\import{dir}{file}]
           / [\subimport{dir}{file}] (and their starred forms), where the child
           path is dir ^ file. OPEN-034/C-39: a real paper put its whole
           preamble in [\subimport{tex}{header.tex}] — thmtools load +
           shared-counter [\newtheorem] — and because the closure could not SEE
           that file, the shipped OPEN-002 detector never fired: a MEASURED
           false-READY on virgin data (2507.11132v1, "! Command \c@lemma already
           defined"). Exactly the C-37 shape: every closure-matcher gap is a
           future manufacture. *)
        let import_cl =
          if starts "\\subimport*{" then Some 12
          else if starts "\\subimport{" then Some 11
          else if starts "\\import*{" then Some 9
          else if starts "\\import{" then Some 8
          else None
        in
        (* keep-style: \usepackage[..]{a,b} / \RequirePackage /
           \documentclass *)
        let keep_kind =
          if starts "\\usepackage" then Some (11, [ ".sty" ])
          else if starts "\\RequirePackage" then Some (15, [ ".sty" ])
          else if starts "\\documentclass" then Some (14, [ ".cls" ])
          else None
        in
        match (replace_cl, keep_kind) with
        | None, _ when import_cl <> None -> (
            (* read {dir} then {file}; splice the child at dir/file *)
            let cl = match import_cl with Some c -> c | None -> 0 in
            let j = ref (pos + cl) in
            while !j < n && masked.[!j] <> '}' do
              incr j
            done;
            if !j >= n then i := pos + 1
            else
              let dir = String.sub src (pos + cl) (!j - pos - cl) in
              let k = ref (!j + 1) in
              while
                !k < n
                && (masked.[!k] = ' '
                   || masked.[!k] = '\t'
                   || masked.[!k] = '\n'
                   || masked.[!k] = '\r')
              do
                incr k
              done;
              if !k >= n || masked.[!k] <> '{' then i := !j + 1
              else
                let fstart = !k + 1 in
                let e = ref fstart in
                while !e < n && masked.[!e] <> '}' do
                  incr e
                done;
                if !e >= n then i := pos + 1
                else
                  let file = String.sub src fstart (!e - fstart) in
                  let rel = Filename.concat dir file in
                  match resolve_with [ ".tex" ] rel with
                  | Some path -> (
                      match claim path with
                      | Some child ->
                          push key (String.sub src !last (pos - !last));
                          edge key pos "import" rel path;
                          walk (depth + 1) path child;
                          last := !e + 1;
                          i := !e + 1
                      | None -> i := !e)
                  | None -> i := !e)
        | Some cl, _ -> (
            let j = ref (pos + cl) in
            while !j < n && masked.[!j] <> '}' do
              incr j
            done;
            if !j >= n then i := pos + 1
            else
              let raw = String.sub src (pos + cl) (!j - pos - cl) in
              match resolve_with [ ".tex" ] raw with
              | Some path -> (
                  match claim path with
                  | Some child ->
                      push key (String.sub src !last (pos - !last));
                      edge key pos
                        (if cl = 7 then "input" else "include")
                        raw path;
                      walk (depth + 1) path child;
                      last := !j + 1;
                      i := !j + 1
                  | None -> i := !j)
              | None -> i := !j)
        | None, Some (cl, exts) -> (
            (* skip optional [..] on the mask, then the {names} group *)
            let j = ref (pos + cl) in
            while
              !j < n
              && (masked.[!j] = ' '
                 || masked.[!j] = '\t'
                 || masked.[!j] = '\n'
                 || masked.[!j] = '\r')
            do
              incr j
            done;
            if !j < n && masked.[!j] = '[' then
              while !j < n && masked.[!j] <> ']' do
                incr j
              done;
            if !j < n && masked.[!j] = ']' then incr j;
            while
              !j < n
              && (masked.[!j] = ' '
                 || masked.[!j] = '\t'
                 || masked.[!j] = '\n'
                 || masked.[!j] = '\r')
            do
              incr j
            done;
            match group_at src masked !j with
            | Some (names, past) ->
                let locals =
                  String.split_on_char ',' names
                  |> List.filter_map (resolve_with exts)
                in
                if locals = [] then i := past
                else (
                  (* KEEP the directive text, splice each local file after. *)
                  push key (String.sub src !last (past - !last));
                  List.iter
                    (fun path ->
                      match claim path with
                      | Some child ->
                          edge key pos "package" path path;
                          walk (depth + 1) path child
                      | None -> ())
                    locals;
                  last := past;
                  i := past)
            | None -> i := pos + 1)
        | None, None ->
            (* OPEN-042/C-37: the PRIMITIVE braceless form — [\input name] —
               reaches children exactly like [\input{name}] (76/2,961 real
               papers use it), and leaving it unresolved made the closure
               BREAKER PROBE blind: a child carrying catcode-% behind [\input
               pctchild] let comment blanking proceed and manufactured a
               measured false-READY (C-30 pass, two spellings).
               Resolve-and-splice when the file exists locally; when it does
               not, T2's missing-file check already holds the document (kpathsea
               tree files included, OPEN-040), so the unresolved case cannot
               manufacture. *)
            let is_letter c =
              (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
            in
            let is_fname c =
              is_letter c
              || (c >= '0' && c <= '9')
              || c = '_'
              || c = '.'
              || c = '/'
              || c = '-'
            in
            if
              starts "\\input"
              && pos + 6 < n
              &&
              let c = masked.[pos + 6] in
              (not (is_letter c)) && c <> '{'
            then (
              let j = ref (pos + 6) in
              while !j < n && (masked.[!j] = ' ' || masked.[!j] = '\t') do
                incr j
              done;
              let name_start = !j in
              while !j < n && is_fname masked.[!j] do
                incr j
              done;
              if !j > name_start then
                let raw = String.sub src name_start (!j - name_start) in
                match resolve_with [ ".tex" ] raw with
                | Some path -> (
                    match claim path with
                    | Some child ->
                        push key (String.sub src !last (pos - !last));
                        edge key pos "input" raw path;
                        walk (depth + 1) path child;
                        last := !j;
                        i := !j
                    | None -> i := !j)
                | None -> i := !j
              else i := pos + 1)
            else incr i
      done;
      push key (String.sub src !last (String.length src - !last))
  in
  (* Fast path: nothing resolvable in the blanked root ⇒ one segment, no IO
     beyond the (cheap) local-file existence probes at directive sites. *)
  walk 0 "<root>" root_src;
  List.rev !segs

let read_closure_source (proj : Project_model.t) ~(root_src : string) : string =
  match closure_segments proj ~root_src with
  | [ (_, only) ] -> only
  | segs -> String.concat "\n" (List.map snd segs)

(* The closure as a list of whole FILES rather than spliced segments. The
   strict-tier boundary scan needs a file and a line for every construct it
   reports, and a spliced segment has lost both. Each distinct key that
   [closure_segments] visited is returned once, in first-visit order, with the
   root first. The root carries [root_src]; every other file is re-read whole
   from disk, and a file that cannot be re-read is omitted. *)
let closure_files (proj : Project_model.t) ~(root_src : string) :
    (string * string) list =
  let root_path = (Project_model.root_file proj).path in
  let seen = Hashtbl.create 8 in
  let keys = ref [] in
  List.iter
    (fun (key, _) ->
      if not (Hashtbl.mem seen key) then (
        Hashtbl.replace seen key ();
        keys := key :: !keys))
    (closure_segments proj ~root_src);
  let read p =
    try
      let ic = open_in_bin p in
      Fun.protect
        ~finally:(fun () -> close_in_noerr ic)
        (fun () -> Some (really_input_string ic (in_channel_length ic)))
    with Sys_error _ -> None
  in
  let others =
    List.rev !keys
    |> List.filter (fun k -> k <> "<root>" && k <> root_path)
    |> List.filter_map (fun k -> Option.map (fun c -> (k, c)) (read k))
  in
  (root_path, root_src) :: others

(* 2026-11-27 (belt, design eod 4): the texts of every non-root file the closure
   visits, in first-visit order, or [None] when any of them cannot be re-read
   ([closure_files] omits such a file; the stop locator must not treat a missing
   child as an empty one). *)
let closure_child_texts (proj : Project_model.t) ~(root_src : string) :
    string list option =
  let root_path = (Project_model.root_file proj).path in
  let seen = Hashtbl.create 8 in
  let keys = ref [] in
  List.iter
    (fun (key, _) ->
      if not (Hashtbl.mem seen key) then (
        Hashtbl.replace seen key ();
        keys := key :: !keys))
    (closure_segments proj ~root_src);
  let read p =
    try
      let ic = open_in_bin p in
      Fun.protect
        ~finally:(fun () -> close_in_noerr ic)
        (fun () -> Some (really_input_string ic (in_channel_length ic)))
    with Sys_error _ -> None
  in
  List.rev !keys
  |> List.filter (fun k -> k <> "<root>" && k <> root_path)
  |> List.fold_left
       (fun acc k ->
         match (acc, read k) with Some l, Some c -> Some (c :: l) | _ -> None)
       (Some [])
  |> Option.map List.rev

(* The SC (self-collision) verdict over the closure: scan each segment with ITS
   FILE's carried scanner state — per-file depths, splice-order events — exactly
   the contract [sc_scan_segment] documents. Segments are
   comment/verbatim/url-blanked here because the scanner itself is range-naive;
   a guard or declaration inside a comment must not count. *)
let closure_self_collision (proj : Project_model.t) ~(root_src : string) :
    string option =
  let blank src =
    let b = Bytes.of_string src in
    List.iter
      (fun (a, e) ->
        for k = a to e - 1 do
          if k >= 0 && k < Bytes.length b then Bytes.set b k ' '
        done)
      (Validators_common.find_verbatim_comment_url_ranges src);
    Bytes.unsafe_to_string b
  in
  let states : (string, Compile_gate_checks.sc_state) Hashtbl.t =
    Hashtbl.create 8
  in
  let events = ref [] in
  List.iter
    (fun (key, seg) ->
      let st =
        Option.value
          (Hashtbl.find_opt states key)
          ~default:Compile_gate_checks.sc_initial
      in
      let st', evs = Compile_gate_checks.sc_scan_segment st (blank seg) in
      Hashtbl.replace states key st';
      events := !events @ [ evs ])
    (closure_segments proj ~root_src);
  Compile_gate_checks.self_collision_verdict (List.concat !events)

(* Read the root .tex source for T0/T5 if the caller did not supply it. On a
   read failure we surface a T0 reason rather than silently passing. *)
let read_root_source (proj : Project_model.t) : (string, string) result =
  let path = (Project_model.root_file proj).path in
  try
    let ic = open_in_bin path in
    Fun.protect
      ~finally:(fun () -> close_in_noerr ic)
      (fun () -> Ok (really_input_string ic (in_channel_length ic)))
  with Sys_error msg -> Error msg

let check_ready_to_compile ?(fast = true) ?aux_path ?source
    (proj : Project_model.t) (_profile : Build_profile.t) : ready_check_result =
  let source_result =
    match source with Some s -> Ok s | None -> read_root_source proj
  in
  (* Structural-fatal reasons are a pure function of the (closure-resolved)
     source and are computed ONCE, the SAME way on both the fast and full
     branches — fast==full parity is therefore preserved trivially. *)
  let tsf =
    match source_result with
    | Ok src ->
        let closure_source = read_closure_source proj ~root_src:src in
        let self_collision = closure_self_collision proj ~root_src:src in
        structural_fatal_check ~source:src ~closure_source ~self_collision
    | Error _ -> []
  in
  let t0, t5 =
    match source_result with
    | Ok src ->
        (* OPEN-042: the comment-channel gates probe the CLOSURE (a breaker in
           an \input child suppresses blanking of the root) — same discipline as
           the T3/T2 channels. *)
        let probe = read_closure_source proj ~root_src:src in
        (* 2026-11-27 (owner decision O3): the closure files other than the
           root, for T5's child scan and its UTF-8 regime gate. *)
        let children =
          match closure_files proj ~root_src:src with
          | _root :: kids -> kids
          | [] -> []
        in
        (* 2026-11-27 (belt, design eod): the closure children's texts for the
           stop locator, or [None] when any visited file cannot be re-read. *)
        let stop_children = closure_child_texts proj ~root_src:src in
        (* 2026-11-27 (belt, design math REV 6): the spliced closure, for the
           \left/\right closure filter. *)
        let edges = ref [] in
        let closure_segs = closure_segments ~edges proj ~root_src:src in
        (* 2026-11-28 (final fix round): the root's direct \input / \include /
           \import children with their directive offsets, for the ENC child
           scan *)
        let kids =
          List.rev !edges
          |> List.filter_map (fun (parent, pos, kind, arg, path) ->
                 if parent <> "<root>" || kind = "package" then None
                 else
                   match List.assoc_opt path children with
                   | Some text ->
                       Some
                         {
                           k_pos = pos;
                           k_kind = kind;
                           k_arg = arg;
                           k_path = path;
                           k_text = text;
                         }
                   | None -> None)
        in
        if fast then
          (* FAST readiness kernel (v27.1.59): parse ONCE and share the parse
             error list between T0's structural-error check and T5's PRT
             context, and run ONLY the 35 compile-blocking rules.
             Verdict-identical to the full path below. *)
          (* 2026-11-27 (design prt): the readiness parse, OPEN-010 exoneration
             included — the SAME function as the full path's T0 and T5, so
             fast==full parity holds by construction. *)
          let parse_errors =
            Validators.readiness_parse_errors ~probe ~source:src ()
          in
          ( t0_check_with_errors ~probe ~source:src ~parse_errors proj,
            t5_check_fast ~probe ~children ~kids ~stop_children ~closure_segs
              ~source:src ~parse_errors proj )
        else
          (* FULL path: original behaviour — T0 parses independently and T5 runs
             every registered rule then filters. Kept as the safety fallback and
             the differential/correctness-gate reference. *)
          ( t0_check ~probe ~source:src proj,
            t5_check ~probe ~children ~kids ~stop_children ~closure_segs
              ~source:src proj )
    | Error msg ->
        ( [
            T0_parse_fails
              { file = (Project_model.root_file proj).path; message = msg };
          ],
          [] )
  in
  (* v27.1.62 (Bug 3): above the validator input-size cap, [run_all]/
     [run_subset] silently return no compile-blocking results, so T5 and the
     structural-fatal gate would pass VACUOUSLY — an 11 MB document with an
     unbalanced \left( would be judged READY. Emit a conservative NOT-READY
     above the cap instead. This can only ADD a NOT-READY, never a
     false-READY. *)
  let tcap =
    match source_result with
    | Ok src when String.length src > Validators.max_input_bytes ->
        [ T_input_too_large (String.length src) ]
    | _ -> []
  in
  (* v27.1.62 (R7-5): sibling ARTEFACTS pdflatex reads as LaTeX — the [.aux]
     (from a previous run, read at \begin{document}) and the [.bbl] (read at
     \bibliography{..}). An unclosed brace group in either is the deterministic
     "! File ended while scanning" fatal, invisible to a check that only reads
     the root .tex. A valid tool-generated artefact is always balanced, so this
     can only ADD a NOT-READY. *)
  let read_file_opt p =
    try
      let ic = open_in_bin p in
      Fun.protect
        ~finally:(fun () -> close_in_noerr ic)
        (fun () -> Some (really_input_string ic (in_channel_length ic)))
    with Sys_error _ -> None
  in
  let artefact_fatal file kind =
    if Sys.file_exists file && not (Sys.is_directory file) then
      match read_file_opt file with
      | Some content when Compile_gate_checks.unbalanced_open_brace content ->
          [
            T_artefact_fatal
              {
                file;
                message =
                  Printf.sprintf
                    "unbalanced { in %s (corrupt/truncated): ! File ended \
                     while scanning"
                    kind;
              };
          ]
      | _ -> []
    else []
  in
  let tartefact =
    let aux_r =
      match aux_path with Some p -> artefact_fatal p ".aux" | None -> []
    in
    let bbl_r =
      match source_result with
      | Ok src when Compile_gate_checks.source_uses_bibliography src ->
          let bbl =
            Filename.remove_extension (Project_model.root_file proj).path
            ^ ".bbl"
          in
          artefact_fatal bbl ".bbl"
      | _ -> []
    in
    aux_r @ bbl_r
  in
  let reasons =
    t0
    @ t1_check proj
    @ t2_check proj
    @ t3_check proj
    @ t5
    @ tsf
    @ tcap
    @ tartefact
  in
  if reasons = [] then Ready else NotReady reasons

let reason_to_string = function
  | T0_parse_fails { file; message } ->
      Printf.sprintf "T0 parse fails in %s: %s" file message
  | T0_lp_foreign { file; constructs } ->
      Printf.sprintf
        "T0 LP-Foreign construct(s) in %s (outside every supported tier; not a \
         parse failure): %s"
        file constructs
  | T1_expansion_fails msg -> Printf.sprintf "T1 expansion fails: %s" msg
  | T2_project_not_closed `Cycle_in_build_graph ->
      "T2 project not closed: cycle in build graph"
  | T2_project_not_closed (`Missing_file p) ->
      Printf.sprintf "T2 project not closed: missing file %s" p
  | T3_profile_incompatible { feature; profile } ->
      Printf.sprintf
        "T3 profile incompatible: feature %s not supported by profile %s"
        feature profile
  | T4_semantic_incoherent (`Duplicate_labels ds) ->
      Printf.sprintf "T4 semantic incoherent: duplicate labels [%s]"
        (String.concat "; " ds)
  | T4_semantic_incoherent (`Missing_bib_entries es) ->
      Printf.sprintf "T4 semantic incoherent: missing bib entries [%s]"
        (String.concat "; " es)
  | T5_rule_violations ids ->
      Printf.sprintf "T5 rule violations: [%s]" (String.concat "; " ids)
  | T_structural_fatal reasons ->
      Printf.sprintf "structural-fatal (will not compile): [%s]"
        (String.concat "; " reasons)
  | T_artefact_fatal { file; message } ->
      Printf.sprintf "artefact-fatal (%s): %s" file message
  | T_input_too_large n ->
      Printf.sprintf
        "input too large (%d bytes > %d cap): compile-blocking checks cannot \
         run — conservative NOT-READY"
        n Validators.max_input_bytes
