open Validators_common

(* L1 modernization and expansion checks (using post-commands heuristics) *)
include Validators_l1_math

(* MOD-001 legacy 2.09 font switch -> NFSS declarative form. NOTE: the old
   switches (\bf, \it, ...) RESET every font axis (series+shape+family), whereas
   the NFSS switch sets only its own axis, so the substitution is NOT a pure
   render-equivalent — that is exactly why this is a Bucket-C CANDIDATE
   (surfaced for author review) and NOT an auto-fix. *)
let mod_001_nfss = function
  | "bf" -> Some "bfseries"
  | "it" -> Some "itshape"
  | "tt" -> Some "ttfamily"
  | "rm" -> Some "rmfamily"
  | "sl" -> Some "slshape"
  | "sf" -> Some "sffamily"
  | _ -> None

let mod_001_candidate_label =
  "Replace legacy 2.09 font switch with its NFSS declarative form (caveat: the \
   legacy switch resets ALL font axes; the NFSS switch sets only its own — \
   review before applying)"

let l1_mod_001_rule : rule =
  let run s =
    (* MOD-001: Legacy font commands present; prefer modern commands. The count
       diagnostic below is UNCHANGED (extract_command_names / legacy fold); the
       Bucket-C candidates are collected separately from the literal token scan
       so attaching them never perturbs the firing count. *)
    let names = extract_command_names s in
    let legacy = [ "bf"; "it"; "tt"; "rm"; "sl"; "sf" ] in
    let cnt =
      List.fold_left
        (fun acc n -> if List.exists (( = ) n) legacy then acc + 1 else acc)
        0 names
    in
    if cnt > 0 then
      (* Candidate edits: for each literal `\<legacy>` token, replace the whole
         `\bf` span [off, off + 1 + len(name)) with `\bfseries` etc. Offsets
         come from [command_tokens] (backslash position), independent of the
         count. *)
      let candidates =
        command_tokens s
        |> List.filter_map (fun (name, off) ->
               match mod_001_nfss name with
               | None -> None
               | Some nfss ->
                   Some
                     {
                       c_edits =
                         [
                           Cst_edit.make ~start_offset:off
                             ~end_offset:(off + 1 + String.length name)
                             ~replacement:("\\" ^ nfss);
                         ];
                       c_label = mod_001_candidate_label;
                     })
        |> candidates_drop_exempt s
      in
      let message =
        "Legacy font commands (\\bf/\\it/...) present; prefer \\textbf/\\emph"
      in
      if candidates = [] then
        Some (mk_result ~id:"MOD-001" ~severity:Warning ~message ~count:cnt)
      else
        Some
          (mk_result_with_candidates ~id:"MOD-001" ~severity:Warning ~message
             ~count:cnt ~candidates)
    else None
  in
  { id = "MOD-001"; run; languages = [] }

(* NFSS declarative equivalents of the legacy 2.09 switches, extended with the
   small-caps axis (\sc -> \scshape) that MOD-001 does not need. Shared by the
   MOD-002..007 mixed-paragraph candidates: normalising the legacy switch to its
   NFSS form removes the legacy token from the paragraph, achieving the
   consistency the rule wants. Same caveat as MOD-001 (the legacy switch resets
   ALL font axes; the NFSS switch sets only its own) — hence CANDIDATE. *)
let mod_family_nfss = function
  | "bf" -> Some "bfseries"
  | "it" -> Some "itshape"
  | "tt" -> Some "ttfamily"
  | "rm" -> Some "rmfamily"
  | "sl" -> Some "slshape"
  | "sf" -> Some "sffamily"
  | "sc" -> Some "scshape"
  | _ -> None

(* Bucket-C candidates for MOD-002..007: for every LEGACY token that lives in a
   paragraph the rule flagged as mixing legacy+modern, emit a per-occurrence
   candidate replacing `\<legacy>` with its NFSS switch. The offsets come from
   [command_tokens] (the literal source scan), gated to the flagged paragraph
   spans; identical in shape+offset to the MOD-001 candidate for the same token,
   so the two rules never emit CONFLICTING edits. The diagnostic count (always
   1) is untouched. *)
let mod_mixed_candidates s ~legacy ~modern =
  let ranges = mixed_paragraph_ranges s ~legacy ~modern in
  if ranges = [] then []
  else
    command_tokens s
    |> List.filter_map (fun (name, off) ->
           if
             List.exists (( = ) name) legacy
             && List.exists (fun (o, l) -> off >= o && off < o + l) ranges
           then
             match mod_family_nfss name with
             | None -> None
             | Some nfss ->
                 Some
                   {
                     c_edits =
                       [
                         Cst_edit.make ~start_offset:off
                           ~end_offset:(off + 1 + String.length name)
                           ~replacement:("\\" ^ nfss);
                       ];
                     c_label =
                       "Normalise the legacy \\"
                       ^ name
                       ^ " font switch to its NFSS form \\"
                       ^ nfss
                       ^ " for consistency (caveat: the legacy switch resets \
                          ALL font axes; the NFSS switch sets only its own — \
                          review before applying)";
                   }
           else None)
    |> candidates_drop_exempt s

let l1_exp_001_rule : rule =
  let run s =
    (* EXP-001: Incomplete expansion — strip targets still present
       post-expansion *)
    let names = extract_command_names s in
    let targets = [ "textbf"; "emph"; "section" ] in
    let cnt =
      List.fold_left
        (fun acc n -> if List.exists (( = ) n) targets then acc + 1 else acc)
        0 names
    in
    if cnt > 0 then
      Some
        (mk_result ~id:"EXP-001" ~severity:Info
           ~message:
             "Incomplete expansion: catalogue commands remain post-expansion"
           ~count:cnt)
    else None
  in
  { id = "EXP-001"; run; languages = [] }

let l1_mod_002_rule : rule =
  let run s =
    (* MOD-002: Mixed legacy and modern bold commands in same paragraph *)
    let legacy = [ "bf" ] and modern = [ "textbf" ] in
    if has_mixed_in_paragraphs s ~legacy ~modern then
      let candidates = mod_mixed_candidates s ~legacy ~modern in
      if candidates = [] then
        Some
          (mk_result ~id:"MOD-002" ~severity:Warning
             ~message:"Mixed legacy and modern bold commands in same paragraph"
             ~count:1)
      else
        Some
          (mk_result_with_candidates ~id:"MOD-002" ~severity:Warning
             ~message:"Mixed legacy and modern bold commands in same paragraph"
             ~count:1 ~candidates)
    else None
  in
  { id = "MOD-002"; run; languages = [] }

let l1_mod_003_rule : rule =
  let run s =
    (* MOD-003: Mixed legacy and modern italic commands in same paragraph *)
    let legacy = [ "it" ] and modern = [ "emph"; "textit" ] in
    if has_mixed_in_paragraphs s ~legacy ~modern then
      let candidates = mod_mixed_candidates s ~legacy ~modern in
      if candidates = [] then
        Some
          (mk_result ~id:"MOD-003" ~severity:Warning
             ~message:
               "Mixed legacy and modern italic commands in same paragraph"
             ~count:1)
      else
        Some
          (mk_result_with_candidates ~id:"MOD-003" ~severity:Warning
             ~message:
               "Mixed legacy and modern italic commands in same paragraph"
             ~count:1 ~candidates)
    else None
  in
  { id = "MOD-003"; run; languages = [] }

let l1_mod_004_rule : rule =
  let run s =
    (* MOD-004: Mixed legacy and modern roman family commands in same
       paragraph *)
    let legacy = [ "rm" ] and modern = [ "textrm" ] in
    if has_mixed_in_paragraphs s ~legacy ~modern then
      let candidates = mod_mixed_candidates s ~legacy ~modern in
      if candidates = [] then
        Some
          (mk_result ~id:"MOD-004" ~severity:Warning
             ~message:"Mixed legacy and modern roman commands in same paragraph"
             ~count:1)
      else
        Some
          (mk_result_with_candidates ~id:"MOD-004" ~severity:Warning
             ~message:"Mixed legacy and modern roman commands in same paragraph"
             ~count:1 ~candidates)
    else None
  in
  { id = "MOD-004"; run; languages = [] }

let l1_mod_005_rule : rule =
  let run s =
    (* MOD-005: Mixed legacy and modern typewriter commands in same paragraph *)
    let legacy = [ "tt" ] and modern = [ "texttt" ] in
    if has_mixed_in_paragraphs s ~legacy ~modern then
      let candidates = mod_mixed_candidates s ~legacy ~modern in
      if candidates = [] then
        Some
          (mk_result ~id:"MOD-005" ~severity:Warning
             ~message:
               "Mixed legacy and modern typewriter commands in same paragraph"
             ~count:1)
      else
        Some
          (mk_result_with_candidates ~id:"MOD-005" ~severity:Warning
             ~message:
               "Mixed legacy and modern typewriter commands in same paragraph"
             ~count:1 ~candidates)
    else None
  in
  { id = "MOD-005"; run; languages = [] }

let l1_mod_006_rule : rule =
  let run s =
    (* MOD-006: Mixed legacy and modern sans-serif commands in same paragraph *)
    let legacy = [ "sf" ] and modern = [ "textsf" ] in
    if has_mixed_in_paragraphs s ~legacy ~modern then
      let candidates = mod_mixed_candidates s ~legacy ~modern in
      if candidates = [] then
        Some
          (mk_result ~id:"MOD-006" ~severity:Warning
             ~message:
               "Mixed legacy and modern sans-serif commands in same paragraph"
             ~count:1)
      else
        Some
          (mk_result_with_candidates ~id:"MOD-006" ~severity:Warning
             ~message:
               "Mixed legacy and modern sans-serif commands in same paragraph"
             ~count:1 ~candidates)
    else None
  in
  { id = "MOD-006"; run; languages = [] }

let l1_mod_007_rule : rule =
  let run s =
    (* MOD-007: Mixed legacy and modern small-caps commands in same paragraph *)
    let legacy = [ "sc" ] and modern = [ "textsc" ] in
    if has_mixed_in_paragraphs s ~legacy ~modern then
      let candidates = mod_mixed_candidates s ~legacy ~modern in
      if candidates = [] then
        Some
          (mk_result ~id:"MOD-007" ~severity:Warning
             ~message:
               "Mixed legacy and modern small-caps commands in same paragraph"
             ~count:1)
      else
        Some
          (mk_result_with_candidates ~id:"MOD-007" ~severity:Warning
             ~message:
               "Mixed legacy and modern small-caps commands in same paragraph"
             ~count:1 ~candidates)
    else None
  in
  { id = "MOD-007"; run; languages = [] }

let l1_mod_008_rule : rule =
  let run s =
    (* MOD-008: Mixed NFSS series switch vs inline macro in same paragraph
       (bfseries vs textbf) *)
    let legacy = [ "bfseries" ] and modern = [ "textbf" ] in
    if has_mixed_in_paragraphs s ~legacy ~modern then
      Some
        (mk_result ~id:"MOD-008" ~severity:Warning
           ~message:"Mixed NFSS bfseries and inline \\textbf in same paragraph"
           ~count:1)
    else None
  in
  { id = "MOD-008"; run; languages = [] }

let l1_mod_009_rule : rule =
  let run s =
    (* MOD-009: Mixed NFSS shape switch vs inline macro in same paragraph
       (itshape vs textit/emph) *)
    let legacy = [ "itshape" ] and modern = [ "textit"; "emph" ] in
    if has_mixed_in_paragraphs s ~legacy ~modern then
      Some
        (mk_result ~id:"MOD-009" ~severity:Warning
           ~message:
             "Mixed NFSS itshape and inline \\textit/\\emph in same paragraph"
           ~count:1)
    else None
  in
  { id = "MOD-009"; run; languages = [] }

let l1_mod_010_rule : rule =
  let run s =
    (* MOD-010: Mixed NFSS family switch vs inline macro (sffamily vs textsf) *)
    let legacy = [ "sffamily" ] and modern = [ "textsf" ] in
    if has_mixed_in_paragraphs s ~legacy ~modern then
      Some
        (mk_result ~id:"MOD-010" ~severity:Warning
           ~message:"Mixed NFSS sffamily and inline \\textsf in same paragraph"
           ~count:1)
    else None
  in
  { id = "MOD-010"; run; languages = [] }

let l1_mod_011_rule : rule =
  let run s =
    (* MOD-011: Mixed NFSS family switch vs inline macro (ttfamily vs texttt) *)
    let legacy = [ "ttfamily" ] and modern = [ "texttt" ] in
    if has_mixed_in_paragraphs s ~legacy ~modern then
      Some
        (mk_result ~id:"MOD-011" ~severity:Warning
           ~message:"Mixed NFSS ttfamily and inline \\texttt in same paragraph"
           ~count:1)
    else None
  in
  { id = "MOD-011"; run; languages = [] }

let l1_mod_012_rule : rule =
  let run s =
    (* MOD-012: Mixed NFSS family switch vs inline macro (rmfamily vs textrm) *)
    let legacy = [ "rmfamily" ] and modern = [ "textrm" ] in
    if has_mixed_in_paragraphs s ~legacy ~modern then
      Some
        (mk_result ~id:"MOD-012" ~severity:Warning
           ~message:"Mixed NFSS rmfamily and inline \\textrm in same paragraph"
           ~count:1)
    else None
  in
  { id = "MOD-012"; run; languages = [] }

let l1_mod_013_rule : rule =
  let run s =
    (* MOD-013: Mixed NFSS shape switch vs inline macro (scshape vs textsc) *)
    let legacy = [ "scshape" ] and modern = [ "textsc" ] in
    if has_mixed_in_paragraphs s ~legacy ~modern then
      Some
        (mk_result ~id:"MOD-013" ~severity:Warning
           ~message:"Mixed NFSS scshape and inline \\textsc in same paragraph"
           ~count:1)
    else None
  in
  { id = "MOD-013"; run; languages = [] }

let l1_mod_020_rule : rule =
  let run _s =
    let names = extract_command_names _s in
    if has_global_mixing names [ "bfseries" ] [ "textbf" ] then
      Some
        (mk_result ~id:"MOD-020" ~severity:Info
           ~message:
             "Global mix: NFSS bfseries and inline \\textbf appear in \
              different paragraphs"
           ~count:1)
    else None
  in
  { id = "MOD-020"; run; languages = [] }

let l1_mod_021_rule : rule =
  let run _s =
    let names = extract_command_names _s in
    if has_global_mixing names [ "itshape" ] [ "textit"; "emph" ] then
      Some
        (mk_result ~id:"MOD-021" ~severity:Info
           ~message:
             "Global mix: NFSS itshape and inline \\textit/\\emph appear in \
              different paragraphs"
           ~count:1)
    else None
  in
  { id = "MOD-021"; run; languages = [] }

let l1_mod_022_rule : rule =
  let run _s =
    let names = extract_command_names _s in
    if has_global_mixing names [ "rmfamily" ] [ "textrm" ] then
      Some
        (mk_result ~id:"MOD-022" ~severity:Info
           ~message:
             "Global mix: NFSS rmfamily and inline \\textrm appear in \
              different paragraphs"
           ~count:1)
    else None
  in
  { id = "MOD-022"; run; languages = [] }

let l1_mod_023_rule : rule =
  let run _s =
    let names = extract_command_names _s in
    if has_global_mixing names [ "sffamily" ] [ "textsf" ] then
      Some
        (mk_result ~id:"MOD-023" ~severity:Info
           ~message:
             "Global mix: NFSS sffamily and inline \\textsf appear in \
              different paragraphs"
           ~count:1)
    else None
  in
  { id = "MOD-023"; run; languages = [] }

let l1_mod_024_rule : rule =
  let run _s =
    let names = extract_command_names _s in
    if has_global_mixing names [ "ttfamily" ] [ "texttt" ] then
      Some
        (mk_result ~id:"MOD-024" ~severity:Info
           ~message:
             "Global mix: NFSS ttfamily and inline \\texttt appear in \
              different paragraphs"
           ~count:1)
    else None
  in
  { id = "MOD-024"; run; languages = [] }

(* ── DELIM rules: delimiter matching (L1 — operate on expanded text) ── *)

(* DELIM-001: Unmatched delimiters { } after expansion. Count opening vs closing
   braces, ignoring escaped \{ and \}. *)
let l1_delim_001_rule : rule =
  let run s0 =
    (* Ignore braces inside comments and verbatim/\verb/url: blank those byte
       ranges to spaces (offsets preserved) so only real document braces
       count. *)
    let s =
      let b = Bytes.of_string s0 in
      List.iter
        (fun (a, e) ->
          for k = a to e - 1 do
            Bytes.set b k ' '
          done)
        (find_verbatim_comment_url_ranges s0);
      Bytes.unsafe_to_string b
    in
    let n = String.length s in
    let opens = ref 0 in
    let closes = ref 0 in
    let i = ref 0 in
    while !i < n do
      let c = s.[!i] in
      if c = '\\' && !i + 1 < n then (* skip escaped characters *)
        i := !i + 2
      else if c = '{' then (
        incr opens;
        incr i)
      else if c = '}' then (
        incr closes;
        incr i)
      else incr i
    done;
    let net = !opens - !closes in
    (* OPEN-010 (2026-09-02): direction-aware. Net-NEGATIVE stays a fatal Error
       (TeX's "Too many }'s"; the dip case is DELIM-002's territory and the only
       live dip measured on the 2,719 frame fails to compile). A net-POSITIVE
       imbalance is fatal ONLY when some unmatched open sits in a fatal position
       ([Validators_common.benign_surplus_open_braces]: math / argument
       position); the all-benign case is TeX's silently closed end-group —
       measured 38/40 such real papers compile, zero brace-caused failures in
       the class, and the demotion rescues 8 of the 199-sample's
       over-rejections. Constructible fatals (\textbf{ runaway, \def-body,
       unclosed math group) keep firing via the position test — each is pinned
       by a fr_delim_* fixture. *)
    if net = 0 then None
    else if net < 0 then
      Some
        (mk_result ~id:"DELIM-001" ~severity:Error
           ~message:"Unmatched delimiters { … } after macro expansion"
           ~count:(-net))
    else if Validators_common.benign_surplus_open_braces s0 then None
    else
      Some
        (mk_result ~id:"DELIM-001" ~severity:Error
           ~message:"Unmatched delimiters { … } after macro expansion"
           ~count:net)
  in
  { id = "DELIM-001"; run; languages = [] }

(* DELIM-002: Extra closing } detected. Scan left-to-right tracking brace depth;
   if depth ever goes negative, count those positions. *)
let l1_delim_002_rule : rule =
  let run s0 =
    (* Ignore braces inside comments and verbatim/\verb/url: blank those byte
       ranges to spaces (offsets preserved) so only real document braces
       count. *)
    let s =
      let b = Bytes.of_string s0 in
      List.iter
        (fun (a, e) ->
          for k = a to e - 1 do
            Bytes.set b k ' '
          done)
        (find_verbatim_comment_url_ranges s0);
      Bytes.unsafe_to_string b
    in
    let n = String.length s in
    let depth = ref 0 in
    let cnt = ref 0 in
    let i = ref 0 in
    while !i < n do
      let c = s.[!i] in
      if c = '\\' && !i + 1 < n then i := !i + 2
      else if c = '{' then (
        incr depth;
        incr i)
      else if c = '}' then (
        decr depth;
        if !depth < 0 then (
          incr cnt;
          depth := 0);
        incr i)
      else incr i
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"DELIM-002" ~severity:Error
           ~message:"Extra closing } detected" ~count:!cnt)
    else None
  in
  { id = "DELIM-002"; run; languages = [] }

(* DELIM-003 / DELIM-004 (2026-11-27 belt work, design math as revised by its
   check): the counts are the events of [Lr_walk], an exact walk of TeX's own
   \left / \right conditions (groups, math shifts, alignment cells, definitions
   where TeX executes them, conditionals, verbatim). The former per-segment
   "lefts minus rights" over [extract_math_segments] read comments, verbatim,
   definition bodies and the text after \end{document}, split $$..$$ into two
   empty segments and knew no alignment cells (probes s01, s02, s05, s11-s24:
   false verdicts both ways, laptop pdflatex). [count] is now the number of TeX
   error events. *)

(* 2026-11-28 (final fix round, review false_ready F1): where [Lr_walk] abstains
   (a guard, a tainted or delimited macro, an unproved \end{document}, an
   abstaining segment, the step cap, any failure) the walk is undecided, not
   clean. Inside those spans the rules apply the pre-change per-segment count
   (every [extract_math_segments] segment that meets an abstained span), so an
   undecided region gets exactly the baseline verdict: the baseline's false
   NOT-READY returns there, never a false READY. *)
let _lr_spans_cache : (string * (int * int) list) option ref = ref None

let lr_legacy (s : string) (abst : (int * int) list) (f : string -> int) : int =
  if abst = [] then 0
  else
    let spans =
      match !_lr_spans_cache with
      | Some (s', l) when s' == s -> l
      | _ ->
          let l = compute_math_segment_spans s in
          _lr_spans_cache := Some (s, l);
          l
    in
    List.fold_left
      (fun acc (a, l) ->
        if List.exists (fun (x, e) -> a < e && x < a + l) abst then
          acc + f (String.sub s a l)
        else acc)
      0 spans

let legacy_unclosed seg =
  max 0 (count_control_word seg "left" - count_control_word seg "right")

let legacy_extra_right seg =
  max 0 (count_control_word seg "right" - count_control_word seg "left")

let legacy_middle seg =
  let middles = count_control_word seg "middle" in
  if
    middles > 0
    && min (count_control_word seg "left") (count_control_word seg "right") = 0
  then middles
  else 0

(* DELIM-003: Unmatched \left without \right in math mode *)
let l1_delim_003_rule : rule =
  let run s =
    let r = Lr_walk.result s in
    let cnt =
      r.Lr_walk.counts.Lr_walk.unclosed_left
      + lr_legacy s r.Lr_walk.abst legacy_unclosed
    in
    if cnt > 0 then
      Some
        (mk_result ~id:"DELIM-003" ~severity:Error
           ~message:"Unmatched \\left without \\right" ~count:cnt)
    else None
  in
  { id = "DELIM-003"; run; languages = [] }

(* DELIM-004: Unmatched \right without \left in math mode *)
let l1_delim_004_rule : rule =
  let run s =
    let r = Lr_walk.result s in
    let cnt =
      r.Lr_walk.counts.Lr_walk.extra_right
      + lr_legacy s r.Lr_walk.abst legacy_extra_right
    in
    if cnt > 0 then
      Some
        (mk_result ~id:"DELIM-004" ~severity:Error
           ~message:"Unmatched \\right without \\left" ~count:cnt)
    else None
  in
  { id = "DELIM-004"; run; languages = [] }

(* DELIM-005: Mismatched parenthesis sizing (\big vs \Bigg) — detect \bigl/\bigr
   paired with \Biggl/\Biggr or similar size mismatches. *)
let l1_delim_005_rule : rule =
  let size_of s =
    if count_substring s "\\Bigg" > 0 then 4
    else if count_substring s "\\bigg" > 0 then 3
    else if count_substring s "\\Big" > 0 then 2
    else if count_substring s "\\big" > 0 then 1
    else 0
  in
  let re_left = Re_compat.regexp {|\\left|} in
  let re_right = Re_compat.regexp {|\\right|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        (* Look for \left...\right pairs and check if sizing commands within
           differ *)
        let lefts = ref [] and rights = ref [] in
        let i = ref 0 in
        (try
           while true do
             let _mr, p = Re_compat.search_forward re_left seg !i in
             lefts := p :: !lefts;
             i := p + 5
           done
         with Not_found -> ());
        i := 0;
        (try
           while true do
             let _mr, p = Re_compat.search_forward re_right seg !i in
             rights := p :: !rights;
             i := p + 6
           done
         with Not_found -> ());
        (* For each left-right pair, check sizing around them *)
        let left_list = List.rev !lefts and right_list = List.rev !rights in
        let pairs = min (List.length left_list) (List.length right_list) in
        let ll = Array.of_list left_list and rl = Array.of_list right_list in
        for k = 0 to pairs - 1 do
          let lp = ll.(k) and rp = rl.(k) in
          (* Check context around each delimiter for sizing commands *)
          let l_ctx = String.sub seg (max 0 (lp - 10)) (min 10 (max 0 lp)) in
          let r_ctx = String.sub seg (max 0 (rp - 10)) (min 10 (max 0 rp)) in
          let l_size = size_of l_ctx and r_size = size_of r_ctx in
          if l_size > 0 && r_size > 0 && l_size <> r_size then incr cnt
        done)
      math_segs;
    if !cnt > 0 then
      Some
        (mk_result ~id:"DELIM-005" ~severity:Info
           ~message:{|Mismatched parenthesis sizing (\big vs \Bigg)|}
           ~count:!cnt)
    else None
  in
  { id = "DELIM-005"; run; languages = [] }

(* DELIM-006: \big delimiters used outside display math — detect \big, \bigl,
   \bigr etc. in inline math ($...$, \(...\)) rather than display math. *)
let l1_delim_006_rule : rule =
  let re_big =
    Re_compat.regexp {|\\[Bb]ig[lrmg]?[^a-zA-Z]\|\\[Bb]igg[lrmg]?[^a-zA-Z]|}
  in
  let run s =
    let len = String.length s in
    let cnt = ref 0 in
    (* Scan for inline math contexts and look for \big within them *)
    let starts_with prefix idx =
      let plen = String.length prefix in
      idx + plen <= len && String.sub s idx plen = prefix
    in
    let is_escaped idx = idx > 0 && s.[idx - 1] = '\\' in
    let i = ref 0 in
    while !i < len do
      (* Inline math: $...$ (not $$) *)
      if
        (not (is_escaped !i))
        && s.[!i] = '$'
        && (!i + 1 >= len || s.[!i + 1] <> '$')
      then (
        let start = !i + 1 in
        let j = ref start in
        while
          !j < len
          && not
               ((not (is_escaped !j))
               && s.[!j] = '$'
               && (!j + 1 >= len || s.[!j + 1] <> '$'))
        do
          incr j
        done;
        if !j < len then (
          let inline_seg = String.sub s start (!j - start) in
          let k = ref 0 in
          (try
             while true do
               let _mr, _ = Re_compat.search_forward re_big inline_seg !k in
               incr cnt;
               k := Re_compat.match_end _mr
             done
           with Not_found -> ());
          i := !j + 1)
        else i := !i + 1)
      else if (not (is_escaped !i)) && starts_with "\\(" !i then (
        let start = !i + 2 in
        let j = ref start in
        while
          !j < len - 1 && not ((not (is_escaped !j)) && starts_with "\\)" !j)
        do
          incr j
        done;
        if !j < len - 1 then (
          let inline_seg = String.sub s start (!j - start) in
          let k = ref 0 in
          (try
             while true do
               let _mr, _ = Re_compat.search_forward re_big inline_seg !k in
               incr cnt;
               k := Re_compat.match_end _mr
             done
           with Not_found -> ());
          i := !j + 2)
        else i := !i + 1)
      else incr i
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"DELIM-006" ~severity:Info
           ~message:{|\big delimiters used outside display math|} ~count:!cnt)
    else None
  in
  { id = "DELIM-006"; run; languages = [] }

(* DELIM-007: Angle bracket \langle without matching \rangle in math *)
let l1_delim_007_rule : rule =
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        let langles = count_substring seg "\\langle" in
        let rangles = count_substring seg "\\rangle" in
        let diff = abs (langles - rangles) in
        if diff > 0 then cnt := !cnt + diff)
      math_segs;
    if !cnt > 0 then
      Some
        (mk_result ~id:"DELIM-007" ~severity:Error
           ~message:{|Angle bracket \langle without matching \rangle|}
           ~count:!cnt)
    else None
  in
  { id = "DELIM-007"; run; languages = [] }

(* DELIM-008: Empty \left. ... \right. pair — redundant invisible delimiters *)
let l1_delim_008_rule : rule =
  let re = Re_compat.regexp "\\\\left\\.[ \t\n]*\\\\right\\." in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        let i = ref 0 in
        try
          while true do
            let _mr, _ = Re_compat.search_forward re seg !i in
            incr cnt;
            i := Re_compat.match_end _mr
          done
        with Not_found -> ())
      math_segs;
    if !cnt > 0 then
      (* Bucket-C candidate (v27.1.22): the invisible `\left. … \right.` pair
         wraps only whitespace, so it is redundant — replace the whole span with
         its (whitespace) inner content, dropping `\left.` (6 bytes) and
         `\right.` (7 bytes). Review only. *)
      let ranges = find_math_ranges s in
      let rec collect i acc =
        match
          try Some (Re_compat.search_forward re s i) with Not_found -> None
        with
        | None -> List.rev acc
        | Some (mr, _) ->
            let b = Re_compat.match_beginning mr in
            let e = Re_compat.match_end mr in
            (* inner content between `\left.` and `\right.` *)
            let inner = String.sub s (b + 6) (e - b - 13) in
            let acc =
              if is_in_math_range ranges b then
                {
                  c_edits =
                    [
                      Cst_edit.make ~start_offset:b ~end_offset:e
                        ~replacement:inner;
                    ];
                  c_label = "Remove redundant \\left. … \\right. invisible pair";
                }
                :: acc
              else acc
            in
            collect e acc
      in
      let candidates = candidates_drop_vcu_exempt s (collect 0 []) in
      if candidates = [] then
        Some
          (mk_result ~id:"DELIM-008" ~severity:Info
             ~message:{|Empty \left. … \right. pair — redundant|} ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"DELIM-008" ~severity:Info
             ~message:{|Empty \left. … \right. pair — redundant|} ~count:!cnt
             ~candidates)
    else None
  in
  { id = "DELIM-008"; run; languages = [] }

(* DELIM-009: Nested delimiter type mismatch — e.g. { ... ( ... ) ... } where
   brace group contains parenthesized expression or vice versa in math *)
let l1_delim_009_rule : rule =
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        let n = String.length seg in
        let stack = Stack.create () in
        let i = ref 0 in
        while !i < n do
          let c = seg.[!i] in
          if c = '\\' && !i + 1 < n then i := !i + 2
          else if c = '{' || c = '(' || c = '[' then (
            Stack.push c stack;
            incr i)
          else if c = '}' || c = ')' || c = ']' then (
            let expected = match c with '}' -> '{' | ')' -> '(' | _ -> '[' in
            if (not (Stack.is_empty stack)) && Stack.top stack <> expected then
              incr cnt;
            if not (Stack.is_empty stack) then ignore (Stack.pop stack);
            incr i)
          else incr i
        done)
      math_segs;
    if !cnt > 0 then
      Some
        (mk_result ~id:"DELIM-009" ~severity:Warning
           ~message:
             "Mismatched delimiter type: closer does not match its opener"
           ~count:!cnt)
    else None
  in
  { id = "DELIM-009"; run; languages = [] }

(* DELIM-010: Display math uses \big instead of \Big — in display math contexts,
   convention is to use capital sizing commands *)
let l1_delim_010_rule : rule =
  let re_small_big = Re_compat.regexp {|\\big[lrmg]?[^a-zA-Z]|} in
  let run s =
    let len = String.length s in
    let cnt = ref 0 in
    let starts_with prefix idx =
      let plen = String.length prefix in
      idx + plen <= len && String.sub s idx plen = prefix
    in
    let is_escaped idx = idx > 0 && s.[idx - 1] = '\\' in
    let math_envs =
      [
        "equation";
        "equation*";
        "align";
        "align*";
        "gather";
        "gather*";
        "multline";
        "multline*";
        "eqnarray";
        "displaymath";
      ]
    in
    (* Bucket-C candidate (v27.1.34): each `\big`-family sizing command in
       display math should use the capital `\Big` family. The edit capitalises
       exactly the `b` (1 byte) at [match_beginning+1]; the rest of the token
       (the optional l/r/m/g suffix and the following non-letter) is untouched,
       so `\bigl(` -> `\Bigl(`, `\bigg{` -> `\Bigg{`, `\big|` -> `\Big|`. The
       count is byte-identical to the previous diagnostic: candidate collection
       reuses the SAME segment enumeration ([\[..\]] plus [math_envs] bodies via
       the absolute-offset twin [extract_env_block_ranges]), incrementing [cnt]
       at exactly the same matches. Review-only; vcu-exempt. *)
    let cands = ref [] in
    let scan_seg base seg =
      let k = ref 0 in
      try
        while true do
          let mr, _ = Re_compat.search_forward re_small_big seg !k in
          incr cnt;
          let b = base + Re_compat.match_beginning mr + 1 in
          cands :=
            {
              c_edits =
                [ Cst_edit.replace ~start_offset:b ~end_offset:(b + 1) "B" ];
              c_label =
                {|Use \Big-family sizing (\big -> \Big) in display math|};
            }
            :: !cands;
          k := Re_compat.match_end mr
        done
      with Not_found -> ()
    in
    (* Check \[...\] display math *)
    let i = ref 0 in
    while !i < len do
      if (not (is_escaped !i)) && starts_with "\\[" !i then (
        let start = !i + 2 in
        let j = ref start in
        while
          !j < len - 1 && not ((not (is_escaped !j)) && starts_with "\\]" !j)
        do
          incr j
        done;
        if !j < len - 1 then (
          let seg = String.sub s start (!j - start) in
          scan_seg start seg;
          i := !j + 2)
        else i := !i + 1)
      else incr i
    done;
    (* Check display math environments — [extract_env_block_ranges] covers the
       same bytes as [extract_env_blocks], so the count is unchanged. *)
    List.iter
      (fun env ->
        List.iter
          (fun (cs, ce) ->
            let seg = String.sub s cs (ce - cs) in
            scan_seg cs seg)
          (extract_env_block_ranges env s))
      math_envs;
    if !cnt > 0 then
      let candidates = candidates_drop_vcu_exempt s (List.rev !cands) in
      if candidates = [] then
        Some
          (mk_result ~id:"DELIM-010" ~severity:Info
             ~message:{|Display math uses \big instead of \Big|} ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"DELIM-010" ~severity:Info
             ~message:{|Display math uses \big instead of \Big|} ~count:!cnt
             ~candidates)
    else None
  in
  { id = "DELIM-010"; run; languages = [] }

(* DELIM-011: \middle outside a \left...\right group (TeX's "Extra \middle.").
   2026-11-27 belt work, design math D1 as revised by its check (REV 2, REV 17):
   an Error with TeX's own predicate, from [Lr_walk]; it was a Warning that
   fired whenever a segment held \middle and no \left/\right pair, so the T5
   belt could never see it (probes s30b-s30d, s56, s95, s118 fail under laptop
   pdflatex and were READY).

   2026-11-28 (final fix round): where the walk abstains, the rule falls back to
   the pre-change Warning count, so the verdict there is the baseline's (owner
   choice recorded in final/dispositions.txt: the old Warning, not a new
   Error). *)
let l1_delim_011_rule : rule =
  let run s =
    let r = Lr_walk.result s in
    let c = r.Lr_walk.counts in
    if c.Lr_walk.extra_middle > 0 then
      Some
        (mk_result ~id:"DELIM-011" ~severity:Error
           ~message:{|\middle outside a \left...\right group|}
           ~count:c.Lr_walk.extra_middle)
    else
      let old = lr_legacy s r.Lr_walk.abst legacy_middle in
      if old > 0 then
        Some
          (mk_result ~id:"DELIM-011" ~severity:Warning
             ~message:{|\middle delimiter used without symmetric pair|}
             ~count:old)
      else None
  in
  { id = "DELIM-011"; run; languages = [] }

(* ═══════════════════════════════════════════════════════════════════════════
   SCRIPT family — L1 subscript / superscript validators SCRIPT-001 through
   SCRIPT-022
   ═══════════════════════════════════════════════════════════════════════════ *)

(* SCRIPT-001: Multi-char subscript without braces — e.g. _ab where the
   subscript has 2+ chars without { } *)
let l1_script_001_rule : rule =
  (* Match _X where X is 2+ alphanumeric chars not wrapped in braces *)
  let re = Re_compat.regexp {|_\([A-Za-z0-9][A-Za-z0-9]+\)|} in
  (* Fix edits (catalog token: wrap_in_braces): for each bare multi-char
     subscript `_XYZ` INSIDE math, wrap the run in braces → `_{XYZ}`. Computed
     over the ORIGINAL source [s] with absolute byte offsets via
     [find_math_ranges]/[is_in_math_range] (the rule fires inside math, so math
     is NOT exempt). A vcu (verbatim/comment/url) filter drops any edit whose
     `_` lands in a protected span — [find_math_ranges] is context-blind, so a
     stray `$` in a comment could otherwise yield a spurious in-"math" offset
     (this is the [mk_result_with_fix_vcu_exempt] semantic: keep in-math, drop
     verbatim/comment/url). The diagnostic [cnt] below is UNCHANGED (still the
     original [extract_math_segments] scan); the fix only narrows which
     occurrences receive an edit. Idempotent: after `_{XYZ}` the byte following
     `_` is `{`, which the regex (alphanumeric required) no longer matches. *)
  let mk_fix_edits s =
    let math = find_math_ranges s in
    let vcu = find_verbatim_comment_url_ranges s in
    let len = String.length s in
    let edits = ref [] in
    let i = ref 0 in
    (try
       while !i <= len do
         let mr, pos = Re_compat.search_forward re s !i in
         let e = Re_compat.match_end mr in
         (if is_in_math_range math pos && not (is_in_exempt_range vcu pos) then
            let run_str = String.sub s (pos + 1) (e - (pos + 1)) in
            (* OPEN-070. Only an ALL-DIGIT run may be auto-wrapped.

               TeX's `_` scopes exactly ONE token, so a mixed run is not a
               multi-character subscript at all -- `x_0y` IS `x_0` followed by
               `y`, and `a_1b_2` IS `a_1 b_2`. The rule used to treat any run of
               2+ alphanumerics as the subscript and wrap it, which does not
               "fix" those: it silently changes the mathematics, and produces a
               FATAL document. MEASURED at the pin: `$x_0y_0x_0^{-1} = y_0^q$
               and $a_1b_2$` compiles (rc 0); after --apply-fixes it is
               `$x_{0y}_{0x}_0^{-1} = ...$ and $a_{1b}_2$` and pdflatex dies `!
               Double subscript.` `--apply-fixes-for SCRIPT-001` alone rewrote
               30 of 80 virgin real roots (37.5%), and this rule is 21 of the 44
               real papers the default fixer breaks.

               An all-digit run keeps the one case that is not intent-dependent:
               `x_12` is a two-digit subscript, because nobody writes `x_1` next
               to a bare `2`. A mixed run cannot be decided from syntax -- both
               `x_{ab}` and `x_a b` are plausible readings of `x_ab` -- and an
               irreducibly intent-dependent remedy is Bucket C, not auto-apply
               (the SPC-018 precedent). The DIAGNOSTIC is unchanged and still
               counts every bare multi-char subscript. *)
            let all_digits =
              run_str <> ""
              && String.for_all (fun c -> c >= '0' && c <= '9') run_str
            in
            if all_digits then
              edits :=
                Cst_edit.replace ~start_offset:pos ~end_offset:e
                  ("_{" ^ run_str ^ "}")
                :: !edits);
         i := if e > !i then e else !i + 1
       done
     with Not_found -> ());
    List.rev !edits
  in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        let n = String.length seg in
        let i = ref 0 in
        try
          while true do
            let _mr, pos = Re_compat.search_forward re seg !i in
            (* Make sure it's not _{ ... } — check char before match group *)
            if pos + 1 < n && seg.[pos + 1] <> '{' then incr cnt;
            i := Re_compat.match_end _mr
          done
        with Not_found -> ())
      math_segs;
    if !cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"SCRIPT-001" ~severity:Warning
             ~message:"Multi‑char subscript without braces" ~count:!cnt)
      else
        Some
          (mk_result_with_fix ~id:"SCRIPT-001" ~severity:Warning
             ~message:"Multi‑char subscript without braces" ~count:!cnt ~fix)
    else None
  in
  { id = "SCRIPT-001"; run; languages = [] }

(* SCRIPT-002: Superscript dash typed as unicode non-breaking hyphen U+2011
   instead of \textsuperscript{--} *)
let l1_script_002_rule : rule =
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        let n = String.length seg in
        let i = ref 0 in
        while !i < n do
          (* Check for ^ followed by U+2011 (non-breaking hyphen: \xe2\x80\x91)
             or U+2010 (hyphen: \xe2\x80\x90) *)
          if
            seg.[!i] = '^'
            && !i + 3 < n
            && seg.[!i + 1] = '\xe2'
            && seg.[!i + 2] = '\x80'
            && (seg.[!i + 3] = '\x91' || seg.[!i + 3] = '\x90')
          then (
            incr cnt;
            i := !i + 4)
          else incr i
        done)
      math_segs;
    if !cnt > 0 then (
      (* Bucket-C CANDIDATE (v27.1.48): the offending byte is a Unicode hyphen
         (U+2010) or non-breaking hyphen (U+2011) typed directly in a math
         superscript. The determinate proper form in math is a braced ASCII
         minus: `^<hyphen>` -> `^{-}`. We scan the ORIGINAL source (absolute
         offsets), gate each match to a math range, and replace the 3-byte
         Unicode hyphen with `{-}`; vcu-exempt drops matches in
         verbatim/comment/url. Count above is UNCHANGED (still measured over
         [extract_math_segments]). *)
      let math_ranges = find_math_ranges s in
      let n = String.length s in
      let cands = ref [] in
      let i = ref 0 in
      while !i + 3 < n do
        if
          s.[!i] = '^'
          && s.[!i + 1] = '\xe2'
          && s.[!i + 2] = '\x80'
          && (s.[!i + 3] = '\x91' || s.[!i + 3] = '\x90')
          && is_in_math_range math_ranges !i
        then (
          cands :=
            {
              c_edits =
                [
                  Cst_edit.replace ~start_offset:(!i + 1) ~end_offset:(!i + 4)
                    "{-}";
                ];
              c_label =
                {|Use a braced ASCII minus ^{-} for the superscript dash|};
            }
            :: !cands;
          i := !i + 4)
        else incr i
      done;
      let candidates = candidates_drop_vcu_exempt s (List.rev !cands) in
      if candidates = [] then
        Some
          (mk_result ~id:"SCRIPT-002" ~severity:Info
             ~message:{|Superscript dash typed ‘‑’ not \textsuperscript{--}|}
             ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"SCRIPT-002" ~severity:Info
             ~message:{|Superscript dash typed ‘‑’ not \textsuperscript{--}|}
             ~count:!cnt ~candidates))
    else None
  in
  { id = "SCRIPT-002"; run; languages = [] }

(* SCRIPT-003: Comma-separated superscripts lack braces — e.g. ^a,b instead of
   ^{a,b} *)
let l1_script_003_rule : rule =
  let re = Re_compat.regexp {|\^\([A-Za-z0-9],[A-Za-z0-9,]+\)|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter (fun seg -> cnt := !cnt + count_re_matches re seg) math_segs;
    if !cnt > 0 then
      (* Bucket-C candidate: brace EXACTLY the single token that is ALREADY the
         superscript, `^a,b` -> `^{a},b`. In TeX `^a` consumes only the ONE
         following token, so `a` is the superscript and the trailing `,b` sits
         on the baseline; wrapping just that one token in braces is
         render-identical (`^a` === `^{a}`) and absorbs NOTHING from the
         baseline. Promoting the comma group into the superscript (`^{a,b}`)
         would CHANGE the meaning, so it is deliberately NOT done. Offsets on
         ORIGINAL source, math gated, vcu-exempt. *)
      let ranges = find_math_ranges s in
      let is_alnum c =
        (c >= 'A' && c <= 'Z')
        || (c >= 'a' && c <= 'z')
        || (c >= '0' && c <= '9')
      in
      let rec collect i acc =
        match
          try Some (Re_compat.search_forward re s i) with Not_found -> None
        with
        | None -> List.rev acc
        | Some (mr, _) ->
            let b = Re_compat.match_beginning mr in
            let e = Re_compat.match_end mr in
            (* match is `^X,...`; X is the single superscript token at b+1. *)
            let acc =
              if
                is_in_math_range ranges b
                && b + 2 <= String.length s
                && s.[b] = '^'
                && is_alnum s.[b + 1]
              then
                let x = String.make 1 s.[b + 1] in
                {
                  c_edits =
                    [
                      Cst_edit.make ~start_offset:b ~end_offset:(b + 2)
                        ~replacement:("^{" ^ x ^ "}");
                    ];
                  c_label =
                    "Brace the single superscript token (^a,b -> ^{a},b)";
                }
                :: acc
              else acc
            in
            collect (max e (b + 1)) acc
      in
      let candidates = candidates_drop_vcu_exempt s (collect 0 []) in
      if candidates = [] then
        Some
          (mk_result ~id:"SCRIPT-003" ~severity:Warning
             ~message:"Comma‑separated superscripts lack braces" ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"SCRIPT-003" ~severity:Warning
             ~message:"Comma‑separated superscripts lack braces" ~count:!cnt
             ~candidates)
    else None
  in
  { id = "SCRIPT-003"; run; languages = [] }

(* SCRIPT-004: Subscript after prime notation mis-ordered — e.g. f'_i instead of
   f_i' *)
let l1_script_004_rule : rule =
  let re = Re_compat.regexp {|''+_\|'_|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter (fun seg -> cnt := !cnt + count_re_matches re seg) math_segs;
    if !cnt > 0 then
      (* Bucket-C candidate: reorder a prime-run that precedes a subscript
         (`f'_i`) into canonical subscript-then-prime (`f_i'`). In TeX `'` is
         `^{\prime}` and a superscript/subscript pair is independent of order,
         so the two render IDENTICALLY — a render-preserving review candidate.
         The prime-run is moved AFTER the (single-token or braced) subscript
         operand and nothing else is absorbed. Skipped when a `^`/`'`
         immediately follows the operand (reordering would then create a
         double-superscript error). Offsets on ORIGINAL source, math gated,
         vcu-exempt. *)
      let n = String.length s in
      let ranges = find_math_ranges s in
      let is_alnum c =
        (c >= 'A' && c <= 'Z')
        || (c >= 'a' && c <= 'z')
        || (c >= '0' && c <= '9')
      in
      let rec collect i acc =
        if i >= n then List.rev acc
        else if s.[i] = '\'' && is_in_math_range ranges i then (
          (* maximal prime run [i, p) *)
          let p = ref i in
          while !p < n && s.[!p] = '\'' do
            incr p
          done;
          if !p < n && s.[!p] = '_' && !p + 1 < n then
            let primes = String.sub s i (!p - i) in
            let q = !p + 1 in
            (* subscript operand span [q, opend) — a balanced brace group or a
               single token character; -1 means no safe operand. *)
            let opend =
              if s.[q] = '{' then (
                let depth = ref 1 and j = ref (q + 1) in
                while !j < n && !depth > 0 do
                  if s.[!j] = '{' then incr depth
                  else if s.[!j] = '}' then decr depth;
                  incr j
                done;
                if !depth = 0 then !j else -1)
              else if is_alnum s.[q] then q + 1
              else -1
            in
            if opend > 0 then
              let next_ok =
                opend >= n || (s.[opend] <> '^' && s.[opend] <> '\'')
              in
              let acc =
                if next_ok then
                  let operand = String.sub s q (opend - q) in
                  {
                    c_edits =
                      [
                        Cst_edit.make ~start_offset:i ~end_offset:opend
                          ~replacement:("_" ^ operand ^ primes);
                      ];
                    c_label = "Reorder prime after subscript (f'_i -> f_i')";
                  }
                  :: acc
                else acc
              in
              collect opend acc
            else collect !p acc
          else collect !p acc)
        else collect (i + 1) acc
      in
      let candidates = candidates_drop_vcu_exempt s (collect 0 []) in
      if candidates = [] then
        Some
          (mk_result ~id:"SCRIPT-004" ~severity:Info
             ~message:"Subscript after prime notation mis‑ordered" ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"SCRIPT-004" ~severity:Info
             ~message:"Subscript after prime notation mis‑ordered" ~count:!cnt
             ~candidates)
    else None
  in
  { id = "SCRIPT-004"; run; languages = [] }

(* SCRIPT-005: Superscript uses letter l instead of \ell *)
let l1_script_005_rule : rule =
  (* Fix edits: rewrite each detected `^l` → `^{\ell}` and `^{l}` → `^{\ell}`
     INSIDE math. Offsets are computed by scanning the ORIGINAL source [s]
     directly (NOT a length-changing transform), gated to genuine math ranges
     via [find_math_ranges] + [is_in_math_range]; the verbatim/comment/url
     filter is applied by [mk_result_with_fix_vcu_exempt] (math-targeting
     producer, so math is kept but a `$..$` written inside a comment/verbatim is
     not rewritten). The byte-matching logic mirrors the [run] scan below
     exactly (same `^l`/`^{l}` shapes, same standalone-l guard) so it edits
     precisely the occurrences the diagnostic counts. The COUNT below is
     unchanged (still the untouched [extract_math_segments] scan), guaranteeing
     a byte-identical diagnostic / 0-diff differential.

     For `^l`: replace the single `l` byte with `{\ell}` → `^{\ell}`. For
     `^{l}`: replace the single `l` byte with `\ell` → `^{\ell}`. Idempotent:
     after the rewrite the byte following `^` is `{` and the byte after that is
     `\` (not `l`), so neither shape re-matches. *)
  let mk_fix_edits s =
    let n = String.length s in
    let math = find_math_ranges s in
    let inside off = is_in_math_range math off in
    let edits = ref [] in
    let i = ref 0 in
    while !i < n do
      if s.[!i] = '^' && inside !i then
        let j = !i + 1 in
        if j < n then
          if s.[j] = 'l' then (
            (* standalone l: next char is not alphanumeric *)
            let after = j + 1 in
            let is_end =
              after >= n
              ||
              let c = s.[after] in
              not
                ((c >= 'a' && c <= 'z')
                || (c >= 'A' && c <= 'Z')
                || (c >= '0' && c <= '9'))
            in
            if is_end then
              edits :=
                Cst_edit.replace ~start_offset:j ~end_offset:(j + 1) "{\\ell}"
                :: !edits;
            i := after)
          else if s.[j] = '{' then (
            if j + 2 < n && s.[j + 1] = 'l' && s.[j + 2] = '}' then
              edits :=
                Cst_edit.replace ~start_offset:(j + 1) ~end_offset:(j + 2)
                  "\\ell"
                :: !edits;
            i := j + 1)
          else i := j + 1
        else i := j + 1
      else incr i
    done;
    List.rev !edits
  in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        let n = String.length seg in
        let i = ref 0 in
        while !i < n do
          if seg.[!i] = '^' then
            let j = !i + 1 in
            if j < n then
              if seg.[j] = 'l' then (
                (* Make sure next char is not alphanumeric (standalone l) *)
                let after = j + 1 in
                let is_end =
                  after >= n
                  ||
                  let c = seg.[after] in
                  not
                    ((c >= 'a' && c <= 'z')
                    || (c >= 'A' && c <= 'Z')
                    || (c >= '0' && c <= '9'))
                in
                if is_end then incr cnt;
                i := after)
              else if seg.[j] = '{' then (
                (* check for ^{l} *)
                if j + 2 < n && seg.[j + 1] = 'l' && seg.[j + 2] = '}' then
                  incr cnt;
                i := j + 1)
              else i := j + 1
            else i := j + 1
          else incr i
        done)
      math_segs;
    if !cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"SCRIPT-005" ~severity:Info
             ~message:{|Superscript uses letter l instead of \ell|} ~count:!cnt)
      else
        Some
          (mk_result_with_fix_vcu_exempt ~src:s ~id:"SCRIPT-005" ~severity:Info
             ~message:{|Superscript uses letter l instead of \ell|} ~count:!cnt
             ~fix)
    else None
  in
  { id = "SCRIPT-005"; run; languages = [] }

(* SCRIPT-006: Degree symbol typed ° (U+00B0) instead of ^\circ in math. Fix
   producer (v27.1.9): each ° (UTF-8 C2 B0) inside math mode is replaced by the
   literal string ^{\circ}. The DIAGNOSE-ONLY count is untouched (same
   per-segment count_substring). The fix offsets are computed independently over
   the ORIGINAL string `s` via find_all_non_overlapping, filtered to math ranges
   (find_math_ranges / is_in_math_range). Replacing the whole 2-byte sequence
   never lands on a continuation byte, and the output contains no more ° so the
   rule no longer fires there → idempotent and convergent. *)
let l1_script_006_rule : rule =
  let mk_fix_edits s =
    let math = find_math_ranges s in
    Validators_l0_typo.find_all_non_overlapping s "\xc2\xb0"
    |> List.filter (fun off -> is_in_math_range math off)
    |> List.map (fun off ->
           Cst_edit.replace ~start_offset:off ~end_offset:(off + 2) "^{\\circ}")
  in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        (* U+00B0 = \xc2\xb0 in UTF-8 *)
        cnt := !cnt + count_substring seg "\xc2\xb0")
      math_segs;
    if !cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"SCRIPT-006" ~severity:Info
             ~message:{|Degree symbol typed ° instead of ^\circ|} ~count:!cnt)
      else
        Some
          (mk_result_with_fix_vcu_exempt ~src:s ~id:"SCRIPT-006" ~severity:Info
             ~message:{|Degree symbol typed ° instead of ^\circ|} ~count:!cnt
             ~fix)
    else None
  in
  { id = "SCRIPT-006"; run; languages = [] }

(* SCRIPT-007: Subscript text not wrapped in \text{} — e.g. x_{max} where "max"
   is a word (3+ alpha chars) without \text.

   Fix producer (v27.1.12): each firing subscript `_{X}` (X = 3+ letters, not an
   operator abbreviation, not already wrapped) has its content wrapped in
   \text{}, i.e. `_{X}` → `_{\text{X}}`. The DIAGNOSE-ONLY count is untouched
   (the detector loop below is byte-for-byte the original). The fix offsets are
   recomputed independently over the ORIGINAL string `s` (NOT the
   length-changing extract_math_segments copy — the STYLE-033 corruption trap),
   replicating the SAME predicate (regex + operator-exclusion + wrapper-prefix
   check) and gating to real math ranges via find_math_ranges /
   is_in_math_range. The content region [pos+2, next_i-1) is exactly X;
   replacing it with `\text{X}` keeps the outer `_{ }` braces balanced.
   Idempotent + convergent: after the wrap the content starts with `\`
   (`_{\text{…`) so both the regex (`_{[A-Za-z]`) and the wrapper-prefix check
   exclude it — the rule cannot re-fire there. Routed via
   mk_result_with_fix_vcu_exempt (math producer: keep in-math, drop
   verbatim/comment/url). *)
let l1_script_007_rule : rule =
  let re = Re_compat.regexp {|_{\([A-Za-z][A-Za-z][A-Za-z][A-Za-z]*\)}|} in
  let operators =
    [
      "min";
      "max";
      "lim";
      "inf";
      "sup";
      "det";
      "dim";
      "ker";
      "log";
      "exp";
      "sin";
      "cos";
      "tan";
      "arg";
      "deg";
      "gcd";
      "hom";
      "mod";
      "Pr";
    ]
  in
  (* [fires_at src pos matched] — the SAME acceptance predicate as the detector
     loop below, but evaluated over an arbitrary buffer [src] at absolute offset
     [pos] (start of the `_{` of the match). Shared so the fix cannot drift from
     the count. *)
  let fires_at src pos matched =
    (not (List.mem matched operators))
    &&
    let prefix_start = max 0 (pos - 16) in
    let prefix = String.sub src prefix_start (pos - prefix_start + 2) in
    count_substring prefix "\\text{"
    + count_substring prefix "\\mathrm{"
    + count_substring prefix "\\operatorname{"
    = 0
  in
  let mk_fix_edits s =
    let math = find_math_ranges s in
    let edits = ref [] in
    let i = ref 0 in
    let n = String.length s in
    (try
       while !i <= n do
         let mr, pos = Re_compat.search_forward re s !i in
         let matched = Re_compat.matched_group mr 1 s in
         let next_i = Re_compat.match_end mr in
         if is_in_math_range math pos && fires_at s pos matched then
           (* content X occupies [pos+2, next_i-1); wrap it in \text{} *)
           edits :=
             Cst_edit.replace ~start_offset:(pos + 2) ~end_offset:(next_i - 1)
               ("\\text{" ^ matched ^ "}")
             :: !edits;
         i := if next_i > !i then next_i else !i + 1
       done
     with Not_found -> ());
    List.rev !edits
  in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        let i = ref 0 in
        try
          while true do
            let _mr, pos = Re_compat.search_forward re seg !i in
            let matched = Re_compat.matched_group _mr 1 seg in
            let next_i = Re_compat.match_end _mr in
            (* Exclude common math abbreviations *)
            let is_operator = List.mem matched operators in
            (if not is_operator then
               (* Check prefix for \text{, \mathrm{, \operatorname{ using string
                  operations (not Str) to avoid clobbering global match state *)
               let prefix_start = max 0 (pos - 16) in
               let prefix =
                 String.sub seg prefix_start (pos - prefix_start + 2)
               in
               let has_wrapper =
                 count_substring prefix "\\text{"
                 + count_substring prefix "\\mathrm{"
                 + count_substring prefix "\\operatorname{"
                 > 0
               in
               if not has_wrapper then incr cnt);
            i := next_i
          done
        with Not_found -> ())
      math_segs;
    if !cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"SCRIPT-007" ~severity:Warning
             ~message:{|Subscript text not wrapped in \text{}|} ~count:!cnt)
      else
        Some
          (mk_result_with_fix_vcu_exempt ~src:s ~id:"SCRIPT-007"
             ~severity:Warning
             ~message:{|Subscript text not wrapped in \text{}|} ~count:!cnt ~fix)
    else None
  in
  { id = "SCRIPT-007"; run; languages = [] }

(* SCRIPT-008: Chemical formula lacks \mathrm{} in subscript — e.g. $H_2O$ vs
   $\mathrm{H}_2\mathrm{O}$ — detects element+subscript digit pattern outside
   \mathrm{} or \ce{} *)
let l1_script_008_rule : rule =
  (* Pattern: uppercase letter optionally followed by lowercase, then _digit
     e.g. H_2, Na_2, O_2 — these look like chemical formulas *)
  let re = Re_compat.regexp {|\([A-Z][a-z]?\)_\([0-9]+\)|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        (* Skip if inside \ce{} or \mathrm{} context *)
        if
          count_substring seg "\\ce{" = 0 && count_substring seg "\\mathrm{" = 0
        then cnt := !cnt + count_re_matches re seg)
      math_segs;
    if !cnt > 0 then
      Some
        (mk_result ~id:"SCRIPT-008" ~severity:Info
           ~message:{|Chemical formula lacks \mathrm{} in subscript|}
           ~count:!cnt)
    else None
  in
  { id = "SCRIPT-008"; run; languages = [] }

(* SCRIPT-009: Isotope superscript mass number missing — e.g. ^{}_{Z}X or just
   _ZX without a mass number superscript *)
let l1_script_009_rule : rule =
  (* Detect: ^{}_ or ^{ }_ pattern indicating empty mass number *)
  let re = Re_compat.regexp {|\^{[ ]*}_{|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter (fun seg -> cnt := !cnt + count_re_matches re seg) math_segs;
    if !cnt > 0 then
      Some
        (mk_result ~id:"SCRIPT-009" ~severity:Info
           ~message:"Isotope superscript mass number missing" ~count:!cnt)
    else None
  in
  { id = "SCRIPT-009"; run; languages = [] }

(* SCRIPT-010: Use of \limits on inline operator — \limits in inline math
   ($...$, \(...\)) forces display-style limits *)
let l1_script_010_rule : rule =
  let re_limits = Re_compat.regexp {|\\limits|} in
  let run s =
    let inline_segs = extract_inline_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg -> cnt := !cnt + count_re_matches re_limits seg)
      inline_segs;
    if !cnt > 0 then
      (* Bucket-C candidate (v27.1.26): drop `\limits` in INLINE math (display
         math legitimately uses \limits). Deletion, meaning-preserving. *)
      let ranges = find_math_ranges s in
      let inline_ranges =
        List.filter (fun r -> range_is_inline_math s r) ranges
      in
      let in_inline off =
        List.exists (fun (a, b) -> off >= a && off < b) inline_ranges
      in
      let rec collect i acc =
        match
          try Some (Re_compat.search_forward re_limits s i)
          with Not_found -> None
        with
        | None -> List.rev acc
        | Some (mr, _) ->
            let b = Re_compat.match_beginning mr in
            let e = Re_compat.match_end mr in
            let acc =
              if in_inline b then
                {
                  c_edits =
                    [
                      Cst_edit.make ~start_offset:b ~end_offset:e
                        ~replacement:"";
                    ];
                  c_label = "Drop \\limits on an inline operator";
                }
                :: acc
              else acc
            in
            collect e acc
      in
      let candidates = candidates_drop_vcu_exempt s (collect 0 []) in
      if candidates = [] then
        Some
          (mk_result ~id:"SCRIPT-010" ~severity:Info
             ~message:{|Use of \limits on inline operator|} ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"SCRIPT-010" ~severity:Info
             ~message:{|Use of \limits on inline operator|} ~count:!cnt
             ~candidates)
    else None
  in
  { id = "SCRIPT-010"; run; languages = [] }

(* SCRIPT-011: Nested superscript three levels deep — e.g. x^{a^{b^{c}}} *)
let l1_script_011_rule : rule =
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        let n = String.length seg in
        let depth = ref 0 in
        let max_depth = ref 0 in
        let i = ref 0 in
        while !i < n do
          if seg.[!i] = '\\' then i := !i + 2
          else if seg.[!i] = '^' then (
            incr depth;
            if !depth > !max_depth then max_depth := !depth;
            incr i)
          else if seg.[!i] = '}' then (
            if !depth > 0 then decr depth;
            incr i)
          else incr i
        done;
        if !max_depth >= 3 then incr cnt)
      math_segs;
    if !cnt > 0 then
      Some
        (mk_result ~id:"SCRIPT-011" ~severity:Warning
           ~message:"Nested superscript three levels deep" ~count:!cnt)
    else None
  in
  { id = "SCRIPT-011"; run; languages = [] }

(* SCRIPT-012: Prime notation f''' (> 3 primes) — prefer ^{(n)} *)
let l1_script_012_rule : rule =
  let re = Re_compat.regexp {|''''|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter (fun seg -> cnt := !cnt + count_re_matches re seg) math_segs;
    if !cnt > 0 then (
      (* Bucket-C CANDIDATE (v27.1.48): a run of >3 literal primes is hard to
         read; the determinate replacement is derivative-order notation ^{(n)}
         where n = number of primes in the run. We scan the ORIGINAL source,
         gate each run start to a math range, count the primes to compute n, and
         replace the WHOLE run with ^{(n)}. Count above is UNCHANGED. vcu-exempt
         drops protected matches. *)
      let math_ranges = find_math_ranges s in
      let slen = String.length s in
      let cands = ref [] in
      let i = ref 0 in
      while !i < slen do
        if s.[!i] = '\'' then (
          let j = ref !i in
          while !j < slen && s.[!j] = '\'' do
            incr j
          done;
          let run_len = !j - !i in
          if run_len > 3 && is_in_math_range math_ranges !i then
            cands :=
              {
                c_edits =
                  [
                    Cst_edit.replace ~start_offset:!i ~end_offset:!j
                      (Printf.sprintf "^{(%d)}" run_len);
                  ];
                c_label = "Use derivative-order ^{(n)} for a long prime run";
              }
              :: !cands;
          i := !j)
        else incr i
      done;
      let candidates = candidates_drop_vcu_exempt s (List.rev !cands) in
      if candidates = [] then
        Some
          (mk_result ~id:"SCRIPT-012" ~severity:Info
             ~message:"Prime notation f''' (> 3) – prefer ^{(n)}" ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"SCRIPT-012" ~severity:Info
             ~message:"Prime notation f''' (> 3) – prefer ^{(n)}" ~count:!cnt
             ~candidates))
    else None
  in
  { id = "SCRIPT-012"; run; languages = [] }

(* SCRIPT-013: Plus/minus typed directly in subscript — e.g. x_{+} or x_{-}
   where \pm or \mp would be more appropriate *)
let l1_script_013_rule : rule =
  let re = Re_compat.regexp {|_{\([+-]\)}|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter (fun seg -> cnt := !cnt + count_re_matches re seg) math_segs;
    if !cnt > 0 then (
      (* Bucket-C CANDIDATE (v27.1.48): a literal `+`/`-` in a subscript is
         usually meant as the sign operator; the determinate wrapped form is
         `_{\pm}` / `_{\mp}` (semantic plus-minus). We scan the ORIGINAL source,
         gate each `_{+}`/`_{-}` to a math range, and rewrite the sign to
         `\pm`/`\mp` in place. Count above is UNCHANGED. vcu-exempt drops
         protected matches. *)
      let math_ranges = find_math_ranges s in
      let slen = String.length s in
      let cands = ref [] in
      let i = ref 0 in
      while !i + 3 < slen do
        if
          s.[!i] = '_'
          && s.[!i + 1] = '{'
          && (s.[!i + 2] = '+' || s.[!i + 2] = '-')
          && s.[!i + 3] = '}'
          && is_in_math_range math_ranges !i
        then (
          let repl = if s.[!i + 2] = '+' then "\\pm" else "\\mp" in
          cands :=
            {
              c_edits =
                [
                  Cst_edit.replace ~start_offset:(!i + 2) ~end_offset:(!i + 3)
                    repl;
                ];
              c_label = "Wrap subscript sign as \\pm/\\mp";
            }
            :: !cands;
          i := !i + 4)
        else incr i
      done;
      let candidates = candidates_drop_vcu_exempt s (List.rev !cands) in
      if candidates = [] then
        Some
          (mk_result ~id:"SCRIPT-013" ~severity:Info
             ~message:"Plus/minus typed in subscript" ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"SCRIPT-013" ~severity:Info
             ~message:"Plus/minus typed in subscript" ~count:!cnt ~candidates))
    else None
  in
  { id = "SCRIPT-013"; run; languages = [] }

(* SCRIPT-014: Logarithm base subscript italic — \log_x where x is a bare italic
   letter, should be \log_{x} or upright *)
let l1_script_014_rule : rule =
  (* Match \log_ followed by a single letter NOT in braces *)
  let re = Re_compat.regexp {|\\log_\([A-Za-z]\)|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        let i = ref 0 in
        try
          while true do
            let _mr, pos = Re_compat.search_forward re seg !i in
            (* Check it's not \log_{...} — the char after \log_ should not be
               { *)
            let after_underscore = pos + 5 in
            if
              after_underscore < String.length seg
              && seg.[after_underscore] <> '{'
            then incr cnt;
            i := Re_compat.match_end _mr
          done
        with Not_found -> ())
      math_segs;
    if !cnt > 0 then
      (* Bucket-C candidate: brace the single-letter logarithm base subscript,
         `\log_x` -> `\log_{x}`. A single-token subscript is render-identical
         when braced, so this is render-preserving — a review candidate that
         braces EXACTLY the one letter and absorbs nothing else. Offsets on
         ORIGINAL source, math gated, vcu-exempt. *)
      let ranges = find_math_ranges s in
      let rec collect i acc =
        match
          try Some (Re_compat.search_forward re s i) with Not_found -> None
        with
        | None -> List.rev acc
        | Some (mr, _) ->
            let b = Re_compat.match_beginning mr in
            let e = Re_compat.match_end mr in
            (* match is `\log_X`; the base letter is the last byte, at e-1. *)
            let letter = String.make 1 s.[e - 1] in
            let acc =
              if is_in_math_range ranges b then
                {
                  c_edits =
                    [
                      Cst_edit.make ~start_offset:(e - 1) ~end_offset:e
                        ~replacement:("{" ^ letter ^ "}");
                    ];
                  c_label =
                    "Brace the logarithm base subscript (\\log_x -> \\log_{x})";
                }
                :: acc
              else acc
            in
            collect e acc
      in
      let candidates = candidates_drop_vcu_exempt s (collect 0 []) in
      if candidates = [] then
        Some
          (mk_result ~id:"SCRIPT-014" ~severity:Info
             ~message:"Logarithm base subscript italic" ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"SCRIPT-014" ~severity:Info
             ~message:"Logarithm base subscript italic" ~count:!cnt ~candidates)
    else None
  in
  { id = "SCRIPT-014"; run; languages = [] }

(* SCRIPT-015: Time derivative dot mis-aligned — \dot or \ddot used in
   subscript/superscript context *)
let l1_script_015_rule : rule =
  let re = Re_compat.regexp {|[_^]{\\d?dot{|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter (fun seg -> cnt := !cnt + count_re_matches re seg) math_segs;
    if !cnt > 0 then
      Some
        (mk_result ~id:"SCRIPT-015" ~severity:Info
           ~message:"Time derivative dot mis‑aligned" ~count:!cnt)
    else None
  in
  { id = "SCRIPT-015"; run; languages = [] }

(* SCRIPT-016: Prime on Greek letter typed '' not ^\prime — e.g. \alpha''
   instead of \alpha^{\prime\prime} *)
let l1_script_016_rule : rule =
  let greeks =
    [
      "\\alpha";
      "\\beta";
      "\\gamma";
      "\\delta";
      "\\epsilon";
      "\\zeta";
      "\\eta";
      "\\theta";
      "\\iota";
      "\\kappa";
      "\\lambda";
      "\\mu";
      "\\nu";
      "\\xi";
      "\\pi";
      "\\rho";
      "\\sigma";
      "\\tau";
      "\\upsilon";
      "\\phi";
      "\\chi";
      "\\psi";
      "\\omega";
      "\\Gamma";
      "\\Delta";
      "\\Theta";
      "\\Lambda";
      "\\Xi";
      "\\Pi";
      "\\Sigma";
      "\\Upsilon";
      "\\Phi";
      "\\Psi";
      "\\Omega";
      "\\varepsilon";
      "\\vartheta";
      "\\varpi";
      "\\varrho";
      "\\varsigma";
      "\\varphi";
    ]
  in
  (* Fix edits: for each `\greek''` occurrence INSIDE math, replace the two
     ASCII single-quote bytes with `^{\prime\prime}` (proper double-prime
     superscript). Math-mode-only positive filter via [find_math_ranges] +
     [is_in_math_range] (the rule fires inside math, so math is NOT exempt).

     Count is preserved byte-identically: the diagnostic [cnt] below still uses
     the original [extract_math_segments] + [count_substring] logic untouched;
     the fix is computed separately and only narrows which occurrences receive
     an edit. An occurrence FOLLOWED by a third `'` (i.e. `\greek'''`, a
     triple-prime owned by SCRIPT-012/022) is withheld from the fix — editing
     just its first two primes would leave a stray `'`. SCRIPT-019 (also
     diagnose-only) detects the bare `''` and skips triple+ for the same reason;
     both converge on `^{\prime\prime}` when they fix. *)
  let mk_fix_edits s =
    let len = String.length s in
    let math = find_math_ranges s in
    let inside off = is_in_math_range math off in
    List.concat_map
      (fun g ->
        let needle = g ^ "''" in
        let glen = String.length g in
        Validators_l0_typo.find_all_non_overlapping s needle
        |> List.filter (fun off ->
               inside off
               (* withhold triple+ primes: next byte after the pair is not
                  `'` *)
               && not (off + glen + 2 < len && s.[off + glen + 2] = '\''))
        |> List.map (fun off ->
               (* replace the two `''` bytes at [off+glen .. off+glen+2) *)
               Cst_edit.replace ~start_offset:(off + glen)
                 ~end_offset:(off + glen + 2)
                 "^{\\prime\\prime}"))
      greeks
  in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        List.iter
          (fun g ->
            let pat = g ^ "''" in
            cnt := !cnt + count_substring seg pat)
          greeks)
      math_segs;
    if !cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"SCRIPT-016" ~severity:Info
             ~message:{|Prime on Greek letter typed '' not ^\prime|} ~count:!cnt)
      else
        Some
          (mk_result_with_fix_vcu_exempt ~src:s ~id:"SCRIPT-016" ~severity:Info
             ~message:{|Prime on Greek letter typed '' not ^\prime|} ~count:!cnt
             ~fix)
    else None
  in
  { id = "SCRIPT-016"; run; languages = [] }

(* SCRIPT-017: Inconsistent order of sub/superscripts — detects when some atoms
   use x_a^b and others use x^b_a in the same document *)
let l1_script_017_rule : rule =
  let re_sub_sup =
    Re_compat.regexp {|_\({[^}]*}\|[A-Za-z0-9]\)\^\({[^}]*}\|[A-Za-z0-9]\)|}
  in
  let re_sup_sub =
    Re_compat.regexp {|\^\({[^}]*}\|[A-Za-z0-9]\)_\({[^}]*}\|[A-Za-z0-9]\)|}
  in
  (* Bucket-C candidates: normalise the sub-BEFORE-super occurrences (`_X^Y`) to
     the canonical super-BEFORE-sub order (`^Y_X`). This is the SAME direction
     as the shipped SCRIPT-021 producer (`_{b}^{c}` -> `^{c}_{b}`), so the two
     rules AGREE; SCRIPT-021 auto-fixes the fully-braced subset while SCRIPT-017
     offers a reviewable candidate over both braced and single-char operands.
     The diagnostic count below is untouched. *)
  let match_brace s open_idx =
    let n = String.length s in
    let depth = ref 0 and i = ref open_idx and res = ref None in
    while !res = None && !i < n do
      let c = s.[!i] in
      let escaped = !i > 0 && s.[!i - 1] = '\\' in
      (if not escaped then
         match c with
         | '{' -> incr depth
         | '}' ->
             decr depth;
             if !depth = 0 then res := Some !i
         | _ -> ());
      incr i
    done;
    !res
  in
  (* Parse the operand starting at [i]: a `{...}` group (nesting-aware) or a
     single alnum char. Returns (source_substring, end_index_exclusive). *)
  let operand s i =
    let n = String.length s in
    if i >= n then None
    else if s.[i] = '{' then
      match match_brace s i with
      | None -> None
      | Some c -> Some (String.sub s i (c - i + 1), c + 1)
    else
      let ch = s.[i] in
      if
        (ch >= 'A' && ch <= 'Z')
        || (ch >= 'a' && ch <= 'z')
        || (ch >= '0' && ch <= '9')
      then Some (String.sub s i 1, i + 1)
      else None
  in
  let mk_candidates s =
    let ranges = find_math_ranges s in
    let n = String.length s in
    Validators_l0_typo.find_all_non_overlapping s "_"
    |> List.filter_map (fun off ->
           if
             (not (is_in_math_range ranges off))
             || (off > 0 && s.[off - 1] = '\\')
           then None
           else
             match operand s (off + 1) with
             | None -> None
             | Some (sub_src, j) -> (
                 if j >= n || s.[j] <> '^' then None
                 else
                   match operand s (j + 1) with
                   | None -> None
                   | Some (sup_src, k) ->
                       Some
                         {
                           c_edits =
                             [
                               Cst_edit.replace ~start_offset:off ~end_offset:k
                                 (Printf.sprintf "^%s_%s" sup_src sub_src);
                             ];
                           c_label =
                             "Normalise sub/superscript order to canonical \
                              ^…_… (matches SCRIPT-021)";
                         }))
    |> candidates_drop_vcu_exempt s
  in
  let run s =
    let math_segs = extract_math_segments s in
    let sub_sup_count = ref 0 in
    let sup_sub_count = ref 0 in
    List.iter
      (fun seg ->
        sub_sup_count := !sub_sup_count + count_re_matches re_sub_sup seg;
        sup_sub_count := !sup_sub_count + count_re_matches re_sup_sub seg)
      math_segs;
    (* Fire only if both orderings are used *)
    if !sub_sup_count > 0 && !sup_sub_count > 0 then
      let count = min !sub_sup_count !sup_sub_count in
      let candidates = mk_candidates s in
      if candidates = [] then
        Some
          (mk_result ~id:"SCRIPT-017" ~severity:Info
             ~message:"Inconsistent order of sub/superscripts" ~count)
      else
        Some
          (mk_result_with_candidates ~id:"SCRIPT-017" ~severity:Info
             ~message:"Inconsistent order of sub/superscripts" ~count
             ~candidates)
    else None
  in
  { id = "SCRIPT-017"; run; languages = [] }

(* SCRIPT-018: Degree symbol in superscript without braces — e.g. ^\circ without
   braces: should be ^{\circ}.

   Fix producer (v27.1.21): brace each unbraced `^\circ` (6 bytes) into
   `^{\circ}` (8 bytes) inside math. Render-identical (a superscript group of a
   single macro renders the same braced or not). The fix is emitted only when
   the byte after `\circ` is NOT an ASCII letter, so `^\circledcirc` (a longer
   macro of which `\circ` is a prefix) is never corrupted; the diagnostic count
   is unchanged (still tallies every literal `^\circ`). Idempotent: `^{\circ}`
   contains no `^\circ` substring. vcu-exempt (a `$…$` written inside
   verbatim/comment is not rewritten). *)
let l1_script_018_rule : rule =
  let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let mk_fix_edits s =
    let ranges = find_math_ranges s in
    let n = String.length s in
    let needle = "^\\circ" in
    let nlen = String.length needle in
    List.filter_map
      (fun off ->
        let after = off + nlen in
        if
          is_in_math_range ranges off
          && (after >= n || not (is_letter s.[after]))
        then
          Some
            (Cst_edit.replace ~start_offset:off ~end_offset:after "^{\\circ}")
        else None)
      (Validators_l0_typo.find_all_non_overlapping s needle)
  in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        (* Match ^\\circ not preceded by ^{ *)
        let n = String.length seg in
        let target = "^\\circ" in
        let tlen = String.length target in
        let i = ref 0 in
        while !i + tlen <= n do
          if String.sub seg !i tlen = target then (
            (* Check it's not ^{\circ} *)
            if !i + 1 < n && seg.[!i + 1] <> '{' then incr cnt;
            i := !i + tlen)
          else incr i
        done)
      math_segs;
    if !cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"SCRIPT-018" ~severity:Warning
             ~message:"Degree symbol in superscript without braces" ~count:!cnt)
      else
        Some
          (mk_result_with_fix_vcu_exempt ~src:s ~id:"SCRIPT-018"
             ~severity:Warning
             ~message:"Degree symbol in superscript without braces" ~count:!cnt
             ~fix)
    else None
  in
  { id = "SCRIPT-018"; run; languages = [] }

(* SCRIPT-019: Double prime '' instead of ^{\prime\prime} *)
let l1_script_019_rule : rule =
  (* Fix edits (catalog token [replace_with_prime]): each bare double-prime `''`
     INSIDE math is rewritten to the proper superscript `^{\prime\prime}`. Only
     a prime-run of EXACTLY length two is rewritten — the same restriction the
     diagnostic [cnt] below applies (a triple+ run is owned by SCRIPT-012/022
     and is skipped wholesale). Math membership is the positive filter
     ([find_math_ranges] + [is_in_math_range], so math is NOT exempt here); the
     fix is additionally withheld inside verbatim / line-comment / url spans
     ([find_verbatim_comment_url_ranges] — the manual vcu-exempt for a
     math-targeting fix) so a literal `''` in a code listing or `%`-comment is
     never touched.

     Count is preserved byte-identically: the loop below still scans
     [extract_math_segments] unchanged; the fix is computed separately and only
     narrows which counted occurrences receive an edit. An edit here is
     byte-identical to SCRIPT-016's for a `\greek''` occurrence (same range,
     same replacement), so [Cst_edit.dedup_identical] collapses the pair under
     --apply-fixes. Idempotent: the output `^{\prime\prime}` contains no `'`, so
     the rule cannot re-fire on it. *)
  let mk_fix_edits s =
    let len = String.length s in
    let math = find_math_ranges s in
    let vcu = find_verbatim_comment_url_ranges s in
    let inside off = is_in_math_range math off in
    let in_vcu off = is_in_math_range vcu off in
    Validators_l0_typo.find_all_non_overlapping s "''"
    |> List.filter (fun off ->
           inside off
           && (not (in_vcu off))
           (* prime-run of EXACTLY two: must be the run start (no `'` before)
              and not followed by a third `'` *)
           && (off = 0 || s.[off - 1] <> '\'')
           && not (off + 2 < len && s.[off + 2] = '\''))
    |> List.map (fun off ->
           Cst_edit.replace ~start_offset:off ~end_offset:(off + 2)
             "^{\\prime\\prime}")
  in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        let n = String.length seg in
        let i = ref 0 in
        while !i + 1 < n do
          if seg.[!i] = '\'' && seg.[!i + 1] = '\'' then
            if
              (* Skip triple+ primes — those are handled by SCRIPT-012/022 *)
              !i + 2 < n && seg.[!i + 2] = '\''
            then
              (* skip the run of primes *)
              while !i < n && seg.[!i] = '\'' do
                incr i
              done
            else (
              incr cnt;
              i := !i + 2)
          else incr i
        done)
      math_segs;
    if !cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"SCRIPT-019" ~severity:Info
             ~message:{|Double prime '' instead of ^{\prime\prime}|} ~count:!cnt)
      else
        Some
          (mk_result_with_fix ~id:"SCRIPT-019" ~severity:Info
             ~message:{|Double prime '' instead of ^{\prime\prime}|} ~count:!cnt
             ~fix)
    else None
  in
  { id = "SCRIPT-019"; run; languages = [] }

(* SCRIPT-020: Subscript text italic instead of \mathrm — e.g. $T_{eff}$ where
   the subscript is a multi-char word rendered in italic by default, should use
   \mathrm{eff} *)
let l1_script_020_rule : rule =
  (* Reuses the same detection as SCRIPT-007 but focuses specifically on
     subscripts that are abbreviation-like 2-3 char lowercase words *)
  let re = Re_compat.regexp {|_{\([a-z][a-z]+\)}|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        let i = ref 0 in
        try
          while true do
            let _mr, pos = Re_compat.search_forward re seg !i in
            let matched = Re_compat.matched_group _mr 1 seg in
            let next_i = Re_compat.match_end _mr in
            (* Exclude single-letter and known math operators *)
            let is_operator =
              List.mem matched
                [
                  "min";
                  "max";
                  "lim";
                  "inf";
                  "sup";
                  "det";
                  "dim";
                  "ker";
                  "log";
                  "exp";
                  "sin";
                  "cos";
                  "tan";
                  "arg";
                  "deg";
                  "gcd";
                  "hom";
                  "mod";
                ]
            in
            (if (not is_operator) && String.length matched >= 2 then
               (* Check not already wrapped in \mathrm or \text *)
               let prefix_start = max 0 (pos - 9) in
               let prefix =
                 String.sub seg prefix_start (pos - prefix_start + 2)
               in
               if
                 count_substring prefix "\\mathrm{" = 0
                 && count_substring prefix "\\text{" = 0
               then incr cnt);
            i := next_i
          done
        with Not_found -> ())
      math_segs;
    if !cnt > 0 then
      (* Bucket-C candidate: wrap a multi-letter (non-operator) subscript word
         in `\mathrm{…}`, `_{eff}` -> `_{\mathrm{eff}}`. This corrects the
         italic product-looking rendering to upright text — the intended
         review-gated change — bracing EXACTLY the matched word (nothing else
         absorbed). Re-scans the ORIGINAL source with the same operator /
         already-wrapped guards as the count; math gated, vcu-exempt. *)
      let operators =
        [
          "min";
          "max";
          "lim";
          "inf";
          "sup";
          "det";
          "dim";
          "ker";
          "log";
          "exp";
          "sin";
          "cos";
          "tan";
          "arg";
          "deg";
          "gcd";
          "hom";
          "mod";
        ]
      in
      let ranges = find_math_ranges s in
      let rec collect i acc =
        match
          try Some (Re_compat.search_forward re s i) with Not_found -> None
        with
        | None -> List.rev acc
        | Some (mr, _) ->
            let b = Re_compat.match_beginning mr in
            let e = Re_compat.match_end mr in
            let word = Re_compat.matched_group mr 1 s in
            let already_wrapped =
              let ps = max 0 (b - 9) in
              let pre = String.sub s ps (b - ps + 2) in
              count_substring pre "\\mathrm{" > 0
              || count_substring pre "\\text{" > 0
            in
            let acc =
              if
                is_in_math_range ranges b
                && (not (List.mem word operators))
                && String.length word >= 2
                && not already_wrapped
              then
                {
                  c_edits =
                    [
                      (* word span inside `_{ … }` is [b+2, e-1). *)
                      Cst_edit.make ~start_offset:(b + 2) ~end_offset:(e - 1)
                        ~replacement:("\\mathrm{" ^ word ^ "}");
                    ];
                  c_label =
                    "Wrap the subscript word in \\mathrm (\\mathrm{eff})";
                }
                :: acc
              else acc
            in
            collect e acc
      in
      let candidates = candidates_drop_vcu_exempt s (collect 0 []) in
      if candidates = [] then
        Some
          (mk_result ~id:"SCRIPT-020" ~severity:Info
             ~message:{|Subscript text italic instead of \mathrm|} ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"SCRIPT-020" ~severity:Info
             ~message:{|Subscript text italic instead of \mathrm|} ~count:!cnt
             ~candidates)
    else None
  in
  { id = "SCRIPT-020"; run; languages = [] }

(* SCRIPT-021: Sub-sup order not canonical — a_{b}^{c} vs a^{c}_{b} — flag when
   a_{...}^{...} is used (canonical is a^{...}_{...} per convention).

   Fix producer (v27.1.21): reorder a CLEANLY-BRACED `_{B}^{C}` into `^{C}_{B}`
   inside math. Render-identical (TeX places sub/super scripts on the same
   nucleus regardless of source order). Only the fully-braced form is rewritten:
   both groups are located by brace-matching (nesting- and `\{`-escape-aware);
   the single-char alternative the DIAGNOSTIC also counts (`_b^c`) is left
   untouched (count is preserved, fix is a strict subset). Idempotent: after the
   swap the `_{…}` group no longer directly precedes a `^{`. vcu-exempt. *)
let l1_script_021_rule : rule =
  let re =
    Re_compat.regexp {|_\({[^}]*}\|[A-Za-z0-9]\)\^\({[^}]*}\|[A-Za-z0-9]\)|}
  in
  (* Index of the `}` matching the `{` at [open_idx], honouring nesting and
     backslash-escaped braces; None if unbalanced to EOF. *)
  let match_brace s open_idx =
    let n = String.length s in
    let depth = ref 0 in
    let i = ref open_idx in
    let res = ref None in
    while !res = None && !i < n do
      let c = s.[!i] in
      let escaped = !i > 0 && s.[!i - 1] = '\\' in
      (if not escaped then
         match c with
         | '{' -> incr depth
         | '}' ->
             decr depth;
             if !depth = 0 then res := Some !i
         | _ -> ());
      incr i
    done;
    !res
  in
  let mk_fix_edits s =
    let ranges = find_math_ranges s in
    let n = String.length s in
    List.filter_map
      (fun off ->
        (* off = index of `_`; require `_{`, then a matched group, then `^{`,
           then a second matched group. *)
        if
          (not (is_in_math_range ranges off))
          || off + 1 >= n
          || s.[off + 1] <> '{'
        then None
        else
          match match_brace s (off + 1) with
          | None -> None
          | Some c1 -> (
              if c1 + 2 >= n || s.[c1 + 1] <> '^' || s.[c1 + 2] <> '{' then None
              else
                match match_brace s (c1 + 2) with
                | None -> None
                | Some c2 ->
                    let b = String.sub s (off + 2) (c1 - (off + 2)) in
                    let c = String.sub s (c1 + 3) (c2 - (c1 + 3)) in
                    Some
                      (Cst_edit.replace ~start_offset:off ~end_offset:(c2 + 1)
                         (Printf.sprintf "^{%s}_{%s}" c b))))
      (Validators_l0_typo.find_all_non_overlapping s "_{")
  in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter (fun seg -> cnt := !cnt + count_re_matches re seg) math_segs;
    if !cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"SCRIPT-021" ~severity:Warning
             ~message:"Sub‑sup order not canonical (a_{b}^{c} vs a^{c}_{b})"
             ~count:!cnt)
      else
        Some
          (mk_result_with_fix_vcu_exempt ~src:s ~id:"SCRIPT-021"
             ~severity:Warning
             ~message:"Sub‑sup order not canonical (a_{b}^{c} vs a^{c}_{b})"
             ~count:!cnt ~fix)
    else None
  in
  { id = "SCRIPT-021"; run; languages = [] }

(* SCRIPT-022: Superscript prime stacked > 3 — prefer ^{(n)} — similar to
   SCRIPT-012 but specifically for ^{'''...} notation *)
let l1_script_022_rule : rule =
  let re = Re_compat.regexp {|\^{''''|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter (fun seg -> cnt := !cnt + count_re_matches re seg) math_segs;
    if !cnt > 0 then (
      (* Bucket-C CANDIDATE (v27.1.48): `^{''''…}` stacks >3 primes inside an
         explicit superscript group; the determinate replacement is
         derivative-order `^{(n)}` where n = number of primes. We scan the
         ORIGINAL source for `^{` followed by a run of >3 primes then `}`, gate
         to a math range, and replace the whole `^{'''…}` span. Count above is
         UNCHANGED. vcu-exempt drops protected matches. *)
      let math_ranges = find_math_ranges s in
      let slen = String.length s in
      let cands = ref [] in
      let i = ref 0 in
      while !i + 1 < slen do
        if s.[!i] = '^' && s.[!i + 1] = '{' && is_in_math_range math_ranges !i
        then (
          let k = ref (!i + 2) in
          while !k < slen && s.[!k] = '\'' do
            incr k
          done;
          let nprime = !k - (!i + 2) in
          if nprime > 3 && !k < slen && s.[!k] = '}' then (
            cands :=
              {
                c_edits =
                  [
                    Cst_edit.replace ~start_offset:!i ~end_offset:(!k + 1)
                      (Printf.sprintf "^{(%d)}" nprime);
                  ];
                c_label =
                  "Use derivative-order ^{(n)} for a stacked prime group";
              }
              :: !cands;
            i := !k + 1)
          else i := !i + 2)
        else incr i
      done;
      let candidates = candidates_drop_vcu_exempt s (List.rev !cands) in
      if candidates = [] then
        Some
          (mk_result ~id:"SCRIPT-022" ~severity:Info
             ~message:"Superscript prime stacked > 3 – prefer ^{(n)}"
             ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"SCRIPT-022" ~severity:Info
             ~message:"Superscript prime stacked > 3 – prefer ^{(n)}"
             ~count:!cnt ~candidates))
    else None
  in
  { id = "SCRIPT-022"; run; languages = [] }

(* ═══════════════════════════════════════════════════════════════════════ REF
   validators: cross-referencing and label hygiene
   ═══════════════════════════════════════════════════════════════════════ *)

(* ── Bucket-C helpers for label/cite RENAME candidates (v27.1.48) ────────── A
   label/cite key rename is INTENT-dependent and may span other files, so it is
   surfaced as a Bucket-C candidate, never auto-applied. Because candidates
   never mutate the document mechanically, an IN-FILE multi-edit candidate that
   rewrites the `\label{old}` definition AND every in-file `\ref{old}` /
   `\eqref{old}` / `\pageref{old}` / `\cref{old}` / `\autoref{old}` is byte-safe
   (the author reviews before applying). If the sanitised key is empty or
   collides with an existing DISTINCT label, we degrade to a LABEL-ONLY
   candidate (empty edits) that merely names the suggested rename. *)

(* [ref_label_ranges s] — absolute (inner_start, inner_end, key) of every
   `\label{...}` in [s] (inner = the bytes between the braces). *)
let ref_label_ranges (s : string) : (int * int * string) list =
  let re = Re_compat.regexp {|\\label{\([^}]*\)}|} in
  let out = ref [] in
  let i = ref 0 in
  (try
     while true do
       let mr, _ = Re_compat.search_forward re s !i in
       let g_start = Re_compat.group_beginning mr 1 in
       let g_end = Re_compat.group_end mr 1 in
       out := (g_start, g_end, String.sub s g_start (g_end - g_start)) :: !out;
       i := Re_compat.match_end mr
     done
   with Not_found -> ());
  List.rev !out

(* [ref_key_ref_ranges s key] — absolute (inner_start, inner_end) of every
   reference command argument in [s] that equals [key], across the common
   referencing commands. Used to rewrite in-file references alongside the
   `\label` definition. *)
let ref_key_ref_ranges (s : string) (key : string) : (int * int) list =
  let cmds = [ "ref"; "eqref"; "pageref"; "cref"; "Cref"; "autoref"; "vref" ] in
  let out = ref [] in
  List.iter
    (fun cmd ->
      let re = Re_compat.regexp ({|\\|} ^ cmd ^ {|{\([^}]*\)}|}) in
      let i = ref 0 in
      try
        while true do
          let mr, _ = Re_compat.search_forward re s !i in
          let g_start = Re_compat.group_beginning mr 1 in
          let g_end = Re_compat.group_end mr 1 in
          if String.sub s g_start (g_end - g_start) = key then
            out := (g_start, g_end) :: !out;
          i := Re_compat.match_end mr
        done
      with Not_found -> ())
    cmds;
  !out

(* [ref_rename_candidate s ~label ~inner_start ~inner_end ~new_key ~all_keys]
   builds a Bucket-C candidate that renames the `\label` at
   [inner_start,inner_end) to [new_key] and rewrites every in-file reference to
   the old key. Degrades to a LABEL-ONLY candidate (empty edits) when the new
   key is empty, unchanged, or collides with a DISTINCT existing label. *)
let ref_rename_candidate (s : string) ~(label : string) ~(inner_start : int)
    ~(inner_end : int) ~(new_key : string) ~(all_keys : string list) :
    candidate_fix =
  let old_key = String.sub s inner_start (inner_end - inner_start) in
  let collides =
    new_key <> old_key && List.exists (fun k -> k = new_key) all_keys
  in
  if new_key = "" || new_key = old_key || collides then
    { c_edits = []; c_label = label }
  else
    let def_edit =
      Cst_edit.replace ~start_offset:inner_start ~end_offset:inner_end new_key
    in
    let ref_edits =
      List.map
        (fun (a, b) -> Cst_edit.replace ~start_offset:a ~end_offset:b new_key)
        (ref_key_ref_ranges s old_key)
    in
    (* def + refs, sorted by start offset so the edit set is non-overlapping and
       ordered (references never overlap the definition span). *)
    let edits =
      List.sort
        (fun (a : Cst_edit.t) b ->
          compare a.Cst_edit.start_offset b.Cst_edit.start_offset)
        (def_edit :: ref_edits)
    in
    { c_edits = edits; c_label = label }

(* REF-001: Undefined \ref/\eqref label after expansion Uses
   Semantic_state.get_state() if available, falls back to regex. *)
let l1_ref_001_rule : rule =
  let run s =
    let cnt =
      match Semantic_state.get_state () with
      | Some st -> List.length st.Semantic_state.undefined_refs
      | None ->
          (* Fallback: regex-based *)
          let labels = extract_labels s in
          let refs = extract_refs s in
          let c = ref 0 in
          List.iter (fun r -> if not (List.mem r labels) then incr c) refs;
          !c
    in
    if cnt > 0 then
      Some
        (mk_result ~id:"REF-001" ~severity:Error
           ~message:{|Undefined \ref / \eqref label after expansion|} ~count:cnt)
    else None
  in
  { id = "REF-001"; run; languages = [] }

(* REF-002: Duplicate label name Uses Semantic_state.get_state() if available,
   falls back to regex. *)
let l1_ref_002_rule : rule =
  let run s =
    let cnt =
      match Semantic_state.get_state () with
      | Some st ->
          (* Count extra occurrences: for each dup key, count how many times it
             appears beyond the first *)
          let label_keys =
            List.map
              (fun (l : Semantic_state.label_entry) -> l.Semantic_state.key)
              st.Semantic_state.labels
          in
          List.fold_left
            (fun acc dup_key ->
              let total =
                List.length (List.filter (fun k -> k = dup_key) label_keys)
              in
              acc + total - 1)
            0 st.Semantic_state.duplicate_labels
      | None ->
          let labels = extract_labels s in
          let seen = Hashtbl.create 16 in
          let c = ref 0 in
          List.iter
            (fun lbl ->
              if Hashtbl.mem seen lbl then incr c else Hashtbl.add seen lbl true)
            labels;
          !c
    in
    if cnt > 0 then (
      (* Bucket-C CANDIDATE (v27.1.48): a duplicate \label has NO single
         determinate new name (each duplicate must be disambiguated uniquely by
         the author), so we surface a LABEL-ONLY candidate per duplicated key
         naming the collision. The diagnostic [cnt] above is untouched. The
         label offset is that of a duplicated \label occurrence; a duplicate
         wholly inside a protected region is dropped by candidates_drop_exempt
         (empty-edit label-only candidates are retained otherwise). *)
      let labels_with_off = ref_label_ranges s in
      let seen = Hashtbl.create 16 in
      let dups = Hashtbl.create 16 in
      List.iter
        (fun (_a, _b, key) ->
          if Hashtbl.mem seen key then Hashtbl.replace dups key true
          else Hashtbl.add seen key true)
        labels_with_off;
      (* One candidate per duplicated occurrence beyond the first, anchored at
         the occurrence offset so exempt-dropping is per-site. *)
      let seen2 = Hashtbl.create 16 in
      let cands =
        List.filter_map
          (fun (a, _b, key) ->
            if Hashtbl.mem dups key then
              if Hashtbl.mem seen2 key then
                Some
                  {
                    c_edits = [ Cst_edit.insert ~at:a "" ];
                    c_label =
                      Printf.sprintf "Rename one of the duplicate labels %S" key;
                  }
              else (
                Hashtbl.add seen2 key true;
                None)
            else None)
          labels_with_off
      in
      let candidates = candidates_drop_exempt s cands in
      if candidates = [] then
        Some
          (mk_result ~id:"REF-002" ~severity:Error
             ~message:"Duplicate label name" ~count:cnt)
      else
        Some
          (mk_result_with_candidates ~id:"REF-002" ~severity:Error
             ~message:"Duplicate label name" ~count:cnt ~candidates))
    else None
  in
  { id = "REF-002"; run; languages = [] }

(* REF-003: Label contains spaces *)
let l1_ref_003_rule : rule =
  let run s =
    let labels = extract_labels s in
    let cnt = ref 0 in
    List.iter (fun lbl -> if String.contains lbl ' ' then incr cnt) labels;
    if !cnt > 0 then
      (* Bucket-C CANDIDATE (v27.1.48): a label with spaces has a determinate
         canonical form — replace each space with a hyphen. We emit an IN-FILE
         rename candidate rewriting the \label definition AND every in-file
         reference to the old key (byte-safe: candidates never auto-apply). If
         the sanitised key collides with an existing distinct label the helper
         degrades to a label-only candidate. Count above is UNCHANGED. *)
      let all_keys = List.map (fun (_, _, k) -> k) (ref_label_ranges s) in
      let sanitize k = String.map (fun c -> if c = ' ' then '-' else c) k in
      let cands =
        List.filter_map
          (fun (a, b, key) ->
            if String.contains key ' ' then
              Some
                (ref_rename_candidate s
                   ~label:"Replace spaces in the label with hyphens"
                   ~inner_start:a ~inner_end:b ~new_key:(sanitize key) ~all_keys)
            else None)
          (ref_label_ranges s)
      in
      let candidates = candidates_drop_exempt s cands in
      if candidates = [] then
        Some
          (mk_result ~id:"REF-003" ~severity:Warning
             ~message:"Label contains spaces" ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"REF-003" ~severity:Warning
             ~message:"Label contains spaces" ~count:!cnt ~candidates)
    else None
  in
  { id = "REF-003"; run; languages = [] }

(* REF-004: Label contains uppercase letters *)
let l1_ref_004_rule : rule =
  let has_upper s =
    let n = String.length s in
    let rec loop i =
      if i >= n then false
      else if s.[i] >= 'A' && s.[i] <= 'Z' then true
      else loop (i + 1)
    in
    loop 0
  in
  let run s =
    let labels = extract_labels s in
    let cnt = ref 0 in
    List.iter (fun lbl -> if has_upper lbl then incr cnt) labels;
    if !cnt > 0 then
      (* Bucket-C CANDIDATE (v27.1.48): the determinate canonical form of a
         label with uppercase letters is its lowercase form. We emit an IN-FILE
         rename candidate (definition + all in-file references). Collisions
         degrade to label-only. Count above is UNCHANGED. *)
      let all_keys = List.map (fun (_, _, k) -> k) (ref_label_ranges s) in
      let cands =
        List.filter_map
          (fun (a, b, key) ->
            if has_upper key then
              Some
                (ref_rename_candidate s ~label:"Lowercase the label"
                   ~inner_start:a ~inner_end:b
                   ~new_key:(String.lowercase_ascii key)
                   ~all_keys)
            else None)
          (ref_label_ranges s)
      in
      let candidates = candidates_drop_exempt s cands in
      if candidates = [] then
        Some
          (mk_result ~id:"REF-004" ~severity:Info
             ~message:"Label contains uppercase letters" ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"REF-004" ~severity:Info
             ~message:"Label contains uppercase letters" ~count:!cnt ~candidates)
    else None
  in
  { id = "REF-004"; run; languages = [] }

(* REF-005: Label not prefixed with fig:/tab:/eq:/sec: *)
let l1_ref_005_rule : rule =
  let prefixes =
    [
      "fig:";
      "tab:";
      "eq:";
      "sec:";
      "ch:";
      "app:";
      "lst:";
      "thm:";
      "lem:";
      "def:";
      "prop:";
      "cor:";
      "rem:";
      "ex:";
      "alg:";
    ]
  in
  let has_prefix lbl =
    List.exists
      (fun p ->
        let plen = String.length p in
        String.length lbl >= plen && String.sub lbl 0 plen = p)
      prefixes
  in
  let run s =
    let labels = extract_labels s in
    let cnt = ref 0 in
    List.iter (fun lbl -> if not (has_prefix lbl) then incr cnt) labels;
    if !cnt > 0 then
      (* Bucket-C CANDIDATE (v27.1.48): which type prefix (fig:/tab:/eq:/sec:…)
         a bare label needs depends on WHAT it labels, so there is no single
         determinate rewrite. We emit a LABEL-ONLY candidate per offending label
         — a zero-width insert at the label's inner start (byte-identical if
         applied) that merely names the suggested change and lets
         candidates_drop_exempt gate it per-site. Count above is UNCHANGED. *)
      let cands =
        List.filter_map
          (fun (a, _b, key) ->
            if not (has_prefix key) then
              Some
                {
                  c_edits = [ Cst_edit.insert ~at:a "" ];
                  c_label =
                    "Add a type prefix (fig:/tab:/eq:/sec:) to the label";
                }
            else None)
          (ref_label_ranges s)
      in
      let candidates = candidates_drop_exempt s cands in
      if candidates = [] then
        Some
          (mk_result ~id:"REF-005" ~severity:Info
             ~message:"Label not prefixed fig:/tab:/eq:/sec:" ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"REF-005" ~severity:Info
             ~message:"Label not prefixed fig:/tab:/eq:/sec:" ~count:!cnt
             ~candidates)
    else None
  in
  { id = "REF-005"; run; languages = [] }

(* REF-006: Page reference uses \ref not \pageref — detects "page \ref{...}" *)
let l1_ref_006_rule : rule =
  let re = Re_compat.regexp {|[Pp]age[ ~]*\\ref{|} in
  let run s =
    let cnt = count_re_matches re s in
    if cnt > 0 then (
      (* Bucket-C CANDIDATE fixes: replacing \ref with \pageref changes the
         rendered page number and depends on author intent, so we surface it for
         review rather than auto-applying. Each match ends at the `{` of
         `\ref{`; the 5-byte `\ref{` token occupies [match_end-5, match_end).
         Replace it with `\pageref{`, keeping the `{...}` argument. Candidates
         whose offset falls in a protected (verbatim/comment/url/math) region
         are dropped. *)
      let exempt = find_exempt_ranges s in
      let candidates = ref [] in
      let i = ref 0 in
      (try
         while true do
           let mr, _ = Re_compat.search_forward re s !i in
           let mend = Re_compat.match_end mr in
           let ref_off = mend - 5 in
           if not (is_in_exempt_range exempt ref_off) then
             candidates :=
               {
                 c_edits =
                   [
                     Cst_edit.make ~start_offset:ref_off ~end_offset:mend
                       ~replacement:{|\pageref{|};
                   ];
                 c_label = {|Use \pageref (page number) instead of \ref|};
               }
               :: !candidates;
           i := mend
         done
       with Not_found -> ());
      let candidates = List.rev !candidates in
      if candidates = [] then
        Some
          (mk_result ~id:"REF-006" ~severity:Info
             ~message:{|Page reference uses \ref not \pageref|} ~count:cnt)
      else
        Some
          (mk_result_with_candidates ~id:"REF-006" ~severity:Info
             ~message:{|Page reference uses \ref not \pageref|} ~count:cnt
             ~candidates))
    else None
  in
  { id = "REF-006"; run; languages = [] }

(* REF-007: Cite key contains whitespace.

   What LaTeX actually does was MEASURED at the pinned pdfTeX
   3.141592653-2.6-1.40.29 (TeX Live 2026) on minimal documents compiled with
   the kernel's own \cite, with natbib, with the cite package and with biblatex.
   The kernel, natbib and biblatex all strip the LEADING whitespace of each
   comma-separated key, so \cite{a, b} and a key list broken across lines after
   its commas resolve both keys and produce no warning under any of the four. A
   key that still contains whitespace once its leading whitespace is dropped is
   a real defect: \cite{a b} leaves the citation `a b' undefined under all four,
   and a TRAILING space or line end, as in \cite{a ,b} or a key list whose last
   key is followed by a newline before the closing brace, leaves `a ' or `b '
   undefined under the kernel, natbib and biblatex (only the cite package strips
   it). None of these is a compile failure, since every case exits with status
   0.

   The severity is Warning, not the Error it used to be, because a key with
   whitespace is fragile rather than wrong. In the 297-package sweep of the real
   corpus every residual hit was compiled at the pinned pdflatex and none left a
   citation undefined: a key such as "Li and Wang2025" resolves because the
   document's own thebibliography declares \bibitem{Li and Wang2025} with the
   same spaces, and the one trailing-space hit loads the cite package, which
   strips the blank. Such a key still breaks the moment the bibliography moves
   to BibTeX or biblatex, and the sibling rule REF-003 reports a label with
   spaces at the same Warning severity.

   The previous implementation fired whenever the brace argument contained any
   space or tab, so the legal and very common \cite{a, b} was an Error finding
   on roughly half of all real papers. This scanner fires only when some key,
   after its leading whitespace is dropped, still contains whitespace. A comment
   inside the argument contributes nothing, because TeX discards it together
   with its line end and the next line's leading spaces. The command must look
   like a citation, meaning \cite followed by letters, an optional star, and
   optional bracketed arguments before the brace, and it must not be natbib's
   free-text \citetext, the \citestyle declaration, or one of the
   bibliography-formatting macros \citename, \citenamefont and \citeauthoryear,
   whose argument is an author name printed in a .bbl entry rather than a key. A
   \cite inside a comment, verbatim or url region is ignored. *)
let ref_007_is_ws c = c = ' ' || c = '\t' || c = '\n' || c = '\r'

(* [ref_007_arg_defective arg] is true iff some comma-separated key of [arg]
   still contains whitespace after its leading whitespace is dropped. *)
let ref_007_arg_defective (arg : string) : bool =
  let n = String.length arg in
  let at_key_start = ref true in
  let pending_ws = ref false in
  let bad = ref false in
  let i = ref 0 in
  while (not !bad) && !i < n do
    let c = arg.[!i] in
    if c = '%' && (!i = 0 || arg.[!i - 1] <> '\\') then (
      (* A comment eats the rest of its line, the line end, and the leading
         blanks of the next line. *)
      while !i < n && arg.[!i] <> '\n' do
        incr i
      done;
      incr i;
      while !i < n && (arg.[!i] = ' ' || arg.[!i] = '\t') do
        incr i
      done)
    else (
      if c = ',' then (
        if !pending_ws then bad := true;
        at_key_start := true;
        pending_ws := false)
      else if ref_007_is_ws c then (
        if not !at_key_start then pending_ws := true)
      else (
        if !pending_ws then bad := true;
        at_key_start := false);
      incr i)
  done;
  !bad || !pending_ws

(* [ref_007_defective_args s] lists, in source order, the brace-argument spans
   [(a, b)] of every citation command whose key list is defective. *)
let ref_007_defective_args (s : string) : (int * int) list =
  let n = String.length s in
  let vcu = find_verbatim_comment_url_ranges s in
  let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let out = ref [] in
  let p = ref 0 in
  (try
     while true do
       let q = String.index_from s !p '\\' in
       p := q + 1;
       if
         q + 5 <= n
         && s.[q + 1] = 'c'
         && s.[q + 2] = 'i'
         && s.[q + 3] = 't'
         && s.[q + 4] = 'e'
       then (
         let j = ref (q + 5) in
         while !j < n && is_letter s.[!j] do
           incr j
         done;
         let name = String.sub s (q + 5) (!j - q - 5) in
         if !j < n && s.[!j] = '*' then incr j;
         let ok =
           ref
             (not
                (List.mem name
                   [ "text"; "style"; "name"; "namefont"; "authoryear" ]))
         in
         let more = ref true in
         while !ok && !more do
           while !j < n && ref_007_is_ws s.[!j] do
             incr j
           done;
           if !j < n && s.[!j] = '[' then
             match String.index_from_opt s !j ']' with
             | Some k -> j := k + 1
             | None -> ok := false
           else more := false
         done;
         if !ok && !j < n && s.[!j] = '{' && not (is_in_math_range vcu q) then
           match String.index_from_opt s (!j + 1) '}' with
           | Some k ->
               let a = !j + 1 in
               if ref_007_arg_defective (String.sub s a (k - a)) then
                 out := (a, k) :: !out;
               p := k + 1
           | None -> ())
     done
   with Not_found | Invalid_argument _ -> ());
  List.rev !out

let l1_ref_007_rule : rule =
  let run s =
    let spans = ref_007_defective_args s in
    let cnt = List.length spans in
    if cnt > 0 then
      (* Bucket-C CANDIDATE (v27.1.48): the determinate canonical form strips
         every blank from inside the citation argument while keeping the commas
         that separate keys. Because that renames a key it is surfaced for
         review and never auto-applied. It rewrites exactly the argument span of
         the ORIGINAL source, and it is withheld when the argument holds a
         comment, since joining lines would then comment out the keys after it,
         or when the argument lies in a protected region. *)
      let exempt = find_exempt_ranges s in
      let candidates =
        List.filter_map
          (fun (a, b) ->
            let arg = String.sub s a (b - a) in
            let buf = Buffer.create (String.length arg) in
            String.iter
              (fun c -> if not (ref_007_is_ws c) then Buffer.add_char buf c)
              arg;
            let stripped = Buffer.contents buf in
            if
              is_in_exempt_range exempt a
              || String.contains arg '%'
              || stripped = arg
            then None
            else
              Some
                {
                  c_edits =
                    [ Cst_edit.replace ~start_offset:a ~end_offset:b stripped ];
                  c_label = "Strip whitespace from the cite key";
                })
          spans
      in
      if candidates = [] then
        Some
          (mk_result ~id:"REF-007" ~severity:Warning
             ~message:"Cite key contains whitespace" ~count:cnt)
      else
        Some
          (mk_result_with_candidates ~id:"REF-007" ~severity:Warning
             ~message:"Cite key contains whitespace" ~count:cnt ~candidates)
    else None
  in
  { id = "REF-007"; run; languages = [] }

(* REF-009: Reference appears before label definition (forward ref) Uses
   Semantic_state.get_state() if available, falls back to regex. *)
let l1_ref_009_rule : rule =
  let re_label = Re_compat.regexp {|\\label{[^}]*}|} in
  let re_ref = Re_compat.regexp {|\\eqref{[^}]*}\|\\ref{[^}]*}|} in
  let run s =
    let cnt =
      match Semantic_state.get_state () with
      | Some st -> List.length st.Semantic_state.forward_refs
      | None ->
          let n = String.length s in
          let label_positions = Hashtbl.create 16 in
          let i = ref 0 in
          (try
             while true do
               let _mr, pos = Re_compat.search_forward re_label s !i in
               let m = Re_compat.matched_string _mr s in
               let next = Re_compat.match_end _mr in
               let inner = String.sub m 7 (String.length m - 8) in
               if not (Hashtbl.mem label_positions inner) then
                 Hashtbl.add label_positions inner pos;
               i := next
             done
           with Not_found -> ());
          ignore n;
          let c = ref 0 in
          i := 0;
          (try
             while true do
               let _mr, pos = Re_compat.search_forward re_ref s !i in
               let m = Re_compat.matched_string _mr s in
               let next = Re_compat.match_end _mr in
               let brace_pos = String.index m '{' in
               let inner =
                 String.sub m (brace_pos + 1) (String.length m - brace_pos - 2)
               in
               (match Hashtbl.find_opt label_positions inner with
               | Some label_pos -> if pos < label_pos then incr c
               | None -> ());
               i := next
             done
           with Not_found -> ());
          !c
    in
    if cnt > 0 then
      Some
        (mk_result ~id:"REF-009" ~severity:Info
           ~message:"Reference appears before label definition (forward ref)"
           ~count:cnt)
    else None
  in
  { id = "REF-009"; run; languages = [] }

(* ═══════════════════════════════════════════════════════════════════════ CHEM
   validators: chemistry notation
   ═══════════════════════════════════════════════════════════════════════ *)

(* CHEM-001: Missing \ce{} wrapper for chemical formula — detects patterns like
   H_2O, CO_2, NaCl in math mode without \ce{} *)
let l1_chem_001_rule : rule =
  let re = Re_compat.regexp {|[A-Z][a-z]?_\({[0-9]+}\|[0-9]\)|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        if count_substring seg "\\ce{" = 0 then
          cnt := !cnt + count_re_matches re seg)
      math_segs;
    (* Bucket-C CANDIDATE (best-effort bounded): wrap the detected formula in
       \ce{...} (mhchem). The regex already locates the formula span [rs+pos,
       rs+mend) inside the math region, so we emit two INSERT edits — `\ce{` at
       the span start and `}` at the span end — which bracket exactly the
       matched formula. Applying still needs the author to add
       \usepackage{mhchem}, so this is a CANDIDATE and not an auto-applied fix.
       Located on absolute offsets via find_math_ranges; the target is math, so
       we filter with [candidates_drop_vcu_exempt] (verbatim/comment/url only,
       NOT the full exempt set which would drop every genuine in-math
       candidate). *)
    let candidates =
      let ranges = find_math_ranges s in
      let cands = ref [] in
      List.iter
        (fun (rs, re_end) ->
          let seg = String.sub s rs (re_end - rs) in
          if count_substring seg "\\ce{" = 0 then
            let i = ref 0 in
            try
              while true do
                let mr, pos = Re_compat.search_forward re seg !i in
                let mend = Re_compat.match_end mr in
                cands :=
                  {
                    c_edits =
                      [
                        Cst_edit.insert ~at:(rs + pos) "\\ce{";
                        Cst_edit.insert ~at:(rs + mend) "}";
                      ];
                    c_label = {|Wrap the chemical formula in \ce{} (mhchem)|};
                  }
                  :: !cands;
                i := mend
              done
            with Not_found -> ())
        ranges;
      candidates_drop_vcu_exempt s (List.rev !cands)
    in
    if !cnt > 0 then
      if candidates = [] then
        Some
          (mk_result ~id:"CHEM-001" ~severity:Warning
             ~message:{|Missing \ce{} wrapper for chemical formula|} ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"CHEM-001" ~severity:Warning
             ~message:{|Missing \ce{} wrapper for chemical formula|} ~count:!cnt
             ~candidates)
    else None
  in
  { id = "CHEM-001"; run; languages = [] }

(* CHEM-002: Oxidation-state superscript missing braces — e.g. Fe^2+ should be
   Fe^{2+} *)
let l1_chem_002_rule : rule =
  let re = Re_compat.regexp {|[A-Z][a-z]?\^[0-9][+-]|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter (fun seg -> cnt := !cnt + count_re_matches re seg) math_segs;
    if !cnt > 0 then
      (* Bucket-C candidate (mhchem-style): brace an oxidation-state charge so
         both digit and sign share the superscript, `Fe^2+` -> `Fe^{2+}`. The
         element-symbol-anchored pattern makes the intent unambiguous. Only the
         `^D S` tail (caret, digit, sign) is rewritten; the element is
         untouched. Offsets on ORIGINAL source, math gated, vcu-exempt. *)
      let ranges = find_math_ranges s in
      let rec collect i acc =
        match
          try Some (Re_compat.search_forward re s i) with Not_found -> None
        with
        | None -> List.rev acc
        | Some (mr, _) ->
            let b = Re_compat.match_beginning mr in
            let e = Re_compat.match_end mr in
            (* match ends `^` digit sign — the caret is at e-3. *)
            let caret = e - 3 in
            let inner = String.sub s (caret + 1) 2 in
            let acc =
              if is_in_math_range ranges b then
                {
                  c_edits =
                    [
                      Cst_edit.make ~start_offset:caret ~end_offset:e
                        ~replacement:("^{" ^ inner ^ "}");
                    ];
                  c_label =
                    "Brace the oxidation-state charge (Fe^2+ -> Fe^{2+})";
                }
                :: acc
              else acc
            in
            collect e acc
      in
      let candidates = candidates_drop_vcu_exempt s (collect 0 []) in
      if candidates = [] then
        Some
          (mk_result ~id:"CHEM-002" ~severity:Warning
             ~message:"Oxidation‑state superscript missing braces" ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"CHEM-002" ~severity:Warning
             ~message:"Oxidation‑state superscript missing braces" ~count:!cnt
             ~candidates)
    else None
  in
  { id = "CHEM-002"; run; languages = [] }

(* CHEM-003: Isotope mass number subscripted not superscripted — e.g. _14C
   should be ^{14}C *)
let l1_chem_003_rule : rule =
  let re = Re_compat.regexp {|_\({[0-9]+}\|[0-9]+\)[A-Z]|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        if count_substring seg "\\ce{" = 0 then
          cnt := !cnt + count_re_matches re seg)
      math_segs;
    if !cnt > 0 then
      (* Bucket-C candidate (mhchem-style): promote an isotope mass number from
         subscript to superscript, `_{14}C` / `_14C` -> `^{14}C`. Only the
         `_`/`_NN` prefix is rewritten; the following element letter is kept.
         Skipped inside a `\ce{…}` group (mhchem handles isotopes there), mirror
         of the diagnostic's `\ce{` guard. Offsets on ORIGINAL source, math
         gated, vcu-exempt. *)
      let n = String.length s in
      let ranges = find_math_ranges s in
      let in_ce off =
        List.exists
          (fun (a, b') ->
            off >= a
            && off < b'
            && count_substring (String.sub s a (b' - a)) "\\ce{" > 0)
          ranges
      in
      let rec collect i acc =
        match
          try Some (Re_compat.search_forward re s i) with Not_found -> None
        with
        | None -> List.rev acc
        | Some (mr, _) ->
            let b = Re_compat.match_beginning mr in
            let e = Re_compat.match_end mr in
            let acc =
              if is_in_math_range ranges b && not (in_ce b) then
                let edit =
                  if b + 1 < n && s.[b + 1] = '{' then
                    (* braced `_{14}C`: flip only the `_` to `^`. *)
                    Cst_edit.make ~start_offset:b ~end_offset:(b + 1)
                      ~replacement:"^"
                  else
                    (* unbraced `_14C`: `_` + digits [b+1, e-1) -> `^{14}`. *)
                    let digits = String.sub s (b + 1) (e - 1 - (b + 1)) in
                    Cst_edit.make ~start_offset:b ~end_offset:(e - 1)
                      ~replacement:("^{" ^ digits ^ "}")
                in
                {
                  c_edits = [ edit ];
                  c_label =
                    "Superscript the isotope mass number (_14C -> ^{14}C)";
                }
                :: acc
              else acc
            in
            collect e acc
      in
      let candidates = candidates_drop_vcu_exempt s (collect 0 []) in
      if candidates = [] then
        Some
          (mk_result ~id:"CHEM-003" ~severity:Warning
             ~message:"Isotope mass number subscripted, not superscripted"
             ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"CHEM-003" ~severity:Warning
             ~message:"Isotope mass number subscripted, not superscripted"
             ~count:!cnt ~candidates)
    else None
  in
  { id = "CHEM-003"; run; languages = [] }

(* CHEM-004: Charge written ^- instead of ^{-}.

   Fix producer (v27.1.21): brace a single-char charge superscript, rewriting
   `^-` / `^+` (2 bytes) into `^{-}` / `^{+}` (4 bytes) inside math. The fix is
   gated to a charge context — the byte before `^` must be an ASCII letter (an
   element symbol like `H`, or the second letter of `Na`) — matching the
   diagnostic's `[A-Z][a-z]?` domain and never touching a general math `a^-b`.
   Render-identical (a one-token superscript renders the same braced or not).
   Idempotent: `^{-}` contains no `^-`. vcu-exempt. *)
let l1_chem_004_rule : rule =
  let re = Re_compat.regexp {|[A-Z][a-z]?\^[+-][^}]|} in
  let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let mk_fix_edits s =
    let ranges = find_math_ranges s in
    let n = String.length s in
    let edits = ref [] in
    let i = ref 0 in
    while !i < n - 1 do
      if
        s.[!i] = '^'
        && (s.[!i + 1] = '-' || s.[!i + 1] = '+')
        && !i > 0
        && is_letter s.[!i - 1]
        && is_in_math_range ranges !i
      then (
        let sign = String.make 1 s.[!i + 1] in
        edits :=
          Cst_edit.replace ~start_offset:!i ~end_offset:(!i + 2)
            ("^{" ^ sign ^ "}")
          :: !edits;
        i := !i + 2)
      else incr i
    done;
    List.rev !edits
  in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter (fun seg -> cnt := !cnt + count_re_matches re seg) math_segs;
    if !cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"CHEM-004" ~severity:Info
             ~message:"Charge written ^- instead of ^{-}" ~count:!cnt)
      else
        Some
          (mk_result_with_fix_vcu_exempt ~src:s ~id:"CHEM-004" ~severity:Info
             ~message:"Charge written ^- instead of ^{-}" ~count:!cnt ~fix)
    else None
  in
  { id = "CHEM-004"; run; languages = [] }

(* CHEM-005: Chemical arrow typed '->' not \rightarrow — detects -> in math that
   is not part of \rightarrow.

   Fix producer (v27.1.10): for every bare ASCII "->" (bytes 0x2D 0x3E) that
   falls inside a math range, replace the 2-byte sequence with the literal
   "\rightarrow". The COUNT is left byte-identical (still computed from
   [extract_math_segments] with the total−proper−longarrow heuristic); the fix
   set is derived INDEPENDENTLY from the ORIGINAL source [s] via
   [Validators_l0_typo.find_all_non_overlapping] filtered to [find_math_ranges]
   — never from a length-changing transform (avoids the STYLE-033 offset-drift
   corruption class). Math-mode-only positive filter, so plain
   [mk_result_with_fix]. Idempotent + convergent: "\rightarrow" contains no "->"
   substring, so a second pass finds nothing to replace. Sibling of MATH-078
   ("-->" → "\longrightarrow"). *)
let l1_chem_005_rule : rule =
  let needle = "->" in
  let replacement = "\\rightarrow" in
  let mk_fix_edits s =
    let math = find_math_ranges s in
    let inside off = is_in_math_range math off in
    let offsets =
      List.filter inside (Validators_l0_typo.find_all_non_overlapping s needle)
    in
    List.map
      (fun off ->
        Cst_edit.replace ~start_offset:off
          ~end_offset:(off + String.length needle)
          (control_word_repl s (off + String.length needle) replacement))
      offsets
  in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        let total = count_substring seg "->" in
        let proper = count_substring seg "\\rightarrow" in
        let longarrow = count_substring seg "\\longrightarrow" in
        let bare = total - proper - longarrow in
        if bare > 0 then cnt := !cnt + bare)
      math_segs;
    if !cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"CHEM-005" ~severity:Info
             ~message:{|Chemical arrow typed '->' not \rightarrow|} ~count:!cnt)
      else
        Some
          (mk_result_with_fix_vcu_exempt ~src:s ~id:"CHEM-005" ~severity:Info
             ~message:{|Chemical arrow typed '->' not \rightarrow|} ~count:!cnt
             ~fix)
    else None
  in
  { id = "CHEM-005"; run; languages = [] }

(* CHEM-006: Stoichiometry coefficient inside \ce missing — detects \ce{H2O}
   without a leading number when multiple molecules are implied *)
let l1_chem_006_rule : rule =
  let ce_prefix = "\\ce{" in
  let ce_plen = String.length ce_prefix in
  let run s =
    (* Only flag if there are \ce{} with + (reactions) where some lack
       coefficients *)
    let cnt = ref 0 in
    let n = String.length s in
    let i = ref 0 in
    while !i <= n - ce_plen do
      (* Manual scan for \ce{ *)
      if String.sub s !i ce_plen = ce_prefix then (
        let start = !i + ce_plen in
        (* Find matching } *)
        let brace_level = ref 1 in
        let j = ref start in
        while !j < n && !brace_level > 0 do
          if s.[!j] = '{' then incr brace_level
          else if s.[!j] = '}' then decr brace_level;
          incr j
        done;
        if !brace_level = 0 then (
          let ce_content = String.sub s start (!j - start - 1) in
          (* Check if this \ce has a + (reaction) *)
          (if count_substring ce_content " + " > 0 then
             (* Check if any reactant/product lacks a coefficient *)
             let parts = String.split_on_char '+' ce_content in
             List.iter
               (fun part ->
                 let trimmed = String.trim part in
                 if
                   String.length trimmed > 0
                   && trimmed.[0] >= 'A'
                   && trimmed.[0] <= 'Z'
                 then incr cnt)
               parts);
          i := !j)
        else i := !i + 1)
      else i := !i + 1
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"CHEM-006" ~severity:Warning
           ~message:{|Stoichiometry coefficient inside \ce missing|} ~count:!cnt)
    else None
  in
  { id = "CHEM-006"; run; languages = [] }

(* CHEM-007: Reaction conditions not in \text above arrow — detects
   ->[conditions] or ->[\text{...}] patterns *)
let l1_chem_007_rule : rule =
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        (* Look for -> followed by [...] without \text inside *)
        let n = String.length seg in
        let i = ref 0 in
        while !i < n - 3 do
          if
            seg.[!i] = '-'
            && seg.[!i + 1] = '>'
            && !i + 2 < n
            && seg.[!i + 2] = '['
          then (
            (* Found ->[, scan for closing ] *)
            let j = ref (!i + 3) in
            while !j < n && seg.[!j] <> ']' do
              incr j
            done;
            (if !j < n then
               let bracket_content = String.sub seg (!i + 3) (!j - !i - 3) in
               if
                 count_substring bracket_content "\\text{" = 0
                 && String.length bracket_content > 0
               then incr cnt);
            i := !j + 1)
          else incr i
        done)
      math_segs;
    if !cnt > 0 then
      Some
        (mk_result ~id:"CHEM-007" ~severity:Info
           ~message:{|Reaction conditions not in \text above arrow|} ~count:!cnt)
    else None
  in
  { id = "CHEM-007"; run; languages = [] }

(* CHEM-008: State symbols (aq), (s), (l), (g) not wrapped in \text *)
let l1_chem_008_rule : rule =
  let state_syms = [ "(aq)"; "(s)"; "(l)"; "(g)" ] in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        List.iter
          (fun sym ->
            let total = count_substring seg sym in
            let wrapped = count_substring seg ("\\text{" ^ sym ^ "}") in
            let bare = total - wrapped in
            if bare > 0 then cnt := !cnt + bare)
          state_syms)
      math_segs;
    if !cnt > 0 then
      (* Bucket-C candidate: wrap a bare state symbol in \text so it typesets
         upright, `(aq)` -> `\text{(aq)}`. Only occurrences that sit inside math
         and are not already `\text{…}`-wrapped are surfaced. Offsets on
         ORIGINAL source, math gated, vcu-exempt. Never auto-applied. *)
      let ranges = find_math_ranges s in
      let raw =
        List.concat_map
          (fun sym ->
            let slen = String.length sym in
            List.filter_map
              (fun off ->
                let already_wrapped =
                  off >= 6 && String.sub s (off - 6) 6 = {|\text{|}
                in
                if is_in_math_range ranges off && not already_wrapped then
                  Some
                    {
                      c_edits =
                        [
                          Cst_edit.make ~start_offset:off
                            ~end_offset:(off + slen)
                            ~replacement:({|\text{|} ^ sym ^ "}");
                        ];
                      c_label =
                        "Wrap the state symbol in \\text ("
                        ^ sym
                        ^ " -> \\text{"
                        ^ sym
                        ^ "})";
                    }
                else None)
              (Validators_l0_typo.find_all_non_overlapping s sym))
          state_syms
      in
      let candidates = candidates_drop_vcu_exempt s raw in
      if candidates = [] then
        Some
          (mk_result ~id:"CHEM-008" ~severity:Info
             ~message:{|State symbols (aq) not wrapped in \text|} ~count:!cnt)
      else
        Some
          (mk_result_with_candidates ~id:"CHEM-008" ~severity:Info
             ~message:{|State symbols (aq) not wrapped in \text|} ~count:!cnt
             ~candidates)
    else None
  in
  { id = "CHEM-008"; run; languages = [] }

(* CHEM-009: Equilibrium arrow typed as <> or <-> — should use
   \rightleftharpoons *)
let l1_chem_009_rule : rule =
  let replacement = "\\rightleftharpoons" in
  (* Emit one Replace edit per matched ASCII equilibrium arrow ("<->" or "<=>",
     3 bytes each) that falls inside a real math range of the ORIGINAL source
     [s]. Offsets are computed from [s] via [find_math_ranges] +
     [find_all_non_overlapping] — never from the length-changing
     [extract_math_segments] used for counting (STYLE-033 corruption trap).
     Idempotent: [\rightleftharpoons] contains neither needle. *)
  let mk_fix_edits s =
    let math = find_math_ranges s in
    let inside off = is_in_math_range math off in
    let edits_for needle =
      List.filter_map
        (fun off ->
          if inside off then
            Some
              (Cst_edit.replace ~start_offset:off
                 ~end_offset:(off + String.length needle)
                 (control_word_repl s (off + String.length needle) replacement))
          else None)
        (Validators_l0_typo.find_all_non_overlapping s needle)
    in
    edits_for "<->" @ edits_for "<=>"
  in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        let cnt1 = count_substring seg "<->" in
        let cnt2 = count_substring seg "<=>" in
        cnt := !cnt + cnt1 + cnt2)
      math_segs;
    if !cnt > 0 then
      let fix = mk_fix_edits s in
      if fix = [] then
        Some
          (mk_result ~id:"CHEM-009" ~severity:Warning
             ~message:"Equilibrium arrow typed as '<>'" ~count:!cnt)
      else
        Some
          (mk_result_with_fix_vcu_exempt ~src:s ~id:"CHEM-009" ~severity:Warning
             ~message:"Equilibrium arrow typed as '<>'" ~count:!cnt ~fix)
    else None
  in
  { id = "CHEM-009"; run; languages = [] }

(* CMD-007: Optional argument declared but not used in definition body *)
let l1_cmd_007_rule : rule =
  let re_newcmd =
    Re_compat.regexp
      {|\\\(newcommand\|renewcommand\|providecommand\){\\[a-zA-Z]+}\[[0-9]+\]|}
  in
  let run s =
    let cnt = ref 0 in
    let i = ref 0 in
    let n = String.length s in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward re_newcmd s !i in
         let mstart = Re_compat.match_beginning _mr in
         let mend = Re_compat.match_end _mr in
         (* Extract the arity from [N] *)
         let bracket_start = ref (mend - 2) in
         while !bracket_start > mstart && s.[!bracket_start] <> '[' do
           decr bracket_start
         done;
         let arity_str =
           String.sub s (!bracket_start + 1) (mend - 2 - !bracket_start)
         in
         let arity = try int_of_string arity_str with Failure _ -> 0 in
         (* Find the definition body in the next brace block *)
         if mend < n && s.[mend] = '{' then (
           let depth = ref 1 in
           let j = ref (mend + 1) in
           while !j < n && !depth > 0 do
             if s.[!j] = '{' then incr depth
             else if s.[!j] = '}' then decr depth;
             incr j
           done;
           if !depth = 0 then (
             let body = String.sub s (mend + 1) (!j - mend - 2) in
             (* Check each #k appears in body *)
             let unused = ref false in
             for k = 1 to arity do
               let param = Printf.sprintf "#%d" k in
               if count_substring body param = 0 then unused := true
             done;
             if !unused then incr cnt);
           i := !j)
         else i := mend
       done
     with Not_found -> ());
    if !cnt > 0 then
      Some
        (mk_result ~id:"CMD-007" ~severity:Info
           ~message:"Optional argument not used inside definition body"
           ~count:!cnt)
    else None
  in
  { id = "CMD-007"; run; languages = [] }

(* CMD-010: More than three successive macro renewals *)
let l1_cmd_010_rule : rule =
  let run s =
    let lines = String.split_on_char '\n' s in
    let cnt = ref 0 in
    let consecutive = ref 0 in
    List.iter
      (fun line ->
        let trimmed = String.trim line in
        let prefix = "\\renewcommand" in
        let plen = String.length prefix in
        if String.length trimmed >= plen && String.sub trimmed 0 plen = prefix
        then (
          incr consecutive;
          if !consecutive > 3 then incr cnt)
        else consecutive := 0)
      lines;
    if !cnt > 0 then
      Some
        (mk_result ~id:"CMD-010" ~severity:Info
           ~message:"More than three successive macro renewals" ~count:!cnt)
    else None
  in
  { id = "CMD-010"; run; languages = [] }

(* FONT-001: Small-caps applied to all-caps word (ineffective) *)
let l1_font_001_rule : rule =
  let textsc_prefix = "\\textsc{" in
  let textsc_plen = String.length textsc_prefix in
  let run s =
    let cnt = ref 0 in
    let n = String.length s in
    let i = ref 0 in
    while !i <= n - textsc_plen do
      if String.sub s !i textsc_plen = textsc_prefix then (
        let start = !i + textsc_plen in
        let depth = ref 1 in
        let j = ref start in
        while !j < n && !depth > 0 do
          if s.[!j] = '{' then incr depth else if s.[!j] = '}' then decr depth;
          incr j
        done;
        if !depth = 0 then (
          let content = String.sub s start (!j - start - 1) in
          (* Check if content is all uppercase letters and spaces *)
          let all_upper = ref true in
          let has_alpha = ref false in
          String.iter
            (fun c ->
              if c >= 'A' && c <= 'Z' then has_alpha := true
              else if c = ' ' then ()
              else all_upper := false)
            content;
          if !all_upper && !has_alpha then incr cnt);
        i := !j)
      else incr i
    done;
    if !cnt > 0 then
      Some
        (mk_result ~id:"FONT-001" ~severity:Info
           ~message:"Small‑caps applied to all‑caps word (ineffective)"
           ~count:!cnt)
    else None
  in
  { id = "FONT-001"; run; languages = [] }

(* FONT-004: Font change inside math via \textit not \mathit *)
let l1_font_004_rule : rule =
  let text_font_cmds =
    [ "\\textit{"; "\\textbf{"; "\\textrm{"; "\\textsf{"; "\\texttt{" ]
  in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        List.iter
          (fun cmd -> cnt := !cnt + count_substring seg cmd)
          text_font_cmds)
      math_segs;
    if !cnt > 0 then
      Some
        (mk_result ~id:"FONT-004" ~severity:Info
           ~message:{|Font change inside math via \textit not \mathit|}
           ~count:!cnt)
    else None
  in
  { id = "FONT-004"; run; languages = [] }

(* RTL-003: Unbalanced \beginR / \endR primitives *)
let l1_rtl_003_rule : rule =
  let run s =
    let opens = count_substring s "\\beginR" in
    let closes = count_substring s "\\endR" in
    if opens <> closes && (opens > 0 || closes > 0) then
      Some
        (mk_result ~id:"RTL-003" ~severity:Error
           ~message:{|Unbalanced \beginR / \endR primitives|}
           ~count:(abs (opens - closes)))
    else None
  in
  { id = "RTL-003"; run; languages = [ "ar"; "he" ] }

(* RTL-004: RTL punctuation not mirrored in math *)
let l1_rtl_004_rule : rule =
  (* Hebrew maqaf U+05BE, Arabic comma U+060C, Hebrew geresh U+05F3 *)
  let rtl_puncts = [ "\xd6\xbe"; "\xd8\x8c"; "\xd7\x83" ] in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter
      (fun seg ->
        List.iter
          (fun punct -> cnt := !cnt + count_substring seg punct)
          rtl_puncts)
      math_segs;
    if !cnt > 0 then
      Some
        (mk_result ~id:"RTL-004" ~severity:Warning
           ~message:"RTL punctuation not mirrored in math" ~count:!cnt)
    else None
  in
  { id = "RTL-004"; run; languages = [ "ar"; "he" ] }

(* CJK-008: Full-width space U+3000 inside math mode.

   v27.0.64: fix producer that deletes each U+3000 (3 bytes UTF-8 `E3 80 80`)
   whose offset falls inside a math range (`$..$`, `$$..$$`, `\(..\)`, `\[..\]`,
   or one of the 11 math environments). Same delete-3-bytes shape as v27.0.57
   CHAR-012, applied inside math rather than universally.

   Switched from `extract_math_segments` to `find_math_ranges`: the latter gives
   absolute byte offsets needed for fix emission, AND treats `$$..$$` as one
   matched-pair display-math range (the single-toggle interpretation in
   `extract_math_segments` would have missed U+3000 in `$$..$$`). Since the
   diagnostic was previously emitted on counts only, a count change in `$$..$$`
   corpora reflects a correct semantics rather than a regression.

   Severity Warning preserved. *)
let l1_cjk_008_rule : rule =
  let run s =
    let ranges = find_math_ranges s in
    let n = String.length s in
    let edits = ref [] in
    let i = ref 0 in
    while !i < n - 2 do
      if
        Char.code s.[!i] = 0xE3
        && Char.code s.[!i + 1] = 0x80
        && Char.code s.[!i + 2] = 0x80
        && is_in_math_range ranges !i
      then (
        edits := Cst_edit.delete ~start_offset:!i ~end_offset:(!i + 3) :: !edits;
        i := !i + 3)
      else incr i
    done;
    let edits = List.rev !edits in
    let cnt = List.length edits in
    if cnt > 0 then
      Some
        (mk_result_with_fix_vcu_exempt ~src:s ~id:"CJK-008" ~severity:Warning
           ~message:"Full‑width space U+3000 inside math mode" ~count:cnt
           ~fix:edits)
    else None
  in
  { id = "CJK-008"; run; languages = [ "zh"; "ja"; "ko" ] }

(* CJK-015: Chinese comma U+3001 (ideographic comma) inside math mode.

   v27.0.65: fix producer that deletes each U+3001 (3 bytes UTF-8 `E3 80 81`)
   whose offset falls inside a math range. Mechanical sibling of v27.0.64
   CJK-008 — same rewrite (`extract_math_segments` → `find_math_ranges` for
   absolute byte offsets), same delete-3-bytes shape, same `$$..$$` matched-pair
   semantic correction.

   No overlap with CHAR-016 (v27.0.63) which also fixes U+3001: CHAR-016's gate
   is outside-math AND `is_ascii_context`, so the math interior is exclusively
   CJK-015's territory; the gates are mutually exclusive.

   Severity Warning preserved. *)
let l1_cjk_015_rule : rule =
  let run s =
    let ranges = find_math_ranges s in
    let n = String.length s in
    let edits = ref [] in
    let i = ref 0 in
    while !i < n - 2 do
      if
        Char.code s.[!i] = 0xE3
        && Char.code s.[!i + 1] = 0x80
        && Char.code s.[!i + 2] = 0x81
        && is_in_math_range ranges !i
      then (
        edits := Cst_edit.delete ~start_offset:!i ~end_offset:(!i + 3) :: !edits;
        i := !i + 3)
      else incr i
    done;
    let edits = List.rev !edits in
    let cnt = List.length edits in
    if cnt > 0 then
      Some
        (mk_result_with_fix_vcu_exempt ~src:s ~id:"CJK-015" ~severity:Warning
           ~message:"Chinese comma U+3001 inside math mode" ~count:cnt
           ~fix:edits)
    else None
  in
  { id = "CJK-015"; run; languages = [ "zh"; "ja"; "ko" ] }

(* TYPO-059: Punctuation inside math adjacent to operators — e.g. ,= or ;+ *)
let l1_typo_059_rule : rule =
  let re = Re_compat.regexp {|[,;.][ ]*[=<>+\-]|} in
  let run s =
    let math_segs = extract_math_segments s in
    let cnt = ref 0 in
    List.iter (fun seg -> cnt := !cnt + count_re_matches re seg) math_segs;
    if !cnt > 0 then
      Some
        (mk_result ~id:"TYPO-059" ~severity:Info
           ~message:"Punctuation inside math must be typed with spacing macros"
           ~count:!cnt)
    else None
  in
  { id = "TYPO-059"; run; languages = [] }

(* PT-002: pt-BR decimal comma and thousand dot enforcement *)
let l1_pt_002_rule : rule =
  (* Detect 1.234 or 3.14 patterns that should use comma as decimal separator in
     pt-BR. Only fire if document uses brazilian/portuges. *)
  let re_num = Re_compat.regexp {|[0-9]+\.[0-9]+|} in
  let re_br =
    Re_compat.regexp
      {|\\\(usepackage\|documentclass\).*\(brazilian\|brazil\|portuges\)|}
  in
  let run s =
    (* Only fire if the document uses pt-BR *)
    let has_br =
      try
        let _mr, _ = Re_compat.search_forward re_br s 0 in
        true
      with Not_found -> false
    in
    if has_br then (
      let math_segs = extract_math_segments s in
      let cnt = ref 0 in
      List.iter (fun seg -> cnt := !cnt + count_re_matches re_num seg) math_segs;
      if !cnt > 0 then
        Some
          (mk_result ~id:"PT-002" ~severity:Info
             ~message:"pt‑BR: decimal comma and thousand dot enforcement"
             ~count:!cnt)
      else None)
    else None
  in
  { id = "PT-002"; run; languages = [ "pt" ] }

(* ══════════════════════════════════════════════════════════════════════ L3-*
   rules — LaTeX3 / expl3 style validators (L1_Expanded precondition)
   ══════════════════════════════════════════════════════════════════════ *)

(* L3-001: LaTeX3 \tl_new:N in preamble mixed with 2e macros *)
let l1_l3_001_rule : rule =
  let re_expl3 =
    Re_compat.regexp
      {|\\[a-z]+_[a-z_]+:[a-zA-Z]+\|\\tl_new:N\|\\int_new:N\|\\bool_new:N|}
  in
  let re_2e =
    Re_compat.regexp
      {|\\newcommand\|\\renewcommand\|\\newenvironment\|\\renewenvironment|}
  in
  let re_begin_doc = Re_compat.regexp_string {|\begin{document}|} in
  let run s =
    let preamble =
      try
        let _mr, idx = Re_compat.search_forward re_begin_doc s 0 in
        String.sub s 0 idx
      with Not_found -> s
    in
    let has_expl3 =
      try
        let _mr, _ = Re_compat.search_forward re_expl3 preamble 0 in
        ignore _mr;
        true
      with Not_found -> false
    in
    let has_2e =
      try
        let _mr, _ = Re_compat.search_forward re_2e preamble 0 in
        ignore _mr;
        true
      with Not_found -> false
    in
    if has_expl3 && has_2e then
      Some
        (mk_result ~id:"L3-001" ~severity:Info
           ~message:{|LaTeX3 \tl_new:N in preamble mixed with 2e macros|}
           ~count:1)
    else None
  in
  { id = "L3-001"; run; languages = [] }

(* L3-002: Expl3 variable declared after \begin{document} *)
let l1_l3_002_rule : rule =
  let re_expl3_decl =
    Re_compat.regexp {|\\[a-z]+_new:N\|\\[a-z]+_const:Nn\|\\[a-z]+_gset:Nn|}
  in
  let re_begin_doc2 = Re_compat.regexp_string {|\begin{document}|} in
  let run s =
    let body =
      try
        let _mr, idx = Re_compat.search_forward re_begin_doc2 s 0 in
        let start = idx + 16 in
        if start < String.length s then
          String.sub s start (String.length s - start)
        else ""
      with Not_found -> ""
    in
    if String.length body = 0 then None
    else
      let cnt = count_re_matches re_expl3_decl body in
      if cnt > 0 then
        Some
          (mk_result ~id:"L3-002" ~severity:Warning
             ~message:{|Expl3 variable declared after \begin{document}|}
             ~count:cnt)
      else None
  in
  { id = "L3-002"; run; languages = [] }

(* L3-003: Expl3 and etoolbox patch macros combined *)
let l1_l3_003_rule : rule =
  let re_expl3 =
    Re_compat.regexp {|\\ExplSyntaxOn\|\\[a-z]+_[a-z_]+:[a-zA-Z]|}
  in
  let re_etoolbox =
    Re_compat.regexp
      {|\\patchcmd\|\\apptocmd\|\\pretocmd\|\\robustify\|\\AtBeginEnvironment|}
  in
  let run s =
    let has_expl3 =
      try
        let _mr, _ = Re_compat.search_forward re_expl3 s 0 in
        ignore _mr;
        true
      with Not_found -> false
    in
    let has_etoolbox =
      try
        let _mr, _ = Re_compat.search_forward re_etoolbox s 0 in
        ignore _mr;
        true
      with Not_found -> false
    in
    if has_expl3 && has_etoolbox then
      Some
        (mk_result ~id:"L3-003" ~severity:Warning
           ~message:"Expl3 and etoolbox patch macros combined" ~count:1)
    else None
  in
  { id = "L3-003"; run; languages = [] }

(* L3-004: Undocumented \__module_internal:N used *)
let l1_l3_004_rule : rule =
  let re = Re_compat.regexp {|\\__[a-z_]+:[a-zA-Z]*|} in
  let run s =
    let cnt = count_re_matches re s in
    if cnt > 0 then
      Some
        (mk_result ~id:"L3-004" ~severity:Info
           ~message:{|Undocumented \__module_internal:N used|} ~count:cnt)
    else None
  in
  { id = "L3-004"; run; languages = [] }

(* L3-005: Missing \ExplSyntaxOn guard around expl3 code *)
let l1_l3_005_rule : rule =
  let re_expl3_func = Re_compat.regexp {|\\[a-z]+_[a-z_]+:[nNoVvxfeTFpw]+|} in
  let re_syntax_on = Re_compat.regexp_string {|\ExplSyntaxOn|} in
  let run s =
    let has_expl3 =
      try
        let _mr, _ = Re_compat.search_forward re_expl3_func s 0 in
        ignore _mr;
        true
      with Not_found -> false
    in
    if not has_expl3 then None
    else
      let has_guard =
        try
          let _mr, _ = Re_compat.search_forward re_syntax_on s 0 in
          ignore _mr;
          true
        with Not_found -> false
      in
      if not has_guard then
        Some
          (mk_result ~id:"L3-005" ~severity:Error
             ~message:{|Missing \ExplSyntaxOn guard around expl3 code|} ~count:1)
      else None
  in
  { id = "L3-005"; run; languages = [] }

(* L3-006: Expl3 variable clobbers package macro name *)
let l1_l3_006_rule : rule =
  let re_pkg = Re_compat.regexp {|\\usepackage\(\[[^]]*\]\)?{\([^}]+\)}|} in
  let re_var = Re_compat.regexp {|\\[lg]_\([a-z]+\)_[a-z_]+:[a-zA-Z]*|} in
  let run s =
    let pkgs = ref [] in
    let i = ref 0 in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward re_pkg s !i in
         let pkg_list = Re_compat.matched_group _mr 2 s in
         List.iter
           (fun p ->
             let p = String.trim p in
             if String.length p > 0 then pkgs := p :: !pkgs)
           (String.split_on_char ',' pkg_list);
         i := Re_compat.match_end _mr
       done
     with Not_found -> ());
    if !pkgs = [] then None
    else
      let cnt = ref 0 in
      let j = ref 0 in
      (try
         while true do
           let _mr, _ = Re_compat.search_forward re_var s !j in
           let var_prefix = Re_compat.matched_group _mr 1 s in
           if List.mem var_prefix !pkgs then incr cnt;
           j := Re_compat.match_end _mr
         done
       with Not_found -> ());
      if !cnt > 0 then
        Some
          (mk_result ~id:"L3-006" ~severity:Warning
             ~message:"Expl3 variable clobbers package macro name" ~count:!cnt)
      else None
  in
  { id = "L3-006"; run; languages = [] }

(* L3-007: Mix of camelCase and snake_case in expl3 names *)
let l1_l3_007_rule : rule =
  let re_camel =
    Re_compat.regexp {|\\[a-z]+[A-Z][a-zA-Z]*_[a-z_]+:[a-zA-Z]*|}
  in
  let re_syntax_on = Re_compat.regexp_string {|\ExplSyntaxOn|} in
  let run s =
    let has_expl3 =
      try
        let _mr, _ = Re_compat.search_forward re_syntax_on s 0 in
        ignore _mr;
        true
      with Not_found -> false
    in
    if not has_expl3 then None
    else
      let cnt = count_re_matches re_camel s in
      if cnt > 0 then
        Some
          (mk_result ~id:"L3-007" ~severity:Info
             ~message:"Mix of camelCase and snake_case in expl3 names"
             ~count:cnt)
      else None
  in
  { id = "L3-007"; run; languages = [] }

(* L3-009: LaTeX3 function deprecated _n: variant used *)
let l1_l3_009_rule : rule =
  let deprecated =
    [
      {|\tl_to_str:n|};
      {|\tl_count:n|};
      {|\str_if_eq:nn|};
      {|\int_eval:n|};
      {|\fp_eval:n|};
      {|\prop_get:Nn|};
      {|\seq_count:N|};
    ]
  in
  let run s =
    let cnt =
      List.fold_left (fun acc pat -> acc + count_substring s pat) 0 deprecated
    in
    if cnt > 0 then
      Some
        (mk_result ~id:"L3-009" ~severity:Info
           ~message:"LaTeX3 function deprecated _n: variant used" ~count:cnt)
    else None
  in
  { id = "L3-009"; run; languages = [] }

(* L3-011: Engine-branch uses pdfTeX primitive in LuaTeX or XeTeX path *)
let l1_l3_011_rule : rule =
  let re_luatex_branch =
    Re_compat.regexp {|\\sys_if_engine_luatex:T\|\\ifluatex\|\\ifLuaTeX|}
  in
  let re_xetex_branch =
    Re_compat.regexp {|\\sys_if_engine_xetex:T\|\\ifxetex\|\\ifXeTeX|}
  in
  let pdftex_prims =
    [
      {|\pdfoutput|};
      {|\pdfliteral|};
      {|\pdfcatalog|};
      {|\pdfcompresslevel|};
      {|\pdfobjcompresslevel|};
      {|\pdfminorversion|};
      {|\pdfsavepos|};
      {|\pdflastxpos|};
    ]
  in
  let run s =
    let has_lua =
      try
        let _mr, _ = Re_compat.search_forward re_luatex_branch s 0 in
        ignore _mr;
        true
      with Not_found -> false
    in
    let has_xe =
      try
        let _mr, _ = Re_compat.search_forward re_xetex_branch s 0 in
        ignore _mr;
        true
      with Not_found -> false
    in
    if not (has_lua || has_xe) then None
    else
      let cnt =
        List.fold_left (fun acc p -> acc + count_substring s p) 0 pdftex_prims
      in
      if cnt > 0 then
        Some
          (mk_result ~id:"L3-011" ~severity:Warning
             ~message:"Engine‑branch uses pdfTeX primitive in Lua/XeTeX path"
             ~count:cnt)
      else None
  in
  { id = "L3-011"; run; languages = [] }

(* CMD-001: Command \newcommand defined but never used *)
let l1_cmd_001_rule : rule =
  let def_re =
    Re_compat.regexp
      "\\\\\\(newcommand\\|renewcommand\\)[ \t\n]*{?\\\\\\([a-zA-Z]+\\)}?"
  in
  let find_substring s pat from =
    let n = String.length s and m = String.length pat in
    if m = 0 || n < m then raise Not_found
    else
      let rec loop i =
        if i > n - m then raise Not_found
        else if String.sub s i m = pat then i
        else loop (i + 1)
      in
      loop from
  in
  let def_ctx_re = Re_compat.regexp {|\\newcommand\|\\renewcommand|} in
  let run s =
    (* Collect all defined command names *)
    let defs = ref [] in
    let i = ref 0 in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward def_re s !i in
         let name = Re_compat.matched_group _mr 2 s in
         defs := name :: !defs;
         i := Re_compat.match_end _mr
       done
     with Not_found -> ());
    (* Check each defined name for usage elsewhere *)
    let len = String.length s in
    let cnt =
      List.fold_left
        (fun acc name ->
          let pat = "\\" ^ name in
          let pat_len = String.length pat in
          let uses = ref 0 in
          let j = ref 0 in
          (try
             while true do
               let pos = find_substring s pat !j in
               (* Check character after match is not a letter (word boundary) *)
               let after_ok =
                 pos + pat_len >= len
                 ||
                 let c = s.[pos + pat_len] in
                 not ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'))
               in
               (if after_ok then
                  (* Check this isn't the definition itself *)
                  let is_def =
                    pos >= 11
                    &&
                    let start = max 0 (pos - 15) in
                    let ctx = String.sub s start (pos - start) in
                    try
                      let _mr, _ = Re_compat.search_forward def_ctx_re ctx 0 in
                      true
                    with Not_found -> false
                  in
                  if not is_def then incr uses);
               j := pos + 1
             done
           with Not_found -> ());
          if !uses = 0 then acc + 1 else acc)
        0 !defs
    in
    if cnt > 0 then
      (* Bucket-C LABEL-ONLY candidate: removal of an "unused" \newcommand is
         NOT safe to bound — the macro may be referenced in another file (\input
         / \include), in a \csname..\endcsname construction, or in a package the
         single-file scan cannot see. So we surface a review label with EMPTY
         edits (the author performs the deletion) rather than a real-edit
         fix. *)
      Some
        (mk_result_with_candidates ~id:"CMD-001" ~severity:Info
           ~message:{|Command \newcommand defined but never used|} ~count:cnt
           ~candidates:
             [
               {
                 c_edits = [];
                 c_label =
                   "Consider removing the unused \\newcommand definition \
                    (verify it is not used in another file first)";
               };
             ])
    else None
  in
  { id = "CMD-001"; run; languages = [] }

(* CMD-003: User macro name clashes with package macro *)
let l1_cmd_003_rule : rule =
  let known_macros =
    [
      "textbf";
      "textit";
      "emph";
      "href";
      "cite";
      "ref";
      "label";
      "caption";
      "footnote";
      "section";
      "subsection";
      "subsubsection";
      "paragraph";
      "includegraphics";
      "begin";
      "end";
      "item";
      "maketitle";
      "tableofcontents";
      "bibliography";
      "usepackage";
      "documentclass";
      "title";
      "author";
      "date";
      "centering";
      "hspace";
      "vspace";
      "frac";
      "sqrt";
      "text";
    ]
  in
  let def_re =
    Re_compat.regexp
      "\\\\\\(newcommand\\|renewcommand\\)[ \t\n]*{?\\\\\\([a-zA-Z]+\\)}?"
  in
  let run s =
    let cnt = ref 0 in
    let i = ref 0 in
    (try
       while true do
         let _mr, _ = Re_compat.search_forward def_re s !i in
         let name = Re_compat.matched_group _mr 2 s in
         if List.mem name known_macros then incr cnt;
         i := Re_compat.match_end _mr
       done
     with Not_found -> ());
    if !cnt > 0 then
      Some
        (mk_result ~id:"CMD-003" ~severity:Warning
           ~message:"User macro name clashes with package macro" ~count:!cnt)
    else None
  in
  { id = "CMD-003"; run; languages = [] }

let rules_l1 : rule list =
  [
    l1_cmd_001_rule;
    l1_cmd_003_rule;
    l1_mod_001_rule;
    l1_exp_001_rule;
    l1_mod_002_rule;
    l1_mod_003_rule;
    l1_mod_004_rule;
    l1_mod_005_rule;
    l1_mod_006_rule;
    l1_mod_007_rule;
    l1_mod_008_rule;
    l1_mod_009_rule;
    l1_mod_010_rule;
    l1_mod_011_rule;
    l1_mod_012_rule;
    l1_mod_013_rule;
    l1_mod_020_rule;
    l1_mod_021_rule;
    l1_mod_022_rule;
    l1_mod_023_rule;
    l1_mod_024_rule;
    l1_delim_001_rule;
    l1_delim_002_rule;
    l1_delim_003_rule;
    l1_delim_004_rule;
    l1_delim_005_rule;
    l1_delim_006_rule;
    l1_delim_007_rule;
    l1_delim_008_rule;
    l1_delim_009_rule;
    l1_delim_010_rule;
    l1_delim_011_rule;
    l1_script_001_rule;
    l1_script_002_rule;
    l1_script_003_rule;
    l1_script_004_rule;
    l1_script_005_rule;
    l1_script_006_rule;
    l1_script_007_rule;
    l1_script_008_rule;
    l1_script_009_rule;
    l1_script_010_rule;
    l1_script_011_rule;
    l1_script_012_rule;
    l1_script_013_rule;
    l1_script_014_rule;
    l1_script_015_rule;
    l1_script_016_rule;
    l1_script_017_rule;
    l1_script_018_rule;
    l1_script_019_rule;
    l1_script_020_rule;
    l1_script_021_rule;
    l1_script_022_rule;
    l1_math_009_rule;
    l1_math_010_rule;
    l1_math_011_rule;
    l1_math_012_rule;
    l1_math_013_rule;
    l1_math_014_rule;
    l1_math_015_rule;
    l1_math_016_rule;
    l1_math_017_rule;
    l1_math_018_rule;
    l1_math_019_rule;
    l1_math_020_rule;
    l1_math_021_rule;
    l1_math_022_rule;
    l1_math_025_rule;
    l1_math_028_rule;
    l1_math_029_rule;
    l1_math_030_rule;
    l1_math_031_rule;
    l1_math_033_rule;
    l1_math_034_rule;
    l1_math_035_rule;
    l1_math_036_rule;
    l1_math_037_rule;
    l1_math_038_rule;
    l1_math_039_rule;
    l1_math_040_rule;
    l1_math_041_rule;
    l1_math_042_rule;
    l1_math_043_rule;
    l1_math_044_rule;
    l1_math_045_rule;
    l1_math_046_rule;
    l1_math_047_rule;
    l1_math_048_rule;
    l1_math_049_rule;
    l1_math_050_rule;
    l1_math_051_rule;
    l1_math_052_rule;
    l1_math_053_rule;
    l1_math_055_rule;
    l1_math_057_rule;
    l1_math_058_rule;
    l1_math_065_rule;
    l1_math_066_rule;
    l1_math_068_rule;
    l1_math_069_rule;
    l1_math_071_rule;
    l1_math_078_rule;
    l1_math_079_rule;
    l1_math_082_rule;
    l1_math_085_rule;
    l1_math_094_rule;
    l1_math_105_rule;
    l1_math_056_rule;
    l1_math_059_rule;
    l1_math_060_rule;
    l1_math_061_rule;
    l1_math_067_rule;
    l1_math_070_rule;
    l1_math_073_rule;
    l1_math_077_rule;
    l1_math_081_rule;
    l1_math_084_rule;
    l1_math_086_rule;
    l1_math_090_rule;
    l1_math_093_rule;
    l1_math_098_rule;
    l1_math_072_rule;
    l1_math_074_rule;
    l1_math_087_rule;
    l1_math_088_rule;
    l1_math_091_rule;
    l1_math_092_rule;
    l1_math_095_rule;
    l1_math_096_rule;
    l1_math_097_rule;
    l1_math_099_rule;
    l1_math_101_rule;
    l1_math_104_rule;
    l1_math_106_rule;
    l1_math_108_rule;
    l1_ref_001_rule;
    l1_ref_002_rule;
    l1_ref_003_rule;
    l1_ref_004_rule;
    l1_ref_005_rule;
    l1_ref_006_rule;
    l1_ref_007_rule;
    l1_ref_009_rule;
    l1_chem_001_rule;
    l1_chem_002_rule;
    l1_chem_003_rule;
    l1_chem_004_rule;
    l1_chem_005_rule;
    l1_chem_006_rule;
    l1_chem_007_rule;
    l1_chem_008_rule;
    l1_chem_009_rule;
    l1_cmd_007_rule;
    l1_cmd_010_rule;
    l1_font_001_rule;
    l1_font_004_rule;
    l1_rtl_003_rule;
    l1_rtl_004_rule;
    l1_cjk_008_rule;
    l1_cjk_015_rule;
    l1_typo_059_rule;
    l1_pt_002_rule;
    (* L3-001..011 are served by the L2 copies (r_l3_00x in Validators_l2, plus
       r_l3_008/r_l3_010 in Validators_l1_expl3). The L1 copies here are DEAD:
       defined, never registered.

       ⚠ l1_l3_006_rule used to be registered on this line, and it was the only
       one of its family that was — its eight siblings were dropped and it was
       left behind. The two implementations are NOT the same check: the L1 one
       keys on \usepackage + the \l_pkg_name:N colon form, the L2 one on
       \newcommand + \l_name_tl. Both emitted the identical id, severity and
       message, so a document tripping both got two indistinguishable L3-006
       warnings (measured: 2 findings on a source carrying both shapes, 1 after
       this change). The golden fixture corpora/lint/l5_expl3_tikz/l3_006.tex
       exercises the L2 rule, which is the one kept.

       ⚠ The comment previously here claimed these were "moved to
       Validators_l1_expl3". They were not: rules_l1_expl3 is [r_char_004;
       r_math_006; r_l3_008; r_l3_010]. Dead, not moved. *)
  ]
