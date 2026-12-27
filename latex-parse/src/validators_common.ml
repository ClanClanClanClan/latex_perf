(* ══════════════════════════════════════════════════════════════════════
   Validators_common — shared types and helpers for the validator engine
   ══════════════════════════════════════════════════════════════════════ *)

type severity = Error | Warning | Info

type candidate_fix = { c_edits : Cst_edit.t list; c_label : string }
(** A CANDIDATE fix (Bucket C): a suggested edit set that depends on author
    INTENT and therefore must NOT auto-apply. [c_edits] is a non-overlapping
    edit set; [c_label] is a human-readable description shown to the author for
    review. Candidates are surfaced by [--list-candidate-fixes] for an editor
    frontend to offer, but are deliberately ignored by [--apply-fixes] /
    [--apply-fixes-for], which only apply the [fix] field. *)

type result = {
  id : string;
  severity : severity;
  message : string;
  count : int;
  fix : Cst_edit.t list option;
      (** Optional fix suggestions. [None] = no fix available for this firing;
          [Some []] is ill-formed (use [None]); [Some edits] is a
          non-overlapping edit set that, when applied via
          [Rewrite_engine.apply], makes the rule stop firing on the output.
          Introduced in v26.2.1 to back the [--apply-fixes] CLI flag. See
          [docs/v26_2/FIX_STYLE_GUIDE.md] for producer conventions. *)
  candidate_fixes : candidate_fix list;
      (** Bucket-C CANDIDATE fixes: intent-dependent suggestions surfaced for
          author review via [--list-candidate-fixes]. Defaults to [[]] for every
          rule (set via the [mk_result] / [mk_result_with_fix] constructors); a
          rule opts in with [mk_result_with_candidates]. These are NEVER applied
          by [--apply-fixes]; only [fix] is. *)
}

(** Construct a [result] with no fix suggestion ([fix = None]). Every rule
    introduced before v26.2.1 should use this helper; rules that emit fix
    suggestions use [mk_result_with_fix] below. *)
let mk_result ~id ~severity ~message ~count =
  { id; severity; message; count; fix = None; candidate_fixes = [] }

(** Construct a [result] that carries a non-empty edit list. Fails if [fix] is
    the empty list — an empty [Some] is indistinguishable from [None]
    semantically but harder to audit, so the caller must pass [mk_result ...]
    when no fix is available. *)
let mk_result_with_fix ~id ~severity ~message ~count ~fix =
  if fix = [] then
    invalid_arg "Validators_common.mk_result_with_fix: empty fix list"
  else { id; severity; message; count; fix = Some fix; candidate_fixes = [] }

(** Construct a [result] carrying one or more Bucket-C CANDIDATE fixes (see
    {!type:candidate_fix}). Sets [fix = None] (candidates are never
    auto-applied) and [candidate_fixes = candidates]. Fails if [candidates = []]
    — a rule with no candidate to offer should use [mk_result] instead. The
    diagnostic [count] is supplied by the caller and is untouched, so attaching
    candidates never changes a rule's firing behaviour. *)
let mk_result_with_candidates ~id ~severity ~message ~count ~candidates =
  if candidates = [] then
    invalid_arg
      "Validators_common.mk_result_with_candidates: empty candidate list"
  else
    { id; severity; message; count; fix = None; candidate_fixes = candidates }

type rule = {
  id : string;
  run : string -> result option;
  languages : string list;
      (** Language codes this rule applies to (ISO 639-1). Empty list =
          universal (fires on all documents). Non-empty = only fires when
          document language matches. *)
}

(** Construct a universal rule (fires on all documents). *)
let mk_rule id run = { id; run; languages = [] }

(** Construct a language-specific rule. *)
let mk_lang_rule id run langs = { id; run; languages = langs }

(* Helpers *)
let count_char (s : string) (c : char) : int =
  let n = String.length s in
  let rec loop i acc =
    if i >= n then acc
    else loop (i + 1) (acc + if String.unsafe_get s i = c then 1 else 0)
  in
  loop 0 0

let count_substring (s : string) (sub : string) : int =
  let n = String.length s and m = String.length sub in
  if m = 0 || n < m then 0
  else
    let rec loop i acc =
      if i > n - m then acc
      else if String.sub s i m = sub then loop (i + 1) (acc + 1)
        (* allow overlaps *)
      else loop (i + 1) acc
    in
    loop 0 0

(* Count occurrences of the CONTROL WORD [\cw] in [s]. [cw] is the name only,
   without its backslash.

   [count_substring] cannot answer this question. A TeX control word ends at the
   first NON-LETTER, so a raw substring count reads [\rightarrow] as [\right]
   and [\leftarrow] as [\left]. DELIM-003/004 counted delimiters that way and
   therefore rejected [$A \rightarrow B$]: CLI NOT-READY, pdflatex exit 0. On a
   70-paper sample of the real-paper corpus that single defect accounted for 20
   of 39 over-rejections — and [\rightarrow] is about as common as mathematical
   notation gets.

   Walks the string rather than searching it, so the second backslash of a
   DOUBLED ESCAPE is never re-read as the start of a fresh command: in [$a
   \\left(b$] the [\\] is a line break and [left] is ordinary text, not a
   delimiter. Searching for the substring counts it; this does not.

   Failure direction: this can only ever count FEWER occurrences than
   [count_substring], never more, so a caller that was over-rejecting becomes
   more permissive and one that was correct is unchanged. *)
let count_control_word (s : string) (cw : string) : int =
  let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let n = String.length s and m = String.length cw in
  let cnt = ref 0 and i = ref 0 in
  while !i < n do
    if String.unsafe_get s !i = '\\' && !i + 1 < n then
      if is_letter (String.unsafe_get s (!i + 1)) then (
        let st = !i + 1 in
        let j = ref st in
        while !j < n && is_letter (String.unsafe_get s !j) do
          incr j
        done;
        if !j - st = m && String.sub s st m = cw then incr cnt;
        i := !j)
      else (* Control SYMBOL: step past BOTH bytes. *)
        i := !i + 2
    else incr i
  done;
  !cnt

let contains_substring (s : string) (needle : string) : bool =
  let slen = String.length s and nlen = String.length needle in
  if nlen = 0 then true
  else if nlen > slen then false
  else
    let rec loop i =
      if i > slen - nlen then false
      else if String.sub s i nlen = needle then true
      else loop (i + 1)
    in
    loop 0

let any_line_pred (s : string) (pred : string -> bool) : int * int =
  (* returns (lines_checked, lines_matched) *)
  let len = String.length s in
  let rec loop i cur acc total =
    if i >= len then
      let total = total + if cur >= 0 then 1 else 0 in
      let matched =
        if cur >= 0 then if pred (String.sub s cur (i - cur)) then 1 else 0
        else 0
      in
      (total, acc + matched)
    else if String.unsafe_get s i = '\n' then
      let line = if cur >= 0 then String.sub s cur (i - cur) else "" in
      let acc = acc + if cur >= 0 && pred line then 1 else 0 in
      loop (i + 1) (i + 1) acc (total + 1)
    else if cur < 0 then loop (i + 1) 0 acc total
    else loop (i + 1) cur acc total
  in
  loop 0 0 0 0

(* Split text into paragraphs separated by two or more newlines *)
let split_into_paragraphs (s : string) : (int * int) list =
  (* returns list of (start, len) spans for each paragraph *)
  let n = String.length s in
  let rec collect acc i cur newlines =
    if i >= n then
      let acc = if cur < n then (cur, n - cur) :: acc else acc in
      List.rev acc
    else
      let c = String.unsafe_get s i in
      if c = '\n' then
        let newlines' = newlines + 1 in
        if newlines' >= 2 then
          let acc =
            if i - newlines' > cur then (cur, i - cur - newlines') :: acc
            else acc
          in
          collect acc (i + 1) (i + 1) 0
        else collect acc (i + 1) cur newlines'
      else collect acc (i + 1) cur 0
  in
  collect [] 0 0 0

(* Math-aware stripper: remove $...$, \( ... \), \[ ... \], and common math
   environments *)
let strip_math_segments (s : string) : string =
  let len = String.length s in
  let buf = Buffer.create len in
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
      "alignat";
      "alignat*";
      "flalign";
      "flalign*";
      "eqnarray";
      "IEEEeqnarray";
      "IEEEeqnarray*";
      "math";
      "displaymath";
    ]
  in
  let math_env_tbl = Hashtbl.create 32 in
  List.iter (fun e -> Hashtbl.replace math_env_tbl e ()) math_envs;
  let is_math_env name = Hashtbl.mem math_env_tbl name in
  let starts_with prefix idx =
    let plen = String.length prefix in
    idx + plen <= len && String.sub s idx plen = prefix
  in
  let is_escaped idx =
    let rec count back acc =
      if back < 0 then acc
      else if String.unsafe_get s back = '\\' then count (back - 1) (acc + 1)
      else acc
    in
    count (idx - 1) 0 land 1 = 1
  in
  let parse_begin idx =
    let prefix = "\\begin{" in
    if not (starts_with prefix idx) then None
    else
      let name_start = idx + String.length prefix in
      let j = ref name_start in
      while !j < len && String.unsafe_get s !j <> '}' do
        incr j
      done;
      if !j >= len then None
      else
        let name = String.sub s name_start (!j - name_start) in
        Some (name, !j + 1)
  in
  let rec skip_env name idx depth =
    let end_prefix = "\\end{" ^ name ^ "}" in
    let end_len = String.length end_prefix in
    if idx >= len then len
    else if (not (is_escaped idx)) && starts_with end_prefix idx then
      if depth = 0 then idx + end_len
      else skip_env name (idx + end_len) (depth - 1)
    else if (not (is_escaped idx)) && starts_with "\\begin{" idx then
      match parse_begin idx with
      | Some (inner, next_idx) when is_math_env inner ->
          let after_inner = skip_env inner next_idx 0 in
          skip_env name after_inner depth
      | Some (_, next_idx) -> skip_env name next_idx depth
      | None -> skip_env name (idx + 1) depth
    else skip_env name (idx + 1) depth
  in
  let in_dollar = ref false in
  let in_paren = ref false in
  let in_brack = ref false in
  let rec loop i =
    if i >= len then ()
    else if !in_dollar then
      if (not (is_escaped i)) && s.[i] = '$' then (
        in_dollar := false;
        loop (i + 1))
      else loop (i + 1)
    else if !in_paren then
      if (not (is_escaped i)) && starts_with "\\)" i then (
        in_paren := false;
        loop (i + 2))
      else loop (i + 1)
    else if !in_brack then
      if (not (is_escaped i)) && starts_with "\\]" i then (
        in_brack := false;
        loop (i + 2))
      else loop (i + 1)
    else if (not (is_escaped i)) && s.[i] = '$' then (
      in_dollar := true;
      loop (i + 1))
    else if (not (is_escaped i)) && starts_with "\\(" i then (
      in_paren := true;
      loop (i + 2))
    else if (not (is_escaped i)) && starts_with "\\[" i then (
      in_brack := true;
      loop (i + 2))
    else if (not (is_escaped i)) && starts_with "\\begin{" i then (
      match parse_begin i with
      | Some (name, after_begin) when is_math_env name ->
          let next_i = skip_env name after_begin 0 in
          loop next_i
      | _ ->
          Buffer.add_char buf s.[i];
          loop (i + 1))
    else (
      Buffer.add_char buf s.[i];
      loop (i + 1))
  in
  loop 0;
  Buffer.contents buf

(* find_math_ranges: half-open byte ranges of every math segment in the source.
   Mirrors strip_math_segments' detection logic but records ranges instead of
   producing a stripped buffer. Math segments include inline dollar pairs, paren
   math, bracket math, and 11 named math environments.

   Returned ranges are non-overlapping and sorted by start offset. At EOF with
   an unclosed segment, the range extends to length(s). Used by fix producers
   (TYPO-004 v27.0.6+) to filter match offsets that fall inside math, where a
   textual auto-replacement would corrupt the semantic meaning (e.g.,
   apostrophe-pair as double-prime). *)
let compute_math_ranges (s : string) : (int * int) list =
  let len = String.length s in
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
      "alignat";
      "alignat*";
      "flalign";
      "flalign*";
      "eqnarray";
      "IEEEeqnarray";
      "IEEEeqnarray*";
      "math";
      "displaymath";
    ]
  in
  let math_env_tbl = Hashtbl.create 32 in
  List.iter (fun e -> Hashtbl.replace math_env_tbl e ()) math_envs;
  let is_math_env name = Hashtbl.mem math_env_tbl name in
  let starts_with prefix idx =
    let plen = String.length prefix in
    idx + plen <= len && String.sub s idx plen = prefix
  in
  let is_escaped idx =
    let rec count back acc =
      if back < 0 then acc
      else if String.unsafe_get s back = '\\' then count (back - 1) (acc + 1)
      else acc
    in
    count (idx - 1) 0 land 1 = 1
  in
  (* OPEN-010/DELIM-003 (2026-09-04): [\def\(] defines the CONTROL SEQUENCE [\(]
     — a token in definition-NAME position is not a math delimiter. Treating it
     as one opened a PHANTOM math range from the def site to the next [\)]
     (typically the paired [\def\){..}] line), whose [\left(] then counted as
     unmatched — three measured compiling papers rejected. *)
  let is_def_name idx =
    (* def-FAMILY lookbehind, measured across the frame: \def alone cleared 12
       of 24 class false-fires; the family incl. \renewcommand bare AND brace
       forms ([\renewcommand{\(}]) clears 19 of 24 with zero new fires. One
       optional '{' then optional ws is tolerated between the command and the
       token. *)
    let defs =
      [
        "\\def";
        "\\gdef";
        "\\edef";
        "\\xdef";
        "\\let";
        "\\newcommand";
        "\\renewcommand";
        "\\providecommand";
        "\\DeclareRobustCommand";
      ]
    in
    let q = ref (idx - 1) in
    while !q >= 0 && (s.[!q] = ' ' || s.[!q] = '\t') do
      decr q
    done;
    if !q >= 0 && s.[!q] = '{' then (
      decr q;
      while !q >= 0 && (s.[!q] = ' ' || s.[!q] = '\t') do
        decr q
      done);
    let e = !q + 1 in
    List.exists
      (fun d ->
        let dl = String.length d in
        e >= dl && String.sub s (e - dl) dl = d && not (is_escaped (e - dl)))
      defs
  in

  let parse_begin idx =
    let prefix = "\\begin{" in
    if not (starts_with prefix idx) then None
    else
      let name_start = idx + String.length prefix in
      let j = ref name_start in
      while !j < len && String.unsafe_get s !j <> '}' do
        incr j
      done;
      if !j >= len then None
      else
        let name = String.sub s name_start (!j - name_start) in
        Some (name, !j + 1)
  in
  let rec skip_env name idx depth =
    let end_prefix = "\\end{" ^ name ^ "}" in
    let end_len = String.length end_prefix in
    if idx >= len then len
    else if (not (is_escaped idx)) && starts_with end_prefix idx then
      if depth = 0 then idx + end_len
      else skip_env name (idx + end_len) (depth - 1)
    else if (not (is_escaped idx)) && starts_with "\\begin{" idx then
      match parse_begin idx with
      | Some (inner, next_idx) when is_math_env inner ->
          let after_inner = skip_env inner next_idx 0 in
          skip_env name after_inner depth
      | Some (_, next_idx) -> skip_env name next_idx depth
      | None -> skip_env name (idx + 1) depth
    else skip_env name (idx + 1) depth
  in
  let ranges = ref [] in
  let in_dollar_start = ref None in
  let in_paren_start = ref None in
  let in_brack_start = ref None in
  let i = ref 0 in
  while !i < len do
    let pos = !i in
    if !in_dollar_start <> None then
      if (not (is_escaped pos)) && s.[pos] = '$' then (
        let start_i = match !in_dollar_start with Some s -> s | None -> pos in
        ranges := (start_i, pos + 1) :: !ranges;
        in_dollar_start := None;
        i := pos + 1)
      else i := pos + 1
    else if !in_paren_start <> None then
      if
        (not (is_escaped pos)) && starts_with "\\)" pos && not (is_def_name pos)
      then (
        let start_i = match !in_paren_start with Some s -> s | None -> pos in
        ranges := (start_i, pos + 2) :: !ranges;
        in_paren_start := None;
        i := pos + 2)
      else i := pos + 1
    else if !in_brack_start <> None then
      if
        (not (is_escaped pos)) && starts_with "\\]" pos && not (is_def_name pos)
      then (
        let start_i = match !in_brack_start with Some s -> s | None -> pos in
        ranges := (start_i, pos + 2) :: !ranges;
        in_brack_start := None;
        i := pos + 2)
      else i := pos + 1
    else if (not (is_escaped pos)) && starts_with "$$" pos then (
      (* Display math `$$..$$` matched-pair. Distinct from strip_math_segments'
         single-toggle behaviour: that function treats `$$x$$` as two empty math
         segments around literal `x`, which would let TYPO-004's fix corrupt
         `$$f''(x)=0$$` (the very bug v27.0.5 deferred against). Match `$$`
         first, then scan to the next un-escaped `$$`. *)
      let start_i = pos in
      let j = ref (pos + 2) in
      while !j < len && not ((not (is_escaped !j)) && starts_with "$$" !j) do
        incr j
      done;
      let end_i = if !j + 2 <= len then !j + 2 else len in
      ranges := (start_i, end_i) :: !ranges;
      i := end_i)
    else if (not (is_escaped pos)) && s.[pos] = '$' then (
      in_dollar_start := Some pos;
      i := pos + 1)
    else if
      (not (is_escaped pos)) && starts_with "\\(" pos && not (is_def_name pos)
    then (
      in_paren_start := Some pos;
      i := pos + 2)
    else if
      (not (is_escaped pos)) && starts_with "\\[" pos && not (is_def_name pos)
    then (
      in_brack_start := Some pos;
      i := pos + 2)
    else if (not (is_escaped pos)) && starts_with "\\begin{" pos then
      match parse_begin pos with
      | Some (name, after_begin) when is_math_env name ->
          let next_i = skip_env name after_begin 0 in
          ranges := (pos, next_i) :: !ranges;
          i := next_i
      | _ -> i := pos + 1
    else i := pos + 1
  done;
  (* Close any unmatched segment at EOF *)
  (match !in_dollar_start with
  | Some s -> ranges := (s, len) :: !ranges
  | None -> ());
  (match !in_paren_start with
  | Some s -> ranges := (s, len) :: !ranges
  | None -> ());
  (match !in_brack_start with
  | Some s -> ranges := (s, len) :: !ranges
  | None -> ());
  List.rev !ranges

(* R-SHARED: the memoised math entry point [find_math_ranges] used to live here,
   beside its computation. It now lives just after
   [find_verbatim_comment_url_ranges] (~660 lines below), because as of OPEN-097
   it must blank comments/verbatim/urls before pairing `$`. See the note
   there. *)

(** [is_in_math_range ranges off] — true iff [off] falls inside any range in
    [ranges]. Linear in the number of ranges (typically small). Use with
    [find_math_ranges] to filter fix-edit offsets before emitting replaces. *)
let is_in_math_range (ranges : (int * int) list) (off : int) : bool =
  List.exists (fun (a, b) -> a <= off && off < b) ranges

(** Math-transparent brace groups: the argument of one of these stays in MATH
    mode, so an offset inside it is still math. Everything NOT on this list is
    treated as mode-unknown and therefore denied — see [in_math_mode_here]. *)
let math_transparent_wrappers =
  [
    (* font/alphabet selectors: argument is math, letters just change shape *)
    "mathrm";
    "mathbf";
    "mathit";
    "mathsf";
    "mathtt";
    "mathcal";
    "mathbb";
    "mathfrak";
    "mathscr";
    "boldsymbol";
    "bm";
    "pmb";
    (* operator constructors: the argument IS the operator name, and these are
       the two spellings that make \arg-style tokens legal *)
    "operatorname";
    "operatorname*";
    "DeclareMathOperator";
    (* structural math constructors whose arguments are math lists *)
    "frac";
    "tfrac";
    "dfrac";
    "cfrac";
    "binom";
    "tbinom";
    "dbinom";
    "sqrt";
    "overline";
    "underline";
    "widehat";
    "widetilde";
    "hat";
    "tilde";
    "bar";
    "vec";
    "dot";
    "ddot";
    "overbrace";
    "underbrace";
    "overset";
    "underset";
    "stackrel";
    "substack";
    "left";
    "right";
    "big";
    "Big";
    "bigg";
    "Bigg";
  ]

(** [in_math_mode_here s off] — DEFAULT-DENY mode test for an offset already
    known to lie in a math RANGE.

    ⚠ A MATH RANGE IS NOT MATH MODE, and conflating the two corrupted five real
    papers in one 40-paper differential (OPEN-072). [`\text{...}`] opens a
    TEXT-mode island nested inside [$...$]: amsmath typesets its argument in
    restricted horizontal mode. Inserting a math-only token there — [\arg],
    [\dim], [\max] are all [\mathop] — makes TeX insert a [$] and die
    [! Missing $ inserted.], fatal under -halt-on-error.

    POLARITY IS THE WHOLE DESIGN. The obvious guard is a DENYLIST of text macros
    ([\text], [\mbox], ...). That FAILS OPEN and was refuted by measurement:
    [\emph{\deg}] still breaks 2507.04488v1, [\fbox]/[\tag] are absent from any
    natural list, and a user macro [\newcommand{\note}[1]{\text{#1}}] is
    unreachable by ANY name list. Worse, a denylist keyed on "the control word
    before the innermost brace" fails open on [$\text{{dim}}$], where the
    innermost brace is a bare one.

    So this is an ALLOWLIST and it denies by default: walk out to the innermost
    UNCLOSED brace; if there is none we are directly in the math list and the
    answer is yes; if there is one, the answer is yes only when the control word
    immediately before it is math-transparent. A bare [{] denies, an unknown
    macro denies, a user macro denies.

    FAILURE DIRECTION, which every guard in this codebase must state: denying
    wrongly loses a COSMETIC fix (the operator stays upright-but-unspaced);
    allowing wrongly produces a document pdflatex REFUSES TO BUILD. The
    asymmetry is total, so the tie goes to denying. *)
let in_math_mode_here (s : string) (off : int) : bool =
  (* TeX control-word letters: catcode 11, i.e. ASCII letters only. *)
  let is_cw_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let n = String.length s in
  let off = if off > n then n else off in
  (* Walk backwards tracking brace depth; find the innermost unclosed '{'. *)
  let rec find_open i depth =
    if i < 0 then None
    else
      let esc = i > 0 && s.[i - 1] = '\\' in
      match s.[i] with
      | '}' when not esc -> find_open (i - 1) (depth + 1)
      | '{' when not esc ->
          if depth = 0 then Some i else find_open (i - 1) (depth - 1)
      | _ -> find_open (i - 1) depth
  in
  match find_open (off - 1) 0 with
  | None -> true (* directly in the math list *)
  | Some b ->
      (* Read the control word ending immediately before the brace, allowing the
         space TeX absorbs after a control word. *)
      let j = ref (b - 1) in
      while !j >= 0 && (s.[!j] = ' ' || s.[!j] = '\t') do
        decr j
      done;
      let e = !j in
      while !j >= 0 && is_cw_letter s.[!j] do
        decr j
      done;
      let star = e >= 0 && s.[e] = '*' in
      let e = if star then e - 1 else e in
      let j2 = ref e in
      while !j2 >= 0 && is_cw_letter s.[!j2] do
        decr j2
      done;
      if !j2 < 0 || s.[!j2] <> '\\' || e <= !j2 then false
      else
        let name = String.sub s (!j2 + 1) (e - !j2) in
        let name = if star then name ^ "*" else name in
        List.mem name math_transparent_wrappers

(** [range_is_inline_math s (a, _b)] — true iff the math range starting at byte
    [a] in [s] is an inline math segment (`$..$` with single dollars, or
    `\(..\)`).  Returns [false] for display-math ranges (`$$..$$`, `\[..\]`,
    `\begin{equation}..\end{equation}`, etc.).

    Detection: inline ranges start either with a single `$` (next byte not `$`)
    or with `\(`.  Display ranges start with `$$`, `\[`, or `\begin{...}`.

    Used by MATH-014 (v27.0.67) to gate `\frac` → `\tfrac` replacement to
    inline math contexts only (where `\frac`'s full-size fraction is hard to
    read).  Composes with [find_math_ranges] / [is_in_math_range] for fix
    producers that need an inline-only filter. *)
let range_is_inline_math (s : string) ((a, _b) : int * int) : bool =
  let n = String.length s in
  if a >= n then false
  else if a + 1 < n then
    (s.[a] = '$' && s.[a + 1] <> '$') || (s.[a] = '\\' && s.[a + 1] = '(')
  else s.[a] = '$'

(* ── Context-exemption ranges (P3 token-aware variants) ───────────────────
   Byte ranges where typographic / lexical lint rules must NOT fire because the
   bytes are not ordinary prose: verbatim spans, line comments, and url/href
   targets — composed with [find_math_ranges] for math. The pilot L0 rules were
   string-level and context-blind (docs/archive/RULES_PILOT_TODO.md: "Runtime
   implementation is string-level; token-aware variants will follow post L0
   tokenizer rewire"), so they fired on `--`, `...`, ``..'' etc. inside code
   listings, comments and math. Composing a rule's candidate offsets with
   [is_in_exempt_range (find_exempt_ranges s)] makes it skip those regions — the
   post-pilot-gate prerequisite for graduating a Draft rule to the default
   set. *)

(* Environments whose body is verbatim (literal bytes, no typography
   applies). *)
let verbatim_envs =
  [
    "verbatim";
    "verbatim*";
    "Verbatim";
    "Verbatim*";
    "BVerbatim";
    "LVerbatim";
    "lstlisting";
    "minted";
    "alltt";
    "comment";
    "listing";
    (* tcolorbox's [tcblisting] body is read verbatim (dual-processed: the
       verbatim half keeps `%` literal), so a `%`-line inside it must never be
       blanked as a comment — measured: blanking one hides a live fatal
       (adversarial pre-ship review, direct-use vector). *)
    "tcblisting";
  ]

(** [find_verbatim_comment_url_ranges s] — single left-to-right pass returning
    the byte ranges covered by line comments (`%`..EOL, respecting `\%`),
    inline verbatim (`\verb<d>..<d>`, `\verb*`, `\lstinline<d>..<d>`), verbatim
    environments ([verbatim_envs]), and url targets (`\url{..}`, `\nolinkurl`,
    `\path`, and the FIRST argument of `\href{..}{..}`). Precedence is positional
    — whichever region opens first wins, and the scanner jumps past a region's
    end before looking for the next, so a `%`/`$`/`\verb` inside a verbatim span
    (or a `$` inside a comment) is correctly treated as literal.

    NB: callers use the memoised [find_verbatim_comment_url_ranges] wrapper
    below; this is the underlying computation.

    2026-11-27 (belt work, design eod B1): the body is [compute_vcu_ranges_with
    ~envs], with [verbatim_envs] as the environment list; the T5 stop locator
    ([tex_stop]) calls it with filecontents/filecontents* added and never
    through the memoised wrapper. *)
let compute_vcu_ranges_with ~(envs : string list) (s : string) :
    (int * int) list =
  let n = String.length s in
  let tbl = Hashtbl.create 32 in
  List.iter (fun e -> Hashtbl.replace tbl e ()) envs;
  let is_verb_env name = Hashtbl.mem tbl name in
  let is_escaped idx =
    let rec count back acc =
      if back < 0 then acc
      else if String.unsafe_get s back = '\\' then count (back - 1) (acc + 1)
      else acc
    in
    count (idx - 1) 0 land 1 = 1
  in
  let starts_with p idx =
    let pl = String.length p in
    idx + pl <= n && String.sub s idx pl = p
  in
  let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  (* End (exclusive) of the brace group whose opening `{` is at [open_pos]. *)
  let brace_group_end open_pos =
    let depth = ref 0 in
    let k = ref open_pos in
    let stop = ref None in
    while !stop = None && !k < n do
      (if not (is_escaped !k) then
         match String.unsafe_get s !k with
         | '{' -> incr depth
         | '}' ->
             decr depth;
             if !depth = 0 then stop := Some (!k + 1)
         | _ -> ());
      incr k
    done;
    match !stop with Some e -> e | None -> n
  in
  let ranges = ref [] in
  let i = ref 0 in
  while !i < n do
    let pos = !i in
    let c = String.unsafe_get s pos in
    if c = '%' && not (is_escaped pos) then (
      (* v27.1.62 (R7-2a): a line comment ends at the next end-of-line, and
         TeX's input processor treats CR (0x0d, classic-Mac), LF, and CRLF all
         as line terminators. Ending only at '\n' let a '%' on a
         CR-only-terminated line swallow the rest of the file (masking a real
         fatal after it → a false-READY). Stop at CR or LF. *)
      let j = ref pos in
      while
        !j < n
        &&
        let ch = String.unsafe_get s !j in
        ch <> '\n' && ch <> '\r'
      do
        incr j
      done;
      ranges := (pos, !j) :: !ranges;
      i := !j)
    else if c = '\\' && not (is_escaped pos) then
      (* OPEN-038/M2 (2026-09-01): TeX terminates the control word [\begin] at
         the non-letter and absorbs following spaces, so `\begin {verbatim}`
         opens the environment exactly as `\begin{verbatim}` does (measured: the
         plain-ASCII sibling compiles rc 0,0). Matching only the exact `\begin{`
         spelling made the scanner treat the space form as prose — the M2
         comment-semantics breaker. Tolerate spaces/tabs between the control
         word and the brace, on BOTH open and close: recognising a space-form
         open while requiring an exact-form close would run the range to EOF
         (over-blanking — the false-READY direction). A letter right after
         [\begin]/[\end] is a LONGER control word (\beginner, \endverbatim) and
         never matches. *)
      let after_ctrl_word_brace base_len at =
        let q = ref (at + base_len) in
        if !q < n && is_letter (String.unsafe_get s !q) then None
        else
          (* TeX absorbs spaces/tabs AND at most ONE end-of-line after the
             control word (measured: `\begin`+newline+`{verbatim}` compiles and
             IS verbatim; a BLANK line is \par — "Paragraph ended before \begin
             was complete", fatal — so a second newline never matches). CRLF
             counts as the one newline. *)
          let newlines = ref 0 in
          let continue_ws = ref true in
          while !continue_ws && !q < n do
            match String.unsafe_get s !q with
            | ' ' | '\t' -> incr q
            | '\n' ->
                if !newlines >= 1 then continue_ws := false
                else (
                  incr newlines;
                  incr q)
            | '\r' ->
                if !newlines >= 1 then continue_ws := false
                else (
                  incr newlines;
                  incr q;
                  if !q < n && String.unsafe_get s !q = '\n' then incr q)
            | _ -> continue_ws := false
          done;
          if !q < n && String.unsafe_get s !q = '{' then Some !q else None
      in
      let env_open at =
        (* [Some (name, close_brace_pos)] iff s[at..] is \begin<ws>*{name} *)
        if not (starts_with "\\begin" at) then None
        else
          match after_ctrl_word_brace 6 at with
          | None -> None
          | Some bp ->
              let ns = bp + 1 in
              let j = ref ns in
              while !j < n && String.unsafe_get s !j <> '}' do
                incr j
              done;
              if !j < n then Some (String.sub s ns (!j - ns), !j) else None
      in
      let env_close at name =
        (* [Some stop] (exclusive) iff s[at..] is the EXACT byte string
           [\end{name}]. Asymmetric with the open side ON PURPOSE: verbatim
           environments close on the literal delimiter text (\@xverbatim), so
           `\end {verbatim}` (spaced) does NOT terminate the environment —
           measured: pdflatex "File ended while scanning use of \@xverbatim".
           Tolerating it here would end the recorded range EARLY and expose live
           verbatim bytes to comment blanking (the manufactured- false-READY
           direction, measured by the pre-ship review). *)
        let endp = "\\end{" ^ name ^ "}" in
        if starts_with endp at then Some (at + String.length endp) else None
      in
      match env_open pos with
      | Some (name, j) when is_verb_env name ->
          let k = ref (j + 1) in
          let stop = ref None in
          while !stop = None && !k < n do
            match env_close !k name with
            | Some e -> stop := Some e
            | None -> incr k
          done;
          let stop = match !stop with Some e -> e | None -> n in
          ranges := (pos, stop) :: !ranges;
          i := stop
      | _ ->
          if starts_with "\\verb" pos || starts_with "\\lstinline" pos then (
            let is_lst = starts_with "\\lstinline" pos in
            let cmdlen = if is_lst then 10 else 5 in
            let after = ref (pos + cmdlen) in
            if !after < n && String.unsafe_get s !after = '*' then incr after;
            (* \lstinline — and ONLY \lstinline — takes an OPTIONAL [key=value]
               argument, and the delimiter follows it. Reading the byte at a
               fixed offset made '[' the delimiter, so the range ended at the
               NEXT '[' — or, far more often, at EOF.

               ⚠ The [is_lst] guard is load-bearing. \verb has NO optional
               argument and '[' is a perfectly legal \verb delimiter
               (`\verb[a--b[` compiles, rc 0). Consuming a bracket group for
               \verb walks past the real closing delimiter, lands on a letter,
               and records NO RANGE AT ALL — so the fixer rewrote the VERBATIM
               BODY (a--b -> a–b, verified). That is verbatim corruption, the
               fixer's cardinal sin.

               Both directions were measured. With a '[' inside the option VALUE
               (\lstinline[caption={[x]}]|a--b|) the range ends early and the
               fixer REWRITES THE VERBATIM: a--b -> a–b. With no later '[' the
               range runs to end of file and silently withholds every fix in the
               rest of the document — verified with a dash before and after an
               \lstinline[language=C]: the one before is fixed, the one after is
               not.

               Closing at an UNESCAPED ']' at brace depth 0 mirrors the verified
               drop_after_rbracket (proofs/BodyTokenFrontEnd.v), so a ']' inside
               a braced option value cannot close the group early. An unclosed
               group leaves [after] where it was, which degrades to today's
               behaviour rather than inventing a range. *)
            if is_lst && !after < n && String.unsafe_get s !after = '[' then (
              let e = ref (!after + 1) and depth = ref 0 and fin = ref (-1) in
              while !fin < 0 && !e < n do
                (match String.unsafe_get s !e with
                | '\\' -> incr e
                | '{' -> incr depth
                | '}' -> if !depth > 0 then decr depth
                | ']' -> if !depth = 0 then fin := !e + 1
                | _ -> ());
                incr e
              done;
              if !fin >= 0 then after := !fin);
            (* TeX terminates a CONTROL WORD at the first non-letter and absorbs
               the following spaces, so `X \verb |ab| Y` is legal and its
               delimiter is '|', not the space. Reading the byte at a fixed
               offset took the SPACE as the delimiter and produced a range
               ending at the next space. Verified: that document compiles, rc
               0. *)
            while
              !after < n
              && (String.unsafe_get s !after = ' '
                 || String.unsafe_get s !after = '\t')
            do
              incr after
            done;
            if is_lst && !after < n && String.unsafe_get s !after = '{' then (
              (* `\lstinline{code}` is a BRACE GROUP closed by the matching '}',
                 not a character delimiter closed by a SECOND '{'. This is the
                 MOST COMMON form in the corpus — 30 of 67 \lstinline uses,
                 against 22 for the '[' form — and taking '{' as a delimiter
                 over-reached to the next '{', usually the brace of a later
                 command, silently withholding every fix in between.

                 Verified on `\lstinline{a -- b} then -- one, then \textbf{bold}
                 then -- two`: the range ran to the '{' of \textbf, so `-- one`
                 was withheld while `-- two` was fixed. Exactly the over-reach
                 the '[' branch above was added to remove, in the form it left
                 behind.

                 \verb is deliberately NOT included: it has no brace-group form,
                 '{' there is an ordinary delimiter character, and the corpus
                 has zero `\verb{` occurrences. *)
              let stop = brace_group_end !after in
              ranges := (pos, stop) :: !ranges;
              i := stop)
            else if !after < n && not (is_letter (String.unsafe_get s !after))
            then (
              (* The next char is the delimiter; the non-letter guard avoids
                 swallowing longer command names (e.g. \verbatim,
                 \verbatiminput). *)
              let delim = String.unsafe_get s !after in
              let k = ref (!after + 1) in
              while !k < n && String.unsafe_get s !k <> delim do
                incr k
              done;
              let stop = if !k < n then !k + 1 else n in
              ranges := (pos, stop) :: !ranges;
              i := stop)
            else i := pos + 1)
          else if
            starts_with "\\url{" pos
            || starts_with "\\nolinkurl{" pos
            || starts_with "\\path{" pos
          then (
            let bpos = String.index_from s pos '{' in
            let stop = brace_group_end bpos in
            ranges := (pos, stop) :: !ranges;
            i := stop)
          else if starts_with "\\href{" pos then (
            (* Only the first argument (the URL) is verbatim-ish; the link text
               is ordinary prose, so exempt just `\href{..}`. *)
            let bpos = pos + 5 in
            let stop = brace_group_end bpos in
            ranges := (pos, stop) :: !ranges;
            i := stop)
          else i := pos + 1
    else i := pos + 1
  done;
  List.rev !ranges

let compute_verbatim_comment_url_ranges (s : string) : (int * int) list =
  compute_vcu_ranges_with ~envs:verbatim_envs s

(* Per-document memoisation of the range scanners. In one [Validators.run_all]
   pass every rule is handed the SAME source-string object, so the ~30
   context-aware TYPO rules now in the DEFAULT set would otherwise each
   recompute these O(n) scans (and [find_exempt_ranges] also calls the vcu
   scanner). A 1-entry cache keyed by PHYSICAL equality ([==]) collapses that to
   a single computation per document. Correctness is unconditional: a different
   string simply misses and recomputes, and these are pure functions of [s]
   (strings are immutable; [compute_exempt_ranges] blanks a private [Bytes]
   copy, never [s]). Single-threaded validator pass ⇒ no races on the refs. *)
let _vcu_cache : (string * (int * int) list) option ref = ref None

(** Memoised [compute_verbatim_comment_url_ranges] — see the cache note above. *)
let find_verbatim_comment_url_ranges (s : string) : (int * int) list =
  match !_vcu_cache with
  | Some (s', r) when s' == s -> r
  | _ ->
      let r = compute_verbatim_comment_url_ranges s in
      _vcu_cache := Some (s, r);
      r

(* ── OPEN-097: math ranges are computed on the COMMENT-BLANKED view ───────
   [compute_math_ranges] is a raw `$`-pairing scan, so a `$` inside a `%` line
   comment was counted as an opener and paired with the next REAL `$`. That
   produced spurious ranges that swallowed prose: `2507.05786v1` got a
   **8,134-byte** range opened by the literal comment `%%% $ pdfinfo
   template.pdf` and closed by the first genuine `$`, while every other range in
   that file was 4-43 bytes; `2507.04362v1` got **47,607 bytes** running
   unclosed to EOF. Every producer gated on [is_in_math_range] then fired inside
   the prose, and that was the single upstream cause of BOTH remaining OPEN-094
   real-paper breaks, via two different producers.

   ⚠ The asymmetry that hid it for so long: [compute_exempt_ranges] ALREADY
   blanked before computing math, so every rule going through
   [find_exempt_ranges] was comment-safe. Rules calling [find_math_ranges]
   DIRECTLY were not. This is C-27 trap #1 (a regex over raw source counts
   commented-out code) in the most-used helper in the fixer.

   [compute_verbatim_comment_url_ranges] has zero references to math, so there
   is no circularity — but it is defined ~660 lines after [compute_math_ranges],
   which is why this entry point lives HERE rather than beside its computation.

   Cache note: the key is [s], the caller's raw immutable source, NOT the
   blanked copy. The hazard the old note warned about — keying on a string that
   shares bytes with a live [Bytes] — is avoided because the [Bytes] never
   escapes this function. *)
let _math_cache : (string * (int * int) list) option ref = ref None

(** Memoised comment/verbatim/url-aware math ranges — see the note above. *)
let find_math_ranges (s : string) : (int * int) list =
  match !_math_cache with
  | Some (s', r) when s' == s -> r
  | _ ->
      let vcu = find_verbatim_comment_url_ranges s in
      let r =
        if vcu = [] then compute_math_ranges s
        else
          let blanked = Bytes.of_string s in
          List.iter
            (fun (a, b) ->
              for k = a to b - 1 do
                Bytes.set blanked k ' '
              done)
            vcu;
          compute_math_ranges (Bytes.unsafe_to_string blanked)
      in
      _math_cache := Some (s, r);
      r

(** [find_comment_ranges s] — ONLY the line-comment ranges (`%`..EOL) of the vcu
    set: a PROJECTION of [find_verbatim_comment_url_ranges], not a second
    scanner, so it can never diverge from the shared walk. The projection is
    exact because every range the walk records starts either at its `%` byte
    (line comments) or at a `\` (verbatim environments, [\verb]/[\lstinline],
    url commands) — the first byte IS the kind tag. Callers that blank
    "comments" MUST use this, never the full vcu list: treating the whole set as
    comments is the measured 11-false-READY mechanism behind revert #1 (pinned
    by fixture [fr_cmt_g1_verbatim_cjk_liveness]). Memoisation is inherited from
    the wrapped scanner. *)
let find_comment_ranges (s : string) : (int * int) list =
  let n = String.length s in
  List.filter
    (fun (a, _) -> a < n && String.unsafe_get s a = '%')
    (find_verbatim_comment_url_ranges s)

(** [blank_line_comments s] — [s] with every line-comment range
    ([find_comment_ranges], so a `%` inside verbatim/url is untouched) replaced
    by spaces, INCLUDING the `%` itself and PRESERVING every CR/LF byte (comment
    ranges stop before the terminator by construction, so offsets and line
    structure are byte-identical). This is the same transformation the OPEN-007
    counterfactual measured at 34/0/0 on the 199-root frame — but note the
    counterfactual blanked the FILE bytes (every check saw blanked input), while
    production applies it to the T3/model extraction view only, so the
    production rescue count is the T3-channel SHARE of that 34 (measured on
    landing; the rest routes through T2/T0/T5 comment-blindness, still open).
    Feature detection on the blanked copy stops reading commented-out bytes as
    live. Returns [s] itself (physical identity) when there is nothing to blank,
    keeping the downstream 1-entry caches hot. *)
let blank_line_comments (s : string) : string =
  match find_comment_ranges s with
  | [] -> s
  | ranges ->
      let b = Bytes.of_string s in
      List.iter
        (fun (a, e) ->
          for k = a to e - 1 do
            let ch = Bytes.get b k in
            if ch <> '\n' && ch <> '\r' then Bytes.set b k ' '
          done)
        ranges;
      Bytes.unsafe_to_string b

(* [sub_eq s a pfx] is [String.sub s a (String.length pfx) = pfx] guarded by the
   bounds test [a + String.length pfx <= String.length s], computed WITHOUT
   allocating the substring. OPEN-104 (v27.1.65): the breaker scans below and
   every structural detector in [Compile_gate_checks] asked the allocating form
   at every byte of the source, once per needle, and on a 300 KB real paper that
   allocate-copy-compare was the largest single cost of a cold --compile-check.
   A negative [a] raises the same [Invalid_argument] that [String.sub] raised,
   so even the failure behaviour is unchanged. *)
let sub_eq (s : string) (a : int) (pfx : string) : bool =
  let pl = String.length pfx in
  a + pl <= String.length s
  &&
  if a < 0 then invalid_arg "String.sub / Bytes.sub"
  else
    (* 2026-11-27 (belt work, design prt): a loop, not a local recursive closure
       — the closure was allocated on every call, and the breaker scans call
       this at every byte of the source for each arm. Same result. *)
    let k = ref 0 in
    while !k < pl && String.unsafe_get s (a + !k) = String.unsafe_get pfx !k do
      incr k
    done;
    !k = pl

(* the offset of the next backslash at or after [i], or the length of [s]: the
   breaker scans below look only for backslash-led needles (2026-11-27, belt
   work, design prt: a jump instead of a test at every offset; same result) *)
let next_bs (s : string) (i : int) : int =
  let n = String.length s in
  if i >= n then n
  else match String.index_from_opt s i '\\' with Some j -> j | None -> n

(** [comment_semantics_breaker s] — FAIL-CLOSED guard for comment blanking:
    [true] iff [s] contains a construct that changes what `%` means or makes the
    scanner's verbatim model unreliable, so blanking could hide LIVE fatal bytes
    (the manufactured-false-READY direction). Callers must then skip blanking
    entirely and fall back to the raw source — degrading to today's
    over-rejection, never to a false-READY. The list is the measured breaker
    battery (fixtures [fr_cmt_m1_*]/[m3]/[m4]/[m4b]) plus the wild-type
    spellings of the same mechanisms:
    - custom verbatim-environment DEFINITIONS the env list cannot know
      ([\lstnewenvironment], fancyvrb's [\DefineVerbatimEnvironment] /
      [\CustomVerbatimEnvironment] / [\RecustomVerbatimEnvironment], tcolorbox
      [\newtcblisting]/[\NewTCBListing], minted [\newminted], and plain-TeX
      wrappers via [\endverbatim]);
    - short-verb machinery making an arbitrary character verbatim-open
      ([\DefineShortVerb], [\MakeShortVerb], [\lstMakeShortInline]);
    - `%`-catcode surgery ([\MakePercentIgnore], or a [\catcode] assignment
      whose target bytes mention `%`/37 within the lookahead window);
    - a letter-delimited [\verb] (legal TeX; the scanner's letter guard — which
      protects [\verbatiminput] — records no range there, fixture m3). Detection
      is RAW-substring (no comment stripping): a breaker that is itself
      commented out still suppresses — fail-closed, by design. *)
let comment_semantics_breaker (s : string) : bool =
  let n = String.length s in
  (* 2026-11-27 (belt work, design prt): jump between occurrences of the
     needle's first byte instead of testing every offset. Same result. *)
  let has sub =
    let m = String.length sub in
    if m = 0 then true
    else
      let c0 = String.unsafe_get sub 0 in
      let rec go i =
        i + m <= n
        &&
        match String.index_from_opt s i c0 with
        | None -> false
        | Some j -> (j + m <= n && sub_eq s j sub) || go (j + 1)
      in
      go 0
  in
  let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  (* [\<name>] as a CONTROL WORD: the next byte must not be a letter, so
     [has_cmd "Verb"] fires on `\Verb!a%b!` but never on `\Verbatim` /
     `\begin{Verbatim}` (measured: the naive substring arm's entire frame
     footprint was false-fires on longer fancyvrb/moreverb words). *)
  let has_cmd name =
    let needle = "\\" ^ name in
    let m = String.length needle in
    let rec at i =
      if i + m > n then false
      else
        match String.index_from_opt s i '\\' with
        | None -> false
        | Some j ->
            j + m <= n
            && sub_eq s j needle
            && (j + m >= n || not (is_letter (String.unsafe_get s (j + m))))
            || at (j + 1)
    in
    at 0
  in
  (* [\@makeother\%] — %-catcode surgery with no literal [\catcode] token
     (LaTeX's own idiom; measured manufacture vector). '%' in a short window
     after [\@makeother] to tolerate spacing. *)
  let makeother_percent () =
    let needle = "\\@makeother" in
    let m = String.length needle in
    let rec at i =
      if i + m > n then false
      else if sub_eq s i needle then (
        (* Same EOL bound as the \catcode arm: never read into the next line. *)
        let hit = ref false in
        let k = ref (i + m) in
        let stop = min n (i + m + 4) in
        let live = ref true in
        while !live && !k < stop do
          (match String.unsafe_get s !k with
          | '\n' | '\r' -> live := false
          | '%' -> hit := true
          | _ -> ());
          incr k
        done;
        !hit || at (i + m))
      else at (next_bs s (i + 1))
    in
    at 0
  in
  (* xparse verbatim argument spec: [\NewDocumentCommand\x{... v ...}] makes the
     defined command read a DELIMITED VERBATIM argument, so a `%` inside its use
     is literal (measured manufacture vector). Look for a 'v' inside the spec
     brace group following the definition command — the group is found within a
     short window; a 'v' anywhere in it (even in an O{..} default) merely fails
     CLOSED. *)
  let xparse_verb_spec () =
    let defs =
      [
        "\\NewDocumentCommand";
        "\\RenewDocumentCommand";
        "\\ProvideDocumentCommand";
        "\\DeclareDocumentCommand";
      ]
    in
    let check_from i m =
      (* Parse the argument-SPEC group and look inside THAT ONLY:
         \NewDocumentCommand {\cmd} {spec} {body} \NewDocumentCommand \cmd
         {spec} {body}

         OPEN-048. The first version of this scanned a flat 160-byte window and
         fired on ANY 'v' at brace depth > 0 — a comment that admitted itself
         ("keeping it simple ... fail-closed"). It never stopped at the end of
         the spec, so the definition BODY was in scope, and \vphantom in a body
         fired it. That is not a harmless over-fire: this breaker DISABLES
         COMMENT BLANKING for the whole document, so the feature detector then
         reads commented-out preamble lines as live. MEASURED consequence: a
         real 31-page paper that pdflatex compiles (rc 0) was rejected NOT-READY
         on `%\usepackage{fontspec}` — a line the author had commented OUT — and
         the one-letter control (\hphantom) came back READY. MEASURED rate over
         2,899 real roots: the breaker fired on 8 papers and NOT ONE of the 8
         has a 'v' in its actual spec group. 8/8 false, and there is not a
         single genuine v-argument xparse definition in the whole corpus.

         Precision here costs no soundness: reading the real spec still fires on
         every genuine `v`, and only stops firing on bodies, which were never
         evidence. A 'v' anywhere INSIDE the spec group still counts, including
         in an O{..} default — that part of the original conservatism is kept
         deliberately. If the spec group cannot be located inside the window the
         answer is [false], exactly as before. *)
      let stop = min n (i + m + 160) in
      let j = ref (i + m) in
      let skip_ws () =
        while
          !j < stop
          &&
          let c = String.unsafe_get s !j in
          c = ' ' || c = '\t' || c = '\n' || c = '\r'
        do
          incr j
        done
      in
      (* [!j] must be on '{'; leaves [!j] one past the matching '}'. *)
      let skip_group () =
        if !j < stop && String.unsafe_get s !j = '{' then (
          let d = ref 0 and fin = ref false in
          while (not !fin) && !j < stop do
            (match String.unsafe_get s !j with
            | '{' -> incr d
            | '}' ->
                decr d;
                if !d = 0 then fin := true
            | _ -> ());
            incr j
          done;
          !fin)
        else false
      in
      skip_ws ();
      (* argument 1: the command name, as {\cmd} or as a bare \cmd *)
      let named =
        if !j < stop && String.unsafe_get s !j = '{' then skip_group ()
        else if !j < stop && String.unsafe_get s !j = '\\' then (
          incr j;
          while !j < stop && is_letter (String.unsafe_get s !j) do
            incr j
          done;
          true)
        else false
      in
      if not named then false
      else (
        skip_ws ();
        if !j >= stop || String.unsafe_get s !j <> '{' then false
        else
          let a = !j in
          if not (skip_group ()) then false
          else
            let b = !j in
            let found = ref false in
            for k = a + 1 to b - 2 do
              if String.unsafe_get s k = 'v' then found := true
            done;
            !found)
    in
    let rec scan i =
      if i >= n then false
      else
        let hit =
          List.exists
            (fun d ->
              let m = String.length d in
              i + m <= n
              && sub_eq s i d
              && (i + m >= n || not (is_letter (String.unsafe_get s (i + m))))
              && check_from i m)
            defs
        in
        hit || scan (next_bs s (i + 1))
    in
    scan 0
  in
  (* \catcode with '%' (or its code 37) in the next few bytes. *)
  let catcode_percent () =
    let needle = "\\catcode" in
    let m = String.length needle in
    let rec at i =
      if i + m > n then false
      else if sub_eq s i needle then (
        (* The lookahead must STOP at end-of-line: a `%` on the NEXT line is an
           ordinary comment, not this assignment's target — measured false-fire
           on asme2e.cls (`\catcode`\:12` + EOL + a comment line), which cost a
           real rescue in the 199-sweep before this bound. *)
        let hit = ref false in
        let k = ref (i + m) in
        let stop = min n (i + m + 8) in
        let live = ref true in
        while !live && !k < stop do
          (match String.unsafe_get s !k with
          | '\n' | '\r' -> live := false
          | '%' -> hit := true
          | '3' when !k + 1 < n && String.unsafe_get s (!k + 1) = '7' ->
              hit := true
          | _ -> ());
          incr k
        done;
        !hit || at (i + m))
      else at (next_bs s (i + 1))
    in
    at 0
  in
  (* \verb with a LETTER delimiter: `\verb aXa` (spaces absorbed) or
     `\verb*aXa`. A letter directly after `\verb` is a longer control word
     (\verbatim, \verbdef) and does not count. *)
  let verb_letter_delim () =
    let needle = "\\verb" in
    let m = String.length needle in
    let rec at i =
      if i + m > n then false
      else if sub_eq s i needle then (
        let q = ref (i + m) in
        if !q < n && String.unsafe_get s !q = '*' then incr q;
        if
          !q < n
          && is_letter (String.unsafe_get s !q)
          && i + m < n
          && String.unsafe_get s (i + m) = '*'
        then true (* \verb*<letter> *)
        else if !q < n && is_letter (String.unsafe_get s !q) then
          at (next_bs s (i + 1)) (* longer control word, e.g. \verbatim *)
        else
          let p = ref !q in
          while
            !p < n
            &&
            let ch = String.unsafe_get s !p in
            ch = ' ' || ch = '\t'
          do
            incr p
          done;
          if !p > !q && !p < n && is_letter (String.unsafe_get s !p) then true
          else at (next_bs s (i + 1)))
      else at (next_bs s (i + 1))
    in
    at 0
  in
  has_cmd "Verb"
  || has_cmd "SaveVerb"
  || has_cmd "verbdef"
  || makeother_percent ()
  || xparse_verb_spec ()
  || has "\\lstnewenvironment"
  || has "\\DefineVerbatimEnvironment"
  || has "\\CustomVerbatimEnvironment"
  || has "\\RecustomVerbatimEnvironment"
  || has "\\newtcblisting"
  || has "\\NewTCBListing"
  || has "\\newminted"
  (* OPEN-073: CONTROL WORD, not substring. As `has "\\endverbatim"` this
     matched `\\endverbatimwrite` -- a different macro, from the verbatimwrite
     package -- and firing here DISABLES COMMENT BLANKING for the whole
     document, which is the over-rejection direction for every comment-aware
     check. MEASURED over the 2,961-paper corpus: 18 files contain the
     substring, only 1 has a real `\\endverbatim` control word, so 17 of 18
     (94%) were false fires, all of them `\\endverbatimwrite`. ORACLE-CONFIRMED
     cost: 2507.09512v1/sample-1col.tex compiles at the pin (rc 0,
     1,531,848-byte PDF) and the CLI returned NOT-READY `japanese_cjk`, on CJK
     that exists only inside a `%` comment on line 274 -- because its
     ceurart.cls carries `\\endverbatimwrite`. This is the same defect the
     `has_cmd` helper was introduced to prevent; its own docstring records the
     earlier round of false-fires on longer fancyvrb words. ⚠ The other
     substring arms are LEFT AS SUBSTRINGS, and that is measured, not lazy: none
     of them has a single longer-word occurrence anywhere in the corpus, and
     `\\newminted` is deliberately a prefix match because `\\newmintedfile` /
     `\\newmintinline` are real commands that must also fire (its own docstring
     says so). *)
  || has_cmd "endverbatim"
  || has "\\DefineShortVerb"
  || has "\\MakeShortVerb"
  || has "\\lstMakeShortInline"
  || has "\\MakePercentIgnore"
  || catcode_percent ()
  || verb_letter_delim ()

(** [defined_verbatim_env_names s] — the environment NAMES declared by the
    liveness-eligible custom-verbatim definition commands ([\lstnewenvironment],
    fancyvrb's Define/Custom/Recustom, tcolorbox's
    [\newtcblisting]/[\NewTCBListing]): first mandatory brace group, one
    optional [..] tolerated before it. A malformed definition (no readable name)
    is reported as ["!"] — a name no [\begin] can match textually, which the
    multi-source verdict treats as a HARD breaker (fail-closed). [\newminted] is
    deliberately NOT eligible: it derives the usable env name ([<name>code])
    instead of using the declared one, so it stays an unconditional breaker. *)
let defined_verbatim_env_names (s : string) : string list =
  let n = String.length s in
  let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let defs =
    [
      "\\lstnewenvironment";
      "\\DefineVerbatimEnvironment";
      "\\CustomVerbatimEnvironment";
      "\\RecustomVerbatimEnvironment";
      "\\newtcblisting";
      "\\NewTCBListing";
    ]
  in
  let out = ref [] in
  List.iter
    (fun d ->
      let m = String.length d in
      let i = ref 0 in
      while !i + m <= n do
        if
          sub_eq s !i d
          && (!i + m >= n || not (is_letter (String.unsafe_get s (!i + m))))
        then (
          let q = ref (!i + m) in
          (* tolerate spaces and ONE optional [..] before the name group *)
          while !q < n && (s.[!q] = ' ' || s.[!q] = '\t') do
            incr q
          done;
          if !q < n && s.[!q] = '[' then (
            while !q < n && s.[!q] <> ']' do
              incr q
            done;
            if !q < n then incr q;
            while !q < n && (s.[!q] = ' ' || s.[!q] = '\t') do
              incr q
            done);
          if !q < n && s.[!q] = '{' then (
            let e = ref (!q + 1) in
            while !e < n && s.[!e] <> '}' do
              incr e
            done;
            if !e < n && !e > !q + 1 then
              out := String.sub s (!q + 1) (!e - !q - 1) :: !out
            else out := "!" :: !out)
          else out := "!" :: !out;
          i := !i + m)
        else i := next_bs s (!i + 1)
      done)
    defs;
  List.rev !out

(** [env_name_used sources name] — true iff any source contains a textual
    [\begin{name}] (spaces/tabs and one newline tolerated after [\begin],
    matching the scanner's open-side tolerance). Used by the multi-source
    breaker verdict's definition-liveness refinement. *)
let env_name_used (sources : string list) (name : string) : bool =
  let target = "{" ^ name ^ "}" in
  let tl = String.length target in
  List.exists
    (fun s ->
      let n = String.length s in
      let i = ref 0 in
      let found = ref false in
      while (not !found) && !i + 6 <= n do
        if sub_eq s !i "\\begin" then (
          let q = ref (!i + 6) in
          let nl = ref 0 in
          let go = ref true in
          while !go && !q < n do
            match s.[!q] with
            | ' ' | '\t' -> incr q
            | '\n' | '\r' ->
                if !nl >= 1 then go := false
                else (
                  incr nl;
                  incr q)
            | _ -> go := false
          done;
          if !q + tl <= n && sub_eq s !q target then found := true);
        incr i
      done;
      !found)
    sources

(** [comment_blanking_breakers sources] — the MULTI-SOURCE breaker verdict for
    comment blanking: [true] iff blanking must be suppressed. All non-definition
    breakers ([comment_semantics_breaker]'s catcode/short-verb/ xparse/\verb
    arms) are unconditional. Definition-family breakers get the
    DEFINITION-LIVENESS refinement (measured on the frame, 2026-09-01/02): a
    custom-verbatim DEFINITION whose env name never appears in [\begin{..}]
    across ANY probed source has no body whose %-semantics blanking could
    corrupt — the flagship T2 rescue (2507.08906v1) carries exactly such an
    unused [\newtcblisting], and treating it as a breaker forfeits a measured
    rescue for zero protection. A USED definition stays a breaker (the fr_cmt_m1
    fixture pins this at exit level: its [code] env is used, so blanking stays
    suppressed and the CJK inside stays live). Malformed definitions surface as
    the unusable name "!" and suppress (fail-closed). *)
let compute_comment_blanking_breakers (sources : string list) : bool =
  let hard s =
    (* comment_semantics_breaker minus the liveness-eligible definition arms *)
    comment_semantics_breaker s
    &&
    let defined = defined_verbatim_env_names s in
    defined = []
    ||
    (* re-check: does any NON-definition arm fire? Cheapest exact test: blank
       the definition COMMANDS out and re-run the full breaker. *)
    let b = Bytes.of_string s in
    List.iter
      (fun d ->
        let dl = String.length d in
        let i = ref 0 in
        let n = Bytes.length b in
        while !i + dl <= n do
          if Bytes.sub_string b !i dl = d then (
            Bytes.fill b !i dl ' ';
            i := !i + dl)
          else incr i
        done)
      [
        "\\lstnewenvironment";
        "\\DefineVerbatimEnvironment";
        "\\CustomVerbatimEnvironment";
        "\\RecustomVerbatimEnvironment";
        "\\newtcblisting";
        "\\NewTCBListing";
      ];
    comment_semantics_breaker (Bytes.unsafe_to_string b)
  in
  List.exists hard sources
  ||
  let defined = List.concat_map defined_verbatim_env_names sources in
  List.exists (fun name -> name = "!" || env_name_used sources name) defined

(* 2026-11-27 (belt work, design prt): [comment_blanking_breakers] is memoised
   on PHYSICAL equality of the source strings. One --compile-check asks it about
   the same strings several times (the classification view, the readiness parse,
   the ENC region, ...), and it is the costliest scan of the comment channel
   (measured: about 80 ms on a 300 KB constructed input on a loaded laptop,
   against a few ms for the vcu walk). Correctness is unconditional, as for the
   vcu cache above: a pure function of immutable strings, and a different list
   simply misses. Four entries, most recent first. *)
let _cbb_cache : (string list * bool) list ref = ref []

let comment_blanking_breakers (sources : string list) : bool =
  let same l =
    List.compare_lengths l sources = 0 && List.for_all2 ( == ) l sources
  in
  match List.find_opt (fun (l, _) -> same l) !_cbb_cache with
  | Some (_, r) -> r
  | None ->
      let r = compute_comment_blanking_breakers sources in
      _cbb_cache :=
        (sources, r)
        :: (match !_cbb_cache with a :: b :: c :: _ -> [ a; b; c ] | l -> l);
      r

(* 2026-11-28 (final fix round, review false_ready F3): the last-backslash
   dead-tail cuts ([root_eod_tail_cut], [child_dead_tail_cut]) are gone. Their
   condition 7 ("no '#', so no macro can take the final \end{document} as an
   argument") was false: \newcommand\gobble[1]{} and the kernel's \@gobble take
   arguments with no '#', and the run can still end later through an active
   character (review a11-a16, d07: rc 1). The tail after the stop is cut only
   where [tex_stop] below proves the stop. *)

(* [s] with every byte at or after [c], except CR and LF, set to ' '. Returns
   [s] itself when there is nothing to blank. *)
let blank_from (s : string) (c : int) : string =
  let n = String.length s in
  if c >= n then s
  else
    let b = Bytes.of_string s in
    for k = c to n - 1 do
      let ch = Bytes.get b k in
      if ch <> '\n' && ch <> '\r' then Bytes.set b k ' '
    done;
    Bytes.unsafe_to_string b

(** [benign_surplus_open_braces s] — OPEN-010: [true] iff the vcu-blanked source
    has a NET-POSITIVE brace imbalance that never dips negative AND every
    unmatched [{] sits in a BENIGN position, i.e. the surplus opens are bare
    groups that TeX closes silently at [\end] ("(\end occurred inside a group)",
    exit 0 — measured: 38/40 such real papers compile and the 2 failures are
    brace-unrelated). A position is FATAL — the function returns [false] — when
    the unmatched open:
    - sits inside a math range (an unclosed math group is an error-halt), or
    - immediately follows [}] (a second macro ARGUMENT — runaway risk), or
    - immediately follows a control word NOT in the argless whitelist
      ([\textbf{] unclosed is "Runaway argument", strong-fatal — measured; the
      whitelist carries only certainly-argument-less words, incl. the four
      measured rescue shapes [\medskip]/[\fi]/[\tableofcontents]/ [\newpage]: a
      MISSING entry degrades to over-rejection, a wrong entry would manufacture
      a false-READY, so nothing speculative goes in). Balanced sources and
      net-NEGATIVE/dipping sources return [false] (the latter are DELIM-002's
      fatal territory — the only live dip measured on the frame fails to
      compile). Whitespace (incl. newlines) is skipped when looking backwards:
      TeX's tokenizer does the same. *)
let benign_surplus_open_braces (s0 : string) : bool =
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
  let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let whitelist =
    [
      "medskip";
      "smallskip";
      "bigskip";
      "newpage";
      "clearpage";
      "pagebreak";
      "noindent";
      "indent";
      "par";
      "fi";
      "else";
      "relax";
      "centering";
      "raggedright";
      "raggedleft";
      "vfill";
      "hfill";
      "vfil";
      "hfil";
      "newline";
      "tableofcontents";
      "maketitle";
      "listoffigures";
      "listoftables";
      "quad";
      "qquad";
      "leavevmode";
      "unskip";
      "strut";
      "bigbreak";
      "medbreak";
      "smallbreak";
      "hline";
      "midrule";
      "toprule";
      "bottomrule";
    ]
  in
  (* unmatched-open stack over the blanked bytes, escape-aware exactly like
     DELIM-001's counter (skip any backslash-escaped pair). [close_to_open] maps
     every close brace to its matching open, so the position test below can
     CHAIN through `}`-adjacency: `{bare}{` is two bare groups (benign) while
     `\frac{a}{` chains to an argument-taking control word (fatal). *)
  let stack = ref [] in
  let dipped = ref false in
  let close_to_open : (int, int) Hashtbl.t = Hashtbl.create 64 in
  let i = ref 0 in
  while !i < n do
    let c = String.unsafe_get s !i in
    if c = '\\' && !i + 1 < n then i := !i + 2
    else (
      (if c = '{' then stack := !i :: !stack
       else if c = '}' then
         match !stack with
         | [] -> dipped := true
         | o :: r ->
             Hashtbl.replace close_to_open !i o;
             stack := r);
      incr i)
  done;
  let unmatched = List.rev !stack in
  if !dipped || unmatched = [] then false
  else
    let math = find_math_ranges s in
    let in_math p = List.exists (fun (a, e) -> p >= a && p < e) math in
    (* Position class of an OPEN brace at [p], chaining through a preceding `}`
       to ITS open (fuel-bounded): argument position iff the chain ends at a
       non-whitelisted control word. *)
    let rec open_is_bare fuel p =
      fuel > 0
      &&
      let q = ref (p - 1) in
      while
        !q >= 0
        &&
        let ch = String.unsafe_get s !q in
        ch = ' ' || ch = '\t' || ch = '\n' || ch = '\r'
      do
        decr q
      done;
      if !q < 0 then true
      else
        match String.unsafe_get s !q with
        | '}' -> (
            match Hashtbl.find_opt close_to_open !q with
            | Some o -> open_is_bare (fuel - 1) o
            | None -> false (* unmatched close before us: stay conservative *))
        | ch when is_letter ch ->
            let e = !q in
            let b = ref !q in
            while !b >= 0 && is_letter (String.unsafe_get s !b) do
              decr b
            done;
            if !b >= 0 && String.unsafe_get s !b = '\\' then (
              (* escaped-backslash parity: an even backslash run means the
                 backslash is LITERAL text, not a control-word intro *)
              let run = ref 0 in
              let k = ref (!b - 1) in
              while !k >= 0 && String.unsafe_get s !k = '\\' do
                incr run;
                decr k
              done;
              if !run land 1 = 1 then true (* literal \\word then { : bare *)
              else List.mem (String.sub s (!b + 1) (e - !b)) whitelist)
            else true (* plain word then { : bare group *)
        | _ -> true
    in
    let benign p = (not (in_math p)) && open_is_bare 64 p in
    List.for_all benign unmatched

(** [find_exempt_ranges s] — all byte ranges where typography/lexical rules must
    not fire: verbatim + comments + url targets
    ([find_verbatim_comment_url_ranges]) plus math ([find_math_ranges]).

    To detect math correctly, the verbatim/comment/url spans are first BLANKED
    to spaces (offsets preserved) and [find_math_ranges] is run on the blanked
    copy. [find_math_ranges] is itself context-blind about comments/verbatim, so
    a stray `$` in a comment would otherwise desync all downstream math pairing;
    blanking neutralises those bytes (a space is never a math toggle) without
    shifting any offset, so the math ranges are accurate outside protected
    regions. The result is sorted by start; overlaps are harmless for the
    existential [is_in_exempt_range] check.

    NB: callers use the memoised [find_exempt_ranges] wrapper below; this is the
    underlying computation. Its internal vcu call goes through the memoised
    [find_verbatim_comment_url_ranges], so that scan is shared too. *)
let compute_exempt_ranges (s : string) : (int * int) list =
  let vcu = find_verbatim_comment_url_ranges s in
  (* Since OPEN-097 [find_math_ranges] does this blanking itself, so the two
     paths can no longer disagree about what counts as math — which is exactly
     the asymmetry that hid the comment-blindness. It also shares the memo
     instead of re-scanning. *)
  let math = find_math_ranges s in
  List.sort (fun (a, _) (c, _) -> compare a c) (List.rev_append vcu math)

let _exempt_cache : (string * (int * int) list) option ref = ref None

(** Memoised [compute_exempt_ranges] — see the cache note above
    [find_verbatim_comment_url_ranges]. *)
let find_exempt_ranges (s : string) : (int * int) list =
  match !_exempt_cache with
  | Some (s', r) when s' == s -> r
  | _ ->
      let r = compute_exempt_ranges s in
      _exempt_cache := Some (s, r);
      r

(** [is_in_exempt_range ranges off] — true iff [off] is inside any exempt range.
    (Alias of the generic point-in-ranges test [is_in_math_range].) *)
let is_in_exempt_range = is_in_math_range

(** [blank_exempt s] — length-preserving copy of [s] with every exempt range
    (verbatim / comment / url / math) space-filled, newlines kept.

    OPEN-066. For a fix producer that READS a trigger anywhere in the source and
    writes somewhere ELSE — the [mk_usepackage_insert] family — the exempt layer
    is no protection at all: [mk_result_with_fix_exempt] drops edits that LAND
    in a protected range, but these edits land in the preamble. CJK-004 saw CJK
    inside a comment and injected [\usepackage{xeCJK}], which aborts under
    pdflatex; measured on 10 of 191 real roots.

    Detect on [blank_exempt s]; insert using the ORIGINAL [s], because the edit
    offset must index the real bytes. That is the same split REF-011 documents. *)
let blank_exempt (s : string) : string =
  let b = Bytes.of_string s in
  let n = Bytes.length b in
  List.iter
    (fun (a, z) ->
      let z = min z n in
      for i = max 0 a to z - 1 do
        if Bytes.get b i <> '\n' then Bytes.set b i ' '
      done)
    (find_exempt_ranges s);
  Bytes.to_string b

(** [find_dead_ranges s] — byte spans that pdflatex NEVER EXPANDS.

    OPEN-068. A DIFFERENT hole from [find_exempt_ranges], and the one that
    reopened the CJK-004 class after OPEN-066 had closed it. The exempt ranges
    are the regions whose bytes the AUTHOR wants left alone (verbatim, comment,
    url, math). These are the regions TEX ITSELF never reaches:

    - [\iffalse ... \else|\fi] — the standard comment-out-a-block idiom
    - [\if 0 ... \else|\fi] — the plain-TeX variant of the same
    - everything after [\endinput]
    - everything after the first [\end{document}]
    - [filecontents] / [filecontents*] bodies — written to a file, not typeset

    MEASURED at the pin (pdfTeX 3.141592653-2.6-1.40.29): a fixer that reads a
    trigger out of any of these five and injects [\usepackage{xeCJK}] into the
    preamble takes a document from rc 0 to rc 1, because xeCJK aborts under
    pdflatex. That is exactly the harm OPEN-066 measured on 10 of 191 real roots
    — in regions the OPEN-066 fix did not enumerate, because it listed
    author-verbatim region NAMES instead of asking whether TeX expands the byte.

    ⚠ DIRECTION OF ERROR. This deliberately OVER-approximates deadness, and is
    documented for the [mk_usepackage_insert] family ONLY, where over-
    approximating is the safe direction: calling a live span dead merely
    WITHHOLDS a package insertion (the state that shipped for years), while
    calling a dead span live CORRUPTS the document. Do NOT reuse it to suppress
    a DIAGNOSTIC without measuring first — there the error direction inverts,
    and 13.5% of the real corpus (393 of 2,916 files) carries content after
    [\end{document}], so the corpus move would be large. *)
let compute_dead_ranges (s : string) : (int * int) list =
  let n = String.length s in
  let skip = find_verbatim_comment_url_ranges s in
  let is_ws c = c = ' ' || c = '\t' || c = '\n' || c = '\r' || c = '\012' in
  let is_escaped idx =
    let rec count b acc =
      if b < 0 then acc
      else if String.unsafe_get s b = '\\' then count (b - 1) (acc + 1)
      else acc
    in
    count (idx - 1) 0 land 1 = 1
  in
  let starts pfx j =
    let pl = String.length pfx in
    j + pl <= n && String.sub s j pl = pfx
  in
  (* A control word ends at a non-letter, so [\fi] must not match inside
     [\fill], nor [\if] inside [\ifdefined]. *)
  let starts_cw pfx j =
    starts pfx j
    &&
    let k = j + String.length pfx in
    k >= n
    ||
    let c = String.unsafe_get s k in
    not ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'))
  in
  let skip_ws j =
    let k = ref j in
    while !k < n && is_ws (String.unsafe_get s !k) do
      incr k
    done;
    !k
  in
  (* From [j0] to the FIRST following [\else] or [\fi]. Under-approximates when
     a conditional is nested inside; see the direction-of-error note. *)
  let close_conditional j0 =
    let k = ref j0 and stop = ref (-1) in
    while !stop < 0 && !k < n do
      if is_in_exempt_range skip !k || is_escaped !k then incr k
      else if starts_cw "\\else" !k then stop := !k + 5
      else if starts_cw "\\fi" !k then stop := !k + 3
      else incr k
    done;
    if !stop >= 0 then !stop else n
  in
  let acc = ref [] in
  (* Pass 1: filecontents bodies. The environment writes its body verbatim to a
     file; nothing in it is typeset in THIS document. *)
  List.iter
    (fun env ->
      let bgn = "\\begin{" ^ env ^ "}" and fin = "\\end{" ^ env ^ "}" in
      let j = ref 0 in
      while !j < n do
        if starts bgn !j && not (is_escaped !j) then (
          let k = ref (!j + String.length bgn) and stop = ref (-1) in
          while !stop < 0 && !k < n do
            if starts fin !k then stop := !k + String.length fin else incr k
          done;
          let e = if !stop >= 0 then !stop else n in
          acc := (!j, e) :: !acc;
          j := e)
        else incr j
      done)
    [ "filecontents*"; "filecontents" ];
  (* Pass 2: conditionals, \endinput and the tail after \end{document}. *)
  let j = ref 0 and depth = ref 0 and halted = ref false in
  while (not !halted) && !j < n do
    if is_in_exempt_range skip !j || is_escaped !j then incr j
    else
      let c = String.unsafe_get s !j in
      if c = '{' then (
        incr depth;
        incr j)
      else if c = '}' then (
        if !depth > 0 then decr depth;
        incr j)
      else if !depth = 0 && starts_cw "\\iffalse" !j then (
        let e = close_conditional (!j + 8) in
        acc := (!j, e) :: !acc;
        j := e)
      else if
        !depth = 0
        && starts_cw "\\if" !j
        &&
        let k = skip_ws (!j + 3) in
        k < n && String.unsafe_get s k = '0'
      then (
        let e = close_conditional (!j + 3) in
        acc := (!j, e) :: !acc;
        j := e)
      else if !depth = 0 && starts_cw "\\endinput" !j then (
        (* \endinput ends the FILE: TeX reads nothing after it. *)
        acc := (!j, n) :: !acc;
        halted := true)
      else if starts "\\end" !j && starts "{document}" (skip_ws (!j + 4)) then (
        let e = skip_ws (!j + 4) + String.length "{document}" in
        acc := (e, n) :: !acc;
        halted := true)
      else incr j
  done;
  List.sort (fun (a, _) (c, _) -> compare a c) !acc

let _dead_cache : (string * (int * int) list) option ref = ref None

(** Memoised [compute_dead_ranges] — same physical-equality cache as
    [find_exempt_ranges]; the insert family calls it five times per document. *)
let find_dead_ranges (s : string) : (int * int) list =
  match !_dead_cache with
  | Some (s', r) when s' == s -> r
  | _ ->
      let r = compute_dead_ranges s in
      _dead_cache := Some (s, r);
      r

(** [blank_nonlive s] — [blank_exempt] plus [find_dead_ranges], length- and
    offset-preserving. The detection surface for a fix producer that reads a
    trigger ANYWHERE and writes to the PREAMBLE: such a rule must see only bytes
    that are both the author's live content AND expanded by TeX. *)
let blank_nonlive (s : string) : string =
  let b = Bytes.of_string (blank_exempt s) in
  let n = Bytes.length b in
  List.iter
    (fun (a, z) ->
      let z = min z n in
      for i = max 0 a to z - 1 do
        if Bytes.get b i <> '\n' then Bytes.set b i ' '
      done)
    (find_dead_ranges s);
  Bytes.to_string b

(* ── tex_stop: where pdfTeX stops reading the root (2026-11-27 belt, eod) ───

   Design: ~/.cache/lp-belt-2026-11-27/design/eod/design.txt as revised by
   check/eod/revised_design.txt (R1-R11; executable prototype
   check/eod/tools/rev_cut.py). This is a port of that prototype with the
   following differences, each strictly more conservative (it can only turn an
   [Ok] into an [Error]):

   - the real [comment_blanking_breakers] gate instead of the substring arms;

   - the real vcu ([compute_vcu_ranges_with], never the memoised wrapper, so
   [_vcu_cache] is never written with filecontents-blanked ranges);

   - a macro parameter #j anywhere in a body window (not only as the body's last
   item) has its argument checked, an argument group is checked in the context
   it was written in (so a #k inside it resolves to the caller's argument), an
   argument that is a root macro has its own body checked, and #1 of a macro
   with an optional argument is refused;

   - a control symbol whose character is a non-ASCII byte is refused;

   - \providecommand records Unknown (a package may already define the name, and
   then \providecommand does nothing).

   [tex_stop ~children source] = [Ok c] means: under trust base K' (revised
   design), pdfTeX reads no byte of [source] at offset >= c. Either it executes
   the \end{document} whose closing brace is byte c-1, or it stops at an earlier
   depth-0 \end{document} inside a conditional, and then the bytes between are
   brace-balanced. [Error reason] means undecided: the caller keeps today's
   behaviour. [children] are the texts of the closure files other than the
   root. *)

let tex_stop_max_bytes = 10 * 1024 * 1024
(* = Validators.max_input_bytes (pinned by test_compile_contract) *)

type ts_kind = TS_comment | TS_env of string | TS_verb | TS_url of bool

exception Ts_refuse of string

let ts_refuse fmt = Printf.ksprintf (fun m -> raise (Ts_refuse m)) fmt

let ts_set (l : string list) : (string, unit) Hashtbl.t =
  let t = Hashtbl.create ((2 * List.length l) + 1) in
  List.iter (fun x -> Hashtbl.replace t x ()) l;
  t

let ts_inert_envs = verbatim_envs @ [ "filecontents"; "filecontents*" ]
let ts_vcu_env_names = ts_set ts_inert_envs
let ts_not_verbatim_bodies = ts_set [ "alltt"; "listing" ]

let ts_stop_words =
  ts_set [ "stop"; "enddocument"; "@@end"; "dump"; "endinput" ]

let ts_child_stop_words = ts_set [ "stop"; "enddocument"; "@@end"; "dump" ]

let ts_hazard_words =
  ts_set
    [
      "@makeother";
      "dospecials";
      "obeylines";
      "obeyspaces";
      "active";
      "ExplSyntaxOn";
      "scantokens";
      "everyeof";
      "everypar";
      "everyhbox";
      "everyvbox";
      "everymath";
      "everydisplay";
      "everycr";
      "endlinechar";
      "MakeShortVerb";
      "DefineShortVerb";
      "lstMakeShortInline";
      "shorthandon";
      "useshorthands";
      "defineshorthand";
      "declare@shorthand";
      "initiate@active@char";
      "excludecomment";
      "includecomment";
      "specialcomment";
      "processcomment";
      "excludeversion";
      "includeversion";
      "markversion";
      "generalcomment";
      "comment";
      "endcomment";
      "verbatim";
      "endverbatim";
      "Verbatim";
      "endVerbatim";
      "BVerbatim";
      "endBVerbatim";
      "LVerbatim";
      "endLVerbatim";
      "lstlisting";
      "endlstlisting";
      "minted";
      "endminted";
      "alltt";
      "endalltt";
      "filecontents";
      "endfilecontents";
      "mintinline";
      "mint";
      "newminted";
      "newmint";
      "newmintinline";
      "DeclareUrlCommand";
      "urldef";
      "Verb";
      "SaveVerb";
      "UseVerb";
      "verbdef";
      "tcboxverb";
      "cprotect";
      "cprotEnv";
      "verb";
      "lstinline";
    ]

let ts_urlish = ts_set [ "url"; "nolinkurl"; "path"; "href" ]

let ts_forbidden_names =
  ts_set
    [
      "fi";
      "else";
      "or";
      "unless";
      "end";
      "enddocument";
      "document";
      "begin";
      "stop";
      "dump";
      "endinput";
      "@@end";
      "verb";
      "verbatim";
      "endverbatim";
      "comment";
      "endcomment";
      "csname";
      "endcsname";
      "catcode";
      "@checkend";
      "input";
      "@@input";
      "include";
      "par";
      (* R9 *)
      "url";
      "nolinkurl";
      "path";
      "href";
      "lstinline";
      "Verb";
      (* R3 *)
      "bgroup";
      "egroup";
    ]

let ts_def_cmds = ts_set [ "def"; "gdef"; "edef"; "xdef" ]
let ts_let_cmds = ts_set [ "let"; "futurelet" ]

let ts_newcmd =
  ts_set
    [ "newcommand"; "renewcommand"; "providecommand"; "DeclareRobustCommand" ]

let ts_xparse_cmd =
  ts_set
    [
      "NewDocumentCommand";
      "RenewDocumentCommand";
      "ProvideDocumentCommand";
      "DeclareDocumentCommand";
      "NewExpandableDocumentCommand";
      "RenewExpandableDocumentCommand";
      "ProvideExpandableDocumentCommand";
      "DeclareExpandableDocumentCommand";
    ]

let ts_xparse_env =
  ts_set
    [
      "NewDocumentEnvironment";
      "RenewDocumentEnvironment";
      "ProvideDocumentEnvironment";
      "DeclareDocumentEnvironment";
    ]

let ts_envdef =
  ts_set
    [
      "newenvironment";
      "renewenvironment";
      "provideenvironment";
      "NewEnviron";
      "RenewEnviron";
    ]

let ts_namecon_1 =
  ts_set
    [
      "@nameuse";
      "@namedef";
      "csuse";
      "csdef";
      "csgdef";
      "csedef";
      "csxdef";
      "cslet";
      "UseName";
      "usename";
      "@namelet";
    ]

let ts_namecon_2 = ts_set [ "csletcs"; "letcs" ]
let ts_deny_if = ts_set [ "iff" ]

let ts_safe_envs =
  ts_set
    [
      "equation";
      "equation*";
      "eqnarray";
      "eqnarray*";
      "displaymath";
      "math";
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
      "titlepage";
      "thebibliography";
      (* R4 *)
      "list";
      "trivlist";
    ]

let ts_argless_l =
  [
    "clearpage";
    "cleardoublepage";
    "newpage";
    "par";
    "relax";
    "vfill";
    "vfil";
    "maketitle";
    "printbibliography";
    "printindex";
    "appendix";
    "noindent";
    "bigskip";
    "medskip";
    "smallskip";
    "fi";
    "tableofcontents";
    "listoffigures";
    "listoftables";
    "makeatother";
    "makeatletter";
    "centering";
    "hfill";
    "protect";
  ]

let ts_argless = ts_set ts_argless_l

let ts_onearg =
  ts_set
    [
      "bibliography";
      "bibliographystyle";
      "input";
      "include";
      "nocite";
      "label";
      "vspace";
      "addvspace";
      "enlargethispage";
      "thispagestyle";
      "pagestyle";
      "textbf";
      "textit";
      "emph";
      "texttt";
      "textrm";
      "textsf";
      "textsc";
      "textup";
      "textsl";
      "textmd";
      "underline";
      "mbox";
      "fbox";
      "footnote";
      "footnotetext";
      "thanks";
      "marginpar";
      "section";
      "subsection";
      "subsubsection";
      "paragraph";
      "subparagraph";
      "chapter";
      "part";
      "caption";
      "ref";
      "pageref";
      "cite";
      "hspace";
      "author";
      "title";
      "date";
      "centerline";
    ]

let ts_env_cmd_base =
  [
    "figure";
    "table";
    "minipage";
    "tabular";
    "array";
    "equation";
    "eqnarray";
    "displaymath";
    "math";
    "center";
    "flushleft";
    "flushright";
    "itemize";
    "enumerate";
    "description";
    "list";
    "trivlist";
    "quote";
    "quotation";
    "verse";
    "picture";
    "titlepage";
    "thebibliography";
    "theindex";
    "abstract";
    "lrbox";
    "document";
    "tabbing";
    "@float";
    "@dblfloat";
  ]

let ts_inputish =
  ts_set
    [
      "InputIfFileExists";
      "@input";
      "@@input";
      "@iinput";
      "subfile";
      "subfileinclude";
      "includefrom";
      "inputfrom";
      "subincludefrom";
      "subinputfrom";
      "LoadClass";
      "LoadClassWithOptions";
      "RequirePackageWithOptions";
    ]

(* R1: the owner-owned arity list (revised design K'(c)). *)
let ts_extra_arity : (string, int) Hashtbl.t =
  let t = Hashtbl.create 64 in
  List.iter
    (fun (k, a) -> Hashtbl.replace t k a)
    [
      ("item", 0);
      ("qed", 0);
      ("qedhere", 0);
      ("today", 0);
      ("LaTeX", 0);
      ("TeX", 0);
      ("ldots", 0);
      ("dots", 0);
      ("cdots", 0);
      ("hline", 0);
      ("newline", 0);
      ("indent", 0);
      ("square", 0);
      ("Box", 0);
      ("alpha", 0);
      ("beta", 0);
      ("gamma", 0);
      ("delta", 0);
      ("epsilon", 0);
      ("in", 0);
      ("le", 0);
      ("leq", 0);
      ("ge", 0);
      ("geq", 0);
      ("infty", 0);
      ("includegraphics", 1);
      ("bibitem", 1);
      ("setcounter", 2);
      ("addtocounter", 2);
      ("setlength", 2);
      ("addtolength", 2);
      ("IfFileExists", 3);
      ("end", 1);
      ("begin", 1);
      ("begingroup", 0);
      ("endgroup", 0);
      ("else", 0);
      ("or", 0);
      ("iff", 0);
      ("newcommand", 2);
      ("renewcommand", 2);
      ("providecommand", 2);
      ("newenvironment", 3);
      ("renewenvironment", 3);
      ("newtheorem", 2);
      ("usepackage", 1);
      ("RequirePackage", 1);
      ("documentclass", 1);
      ("DeclareMathOperator", 2);
      ("newlength", 1);
      ("newcounter", 1);
      ("def", 2);
      ("gdef", 2);
      ("edef", 2);
      ("xdef", 2);
      ("let", 2);
      ("~", 0);
    ];
  t

(* tokens a test reads UNEXPANDED (\if and \ifcat expand theirs) *)
let ts_if_operands w = match w with "ifx" -> 2 | "ifdefined" -> 1 | _ -> 0

let ts_cs_arity (c : char) : int option =
  match c with
  | '\\' | '%' | '&' | '#' | '$' | '_' | '{' | '}' | ' ' | ',' | ';' | '!' | '/'
  | '@' | '-' | ']' | ')' | '[' | '(' ->
      Some 0
  | '\'' | '`' | '^' | '"' | '~' | '=' | '.' -> Some 1
  | _ -> None

let ts_noopt =
  ts_set
    (List.filter (fun w -> w <> "printbibliography") ts_argless_l
    @ [
        "in";
        "notin";
        "ni";
        "subset";
        "subseteq";
        "supset";
        "supseteq";
        "cup";
        "cap";
        "times";
        "cdot";
        "le";
        "leq";
        "ge";
        "geq";
        "to";
        "mapsto";
        "mid";
        "left";
        "right";
        "big";
        "Big";
        "bigg";
        "Bigg";
        "bigl";
        "bigr";
        "Bigl";
        "Bigr";
        "biggl";
        "biggr";
        "Biggl";
        "Biggr";
        "middle";
        "colon";
        "equiv";
        "approx";
        "sim";
        "pm";
        "mp";
        "setminus";
        "quad";
        "qquad";
        "alpha";
        "beta";
        "gamma";
        "delta";
        "epsilon";
        "lambda";
        "mu";
        "sigma";
        "tau";
        "theta";
        "omega";
        "Omega";
        "infty";
        "ldots";
        "cdots";
        "dots";
        "lbrack";
        "rbrack";
      ])

let ts_mem t k = Hashtbl.mem t k
let ts_max_line = 10000
let ts_is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
let ts_is_cw_letter c = ts_is_letter c || c = '@'
let ts_is_ws c = c = ' ' || c = '\t' || c = '\r' || c = '\n' || c = '\012'

let ts_escaped (s : string) (i : int) : bool =
  let rec go j acc =
    if j >= 0 && String.unsafe_get s j = '\\' then go (j - 1) (acc + 1) else acc
  in
  go (i - 1) 0 land 1 = 1

let ts_is_lit (t : string) : bool =
  t <> ""
  && String.for_all
       (fun c ->
         ts_is_letter c
         || (c >= '0' && c <= '9')
         || c = '_'
         || c = '.'
         || c = '/'
         || c = '-')
       t

let ts_starts_if (w : string) =
  String.length w >= 2 && w.[0] = 'i' && w.[1] = 'f'

(* Exactly one well-formed UTF-8 scalar value in s[a, b] (inclusive). *)
let ts_one_utf8 (s : string) (a : int) (b : int) : bool =
  let len = b - a + 1 in
  let byte k = Char.code (String.unsafe_get s k) in
  let cont k = byte k land 0xC0 = 0x80 in
  if len < 2 || len > 4 then false
  else
    let b0 = byte a in
    match len with
    | 2 -> b0 >= 0xC2 && b0 <= 0xDF && cont (a + 1)
    | 3 ->
        let b1 = byte (a + 1) in
        cont (a + 1)
        && cont (a + 2)
        && ((b0 = 0xE0 && b1 >= 0xA0)
           || (b0 >= 0xE1 && b0 <= 0xEC)
           || (b0 = 0xED && b1 <= 0x9F)
           || b0 = 0xEE
           || b0 = 0xEF)
    | _ ->
        let b1 = byte (a + 1) in
        cont (a + 1)
        && cont (a + 2)
        && cont (a + 3)
        && ((b0 = 0xF0 && b1 >= 0x90)
           || (b0 >= 0xF1 && b0 <= 0xF3)
           || (b0 = 0xF4 && b1 <= 0x8F))

(* The kind of the vcu range that starts at [a] (vcu ranges start at their
   opener: '%', \begin, \verb/\lstinline, \url{/\nolinkurl{/\path{/\href{). *)
let ts_range_kind (s : string) (a : int) : ts_kind =
  let n = String.length s in
  if s.[a] = '%' then TS_comment
  else if sub_eq s a "\\begin" then (
    let q = ref (a + 6) and nl = ref 0 and go = ref true in
    while !go && !q < n do
      match s.[!q] with
      | ' ' | '\t' -> incr q
      | ('\n' | '\r') when !nl = 0 ->
          incr nl;
          if s.[!q] = '\r' && !q + 1 < n && s.[!q + 1] = '\n' then q := !q + 2
          else incr q
      | _ -> go := false
    done;
    if !q < n && s.[!q] = '{' then
      match String.index_from_opt s (!q + 1) '}' with
      | Some j -> TS_env (String.sub s (!q + 1) (j - !q - 1))
      | None -> TS_env ""
    else TS_env "")
  else if sub_eq s a "\\verb" || sub_eq s a "\\lstinline" then TS_verb
  else TS_url (sub_eq s a "\\href")

type ts_frame = {
  f_c0 : int;
  mutable f_opens : string list; (* stack, head = innermost *)
  mutable f_bad : string list; (* stack, head = last closed-but-not-open *)
  mutable f_brk : int;
  mutable f_par : int;
  mutable f_ig : int;
  mutable f_ms : int; (* R5: 0 text, 1 inline, 2 display *)
  mutable f_bk : int; (* R2: pending [ scans *)
  f_tag : int; (* 0 untagged, 1 env begin code, 2 env end code *)
}

let ts_new_frame c0 tag =
  {
    f_c0 = c0;
    f_opens = [];
    f_bad = [];
    f_brk = 0;
    f_par = 0;
    f_ig = 0;
    f_ms = 0;
    f_bk = 0;
    f_tag = tag;
  }

type ts_def =
  | Ts_def of { arity : int; opt : bool; lo : int; hi : int }
  | Ts_unknown

type ts_unit =
  | U_rng of bool (* an \href range: still needs its second argument *)
  | U_grp of int * int (* '{' offset, '}' offset *)
  | U_opt
  | U_param of int
  | U_cw of string
  | U_cs of char
  | U_ch

(* A unit together with the window it was read in: a #k inside an argument group
   resolves to the argument of THAT window's macro. *)
type ts_ctx = {
  cx_body : bool;
  cx_opt : bool;
  cx_args : (ts_unit * ts_ctx) array;
}

let ts_top_ctx = { cx_body = false; cx_opt = false; cx_args = [||] }

type ts_scan_out = Ts_cut of int | Ts_child of string list * string list

(* 2026-11-28 (final fix round, review false_not_ready F1): a ^^ sequence of the
   vcu-blanked view refuses only when its decoded byte is harmful
   ([Utf8_wf.harmful_hathat_at]): a ^^J in \typeout, a ^^e9 in text, change
   nothing this scan models. A ^^ at the end of a line or of the input decodes
   TeX's appended end-of-line character (a letter): harmful. *)
let ts_harmful_hathat (v : string) (i : int) : bool =
  let n = String.length v in
  i + 2 >= n
  || v.[i + 2] = '\n'
  || v.[i + 2] = '\r'
  || Utf8_wf.harmful_hathat_at v i

(* One scan (revised design 2.1-2.10). [root] selects the root rules (stop words
   incl. \endinput, the candidate) or the child rules (2.10, R7a). *)
let ts_scan ?dirs ~(root : bool) ~(extdefs : string list)
    ~(extenv : string list) (s : string) : ts_scan_out =
  let ranges = compute_vcu_ranges_with ~envs:ts_inert_envs s in
  let n = String.length s in
  let v =
    let b = Bytes.of_string s in
    List.iter
      (fun (a, e) ->
        for k = a to min e n - 1 do
          let ch = Bytes.get b k in
          if ch <> '\n' && ch <> '\r' then Bytes.set b k ' '
        done)
      ranges;
    Bytes.unsafe_to_string b
  in
  let kinds = List.map (fun (a, e) -> (a, e, ts_range_kind s a)) ranges in
  let rstart = Hashtbl.create 16 in
  List.iter (fun (a, e, k) -> Hashtbl.replace rstart a (e, k)) kinds;
  let nc =
    Array.of_list
      (List.filter_map
         (fun (a, e, k) ->
           match k with
           | TS_comment -> None
           | TS_url h -> Some (a, e, h)
           | _ -> Some (a, e, false))
         kinds)
  in
  (* the non-comment range containing [q], by binary search on the sorted,
     disjoint vcu ranges *)
  let range_at q =
    let lo = ref 0 and hi = ref (Array.length nc - 1) and res = ref None in
    while !res = None && !lo <= !hi do
      let mid = (!lo + !hi) / 2 in
      let a, e, h = nc.(mid) in
      if q < a then hi := mid - 1
      else if q >= e then lo := mid + 1
      else res := Some (a, h)
    done;
    !res
  in
  let d = ref 0 and c = ref 0 in
  let frames : ts_frame list ref = ref [] in
  let main : string list ref = ref [] in
  let seen_bd = ref false in
  let thm : (string, unit) Hashtbl.t = Hashtbl.create 8 in
  let rootdefs : (string, ts_def) Hashtbl.t = Hashtbl.create 16 in
  List.iter (fun k -> Hashtbl.replace rootdefs k Ts_unknown) extdefs;
  let main_m = ts_new_frame 0 0 in
  let envcmd = ts_set ts_env_cmd_base in
  List.iter (fun k -> Hashtbl.replace envcmd k ()) extenv;
  let envcmd_defined = Hashtbl.create 8 in
  let uni_defs = ref false in
  let pair_pos : (int, int) Hashtbl.t = Hashtbl.create 8 in
  let stash : ts_frame option ref = ref None in
  let top () = match !frames with f :: _ -> f | [] -> main_m in
  let line_bounds str p =
    let a = ref p in
    while !a > 0 && str.[!a - 1] <> '\n' && str.[!a - 1] <> '\r' do
      decr a
    done;
    let e = ref p in
    while !e < String.length str && str.[!e] <> '\n' && str.[!e] <> '\r' do
      incr e
    done;
    (!a, !e)
  in
  let skip_ws_ctrl q =
    let q = ref q and nl = ref 0 and ok = ref true and go = ref true in
    while !go && !q < n do
      match v.[!q] with
      | ' ' | '\t' -> incr q
      | ('\n' | '\r') as ch ->
          if !nl >= 1 then (
            ok := false;
            go := false)
          else (
            incr nl;
            incr q;
            if ch = '\r' && !q < n && v.[!q] = '\n' then incr q)
      | _ -> go := false
    done;
    (!q, !ok)
  in
  let read_brace_name q =
    let q, ok = skip_ws_ctrl q in
    if (not ok) || q >= n || v.[q] <> '{' then (None, q)
    else
      let j = ref (q + 1) in
      while
        !j < n
        &&
        let x = v.[!j] in
        x <> '}' && x <> '{' && x <> '\\' && x <> '\n' && x <> '\r'
      do
        incr j
      done;
      if !j >= n || v.[!j] <> '}' then (None, q)
      else (Some (String.sub v (q + 1) (!j - q - 1)), !j + 1)
  in
  let read_cs_at q =
    if q < n && v.[q] = '\\' && q + 1 < n then
      let r = q + 1 in
      if ts_is_cw_letter v.[r] then (
        let r = ref r in
        while !r < n && ts_is_cw_letter v.[!r] do
          incr r
        done;
        (Some (String.sub v (q + 1) (!r - q - 1)), !r))
      else (Some (String.make 1 v.[q + 1]), q + 2)
    else if q < n && v.[q] = '~' then (Some "~", q + 1)
    else (None, q)
  in
  let read_cs q =
    let q = ref q in
    while
      !q < n && (v.[!q] = ' ' || v.[!q] = '\t' || v.[!q] = '\n' || v.[!q] = '\r')
    do
      incr q
    done;
    if !q < n && v.[!q] = '{' then (
      let r = ref (!q + 1) in
      while !r < n && (v.[!r] = ' ' || v.[!r] = '\t') do
        incr r
      done;
      match read_cs_at !r with
      | None, _ -> (None, !q)
      | Some nm, e ->
          let e = ref e in
          while !e < n && (v.[!e] = ' ' || v.[!e] = '\t') do
            incr e
          done;
          if !e >= n || v.[!e] <> '}' then (None, !q) else (Some nm, !e + 1))
    else read_cs_at !q
  in
  let forbidden = function
    | None -> true
    | Some nm -> ts_starts_if nm || ts_mem ts_forbidden_names nm
  in
  (* q at '{' -> Some (inner_start, end_after_close) on v *)
  let group_span q =
    if q >= n || v.[q] <> '{' then None
    else
      let depth = ref 0 and k = ref q and res = ref None in
      while !res = None && !k < n do
        let ch = v.[!k] in
        if ch = '\\' then k := !k + 2
        else (
          if ch = '{' then incr depth
          else if ch = '}' then (
            decr depth;
            if !depth = 0 then res := Some (q + 1, !k + 1));
          incr k)
      done;
      !res
  in
  let check_literal_name bs =
    let t = String.trim bs in
    String.iter
      (fun ch ->
        if
          not
            (ts_is_letter ch
            || (ch >= '0' && ch <= '9')
            || String.contains "@.:_/- *" ch)
        then ts_refuse "constructed name is not a literal")
      t;
    if
      forbidden (Some t)
      || ts_mem envcmd t
      || String.length t > 3
         && String.sub t 0 3 = "end"
         && ts_mem envcmd (String.sub t 3 (String.length t - 3))
    then ts_refuse "constructed name is forbidden: %S" t
  in
  (* R1: argument units before p, right to left (at most 12) *)
  let units_back p lo body =
    let out = ref [] and cnt = ref 0 in
    let push u =
      out := u :: !out;
      incr cnt
    in
    let q = ref (p - 1) in
    (try
       while !q >= lo && !cnt < 12 do
         while !q >= lo && ts_is_ws v.[!q] && range_at !q = None do
           decr q
         done;
         if !q < lo then raise Exit;
         match range_at !q with
         | Some (ra, h) ->
             push (U_rng h);
             q := ra - 1
         | None ->
             let ch = v.[!q] in
             if ch = '}' && not (ts_escaped v !q) then (
               let bd = ref 0 and k = ref !q and found = ref false in
               while (not !found) && !k >= lo do
                 let x = v.[!k] in
                 if x = '}' && not (ts_escaped v !k) then incr bd
                 else if x = '{' && not (ts_escaped v !k) then (
                   decr bd;
                   if !bd = 0 then found := true);
                 if not !found then decr k
               done;
               if not !found then ts_refuse "unit walk: '}' unmatched";
               push (U_grp (!k, !q));
               q := !k - 1)
             else if
               ch = ']'
               && not
                    (!q >= 1 && v.[!q - 1] = '\\' && not (ts_escaped v (!q - 1)))
             then (
               let k = ref (!q - 1) in
               while
                 !k >= lo
                 &&
                 let x = v.[!k] in
                 x <> '[' && x <> '{' && x <> '}'
               do
                 decr k
               done;
               if !k >= lo && v.[!k] = '[' then (
                 push U_opt;
                 q := !k - 1)
               else (
                 push U_ch;
                 decr q))
             else if
               body
               && ch >= '1'
               && ch <= '9'
               && !q - 1 >= lo
               && v.[!q - 1] = '#'
               && not (ts_escaped v (!q - 1))
             then (
               push (U_param (Char.code ch - 48));
               q := !q - 2)
             else if ts_is_cw_letter ch then (
               let r = ref !q in
               while !r >= lo && ts_is_cw_letter v.[!r] do
                 decr r
               done;
               if !r >= lo && v.[!r] = '\\' && not (ts_escaped v !r) then (
                 push (U_cw (String.sub v (!r + 1) (!q - !r)));
                 q := !r - 1)
               else (
                 push U_ch;
                 decr q))
             else if
               !q - 1 >= lo && v.[!q - 1] = '\\' && not (ts_escaped v (!q - 1))
             then (
               push (U_cs ch);
               q := !q - 2)
             else if ch = '~' then (
               push (U_cw "~");
               decr q)
             else if Char.code ch >= 0x80 then (
               if !uni_defs then
                 ts_refuse
                   "unit walk: a non-ASCII character before the stop while \
                    Unicode characters are defined";
               let k = ref !q in
               while
                 !k >= lo
                 && (let b = Char.code v.[!k] in
                     b >= 0x80 && b <= 0xBF)
                 && !q - !k < 3
               do
                 decr k
               done;
               if not (!k >= lo && ts_one_utf8 v !k !q) then
                 ts_refuse "unit walk: invalid UTF-8 before the stop";
               if
                 !k - 1 >= lo
                 && v.[!k - 1] = '\\'
                 && not (ts_escaped v (!k - 1))
               then ts_refuse "unit walk: control symbol with a non-ASCII byte";
               push U_ch;
               q := !k - 1)
             else (
               push U_ch;
               decr q)
       done
     with Exit -> ());
    List.rev !out
  in
  let arity_of w =
    match Hashtbl.find_opt rootdefs w with
    | Some Ts_unknown ->
        ts_refuse "unit walk: \\%s is (re)defined with an unknown arity" w
    | Some (Ts_def dd) ->
        ((dd.arity - if dd.opt then 1 else 0), Some (dd.lo, dd.hi, dd.opt))
    | None -> (
        if ts_mem ts_argless w then (0, None)
        else if ts_mem ts_onearg w then (1, None)
        else
          match Hashtbl.find_opt ts_extra_arity w with
          | Some a -> (a, None)
          | None ->
              if ts_starts_if w then (2, None)
              else
                ts_refuse
                  "unit walk: \\%s within 9 units of the stop has no known \
                   arity"
                  w)
  in
  (* R1 window: no command within 9 argument units before [p] may still need an
     argument. [ctx] is the window's own context (body flag, optional-arg flag,
     the units its macro took as arguments). *)
  let rec window_ok ?(cand = false) ~p ~lo ~depth ~(ctx : ts_ctx) () =
    if depth > 4 then ts_refuse "unit walk: macro nesting deeper than 4";
    let us = Array.of_list (units_back p lo ctx.cx_body) in
    let nu = Array.length us in
    let skip = Array.make nu false in
    Array.iteri
      (fun idx u ->
        match u with
        | U_cw w when ts_if_operands w > 0 ->
            let j = ref (idx - 1) and left = ref (ts_if_operands w) in
            while !j >= 0 && !left > 0 do
              (match us.(!j) with
              | U_opt -> ()
              | _ ->
                  skip.(!j) <- true;
                  decr left);
              decr j
            done
        | _ -> ())
      us;
    let k = ref 0 in
    try
      for idx = 0 to nu - 1 do
        match us.(idx) with
        | U_opt -> ()
        | u -> (
            incr k;
            if !k > 9 then raise Exit;
            if not skip.(idx) then
              match u with
              | U_grp (o, cl)
                when String.sub v (o + 1) (cl - o - 1) = "document"
                     && idx + 1 < nu
                     && us.(idx + 1) = U_cw "begin" ->
                  if !k = 1 && depth = 0 && (not ctx.cx_body) && lo = 0 && cand
                  then
                    ts_refuse
                      "empty document body (no page is shipped: rc 0, no PDF)";
                  raise Exit
              | U_cw w -> (
                  let ar, rd = arity_of w in
                  if ar > !k - 1 then
                    ts_refuse
                      "pending argument: \\%s needs %d argument(s), %d unit(s) \
                       follow"
                      w ar (!k - 1);
                  match rd with
                  | Some (blo, bhi, bopt) ->
                      (* the units after the macro, in source order, that it
                         takes as its mandatory arguments *)
                      let after = ref [] in
                      for j = idx - 1 downto 0 do
                        match us.(j) with
                        | U_opt -> ()
                        | x -> after := (x, ctx) :: !after
                      done;
                      let after = Array.of_list (List.rev !after) in
                      let mine =
                        Array.sub after 0 (min ar (Array.length after))
                      in
                      window_ok ~p:bhi ~lo:blo ~depth:(depth + 1)
                        ~ctx:{ cx_body = true; cx_opt = bopt; cx_args = mine }
                        ()
                  | None -> ())
              | U_cs x -> (
                  match ts_cs_arity x with
                  | None ->
                      ts_refuse
                        "unit walk: control symbol \\%c has no known arity" x
                  | Some ar ->
                      if ar > !k - 1 then
                        ts_refuse "pending argument of control symbol \\%c" x)
              | U_rng true ->
                  if !k - 1 < 1 then
                    ts_refuse "pending argument: \\href's second argument"
              | U_param j -> check_param ~depth ~ctx ~k:!k j
              | _ -> ())
      done
    with Exit -> ()
  (* a parameter #j at unit position k of a body window: its argument, as
     substituted, must not leave a pending command (strict generalisation of the
     revised design's "body ends with #j" rule) *)
  and check_param ~depth ~ctx ~k j =
    let idx = if ctx.cx_opt then j - 2 else j - 1 in
    if ctx.cx_opt && j = 1 then
      ts_refuse "macro body uses its optional parameter near the stop";
    if idx < 0 || idx >= Array.length ctx.cx_args then
      ts_refuse "macro body uses an optional or unknown parameter near the stop";
    let a, actx = ctx.cx_args.(idx) in
    match a with
    | U_grp (o, cl) ->
        window_ok ~p:cl ~lo:(o + 1) ~depth:(depth + 1) ~ctx:actx ()
    | U_cw w -> (
        let ar, rd = arity_of w in
        match rd with
        | Some (blo, bhi, bopt) ->
            if ar <> 0 then
              ts_refuse "macro argument is a root macro that takes arguments";
            window_ok ~p:bhi ~lo:blo ~depth:(depth + 1)
              ~ctx:{ cx_body = true; cx_opt = bopt; cx_args = [||] }
              ()
        | None ->
            if ar > k - 1 then
              ts_refuse "macro argument is a command needing arguments")
    | U_cs x -> (
        match ts_cs_arity x with
        | Some ar when ar <= k - 1 -> ()
        | _ ->
            ts_refuse "macro argument is a control symbol needing an argument")
    | U_param j2 -> check_param ~depth:(depth + 1) ~ctx:actx ~k j2
    | U_rng true -> if k - 1 < 1 then ts_refuse "pending \\href argument"
    | _ -> ()
  in
  let vrule a e name =
    if ts_mem ts_not_verbatim_bodies name then
      ts_refuse "alltt/listing env (vcu blanks a live body)";
    let endp = "\\end{" ^ name ^ "}" in
    let el = String.length endp in
    let closed = e - a >= el && e <= n && String.sub s (e - el) el = endp in
    if name = "filecontents" || name = "filecontents*" then (
      if
        (* R6: the kernel ends the body at the first exact \end{name} and
           IGNORES the rest of that line *)
        closed
      then (
        let t = ref e in
        while !t < n && (s.[!t] = ' ' || s.[!t] = '\t') do
          incr t
        done;
        if not (!t >= n || s.[!t] = '\n' || s.[!t] = '\r') then
          ts_refuse "text after \\end{%s} on its line (kernel ignores it)" name))
    else if closed then (
      let cs = e - el in
      if not (cs = 0 || s.[cs - 1] = '\n' || s.[cs - 1] = '\r') then
        ts_refuse "verbatim-like close \\end{%s} not at line start" name;
      let t = ref e in
      while !t < n && s.[!t] = ' ' do
        incr t
      done;
      if not (!t >= n || s.[!t] = '\n' || s.[!t] = '\r') then
        ts_refuse "text after \\end{%s} on its line" name;
      (* no "\end" [ \t]+ "{name}" inside the range *)
      let k = ref a in
      while !k + 4 <= cs do
        if sub_eq s !k "\\end" then (
          let t = ref (!k + 4) in
          while !t < cs && (s.[!t] = ' ' || s.[!t] = '\t') do
            incr t
          done;
          if !t > !k + 4 && sub_eq s !t ("{" ^ name ^ "}") && !t < cs then
            ts_refuse "spaced \\end {%s} inside the range" name);
        incr k
      done)
  in
  let catcode_at_ok e =
    (* \s*(`\\@|`@|64)\s*=?\s*(11|12)(?![0-9]) on the raw source *)
    let q = ref e in
    let sp () =
      while !q < n && ts_is_ws s.[!q] do
        incr q
      done
    in
    sp ();
    let ok_target =
      if sub_eq s !q "`\\@" then (
        q := !q + 3;
        true)
      else if sub_eq s !q "`@" then (
        q := !q + 2;
        true)
      else if sub_eq s !q "64" then (
        q := !q + 2;
        true)
      else false
    in
    ok_target
    &&
    (sp ();
     if !q < n && s.[!q] = '=' then incr q;
     sp ();
     (sub_eq s !q "11" || sub_eq s !q "12")
     && (!q + 2 >= n || not (s.[!q + 2] >= '0' && s.[!q + 2] <= '9')))
  in
  let record_def name q arity opt =
    match (name, arity) with
    | Some nm, Some ar when not (Hashtbl.mem rootdefs nm) -> (
        let q = ref q in
        while !q < n && ts_is_ws v.[!q] do
          incr q
        done;
        match group_span !q with
        | Some (lo, e) ->
            Hashtbl.replace rootdefs nm
              (Ts_def { arity = ar; opt; lo; hi = e - 1 })
        | None -> Hashtbl.replace rootdefs nm Ts_unknown)
    | Some nm, _ -> Hashtbl.replace rootdefs nm Ts_unknown
    | None, _ -> ()
  in
  let param_text_ok pt =
    (* (#[1-9])* *)
    let l = String.length pt in
    l mod 2 = 0
    &&
    let ok = ref true in
    for i = 0 to (l / 2) - 1 do
      if pt.[2 * i] <> '#' || pt.[(2 * i) + 1] < '1' || pt.[(2 * i) + 1] > '9'
      then ok := false
    done;
    !ok
  in
  let spec_has str chars =
    String.exists (fun ch -> String.contains chars ch) str
  in
  let result = ref None in
  let cand_seen = ref false in
  let i = ref 0 in
  while !result = None && !i < n do
    let i0 = !i in
    (match Hashtbl.find_opt rstart i0 with
    | Some (e, k) when k <> TS_comment -> (
        (match k with TS_env nm -> vrule i0 e nm | _ -> ());
        if !c > 0 then ts_refuse "verbatim/url range inside a conditional";
        (match k with
        | TS_env _ | TS_verb ->
            if !d > 0 then ts_refuse "verbatim range inside a brace group"
        | _ -> ());
        if
          List.exists
            (fun m ->
              (not (ts_mem ts_safe_envs m))
              && m <> "document"
              && not (Hashtbl.mem thm m))
            !main
        then
          ts_refuse
            "verbatim/url range inside a possibly collecting environment";
        (* R11: the range must not be a pending command's argument *)
        window_ok ~p:i0 ~lo:0 ~depth:0 ~ctx:ts_top_ctx ();
        match k with
        | TS_url _ when !d > 0 ->
            let body = String.sub s i0 (min e n - i0) in
            let nbs = ref 0 in
            String.iter (fun x -> if x = '\\' then incr nbs) body;
            if String.contains body '%' || !nbs > 1 then
              ts_refuse "url range with %% or \\ inside a brace group"
        | _ -> ())
    | _ -> ());
    let ch = v.[i0] in
    if ch = '^' && i0 + 1 < n && v.[i0 + 1] = '^' && ts_harmful_hathat v i0 then
      ts_refuse "^^ notation";
    if ch = '{' then (
      let tag = Option.value (Hashtbl.find_opt pair_pos i0) ~default:0 in
      frames := ts_new_frame !c tag :: !frames;
      incr d;
      i := i0 + 1)
    else if ch = '}' then (
      if !d = 0 then ts_refuse "brace dip (extra })";
      let fr = List.hd !frames in
      frames := List.tl !frames;
      decr d;
      if !c <> fr.f_c0 then
        ts_refuse "conditional unbalanced inside a brace group";
      if fr.f_bk > 0 then
        ts_refuse "pending [ optional argument not closed inside a brace group";
      if fr.f_tag = 1 then (
        if fr.f_bad <> [] || fr.f_brk < 0 || fr.f_par < 0 || fr.f_ig < 0 then
          ts_refuse "environment begin code closes what it did not open";
        stash := Some fr)
      else if fr.f_tag = 2 && !stash <> None then (
        let b = Option.get !stash in
        stash := None;
        (* begin opened [A; B] (stack [B; A]); end must close B then A *)
        if fr.f_opens <> [] || fr.f_bad <> List.rev b.f_opens then
          ts_refuse "environment begin/end code do not pair their environments";
        List.iter
          (fun nm ->
            if not (ts_mem ts_safe_envs nm || Hashtbl.mem thm nm) then
              ts_refuse
                "environment %S opened by an environment definition is not in \
                 SAFE_ENVS"
                nm)
          b.f_opens;
        if
          b.f_ms <> fr.f_ms
          || b.f_brk + fr.f_brk <> 0
          || b.f_par + fr.f_par <> 0
          || b.f_ig + fr.f_ig <> 0
        then ts_refuse "environment begin/end code do not pair their math")
      else (
        if fr.f_opens <> [] || fr.f_bad <> [] then
          ts_refuse "environment unbalanced inside a brace group";
        if fr.f_ms <> 0 || fr.f_brk <> 0 || fr.f_par <> 0 then
          ts_refuse "math shift unbalanced inside a brace group";
        if fr.f_ig <> 0 then
          ts_refuse "\\bgroup/\\egroup unbalanced inside a brace group");
      i := i0 + 1)
    else if ch = '$' then
      let t = top () in
      let two = i0 + 1 < n && v.[i0 + 1] = '$' in
      if t.f_ms = 0 then (
        t.f_ms <- (if two then 2 else 1);
        i := i0 + if two then 2 else 1)
      else if t.f_ms = 1 then (
        t.f_ms <- 0;
        i := i0 + 1)
      else (
        if not two then ts_refuse "single $ inside display math";
        t.f_ms <- 0;
        i := i0 + 2)
    else if ch = '[' then (
      (* R2: a '[' that may open an optional argument still being scanned *)
      let q = ref (i0 - 1) in
      while !q >= 0 && ts_is_ws v.[!q] do
        decr q
      done;
      let pend =
        if !q < 0 then false
        else if v.[!q] = '*' || v.[!q] = '}' || v.[!q] = ']' then true
        else if
          !q >= 1
          && v.[!q] = '\\'
          && v.[!q - 1] = '\\'
          && not (ts_escaped v (!q - 1))
        then true
        else if ts_is_cw_letter v.[!q] then (
          let r = ref !q in
          while !r >= 0 && ts_is_cw_letter v.[!r] do
            decr r
          done;
          if !r >= 0 && v.[!r] = '\\' && not (ts_escaped v !r) then
            let w0 = String.sub v (!r + 1) (!q - !r) in
            match Hashtbl.find_opt rootdefs w0 with
            | None -> not (ts_mem ts_noopt w0)
            | Some (Ts_def dd) -> dd.opt
            | Some Ts_unknown -> true
          else false)
        else false
      in
      if pend then (top ()).f_bk <- (top ()).f_bk + 1;
      i := i0 + 1)
    else if ch = ']' then (
      let t = top () in
      if t.f_bk > 0 then t.f_bk <- t.f_bk - 1;
      i := i0 + 1)
    else if ch <> '\\' then i := i0 + 1
    else
      match read_cs_at i0 with
      | None, _ -> i := i0 + 1
      | Some nm, e when not (ts_is_cw_letter nm.[0]) ->
          let t = top () in
          (match nm.[0] with
          | '[' -> t.f_brk <- t.f_brk + 1
          | ']' -> t.f_brk <- t.f_brk - 1
          | '(' -> t.f_par <- t.f_par + 1
          | ')' -> t.f_par <- t.f_par - 1
          | _ -> ());
          if
            !frames = []
            && (main_m.f_brk < 0
               || main_m.f_par < 0
               || main_m.f_brk > 1
               || main_m.f_par > 1)
          then ts_refuse "display/inline math delimiters out of order";
          i := e
      | Some w, e ->
          if ts_starts_if w && not (ts_mem ts_deny_if w) then incr c
          else if w = "fi" then (
            decr c;
            if !c < 0 then ts_refuse "extra \\fi";
            match !frames with
            | f :: _ when !c < f.f_c0 ->
                ts_refuse
                  "\\fi closes a conditional opened outside its brace group"
            | _ -> ());
          if root && ts_mem ts_stop_words w then
            ts_refuse "stop word \\%s before \\end{document}" w;
          if (not root) && ts_mem ts_child_stop_words w then
            ts_refuse "stop word \\%s in an \\input child" w;
          if ts_mem ts_hazard_words w then ts_refuse "hazard word \\%s" w;
          if w = "DeclareUnicodeCharacter" || w = "newunicodechar" then
            uni_defs := true;
          if w = "bgroup" || w = "egroup" then (
            let t = top () in
            t.f_ig <- (t.f_ig + if w = "bgroup" then 1 else -1);
            if !frames = [] && main_m.f_ig < 0 then
              ts_refuse "\\egroup without \\bgroup at depth 0";
            i := e)
          else (
            if ts_mem ts_inputish w then
              ts_refuse "file-input form the closure does not resolve: \\%s" w;
            (* 2026-11-28 (final fix round): a file directive that TeX provably
               executes — at depth 0, outside every conditional, environment
               that may collect its body and pending [ argument, before any
               \end{document} candidate, and no command within the R1 window
               before it can take it as an argument *)
            (match dirs with
            | Some l
              when root
                   && !d = 0
                   && !c = 0
                   && !frames = []
                   && (not !cand_seen)
                   && main_m.f_bk <= 0
                   && (w = "input"
                      || w = "include"
                      || w = "import"
                      || w = "subimport")
                   && List.for_all
                        (fun m ->
                          ts_mem ts_safe_envs m
                          || m = "document"
                          || Hashtbl.mem thm m)
                        !main
                   &&
                   try
                     window_ok ~p:i0 ~lo:0 ~depth:0 ~ctx:ts_top_ctx ();
                     true
                   with Ts_refuse _ -> false ->
                l := i0 :: !l
            | _ -> ());
            if w = "input" then (
              if e < n && v.[e] = '{' then
                match group_span e with
                | Some (a, ge) when ts_is_lit (String.sub v a (ge - 1 - a)) ->
                    ()
                | _ -> ts_refuse "\\input{..} target is not a literal file name"
              else
                let q = ref e in
                while !q < n && (v.[!q] = ' ' || v.[!q] = '\t') do
                  incr q
                done;
                let r = ref !q in
                while
                  !r < n
                  &&
                  let x = v.[!r] in
                  ts_is_letter x
                  || (x >= '0' && x <= '9')
                  || x = '_'
                  || x = '.'
                  || x = '/'
                  || x = '-'
                do
                  incr r
                done;
                if !r = !q then
                  ts_refuse "\\input form the closure does not resolve");
            (if w = "include" then
               match if e < n && v.[e] = '{' then group_span e else None with
               | Some (a, ge) when ts_is_lit (String.sub v a (ge - 1 - a)) -> ()
               | _ -> ts_refuse "\\include form the closure does not resolve");
            (if w = "import" || w = "subimport" then
               let q = if e < n && v.[e] = '*' then e + 1 else e in
               if not (q < n && v.[q] = '{' && group_span q <> None) then
                 ts_refuse "\\%s form the closure does not resolve" w);
            let is_envcmd = ts_mem envcmd w in
            let is_endenvcmd =
              w <> "end"
              && String.length w > 3
              && String.sub w 0 3 = "end"
              && ts_mem envcmd (String.sub w 3 (String.length w - 3))
            in
            if is_envcmd || is_endenvcmd then (
              (* R4: environment command forms *)
              let nm4 =
                if is_envcmd then w else String.sub w 3 (String.length w - 3)
              in
              if nm4 = "document" then
                ts_refuse "command form of the document environment";
              (if is_envcmd then
                 match !frames with
                 | f :: _ -> f.f_opens <- nm4 :: f.f_opens
                 | [] -> main := nm4 :: !main
               else
                 match !frames with
                 | f :: _ -> (
                     match f.f_opens with
                     | x :: rest when x = nm4 -> f.f_opens <- rest
                     | _ -> f.f_bad <- nm4 :: f.f_bad)
                 | [] -> (
                     match !main with
                     | x :: rest when x = nm4 -> main := rest
                     | _ ->
                         if root then
                           ts_refuse
                             "\\end%s does not match the open environment" nm4));
              i := e)
            else if ts_mem ts_urlish w then
              ts_refuse "\\%s in a form vcu does not model" w
            else (
              if w = "catcode" && not (catcode_at_ok e) then
                ts_refuse "\\catcode other than the @ forms";
              if w = "newif" then
                match read_cs e with
                | Some t, e2 when ts_starts_if t && not (ts_mem ts_deny_if t) ->
                    i := e2
                | _ -> ts_refuse "\\newif with an unusual name"
              else (
                (if w = "newtheorem" then
                   match read_brace_name e with
                   | Some t, _ ->
                       Hashtbl.replace thm t ();
                       Hashtbl.replace envcmd t ();
                       Hashtbl.replace envcmd_defined t ()
                   | None, _ -> ());
                if ts_mem ts_def_cmds w then (
                  let t, e2 = read_cs e in
                  if forbidden t then
                    ts_refuse "\\%s of a forbidden or unreadable name" w;
                  let q = ref e2 in
                  while !q < n && v.[!q] <> '{' do
                    incr q
                  done;
                  let pt = String.sub v e2 (!q - e2) in
                  let pt =
                    match t with
                    | Some nm when ts_is_cw_letter nm.[0] ->
                        let k = ref 0 in
                        while
                          !k < String.length pt
                          && (pt.[!k] = ' '
                             || pt.[!k] = '\t'
                             || pt.[!k] = '\r'
                             || pt.[!k] = '\n')
                        do
                          incr k
                        done;
                        String.sub pt !k (String.length pt - !k)
                    | _ -> pt
                  in
                  if not (param_text_ok pt) then
                    ts_refuse "\\%s with a delimited parameter text %S" w pt;
                  record_def t !q (Some (String.length pt / 2)) false;
                  i := e2)
                else if ts_mem ts_let_cmds w then (
                  let t, e2 = read_cs e in
                  if forbidden t then ts_refuse "\\let of a forbidden name";
                  (match t with
                  | Some nm -> Hashtbl.replace rootdefs nm Ts_unknown
                  | None -> ());
                  let q = ref e2 in
                  while !q < n && (v.[!q] = ' ' || v.[!q] = '\t') do
                    incr q
                  done;
                  if !q < n && v.[!q] = '=' then (
                    incr q;
                    if !q < n && v.[!q] = ' ' then incr q);
                  if w = "futurelet" then (
                    let t2, q2 = read_cs !q in
                    if forbidden t2 then
                      ts_refuse "\\futurelet with a forbidden name";
                    q := q2);
                  if !q < n && String.contains "${}&#^_" v.[!q] then
                    ts_refuse
                      "\\let to a special character (implicit $ { } & # ^ _)";
                  match read_cs_at !q with
                  | Some t3, q3 ->
                      if forbidden (Some t3) then
                        ts_refuse "\\let to a forbidden meaning \\%s" t3;
                      i := q3
                  | None, _ -> i := !q)
                else if ts_mem ts_newcmd w || ts_mem ts_xparse_cmd w then (
                  let q = if e < n && v.[e] = '*' then e + 1 else e in
                  let t, e2 = read_cs q in
                  if forbidden t then
                    ts_refuse "command definition of a forbidden name";
                  if ts_mem ts_newcmd w then (
                    let qq = ref e2 in
                    while !qq < n && ts_is_ws v.[!qq] do
                      incr qq
                    done;
                    let ar = ref (Some 0) and op = ref false in
                    if !qq < n && v.[!qq] = '[' then (
                      (* \[\s*([0-9])\s*\] *)
                      let r = ref (!qq + 1) in
                      while !r < n && ts_is_ws v.[!r] do
                        incr r
                      done;
                      if !r < n && v.[!r] >= '0' && v.[!r] <= '9' then (
                        let dgt = Char.code v.[!r] - 48 in
                        incr r;
                        while !r < n && ts_is_ws v.[!r] do
                          incr r
                        done;
                        if !r < n && v.[!r] = ']' then (
                          ar := Some dgt;
                          qq := !r + 1;
                          while !qq < n && ts_is_ws v.[!qq] do
                            incr qq
                          done;
                          if !qq < n && v.[!qq] = '[' then (
                            op := true;
                            while !qq < n && v.[!qq] <> ']' do
                              incr qq
                            done;
                            incr qq))
                        else ar := None)
                      else ar := None);
                    (* \providecommand does nothing when a package already
                       defines the name: its arity is unknown here *)
                    if w = "providecommand" then ar := None;
                    record_def t !qq !ar !op)
                  else (
                    (match t with
                    | Some nm -> Hashtbl.replace rootdefs nm Ts_unknown
                    | None -> ());
                    let q = ref e2 in
                    while !q < n && ts_is_ws v.[!q] do
                      incr q
                    done;
                    match group_span !q with
                    | None -> ts_refuse "xparse spec not readable"
                    | Some (a, ge) ->
                        if spec_has (String.sub v a (ge - 1 - a)) "urRdDbv" then
                          ts_refuse
                            "xparse spec with a delimited/verbatim argument");
                  i := if t <> None then e2 else e)
                else if ts_mem ts_envdef w || ts_mem ts_xparse_env w then (
                  let t, e2 =
                    read_brace_name (if e < n && v.[e] = '*' then e + 1 else e)
                  in
                  (match t with
                  | None -> ts_refuse "environment definition unreadable"
                  | Some nm when nm = "document" || ts_mem ts_vcu_env_names nm
                    ->
                      ts_refuse
                        "environment definition of document or a verbatim-like \
                         name"
                  | Some nm ->
                      Hashtbl.replace envcmd nm ();
                      Hashtbl.replace envcmd_defined nm ());
                  if ts_mem ts_xparse_env w then (
                    let q = ref e2 in
                    while !q < n && ts_is_ws v.[!q] do
                      incr q
                    done;
                    match group_span !q with
                    | None -> ts_refuse "xparse env spec not readable"
                    | Some (a, ge) ->
                        if spec_has (String.sub v a (ge - 1 - a)) "urRdDbv" then
                          ts_refuse
                            "xparse env spec with a delimited/verbatim/body \
                             argument");
                  if
                    w = "newenvironment"
                    || w = "renewenvironment"
                    || w = "provideenvironment"
                    || ts_mem ts_xparse_env w
                  then (
                    let q = ref e2 in
                    let skipws () =
                      while !q < n && ts_is_ws v.[!q] do
                        incr q
                      done
                    in
                    skipws ();
                    if ts_mem ts_xparse_env w then
                      q :=
                        match group_span !q with
                        | Some (_, ge) -> ge
                        | None -> n
                    else
                      for _ = 1 to 2 do
                        if !q < n && v.[!q] = '[' then (
                          while !q < n && v.[!q] <> ']' do
                            incr q
                          done;
                          incr q;
                          skipws ())
                      done;
                    skipws ();
                    match group_span !q with
                    | Some (_, g1e) ->
                        let q2 = ref g1e in
                        while !q2 < n && ts_is_ws v.[!q2] do
                          incr q2
                        done;
                        if group_span !q2 <> None then (
                          Hashtbl.replace pair_pos !q 1;
                          Hashtbl.replace pair_pos !q2 2)
                    | None -> ());
                  i := e2)
                else if w = "csname" then (
                  let k =
                    let rec find j =
                      if j + 10 > n then -1
                      else if sub_eq v j "\\endcsname" then j
                      else find (j + 1)
                    in
                    find e
                  in
                  let _, le = line_bounds v e in
                  if k < 0 || k > le then
                    ts_refuse "\\csname without \\endcsname on its line";
                  check_literal_name (String.sub v e (k - e));
                  i := k + 10)
                else if ts_mem ts_namecon_1 w || ts_mem ts_namecon_2 w then (
                  let q = ref e in
                  for _ = 1 to if ts_mem ts_namecon_2 w then 2 else 1 do
                    while !q < n && (v.[!q] = ' ' || v.[!q] = '\t') do
                      incr q
                    done;
                    match group_span !q with
                    | None -> ts_refuse "\\%s argument not a brace group" w
                    | Some (a, ge) ->
                        check_literal_name (String.sub v a (ge - 1 - a));
                        q := ge
                  done;
                  i := e)
                else if w = "begin" then (
                  match read_brace_name e with
                  | None, _ -> ts_refuse "\\begin not followed by {name}"
                  | Some name, e2 ->
                      (if !d = 0 then (
                         if name = "document" then (
                           if !seen_bd || !main <> [] || !c <> 0 then
                             ts_refuse
                               "\\begin{document} repeated, nested or \
                                conditional";
                           seen_bd := true);
                         main := name :: !main)
                       else
                         let f = List.hd !frames in
                         f.f_opens <- name :: f.f_opens);
                      i := e2)
                else if w = "end" then
                  match read_brace_name e with
                  | None, _ -> ts_refuse "\\end not followed by {name}"
                  | Some name, e2 ->
                      if !d > 0 then (
                        if name = "document" then
                          ts_refuse "\\end{document} inside a brace group";
                        let f = List.hd !frames in
                        (match f.f_opens with
                        | x :: rest when x = name -> f.f_opens <- rest
                        | _ -> f.f_bad <- name :: f.f_bad);
                        i := e2)
                      else if name = "document" && root then
                        if !c > 0 then (
                          (* executed or skipped: either way TeX stops at or
                             before a LATER certain candidate *)
                          cand_seen := true;
                          i := e2)
                        else (
                          if !main <> [ "document" ] then
                            ts_refuse
                              "environment stack at \\end{document} is [%s]"
                              (String.concat "; " (List.rev !main));
                          if
                            main_m.f_ms <> 0
                            || main_m.f_brk <> 0
                            || main_m.f_par <> 0
                          then ts_refuse "math mode open at \\end{document}";
                          if main_m.f_ig <> 0 then
                            ts_refuse "\\bgroup open at \\end{document}";
                          if main_m.f_bk > 0 then
                            ts_refuse
                              "a [ optional argument may still be scanning at \
                               \\end{document}";
                          window_ok ~cand:true ~p:i0 ~lo:0 ~depth:0
                            ~ctx:ts_top_ctx ();
                          let lb, le = line_bounds s i0 in
                          if le - lb > ts_max_line then
                            ts_refuse
                              "line holding \\end{document} longer than %d \
                               bytes"
                              ts_max_line;
                          result := Some e2)
                      else if name = "document" then
                        ts_refuse "\\end{document} in an \\input child"
                      else if not root then (
                        (match !main with
                        | x :: rest when x = name -> main := rest
                        | _ -> ());
                        i := e2)
                      else (
                        (match !main with
                        | x :: rest when x = name -> main := rest
                        | _ ->
                            ts_refuse
                              "\\end{%s} does not match the open environment"
                              name);
                        i := e2)
                else i := e)))
  done;
  (* "^^" anywhere in the scanned part (the byte loop above can step over the
     first '^' of a pair, e.g. after a control symbol \^) *)
  let scanned = match !result with Some cut -> min cut n | None -> n in
  (let k = ref 0 in
   while !k + 1 < scanned do
     if v.[!k] = '^' && v.[!k + 1] = '^' && ts_harmful_hathat v !k then
       ts_refuse "^^ notation";
     incr k
   done);
  match !result with
  | Some cut -> Ts_cut cut
  | None ->
      if root then ts_refuse "no certain \\end{document} found"
      else (
        (* R7a: a child must leave TeX exactly as it found it *)
        if
          !d <> 0
          || !c <> 0
          || !main <> []
          || main_m.f_ms <> 0
          || main_m.f_brk <> 0
          || main_m.f_par <> 0
          || main_m.f_ig <> 0
          || main_m.f_bk > 0
        then
          ts_refuse
            "an \\input child leaves a group, conditional, environment, math \
             or [ open";
        window_ok ~p:n ~lo:0 ~depth:0 ~ctx:ts_top_ctx ();
        let names =
          Hashtbl.fold (fun k _ acc -> k :: acc) rootdefs []
          @ Hashtbl.fold (fun k () acc -> k :: acc) thm []
          @ Hashtbl.fold (fun k () acc -> k :: acc) envcmd_defined []
        in
        Ts_child
          (names, Hashtbl.fold (fun k () acc -> k :: acc) envcmd_defined []))

let tex_stop_gen ?dirs ~(children : string list) (source : string) :
    (int, string) Stdlib.result =
  if comment_blanking_breakers (source :: children) then
    Error "comment-blanking breaker"
  else if sub_eq source 0 "%&" || sub_eq source 0 "\xef\xbb\xbf%&" then
    Error "first line starts with %& (format/options line)"
  else if String.length source > tex_stop_max_bytes then
    Error "input above the validator size cap"
  else
    try
      let kid_defs = ref [] and kid_envs = ref [] in
      List.iter
        (fun ch ->
          match ts_scan ~root:false ~extdefs:[] ~extenv:[] ch with
          | Ts_child (names, envs) ->
              kid_defs := names @ !kid_defs;
              kid_envs := envs @ !kid_envs
          | Ts_cut _ -> ())
        children;
      match
        ts_scan ?dirs ~root:true ~extdefs:!kid_defs ~extenv:!kid_envs source
      with
      | Ts_cut c -> Ok c
      | Ts_child _ -> Error "internal: child result for the root"
    with
    | Ts_refuse m -> Error m
    | Invalid_argument m | Failure m -> Error ("internal: " ^ m)
    | Not_found -> Error "internal: Not_found"

let tex_stop ~(children : string list) (source : string) :
    (int, string) Stdlib.result =
  tex_stop_gen ~children source

(* [tex_stop_directives ~children source] = [Ok (c, dirs)]: [tex_stop] proves
   the stop [c], and [dirs] are the offsets (of the backslash) of the root's
   \input / \include / \import / \subimport directives that TeX provably
   executes before it (2026-11-28 final fix round: the child ENC scan reads only
   those children). *)
let tex_stop_directives ~(children : string list) (source : string) :
    (int * int list, string) Stdlib.result =
  let l = ref [] in
  match tex_stop_gen ~dirs:l ~children source with
  | Ok c -> Ok (c, List.rev !l)
  | Error m -> Error m

let tex_stop_offset ~(children : string list) (source : string) : int option =
  Result.to_option (tex_stop ~children source)

(** [mk_result_with_fix_exempt ~id ~severity ~message ~count ~src ~fix] —
    exempt-aware constructor for character/whitespace fix producers. Drops every
    edit in [fix] whose start offset falls inside a verbatim / inline \verb /
    comment / url / math region of [src] (via [find_exempt_ranges]), then builds
    a [mk_result_with_fix] from what survives, or a plain [mk_result] if nothing
    does. [count] is supplied by the caller and is NOT touched — the diagnostic
    still tallies every occurrence (so default-mode lint and the differential
    are unchanged); only the FIX is withheld inside protected regions, where
    rewriting literal bytes (a 3-byte fullwidth char → ASCII, a control byte or
    BOM deleted, a tab expanded) would corrupt content the author wrote
    verbatim. Centralises the P3 exempt principle for the older CHAR/CJK/ENC/SPC
    producers that predate it (v27.1.4 verbatim-exemption safety fix). *)
let mk_result_with_fix_exempt ~id ~severity ~message ~count ~src ~fix =
  let exempt = find_exempt_ranges src in
  let fix' =
    List.filter
      (fun (e : Cst_edit.t) -> not (is_in_exempt_range exempt e.start_offset))
      fix
  in
  if fix' = [] then mk_result ~id ~severity ~message ~count
  else mk_result_with_fix ~id ~severity ~message ~count ~fix:fix'

(** [mk_result_with_fix_vcu_exempt ~id ~severity ~message ~count ~src ~fix] —
    the MATH-targeting counterpart of [mk_result_with_fix_exempt]. A rule that
    fixes inside math (e.g. MATH-014 `\frac`→`\tfrac`, SCRIPT-016 `''`→prime)
    finds its targets via [find_math_ranges], which treats a `$..$` written
    inside a `verbatim` / `\verb` / comment as math — so the fix would rewrite
    that literal source. This drops only edits inside the verbatim/comment/url
    ([find_verbatim_comment_url_ranges]) set, KEEPING genuine in-math edits (it
    must not use the full exempt set, which includes math). Count is untouched. *)
let mk_result_with_fix_vcu_exempt ~id ~severity ~message ~count ~src ~fix =
  let vcu = find_verbatim_comment_url_ranges src in
  let fix' =
    List.filter
      (fun (e : Cst_edit.t) -> not (is_in_exempt_range vcu e.start_offset))
      fix
  in
  if fix' = [] then mk_result ~id ~severity ~message ~count
  else mk_result_with_fix ~id ~severity ~message ~count ~fix:fix'

(** [candidates_drop_exempt src cands] — Bucket-C candidate counterpart of
    [mk_result_with_fix_exempt], for TEXT rules. Drops every candidate whose
    FIRST edit's start offset falls inside a verbatim / inline \verb / comment /
    url / math region of [src] (via [find_exempt_ranges]), so a suggestion is
    never offered against bytes the author wrote literally. A candidate with an
    EMPTY [c_edits] carries no offset and therefore CANNOT be located here, so
    it is KEPT — a rule that emits such a label-only candidate is responsible
    for its own exempt gating (see VERB-006). The diagnostic count is
    unaffected: the caller degrades to [mk_result] itself if the surviving
    candidate list is empty. *)
let candidates_drop_exempt (src : string) (cands : candidate_fix list) :
    candidate_fix list =
  let exempt = find_exempt_ranges src in
  List.filter
    (fun (c : candidate_fix) ->
      match c.c_edits with
      | (e : Cst_edit.t) :: _ -> not (is_in_exempt_range exempt e.start_offset)
      | [] -> true)
    cands

(** [candidates_drop_vcu_exempt src cands] — MATH-targeting counterpart of
    [candidates_drop_exempt] (mirrors [mk_result_with_fix_vcu_exempt]). Drops
    only candidates whose first edit lands in a verbatim / comment / url region
    ([find_verbatim_comment_url_ranges]), KEEPING genuine in-math candidates —
    for rules whose targets are themselves math (align / matrix environments),
    where the full exempt set (which includes math) would wrongly discard every
    candidate. Label-only candidates (empty [c_edits]) are kept for the rule to
    gate itself. *)
let candidates_drop_vcu_exempt (src : string) (cands : candidate_fix list) :
    candidate_fix list =
  let vcu = find_verbatim_comment_url_ranges src in
  List.filter
    (fun (c : candidate_fix) ->
      match c.c_edits with
      | (e : Cst_edit.t) :: _ -> not (is_in_exempt_range vcu e.start_offset)
      | [] -> true)
    cands

(** [is_ascii_context ?window ?candidate_bytes s off] — heuristic that returns
    [true] iff the byte window of size [window] (default 32) on each side of the
    candidate UTF-8 sequence at [off] (of length [candidate_bytes], default 3)
    is majority ASCII (bytes < 0x80). The candidate's own bytes are excluded
    from the tally so the multibyte sequence under inspection cannot dominate
    its own context decision.

    Used by CJK rules (CJK-001 fullwidth comma, CJK-002 fullwidth period) to
    gate fixes that swap CJK punctuation for ASCII equivalents. The rule still
    diagnoses every occurrence; the fix is suppressed when surrounding text is
    majority non-ASCII (i.e. the document genuinely uses CJK punctuation and the
    U+FF0x form is intentional). Ties (ascii = extended) resolve to [false] —
    only a strict ASCII majority triggers a fix. *)
let is_ascii_context ?(window = 32) ?(candidate_bytes = 3) (s : string)
    (off : int) : bool =
  let n = String.length s in
  let lo = max 0 (off - window) in
  let hi = min (n - 1) (off + candidate_bytes - 1 + window) in
  let ascii = ref 0 in
  let extended = ref 0 in
  for j = lo to hi do
    if j < off || j >= off + candidate_bytes then
      if Char.code (String.unsafe_get s j) < 0x80 then incr ascii
      else incr extended
  done;
  !ascii > !extended

(** [is_extended_context ?window ?candidate_bytes s off] — symmetric inverse of
    [is_ascii_context]. Returns [true] iff the surrounding window contains
    strictly more extended bytes (≥ 0x80) than ASCII bytes (< 0x80). The
    candidate's own bytes are excluded.

    Used by CJK-010 (half-width punctuation in full-width context) to gate the
    inverse fix: replace an ASCII punctuation byte with its fullwidth Unicode
    equivalent only when the surrounding text is genuinely CJK-heavy. Ties
    resolve to [false] — only a strict extended majority triggers a fix, so an
    isolated ASCII-context character won't be promoted to fullwidth on the
    strength of a single neighbouring CJK byte. *)
let is_extended_context ?(window = 32) ?(candidate_bytes = 3) (s : string)
    (off : int) : bool =
  let n = String.length s in
  let lo = max 0 (off - window) in
  let hi = min (n - 1) (off + candidate_bytes - 1 + window) in
  let ascii = ref 0 in
  let extended = ref 0 in
  for j = lo to hi do
    if j < off || j >= off + candidate_bytes then
      if Char.code (String.unsafe_get s j) < 0x80 then incr ascii
      else incr extended
  done;
  !extended > !ascii

(** [has_cyrillic_context ?window s off] — [true] iff a Cyrillic character
    (U+0400..U+04FF, encoded in UTF-8 as a lead byte 0xD0..0xD3 followed by a
    0x80..0xBF continuation byte) occurs within [window] bytes (default 32) on
    either side of [off].

    Used to make the Russian NBSP-before-em-dash producer (RU-001, inserts a
    NBSP) and its English-oriented inverse (SPC-033, removes that NBSP) mutually
    exclusive BY CONTEXT: RU-001 only emits its fix when this returns [true],
    SPC-033 only emits its fix when it returns [false]. The two producers run
    universally (unfiltered by language) in the [--apply-fixes] converge loop,
    so without this complementary gate they would oscillate forever (space→NBSP→
    space…). Neither rule's COUNT is affected — only the fix-set is gated. *)
let has_cyrillic_context ?(window = 32) (s : string) (off : int) : bool =
  let n = String.length s in
  let lo = max 0 (off - window) in
  let hi = min (n - 1) (off + window) in
  let rec scan j =
    if j >= hi then false
    else
      let c = Char.code (String.unsafe_get s j) in
      let d = Char.code (String.unsafe_get s (j + 1)) in
      if c >= 0xD0 && c <= 0xD3 && d >= 0x80 && d <= 0xBF then true
      else scan (j + 1)
  in
  scan lo

(* -- Conservative sentence-boundary detection (Bucket-B pilot) --
   [is_sentence_end_period s i] decides whether the ASCII `.` at byte offset [i]
   is a GENUINE end-of-sentence period, as opposed to an abbreviation dot, an
   initial, a decimal point, or part of an ellipsis. Deliberately CONSERVATIVE:
   returns [false] when unsure. *)
let sentence_abbreviations : (string, unit) Hashtbl.t =
  let tbl = Hashtbl.create 64 in
  List.iter
    (fun w -> Hashtbl.replace tbl w ())
    [
      "e.g";
      "i.e";
      "etc";
      "cf";
      "vs";
      "al";
      "viz";
      "resp";
      "approx";
      "fig";
      "eq";
      "ch";
      "sec";
      "tab";
      "no";
      "pp";
      "vol";
      "ed";
      "eds";
      "dr";
      "mr";
      "mrs";
      "ms";
      "prof";
      "st";
      "jr";
      "sr";
      "inc";
      "ltd";
      "co";
      "corp";
      "univ";
      "dept";
      "e";
      "i";
      "w";
      (* v27.1.15: months, titles, plurals, scholarly abbrevs (verify-driven) *)
      "jan";
      "feb";
      "mar";
      "apr";
      "jun";
      "jul";
      "aug";
      "sep";
      "sept";
      "oct";
      "nov";
      "dec";
      "gen";
      "sen";
      "gov";
      "col";
      "capt";
      "lt";
      "sgt";
      "rev";
      "rep";
      "mt";
      "ave";
      "rd";
      "hon";
      "pres";
      "supt";
      "adm";
      "cmdr";
      "messrs";
      "op";
      "cit";
      "ibid";
      "seq";
      "ff";
      "ca";
      "circa";
      "chap";
      "par";
      "sect";
      "art";
      "div";
      "nos";
      "vols";
      "figs";
      "eqs";
      "chaps";
      "secs";
      "min";
      "max";
    ];
  tbl

let is_ascii_letter (c : char) : bool =
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')

let is_ascii_digit_c (c : char) : bool = c >= '0' && c <= '9'

(* -- Common-English-word ALLOWLIST (Bucket-B word-frequency layer) --
   [is_sentence_end_period] now fires only when the word ending at the `.` is a
   REAL, frequent English word. This flips the predicate from a blocklist (which
   could not distinguish an unknown lowercase word from a lowercase dotted
   identifier such as `github.Com`, `obj.Method`, `numpy.Array`) to a positive
   allowlist: a sentence that ends in an uncommon technical word is a MISS
   (acceptable for an auto-fix), while a lowercase identifier — never a common
   English word — is never corrupted.

   The set is ~1500 of the most frequent English words, deliberately including
   the common academic / technical words that end sentences in papers (result,
   method, theorem, lemma, proof, value, function, figure, table, section,
   model, data, etc.). Stored lowercased. Words are grouped per source line only
   for readability; each line is whitespace-split at load. *)
let common_english_words : (string, unit) Hashtbl.t =
  let tbl = Hashtbl.create 4096 in
  let src =
    [
      "done finished complete ready above below shown given holds thus hence";
      "next then now here there today first second third final also since while";
      "when where what which done";
      (* general high-frequency function/content words *)
      "the be to of and a in that have it for not on with he as you do at this";
      "but his by from they we say her she or an will my one all would there";
      "their what so up out if about who get which go me when make can like \
       time";
      "no just him know take people into year your good some could them see \
       other";
      "than then now look only come its over think also back after use two how \
       our";
      "work first well way even new want because any these give day most us is \
       are";
      "was were been has had did does said made went gone being am being here \
       where";
      "why while very much many more less few little own same such each every \
       both";
      "under above below between within without across through during before \
       after";
      "again against always never often sometimes usually already still yet \
       ever";
      "however therefore thus hence moreover furthermore nevertheless otherwise";
      "instead indeed rather quite almost enough perhaps maybe likely certainly";
      "clearly simply merely mainly mostly partly fully wholly nearly roughly";
      "around near far away along behind beside beyond toward towards onto upon";
      "off down inside outside forward backward upward downward left right top";
      "bottom middle centre center side front rear edge corner end start begin";
      "began begun finish finished complete completed continue continued remain";
      "remained become became turn turned keep kept hold held bring brought";
      "carry carried move moved run ran walk walked stand stood sit sat lie lay";
      "put set let get got give given take taken made make find found lose lost";
      "win won buy bought sell sold pay paid send sent read write wrote written";
      "speak spoke spoken tell told ask asked answer answered call called name";
      "named show shown showed prove proved proven mean meant meaning follow";
      "follows followed leading led allow allowed enable enabled require \
       required";
      "provide provided produce produced obtain obtained observe observed note";
      "noted notice noticed consider considered assume assumed suppose supposed";
      "define defined describe described denote denoted derive derived apply";
      "applied compute computed calculate calculated estimate estimated measure";
      "measured evaluate evaluated verify verified confirm confirmed check \
       checked";
      "test tested compare compared contrast related relate relates depend";
      "depends increase increased decrease decreased reduce reduced improve";
      "improved extend extended generalize generalized represent represented";
      "denote denotes satisfy satisfies satisfied hold holds imply implies";
      "yield yields express expressed express solve solved analyze analyzed";
      (* academic / paper vocabulary — sentence-ending words in prose *)
      "result results method methods theorem theorems lemma lemmas proof proofs";
      "corollary proposition conjecture definition definitions example examples";
      "value values function functions figure figures table tables section";
      "sections chapter chapters model models data case cases form forms set";
      "sets point points space spaces time times work paper papers study \
       studies";
      "analysis system systems problem problems solution solutions approach";
      "approaches algorithm algorithms matrix matrices vector vectors number";
      "numbers equation equations variable variables parameter parameters";
      "constant constants field fields group groups ring domain range image";
      "graph graphs tree trees node nodes edge path paths cycle chain series";
      "sequence sequences limit limits bound bounds error errors rate rates";
      "sample samples population mean median mode variance distribution density";
      "probability event events state states process processes measure measures";
      "metric metrics norm scalar tensor operator operators map mapping element";
      "elements subset subsets member members class classes object objects type";
      "types property properties feature features factor factors term terms";
      "condition conditions assumption assumptions hypothesis theory theories";
      "framework frameworks structure structures pattern patterns behavior";
      "behaviour performance accuracy precision recall quality property scheme";
      "strategy strategies technique techniques procedure procedures step steps";
      "phase phases stage stages level levels layer layers scale scales unit \
       units";
      "component components module modules network networks input inputs output";
      "outputs signal signals source sources target targets label labels weight";
      "weights score scores cost costs loss gradient function derivative \
       integral";
      "sum product ratio proportion fraction percentage average total count \
       size";
      "length width height depth area volume mass force energy power speed";
      "velocity distance position location region area boundary interior \
       surface";
      (* more everyday content words that legitimately end sentences *)
      "man woman child children person world life hand part place home school";
      "state country city house room door word words page book books story";
      "question questions idea ideas fact facts reason reasons power light \
       water";
      "air land food money business company family friend friends group team";
      "member game war history art music science nature light dark color colour";
      "line lines order group face book eye head heart mind body voice sound";
      "picture story fact truth change effect cause result matter subject topic";
      "issue point view side matter thing things something nothing anything";
      "everything someone anyone everyone nobody bar aside apart alike alone";
      "big small large great high low long short old young early late easy hard";
      "true false right wrong open close full empty free whole half main real";
      "clear certain sure common general special particular important necessary";
      "possible available different similar equal exact precise correct valid";
      "simple complex basic final initial current recent future past present";
      "actual usual normal standard typical natural human social global local";
      "physical mental formal informal direct indirect positive negative active";
      (* v27.1.20 depth: common long-tail nouns/verbs/adverbs (real English
         only) *)
      "month months week weeks hour hours minute minutes second seconds moment";
      "morning evening night day days year years today yesterday tomorrow";
      "job jobs service services business industry market markets economy";
      "father mother parent parents family families friend community society";
      "law laws court government president leader leaders policy policies";
      "car cars road roads street city town village country nation region";
      "health medicine doctor patient hospital disease treatment care";
      "office building room rooms house home floor wall window street";
      "party event meeting conference session lecture talk presentation";
      "research analysis experiment observation measurement sample dataset";
      "teacher student education school class course lesson exam degree";
      "information knowledge understanding awareness insight evidence detail";
      "make makes take takes give gives find finds use uses work works call";
      "need needs feel feels become leave leaves put mean means keep begins";
      "help talk turn start shows hear play run move live believe hold bring";
      "happen write provide sit stand lose pay meet include continue learn";
      "lead understand watch follow stop create speak read allow add spend";
      "grow open walk win offer remember love consider appear buy wait serve";
      "die send expect build stay fall cut reach remain apply differ occur";
      "again once always never often sometimes usually already still soon";
      "later indeed instead rather quite very really almost enough perhaps";
      "kind sort type way ways part parts lot piece pieces bit range set";
    ]
  in
  List.iter
    (fun line ->
      List.iter
        (fun w -> if String.length w > 0 then Hashtbl.replace tbl w ())
        (String.split_on_char ' ' line))
    src;
  tbl

(* [?require_common]: when [true] (default), the word ending at the `.` must be
   in the common-English allowlist for a positive result. This is the SAFE mode
   used by the SPC-018 auto-fix (byte-editing) so that lowercase dotted
   identifiers are never corrupted. Non-editing consumers that only need
   high-recall sentence SEGMENTATION (e.g. the L4 style rules' [sentence_split])
   pass [~require_common:false] to keep the pre-allowlist recall — they never
   rewrite bytes, so a lowercase identifier boundary there is harmless. *)
let is_sentence_end_period ?(require_common = true) (s : string) (i : int) :
    bool =
  let n = String.length s in
  if i < 0 || i >= n || s.[i] <> '.' then false
  else if (i + 1 < n && s.[i + 1] = '.') || (i > 0 && s.[i - 1] = '.') then
    false
  else if
    i > 0
    && i + 1 < n
    && is_ascii_digit_c s.[i - 1]
    && is_ascii_digit_c s.[i + 1]
  then false
  else if i = 0 || not (is_ascii_letter s.[i - 1]) then false
  else
    let rec back j =
      if j > 0 && is_ascii_letter s.[j - 1] then back (j - 1) else j
    in
    let ws = back i in
    let word = String.sub s ws (i - ws) in
    let word_lc = String.lowercase_ascii word in
    if String.length word < 2 then false
      (* Abbreviation blocklist is checked FIRST: an abbreviation whose spelling
         coincides with a common word (e.g. `no`, `co`) must still SUPPRESS. *)
    else if Hashtbl.mem sentence_abbreviations word_lc then false
    else if word.[0] >= 'A' && word.[0] <= 'Z' then
      (* the word ending at the period starts with a capital: a proper noun, an
         initialism (Ph.D), or a dotted identifier (System.Console) — never
         auto-treat as a sentence end. Conservative: costs recall on sentences
         that end in a proper noun, but eliminates the identifier/initialism
         false-positive class. *)
      false
    else if require_common && not (Hashtbl.mem common_english_words word_lc)
    then
      (* Positive ALLOWLIST requirement (Bucket-B word-frequency layer): fire
         only when the lowercase word is a KNOWN common English word. A bare
         lowercase dotted identifier — `github.Com`, `obj.Method`, `numpy.Array`
         — is never a common word, so it is suppressed and never corrupted. A
         sentence ending in an uncommon technical word is a MISS, which is
         acceptable for an auto-fix: a false positive (identifier corruption) is
         far worse than a miss. *)
      false
    else
      let rec next j =
        if j >= n then true
        else if s.[j] = ' ' || s.[j] = '\t' then next (j + 1)
        else
          let c = s.[j] in
          c >= 'A' && c <= 'Z'
      in
      next (i + 1)

(* Tokenize LaTeX command names (with offsets) using Tokenizer_lite *)
let command_tokens (s : string) : (string * int) list =
  let module T = Tokenizer_lite in
  let toks = T.tokenize s in
  let n = String.length s in
  List.rev
  @@ List.fold_left
       (fun acc (t : T.tok) ->
         match t.kind with
         | T.Command ->
             let i = t.s + 1 in
             let k = ref i in
             while
               !k < n
               &&
               let ch = String.unsafe_get s !k in
               (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z')
             do
               incr k
             done;
             if !k > i then
               let name = String.sub s i (!k - i) in
               (name, t.s) :: acc
             else acc
         | _ -> acc)
       [] toks

(* Extract LaTeX command names from source, combining context and token scan *)
let extract_command_names (s : string) : string list =
  let ctx = Validators_context.get_post_commands () in
  let tokens = command_tokens s in
  let token_names = List.map fst tokens in
  if ctx = [] then token_names
  else
    let ctx_names_rev =
      List.fold_left
        (fun acc (pc : Validators_context.post_command) ->
          (* dedup within ctx, and drop any ctx name already seen by the token
             scan — the post-command summary and the literal token scan are two
             views of the same commands, so appending both double-counts. *)
          if
            List.exists (( = ) pc.name) acc
            || List.exists (( = ) pc.name) token_names
          then acc
          else pc.name :: acc)
        [] ctx
    in
    List.rev_append ctx_names_rev token_names

(* Helper: extract content blocks between \begin{env}...\end{env}

   DEPRECATED (Tier 2 Stage 2, V27_2 plan): this substring open/close scan is
   NOT comment/verbatim-aware and does NOT track nesting, so it matches a
   `\begin{env}` written inside a `%` comment or a verbatim/`\verb` span and can
   close the wrong `\end`. New code MUST use [Ast_semantic_state.environments] /
   [Ast_semantic_state.envs_named] (see [Validators_l2.ast_env_bodies] for the
   substring-materialising wrapper), which fixes both bug classes. Retained only
   for the not-yet-migrated legacy callers; the regex-vs-AST divergence on the
   lint corpus is pinned by scripts/tools/check_ast_parity.py. *)
let extract_env_blocks (env : string) (s : string) : string list =
  let open_tag = "\\begin{" ^ env ^ "}" in
  let close_tag = "\\end{" ^ env ^ "}" in
  let open_len = String.length open_tag in
  let close_len = String.length close_tag in
  let n = String.length s in
  let blocks = ref [] in
  let i = ref 0 in
  while !i <= n - open_len do
    if String.sub s !i open_len = open_tag then (
      let start = !i + open_len in
      (* skip optional [...] after \begin{lstlisting} *)
      let content_start = ref start in
      if !content_start < n && s.[!content_start] = '[' then (
        while !content_start < n && s.[!content_start] <> ']' do
          incr content_start
        done;
        if !content_start < n then incr content_start);
      (* find matching \end{env} *)
      let found = ref false in
      let j = ref !content_start in
      while !j <= n - close_len && not !found do
        if String.sub s !j close_len = close_tag then (
          blocks := String.sub s !content_start (!j - !content_start) :: !blocks;
          i := !j + close_len;
          found := true)
        else incr j
      done;
      if not !found then i := n)
    else incr i
  done;
  List.rev !blocks

(* [extract_env_block_ranges env s] — like [extract_env_blocks] but returns the
   absolute (content_start, content_end) byte range of each block body instead
   of the substring. Mirrors [extract_env_blocks]' open/close scan +
   optional-[...] skip byte-for-byte, so the bytes covered are identical — used
   by VERB-002 to emit edits at absolute offsets while keeping its
   substring-based count exact. *)
let extract_env_block_ranges (env : string) (s : string) : (int * int) list =
  let open_tag = "\\begin{" ^ env ^ "}" in
  let close_tag = "\\end{" ^ env ^ "}" in
  let open_len = String.length open_tag in
  let close_len = String.length close_tag in
  let n = String.length s in
  let blocks = ref [] in
  let i = ref 0 in
  while !i <= n - open_len do
    if String.sub s !i open_len = open_tag then (
      let start = !i + open_len in
      let content_start = ref start in
      if !content_start < n && s.[!content_start] = '[' then (
        while !content_start < n && s.[!content_start] <> ']' do
          incr content_start
        done;
        if !content_start < n then incr content_start);
      let found = ref false in
      let j = ref !content_start in
      while !j <= n - close_len && not !found do
        if String.sub s !j close_len = close_tag then (
          blocks := (!content_start, !j) :: !blocks;
          i := !j + close_len;
          found := true)
        else incr j
      done;
      if not !found then i := n)
    else incr i
  done;
  List.rev !blocks

(** [find_verbatim_comment_ranges s] — byte ranges covering ONLY literal
    verbatim blocks (`verbatim`/`lstlisting`/`minted` environment bodies) and
    percent line-comments. Unlike [find_verbatim_comment_url_ranges] it
    deliberately EXCLUDES url targets, so a producer whose whole purpose is to
    edit `\url{}` content (SPC-027) can still fire in prose while withholding
    edits that land inside a verbatim block or comment. The comment scan honours
    backslash-escaping (`\%` is a literal percent, not a comment). *)
let find_verbatim_comment_ranges (s : string) : (int * int) list =
  let n = String.length s in
  let ranges =
    List.concat_map
      (fun env -> extract_env_block_ranges env s)
      [ "verbatim"; "lstlisting"; "minted" ]
  in
  let is_escaped idx =
    let rec count back acc =
      if back < 0 then acc
      else if String.unsafe_get s back = '\\' then count (back - 1) (acc + 1)
      else acc
    in
    count (idx - 1) 0 land 1 = 1
  in
  let ranges = ref ranges in
  let i = ref 0 in
  while !i < n do
    if String.unsafe_get s !i = '%' && not (is_escaped !i) then (
      let j = ref !i in
      while !j < n && String.unsafe_get s !j <> '\n' do
        incr j
      done;
      ranges := (!i, !j) :: !ranges;
      i := !j)
    else incr i
  done;
  List.sort (fun (a, _) (c, _) -> compare a c) !ranges

(* Helper: check if string is inside \begin{document}...\end{document} body *)
let extract_document_body (s : string) : string option =
  let tag = "\\begin{document}" in
  let etag = "\\end{document}" in
  let tlen = String.length tag in
  let elen = String.length etag in
  let n = String.length s in
  let start = ref (-1) in
  let i = ref 0 in
  while !i <= n - tlen do
    if String.sub s !i tlen = tag then (
      start := !i + tlen;
      i := n)
    else incr i
  done;
  if !start < 0 then None
  else
    let finish = ref n in
    let j = ref !start in
    while !j <= n - elen do
      if String.sub s !j elen = etag then (
        finish := !j;
        j := n)
      else incr j
    done;
    Some (String.sub s !start (!finish - !start))

(* ── Helper: extract env blocks with optional args ───────────────────── *)
(* Returns list of (optional_args_string, body_string) for each
   \begin{env}[opts]...\end{env} *)
let extract_env_blocks_with_opts (env : string) (s : string) :
    (string * string) list =
  let open_tag = "\\begin{" ^ env ^ "}" in
  let close_tag = "\\end{" ^ env ^ "}" in
  let open_len = String.length open_tag in
  let close_len = String.length close_tag in
  let n = String.length s in
  let blocks = ref [] in
  let i = ref 0 in
  while !i <= n - open_len do
    if String.sub s !i open_len = open_tag then (
      let after_open = !i + open_len in
      (* extract optional [...] if present *)
      let opts = ref "" in
      let content_start = ref after_open in
      if !content_start < n && s.[!content_start] = '[' then (
        let bracket_start = !content_start + 1 in
        let j = ref bracket_start in
        while !j < n && s.[!j] <> ']' do
          incr j
        done;
        if !j < n then (
          opts := String.sub s bracket_start (!j - bracket_start);
          content_start := !j + 1));
      (* find matching \end{env} *)
      let found = ref false in
      let j = ref !content_start in
      while !j <= n - close_len && not !found do
        if String.sub s !j close_len = close_tag then (
          blocks :=
            (!opts, String.sub s !content_start (!j - !content_start))
            :: !blocks;
          i := !j + close_len;
          found := true)
        else incr j
      done;
      if not !found then i := n)
    else incr i
  done;
  List.rev !blocks

(* ── Helper: extract preamble (everything before \begin{document}) ──── *)
let extract_preamble (s : string) : string =
  let tag = "\\begin{document}" in
  let tlen = String.length tag in
  let n = String.length s in
  let i = ref 0 in
  let pos = ref n in
  while !i <= n - tlen do
    if String.sub s !i tlen = tag then (
      pos := !i;
      i := n)
    else incr i
  done;
  String.sub s 0 !pos

(* ── Helper: extract all \usepackage occurrences with positions ─────── *)
(* Returns list of (position, package_name) *)
let extract_usepackages (s : string) : (int * string) list =
  let re = Re_compat.regexp {|\\usepackage\(\[[^]]*\]\)?{|} in
  let results = ref [] in
  let i = ref 0 in
  (try
     while true do
       let _mr, pos = Re_compat.search_forward re s !i in
       let after_brace = Re_compat.match_end _mr in
       (* find closing brace *)
       let j = ref after_brace in
       while !j < String.length s && s.[!j] <> '}' do
         incr j
       done;
       (if !j < String.length s then
          let pkg_str = String.sub s after_brace (!j - after_brace) in
          (* handle comma-separated packages *)
          let pkgs = String.split_on_char ',' pkg_str in
          List.iter
            (fun p ->
              let p = String.trim p in
              if p <> "" then results := (pos, p) :: !results)
            pkgs);
       i := !j + 1
     done
   with Not_found -> ());
  List.rev !results

(* ── Helper: check if a LaTeX package is loaded (handles options) ────── *)
(* Uses extract_usepackages which handles both \usepackage{pkg} and
   \usepackage[opts]{pkg} and comma-separated packages *)
let has_package (s : string) (pkg : string) : bool =
  let pkgs = extract_usepackages s in
  List.exists (fun (_pos, p) -> p = pkg) pkgs

(** [mk_usepackage_insert s pkg] — the fix edit(s) for an `insert_usepackage`
    producer: insert a `\usepackage{pkg}` line into the preamble, immediately
    after the `\documentclass{...}` line. Returns [] when there is no
    `\documentclass` (a fragment) so the producer degrades to diagnose-only
    there rather than inserting into an unknown position.

    Pairs with a detector gated on [not (has_package s pkg)]: after the insert
    [extract_usepackages] sees the new `\usepackage{pkg}`, so [has_package s pkg]
    holds and the rule no longer fires — idempotent and convergent (no producer
    removes a `\usepackage` line). The inserted text is pure ASCII, so it can
    never split a multibyte sequence, and the offset is an absolute position in
    the ORIGINAL [s]. The chosen packages (booktabs, csquotes, xeCJK, ruby,
    hyperref-when-nothing-else-provides-it) are load-order-insensitive at this
    position, so inserting right after \documentclass is safe. *)
let mk_usepackage_insert (s : string) (pkg : string) : Cst_edit.t list =
  (* OPEN-090. The anchor USED TO BE SEARCHED IN THE RAW BYTES, so a
     COMMENTED-OUT `%\documentclass` matched and the package was inserted before
     the live one. Measured on 2506.14914v1, an Elsevier `elsarticle` template
     whose lines 20-33 are a block of commented alternative class lines with the
     live `\documentclass` at line 36: PKG-011 inserted `\usepackage{booktabs}`
     at line 26 and pdflatex died `! LaTeX Error: \usepackage before
     \documentclass.`

     This is the OPEN-066 class arriving from the other side. OPEN-066 fixed
     reading a TRIGGER out of dead bytes; this is choosing a WRITE POSITION from
     dead bytes, and the existing guard could not see it because the edit lands
     in the preamble, not in the protected range.

     [blank_nonlive] is length- and newline-preserving (it writes spaces in
     place and skips '\n'), so an offset found in the blanked view indexes the
     same byte in [s]. A control-word boundary is required as well, so
     `\documentclassx` cannot anchor the insertion.

     FAILURE DIRECTION: if no LIVE `\documentclass` is found we return [], i.e.
     the diagnostic still fires and no package is inserted. Withholding an
     insertion is the state that shipped for years; inserting into a file with
     no live class is a document pdflatex refuses to build. *)
  let view = blank_nonlive s in
  let vlen = String.length view in
  let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let needle = "\\documentclass" in
  let nlen = String.length needle in
  let rec scan from =
    if from > vlen - nlen then None
    else
      match
        try
          let mr, _ =
            Re_compat.search_forward (Re_compat.regexp_string needle) view from
          in
          Some (Re_compat.match_beginning mr)
        with Not_found -> None
      with
      | None -> None
      | Some i ->
          let after = i + nlen in
          if after < vlen && is_letter view.[after] then scan (i + 1)
          else Some i
  in
  match scan 0 with
  | None -> []
  | Some dc ->
      let n = String.length s in
      let rec find_nl i =
        if i >= n then n else if s.[i] = '\n' then i else find_nl (i + 1)
      in
      let nl = find_nl dc in
      let at = if nl < n then nl + 1 else n in
      [ Cst_edit.insert ~at (Printf.sprintf "\\usepackage{%s}\n" pkg) ]

(** [control_word_repl s after word] — terminate a control-word replacement so
    it can never glue onto a following letter. A fix that replaces a symbol with
    a control word like [\cdot] must not yield [\cdotb] (an UNDEFINED control
    word / compile error) when the next source byte is a letter: TeX reads a
    control word greedily up to the first non-letter. This appends a single
    space to [word] iff the byte at [after] in [s] is an ASCII letter; digits,
    symbols, whitespace, multibyte bytes and EOF already terminate a control
    word, so those cases are byte-unchanged. In math mode the space is
    invisible, so no rendering changes — it only prevents the glue. Mirrors the
    trailing space MATH-044 already bakes into [\le ]/[\ge ]. *)
let control_word_repl (s : string) (after : int) (word : string) : string =
  if after < String.length s then
    let c = s.[after] in
    if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') then word ^ " "
    else word
  else word

(* ── Helper: extract env blocks for both env and env* ────────────────── *)
let extract_env_blocks_starred (env : string) (s : string) : string list =
  let plain = extract_env_blocks env s in
  let starred = extract_env_blocks (env ^ "*") s in
  plain @ starred

(* ── Helper: check for \caption{ or \caption[ (not \captionsetup etc.) *)
let has_caption (body : string) : bool =
  let re = Re_compat.regexp {|\\caption\(\[\|{\)|} in
  try
    let _mr, _ = Re_compat.search_forward re body 0 in
    ignore _mr;
    true
  with Not_found -> false

(* ── Helper: extract all \label{prefix:...} keys ──────────────────────── *)
(* DEPRECATED (Tier 2 Stage 2, V27_2 plan): this regex scan matches `\label{}`
   tokens inside comments / verbatim / `\verb` / url spans (false matches). The
   comment/verbatim-aware replacement is [Ast_semantic_state.labels] (+
   [labels_by_env]); REF-008/REF-010 already run on it. New label/ref code MUST
   use the AST extractors. This helper is retained only for the remaining legacy
   callers (MATH-024/MATH-023 eq: and the fig:/caption rules); the regex-vs-AST
   divergence is pinned by scripts/tools/check_ast_parity.py, which asserts the
   two agree except on protected-region false matches. *)
let extract_labels_with_prefix (prefix : string) (s : string) :
    (int * string) list =
  let re =
    Re_compat.regexp ("\\\\label{" ^ Re_compat.quote prefix ^ "\\([^}]*\\)}")
  in
  let results = ref [] in
  let i = ref 0 in
  (try
     while true do
       let _mr, pos = Re_compat.search_forward re s !i in
       let key = Re_compat.matched_group _mr 1 s in
       results := (pos, prefix ^ key) :: !results;
       i := Re_compat.match_end _mr
     done
   with Not_found -> ());
  List.rev !results

(* ── Helper: extract all \ref{prefix:...}, \eqref{prefix:...},
   \autoref{prefix:...}, \cref{prefix:...} keys ──────────── *)
(* DEPRECATED (Tier 2 Stage 2): comment/verbatim-blind, like
   [extract_labels_with_prefix]. Replacement: [Ast_semantic_state.refs]. See the
   note on [extract_labels_with_prefix] above and check_ast_parity.py. *)
let extract_refs_with_prefix (prefix : string) (s : string) :
    (int * string) list =
  let re =
    Re_compat.regexp
      ("\\\\\\(eq\\)?ref{"
      ^ Re_compat.quote prefix
      ^ "\\([^}]*\\)}"
      ^ "\\|\\\\autoref{"
      ^ Re_compat.quote prefix
      ^ "\\([^}]*\\)}"
      ^ "\\|\\\\cref{"
      ^ Re_compat.quote prefix
      ^ "\\([^}]*\\)}"
      ^ "\\|\\\\Cref{"
      ^ Re_compat.quote prefix
      ^ "\\([^}]*\\)}")
  in
  let results = ref [] in
  let i = ref 0 in
  (try
     while true do
       let _mr, pos = Re_compat.search_forward re s !i in
       (* Try each group to find the match *)
       let key =
         try Re_compat.matched_group _mr 2 s
         with Not_found -> (
           try Re_compat.matched_group _mr 3 s
           with Not_found -> (
             try Re_compat.matched_group _mr 4 s
             with Not_found -> Re_compat.matched_group _mr 5 s))
       in
       results := (pos, prefix ^ key) :: !results;
       i := Re_compat.match_end _mr
     done
   with Not_found -> ());
  List.rev !results

(* ── Helper: extract document class name ─────────────────────────────── *)
(* Matches \documentclass[opts]{classname} or \documentclass{classname}. *)
let extract_docclass (s : string) : string option =
  let re =
    Re_compat.regexp "\\\\documentclass\\(\\[[^]]*\\]\\)?{\\([^}]+\\)}"
  in
  try
    let _mr, _ = Re_compat.search_forward re s 0 in
    ignore _mr;
    Some (Re_compat.matched_group _mr 2 s)
  with Not_found -> None

(* Document classes that conventionally require \maketitle and abstract. *)
let article_like_classes =
  [
    "article";
    "report";
    "scrartcl";
    "scrreprt";
    "scrbook";
    "amsart";
    "IEEEtran";
    "llncs";
    "acmart";
    "revtex4-2";
    "elsarticle";
    "svjour3";
    "memoir";
    "book";
  ]

let is_article_like (s : string) : bool =
  match extract_docclass s with
  | None -> false
  | Some cls -> List.mem cls article_like_classes

(* ── Helper: extract usepackage with options ────────────────────────── *)
(* Returns list of (position, options_string, package_name). Options may be ""
   if no options bracket present. *)
let extract_usepackages_with_opts (s : string) : (int * string * string) list =
  let re = Re_compat.regexp {|\\usepackage\(\[[^]]*\]\)?{|} in
  let re_opts = Re_compat.regexp {|\[\([^]]*\)\]|} in
  let results = ref [] in
  let i = ref 0 in
  (try
     while true do
       let _mr, pos = Re_compat.search_forward re s !i in
       let full = Re_compat.matched_string _mr s in
       let after_brace = Re_compat.match_end _mr in
       let opts =
         try
           let _mr, _ = Re_compat.search_forward re_opts full 0 in
           Re_compat.matched_group _mr 1 full
         with Not_found -> ""
       in
       let j = ref after_brace in
       while !j < String.length s && s.[!j] <> '}' do
         incr j
       done;
       (if !j < String.length s then
          let pkg_str = String.sub s after_brace (!j - after_brace) in
          let pkgs = String.split_on_char ',' pkg_str in
          List.iter
            (fun p ->
              let p = String.trim p in
              if p <> "" then results := (pos, opts, p) :: !results)
            pkgs);
       i := !j + 1
     done
   with Not_found -> ());
  List.rev !results

(* ── Helper: extract caption content from env body ──────────────────── *)
let extract_caption_content (body : string) : string option =
  let re = Re_compat.regexp {|\\caption{|} in
  try
    let _mr, _ = Re_compat.search_forward re body 0 in
    let start = Re_compat.match_end _mr in
    let depth = ref 1 in
    let j = ref start in
    while !j < String.length body && !depth > 0 do
      (match body.[!j] with '{' -> incr depth | '}' -> decr depth | _ -> ());
      if !depth > 0 then incr j
    done;
    if !depth = 0 then Some (String.sub body start (!j - start)) else None
  with Not_found -> None

(* Helper: split bib content into individual entries. Each entry starts with
   @type{key, and ends at the next @ or EOF. *)
let split_bib_entries (s : string) : string list =
  let re = Re_compat.regexp "@[a-zA-Z]+{" in
  let entries = ref [] in
  let starts = ref [] in
  let i = ref 0 in
  (try
     while true do
       let _mr, pos = Re_compat.search_forward re s !i in
       starts := pos :: !starts;
       i := pos + 1
     done
   with Not_found -> ());
  let starts_list = List.rev !starts in
  let n = String.length s in
  let rec build = function
    | [] -> ()
    | [ p ] -> entries := String.sub s p (n - p) :: !entries
    | p :: (q :: _ as rest) ->
        entries := String.sub s p (q - p) :: !entries;
        build rest
  in
  build starts_list;
  List.rev !entries

(* Helper: count regex matches *)
let count_matches (re : Re_compat.regexp) (s : string) : int =
  let cnt = ref 0 in
  let i = ref 0 in
  (try
     while true do
       let _mr, _ = Re_compat.search_forward re s !i in
       incr cnt;
       i := Re_compat.match_end _mr
     done
   with Not_found -> ());
  !cnt

(* Helpers for L1 paragraph-aware mixing using post-command spans *)

(* [mixed_paragraph_ranges s ~legacy ~modern] — the (offset, len) spans of every
   paragraph that contains BOTH a legacy and a modern command (from the given
   sets). This is the offset-carrying core of [has_mixed_in_paragraphs] (which
   is just [<> []]); the MOD-002..007 Bucket-C candidates use the ranges to
   locate the legacy tokens that need normalising, so the returned spans and the
   boolean firing decision stay in lock-step (the diagnostic count is
   unchanged). *)
(* PERF: this was O(paragraphs x commands) and it is shared by twelve MOD-*
   rules (validators_l1.ml:98-339), which made it the largest SUPERLINEAR
   cluster in the whole rule set.

   The previous shape asked, for every paragraph, "does any command anywhere in
   the document fall inside you?" — a [List.exists] over the entire token list
   AND the entire post-command list, run twice per paragraph (legacy, modern).
   Both factors grow with document size (795 paragraphs at 100 KB, 2406 at 300
   KB), so the work grew quadratically.

   Measured with bench_rule_timings, 100 KB -> 300 KB (3x the bytes): the twelve
   MOD rules scaled 6.2-7.3x where the median rule in the whole set scales
   3.13x, and together with TYPO-018 they were 16.6% of total rule time at 300
   KB — a share that grows with every extra kilobyte.

   Inverted here: each command is assigned to its paragraph by BINARY SEARCH
   (paragraph spans come out of [split_into_paragraphs] ascending and disjoint),
   so the cost is O((tokens + post_commands) * log paragraphs).

   Semantics are unchanged by construction. The old predicate kept a paragraph
   iff some legacy-named command AND some modern-named command had a position
   inside its span, drawn from EITHER the post-command context or the token
   scan; the flags below record exactly that, from the same two sources, with
   the same [matches] test. A command that names both sets marks both flags, as
   before. *)
let mixed_paragraph_ranges (s : string) ~(legacy : string list)
    ~(modern : string list) : (int * int) list =
  let paras = split_into_paragraphs s in
  let ranges = if paras = [] then [ (0, String.length s) ] else paras in
  let arr = Array.of_list ranges in
  let np = Array.length arr in
  (* Index of the paragraph containing [pos], or -1. Positions between
     paragraphs belong to none, exactly as the old bounds test implied. *)
  let find_para pos =
    let lo = ref 0 and hi = ref (np - 1) and res = ref (-1) in
    while !res < 0 && !lo <= !hi do
      let mid = (!lo + !hi) / 2 in
      let off, len = arr.(mid) in
      if pos < off then hi := mid - 1
      else if pos >= off + len then lo := mid + 1
      else res := mid
    done;
    !res
  in
  let matches set value = List.exists (( = ) value) set in
  let has_legacy = Array.make (max np 1) false in
  let has_modern = Array.make (max np 1) false in
  let mark name pos =
    let l = matches legacy name and m = matches modern name in
    if l || m then
      let k = find_para pos in
      if k >= 0 then (
        if l then has_legacy.(k) <- true;
        if m then has_modern.(k) <- true)
  in
  List.iter
    (fun (pc : Validators_context.post_command) -> mark pc.name pc.s)
    (Validators_context.get_post_commands ());
  List.iter (fun (name, pos) -> mark name pos) (command_tokens s);
  List.filteri (fun i _ -> has_legacy.(i) && has_modern.(i)) ranges

let has_mixed_in_paragraphs (s : string) ~(legacy : string list)
    ~(modern : string list) : bool =
  mixed_paragraph_ranges s ~legacy ~modern <> []

(* Global modernization suggestions (document-wide mixing across paragraphs) *)
let has_global_mixing names legacy modern : bool =
  let has_any xs = List.exists (fun n -> List.exists (( = ) n) names) xs in
  has_any legacy && has_any modern

(* Helper: extract math segment contents from source. Returns a list of strings,
   each being the content inside a math environment ($...$, \(...\), \[...\], or
   math-class \begin{env}...\end{env}). Unlike strip_math_segments which removes
   math, this returns only the math parts. *)
(* 2026-11-28 (final fix round): the segment scan with source offsets, so the
   \left / \right rules can apply the pre-change count to just the regions where
   [Lr_walk] abstains. [compute_math_segments] is unchanged: it maps these spans
   to substrings. *)
let compute_math_segment_spans (s : string) : (int * int) list =
  let len = String.length s in
  let segments = ref [] in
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
      "alignat";
      "alignat*";
      "flalign";
      "flalign*";
      "eqnarray";
      "IEEEeqnarray";
      "IEEEeqnarray*";
      "math";
      "displaymath";
    ]
  in
  let math_env_tbl = Hashtbl.create 32 in
  List.iter (fun e -> Hashtbl.replace math_env_tbl e ()) math_envs;
  let is_math_env name = Hashtbl.mem math_env_tbl name in
  let starts_with prefix idx =
    let plen = String.length prefix in
    idx + plen <= len && String.sub s idx plen = prefix
  in
  let is_escaped idx =
    let rec count back acc =
      if back < 0 then acc
      else if String.unsafe_get s back = '\\' then count (back - 1) (acc + 1)
      else acc
    in
    count (idx - 1) 0 land 1 = 1
  in
  (* OPEN-010/DELIM-003 (2026-09-04): [\def\(] defines the CONTROL SEQUENCE [\(]
     — a token in definition-NAME position is not a math delimiter. Treating it
     as one opened a PHANTOM math range from the def site to the next [\)]
     (typically the paired [\def\){..}] line), whose [\left(] then counted as
     unmatched — three measured compiling papers rejected. *)
  let is_def_name idx =
    (* def-FAMILY lookbehind, measured across the frame: \def alone cleared 12
       of 24 class false-fires; the family incl. \renewcommand bare AND brace
       forms ([\renewcommand{\(}]) clears 19 of 24 with zero new fires. One
       optional '{' then optional ws is tolerated between the command and the
       token. *)
    let defs =
      [
        "\\def";
        "\\gdef";
        "\\edef";
        "\\xdef";
        "\\let";
        "\\newcommand";
        "\\renewcommand";
        "\\providecommand";
        "\\DeclareRobustCommand";
      ]
    in
    let q = ref (idx - 1) in
    while !q >= 0 && (s.[!q] = ' ' || s.[!q] = '\t') do
      decr q
    done;
    if !q >= 0 && s.[!q] = '{' then (
      decr q;
      while !q >= 0 && (s.[!q] = ' ' || s.[!q] = '\t') do
        decr q
      done);
    let e = !q + 1 in
    List.exists
      (fun d ->
        let dl = String.length d in
        e >= dl && String.sub s (e - dl) dl = d && not (is_escaped (e - dl)))
      defs
  in

  let parse_begin idx =
    if not (starts_with "\\begin{" idx) then None
    else
      let name_start = idx + 7 in
      let j = ref name_start in
      while !j < len && String.unsafe_get s !j <> '}' do
        incr j
      done;
      if !j >= len then None
      else Some (String.sub s name_start (!j - name_start), !j + 1)
  in
  let rec skip_env_end name idx =
    let end_prefix = "\\end{" ^ name ^ "}" in
    let end_len = String.length end_prefix in
    if idx >= len then len
    else if (not (is_escaped idx)) && starts_with end_prefix idx then
      idx + end_len
    else skip_env_end name (idx + 1)
  in
  let in_dollar = ref false in
  let dollar_start = ref 0 in
  let rec loop i =
    if i >= len then ()
    else if !in_dollar then
      if (not (is_escaped i)) && s.[i] = '$' then (
        segments := (!dollar_start, i - !dollar_start) :: !segments;
        in_dollar := false;
        loop (i + 1))
      else loop (i + 1)
    else if (not (is_escaped i)) && s.[i] = '$' then (
      in_dollar := true;
      dollar_start := i + 1;
      loop (i + 1))
    else if (not (is_escaped i)) && starts_with "\\(" i && not (is_def_name i)
    then (
      let start = i + 2 in
      let j = ref start in
      while
        !j < len - 1 && not ((not (is_escaped !j)) && starts_with "\\)" !j)
      do
        incr j
      done;
      if !j < len - 1 then (
        segments := (start, !j - start) :: !segments;
        loop (!j + 2))
      else loop (i + 1))
    else if (not (is_escaped i)) && starts_with "\\[" i && not (is_def_name i)
    then (
      let start = i + 2 in
      let j = ref start in
      while
        !j < len - 1 && not ((not (is_escaped !j)) && starts_with "\\]" !j)
      do
        incr j
      done;
      if !j < len - 1 then (
        segments := (start, !j - start) :: !segments;
        loop (!j + 2))
      else loop (i + 1))
    else if (not (is_escaped i)) && starts_with "\\begin{" i then
      match parse_begin i with
      | Some (name, after_begin) when is_math_env name ->
          let end_pos = skip_env_end name after_begin in
          let end_tag = "\\end{" ^ name ^ "}" in
          let content_end = end_pos - String.length end_tag in
          if content_end > after_begin then
            segments := (after_begin, content_end - after_begin) :: !segments;
          loop end_pos
      | _ -> loop (i + 1)
    else loop (i + 1)
  in
  loop 0;
  List.rev !segments

let compute_math_segments (s : string) : string list =
  List.map (fun (a, l) -> String.sub s a l) (compute_math_segment_spans s)

(* R-SHARED: memoise, the same 1-entry physical-identity idiom as the three
   range scanners above (see the cache note near
   [find_verbatim_comment_url_ranges]). This is the FOURTH scanner of that
   family and the one #521 missed: 127 call sites across validators_l1.ml,
   validators_l1_math.ml and validators_l1_expl3.ml, every one re-scanning the
   whole document AND allocating a fresh substring per math segment.

   Correctness is its siblings' argument: pure function of [s], and OCaml
   strings are immutable, so [==] implies equal contents. A caller passing a
   different string simply misses and recomputes — today's behaviour — so the
   cache's worst case is the status quo.

   ⚠ [compute_math_segments] is deliberately left exposed and uncached for any
   caller that must not populate the cache with a derived buffer, mirroring the
   [compute_exempt_ranges] arrangement above. *)
let _math_seg_cache : (string * string list) option ref = ref None

let extract_math_segments (s : string) : string list =
  match !_math_seg_cache with
  | Some (s', r) when s' == s -> r
  | _ ->
      let r = compute_math_segments s in
      _math_seg_cache := Some (s, r);
      r

(* Helper: extract inline math segments only ($...$ and \(...\)) *)
let extract_inline_math_segments (s : string) : string list =
  let len = String.length s in
  let segments = ref [] in
  let starts_with prefix idx =
    let plen = String.length prefix in
    idx + plen <= len && String.sub s idx plen = prefix
  in
  let is_escaped idx =
    let rec count back acc =
      if back < 0 then acc
      else if String.unsafe_get s back = '\\' then count (back - 1) (acc + 1)
      else acc
    in
    count (idx - 1) 0 land 1 = 1
  in
  let i = ref 0 in
  while !i < len do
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
        segments := String.sub s start (!j - start) :: !segments;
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
        segments := String.sub s start (!j - start) :: !segments;
        i := !j + 2)
      else i := !i + 1)
    else incr i
  done;
  List.rev !segments

(* Helper: count regex matches in a string *)
let count_re_matches (re : Re_compat.regexp) (s : string) : int =
  let cnt = ref 0 in
  let i = ref 0 in
  (try
     while true do
       let _mr, _ = Re_compat.search_forward re s !i in
       incr cnt;
       i := Re_compat.match_end _mr
     done
   with Not_found -> ());
  !cnt

(* Helper: extract all \label{...} values from source *)
let extract_labels (s : string) : string list =
  let re = Re_compat.regexp {|\\label{[^}]*}|} in
  let labels = ref [] in
  let i = ref 0 in
  (try
     while true do
       let _mr, _ = Re_compat.search_forward re s !i in
       let m = Re_compat.matched_string _mr s in
       let next = Re_compat.match_end _mr in
       (* extract content between { and } *)
       let inner = String.sub m 7 (String.length m - 8) in
       labels := inner :: !labels;
       i := next
     done
   with Not_found -> ());
  List.rev !labels

(* Helper: extract all \ref{...} and \eqref{...} label references *)
let extract_refs (s : string) : string list =
  let re = Re_compat.regexp {|\\eqref{[^}]*}\|\\ref{[^}]*}|} in
  let refs = ref [] in
  let i = ref 0 in
  (try
     while true do
       let _mr, _ = Re_compat.search_forward re s !i in
       let m = Re_compat.matched_string _mr s in
       let next = Re_compat.match_end _mr in
       (* Find the { and extract content *)
       let brace_pos = String.index m '{' in
       let inner =
         String.sub m (brace_pos + 1) (String.length m - brace_pos - 2)
       in
       refs := inner :: !refs;
       i := next
     done
   with Not_found -> ());
  List.rev !refs

let severity_to_string = function
  | Error -> "error"
  | Warning -> "warning"
  | Info -> "info"

(* Precondition wiring (stubs) *)
type layer = L0 | L1 | L2 | L3 | L4
