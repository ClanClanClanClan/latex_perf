(* ══════════════════════════════════════════════════════════════════════
   Parser_l2 — comprehensive LaTeX parser (spec §4, W40-52)

   PEG-style recursive descent parser producing a located AST. Features: -
   Location tracking (line, column) on every node - Environment parsing
   (\begin{env}...\end{env}) - Math mode ($...$, \(...\), \[...\], equation,
   align, etc.) - Comment handling (% to end of line) - Verbatim environments
   (lstlisting, minted, verbatim — opaque) - Document structure (preamble/body,
   sections, floats, labels, refs) - Error recovery (continues on malformed
   input) - Dirty region tracking for incremental re-parse
   ══════════════════════════════════════════════════════════════════════ *)

(* ── Location tracking ──────────────────────────────────────── *)

type loc = { line : int; col : int; offset : int; end_offset : int }

let _loc0 = { line = 1; col = 0; offset = 0; end_offset = 0 }

(* ── AST node types ─────────────────────────────────────────── *)

type cmd = { name : string; opts : string list; args : string list }

type node =
  | Word of string
  | Cmd of cmd
  | Group of node list
  | Environment of { env_name : string; opts : string list; body : node list }
  | MathInline of string (* $...$ or \(...\) *)
  | MathDisplay of string (* $$...$$ or \[...\] or equation env *)
  | Comment of string (* % to EOL *)
  | Verbatim of { env_name : string; content : string } (* opaque block *)
  | Whitespace of string
  | Newline
  | Error of { message : string; position : int }

type located_node = { node : node; loc : loc }

(* ── Document structure ─────────────────────────────────────── *)

type doc_section = {
  level : int; (* 0=chapter, 1=section, 2=subsection, etc. *)
  title : string;
  label : string option;
  children : doc_element list;
}

and doc_element =
  | Section of doc_section
  | Paragraph of located_node list
  | Float of {
      kind : string;
      label : string option;
      caption : string option;
      body : located_node list;
    }
  | MathBlock of { env_name : string; content : string }
  | RawNodes of located_node list

type document = {
  preamble : located_node list;
  body : doc_element list;
  labels : (string * loc) list;
  refs : (string * loc) list;
  errors : (string * loc) list;
  packages : (string * string option * loc) list;
  documentclass : (string * string option) option;
}

(* ── Readiness mode (2026-11-27 belt work, design prt REVISED) ──

   The --compile-check readiness parse. [Validators.readiness_parse_errors]
   passes [?readiness] to [parse_located]; every other caller passes nothing and
   gets the historical parse byte for byte. In readiness mode the parse reads
   only what TeX reads in two places:

   (A') a line comment ([comments], the comment projection of the vcu walker in
   Validators_common) is skipped inside the raw math scans ($..$, \(..\),
   \[..\], a math environment body, a tikzpicture body), and a comment also ends
   at CR. The $$ scan stays raw (design A1). Brace arguments, optional arguments
   and \verb stay raw; where their extent differs from TeX's (G1) the parse
   turns [desync] and falls back to today's path for the rest.

   (B) an \iffalse..\fi span that TeX certainly EXECUTES is skipped: C0 the
   token is the primitive \iffalse outside every vcu range; C1 every open frame
   is a known environment (no brace group); C2 no pending undelimited argument
   can reach it (window_ok); C2' no optional argument opened in its paragraph is
   still open (bracket scope); C3 TeX's skip-mode scan finds its \fi exactly
   (forward_match, which aborts rather than guess); C4 the skipped span is
   brace-balanced in that scan. Outside those boundaries, today's code runs.

   Exactness rests on the premises the owner is asked to accept (design D1',
   D2'): the vcu comments are TeX's catcode-14 comments once the breaker gates
   hold; aliases of \fi/\else/\or and conditionals not spelled \if... are not
   used in dead text unless the probed sources define them; packages keep the
   arities of [readiness_arity]. *)

type dead_cfg = {
  fi_alias : string list;
      (** \let/copy targets whose meaning is \fi, \else, \or or \repeat: the
          forward scan aborts on them *)
  redefined : string list;  (** every definer target in the probed sources *)
  counted_ifs : string list;
      (** names declared by \newif (not otherwise redefined) or \let to a
          conditional: counted as conditionals by the forward scan *)
  window_off : bool;  (** no control word may precede the \iffalse *)
  tilde_active : bool;  (** '~' is redefined *)
  utf8_active : bool;  (** \DeclareUnicodeCharacter / \newunicodechar seen *)
  shorthand_active : bool;  (** babel shorthand activation seen *)
  opt_scope_bof : bool;
      (** a user command has an optional argument: the bracket scope runs from
          the beginning of the file, not of the paragraph *)
  extra_envs : string list;  (** \newtheorem environments *)
  removed_envs : string list;
      (** environments the sources redefine, hook or collect *)
}

type readiness = {
  comments : (int * int) array;
      (** sorted line-comment ranges (half-open, a to e; e = the CR, the LF or
          EOF) *)
  vcu : (int * int) array;
      (** the full Validators_common.find_verbatim_comment_url_ranges set *)
  dead : dead_cfg option;  (** [None]: part (B) is off *)
}

type frame = F_group | F_env of string

let str_tbl (l : string list) : (string, unit) Hashtbl.t =
  let t = Hashtbl.create 32 in
  List.iter (fun s -> Hashtbl.replace t s ()) l;
  t

(* P_IF: the primitive conditionals TeX's skip mode counts. *)
let readiness_p_if =
  [
    "if";
    "ifcat";
    "ifnum";
    "ifdim";
    "ifodd";
    "ifvmode";
    "ifhmode";
    "ifmmode";
    "ifinner";
    "ifvoid";
    "ifhbox";
    "ifvbox";
    "ifx";
    "ifeof";
    "iftrue";
    "iffalse";
    "ifcase";
    "ifdefined";
    "ifcsname";
    "iffontchar";
    "ifincsname";
    "ifpdfprimitive";
    "ifpdfabsnum";
    "ifpdfabsdim";
  ]

(* \fi aliases defined by packages (grep of the installed TeX tree): the forward
   scan aborts on them at any level. Plain/LaTeX \let\repeat\fi is handled
   separately (it decrements). *)
let readiness_fi_like =
  [
    "FI";
    "Fi";
    "skfi";
    "xrepeat";
    "irepeat";
    "saferepeat";
    "safeRKrepeat";
    "repeatpgfmathloop";
    "endfilepart";
    "endcomment";
    "metrics";
    "encoding";
  ]

let readiness_else_or =
  [ "else"; "or"; "ELSE"; "Else"; "OR"; "Or"; "skelse"; "skor" ]

(* W_MACRO: \if-spelled names that are macros, not conditionals. *)
let readiness_w_macro =
  [
    "iff";
    "ifthenelse";
    "ifdef";
    "ifundef";
    "ifcsdef";
    "ifcsundef";
    "ifdefmacro";
    "ifcsmacro";
    "ifdefempty";
    "ifbool";
    "iftoggle";
    "ifstrequal";
    "ifstrempty";
    "ifblank";
    "ifnumcomp";
    "ifnumequal";
    "ifdimcomp";
    "ifdimequal";
    "ifboolexpr";
    "ifboolexpe";
    "iflanguage";
  ]

(* ENV_OK: environments an \iffalse may be executed in (C1). *)
let readiness_env_ok =
  [
    "document";
    "itemize";
    "enumerate";
    "description";
    "center";
    "flushleft";
    "flushright";
    "quote";
    "quotation";
    "verse";
    "abstract";
    "figure";
    "figure*";
    "table";
    "table*";
    "proof";
    "minipage";
  ]

(* Table A: the mandatory-argument count of the control words the window may see
   before the \iffalse (premise P-arity). *)
let readiness_arity =
  [
    ( 0,
      [
        "par";
        "fi";
        "else";
        "iftrue";
        "iffalse";
        "relax";
        "noindent";
        "indent";
        "maketitle";
        "newpage";
        "clearpage";
        "cleardoublepage";
        "pagebreak";
        "nopagebreak";
        "linebreak";
        "newline";
        "item";
        "centering";
        "raggedright";
        "raggedleft";
        "medskip";
        "smallskip";
        "bigskip";
        "hline";
        "tableofcontents";
        "listoffigures";
        "listoftables";
        "appendix";
        "today";
        "ldots";
        "dots";
        "quad";
        "qquad";
        "hfill";
        "vfill";
        "null";
      ] );
    ( 1,
      [
        "section";
        "subsection";
        "subsubsection";
        "paragraph";
        "subparagraph";
        "chapter";
        "part";
        "label";
        "ref";
        "eqref";
        "pageref";
        "cite";
        "caption";
        "footnote";
        "textbf";
        "textit";
        "textrm";
        "textsf";
        "texttt";
        "textsc";
        "textsl";
        "textup";
        "emph";
        "underline";
        "mbox";
        "url";
        "title";
        "author";
        "date";
        "thanks";
        "vspace";
        "hspace";
        "usepackage";
        "documentclass";
        "bibliographystyle";
        "bibliography";
        "includegraphics";
      ] );
    ( 2,
      [
        "newtheorem";
        "href";
        "setcounter";
        "addtocounter";
        "setlength";
        "addtolength";
        "newcommand";
        "renewcommand";
      ] );
    (3, [ "newenvironment" ]);
  ]

let p_if_t = str_tbl readiness_p_if
let fi_like_t = str_tbl readiness_fi_like
let else_or_t = str_tbl readiness_else_or

let arity_t : (string, int) Hashtbl.t =
  let t = Hashtbl.create 128 in
  List.iter
    (fun (a, ws) -> List.iter (fun w -> Hashtbl.replace t w a) ws)
    readiness_arity;
  t

(* The dead_cfg as lookup tables, built once per parse. *)
type dead_rt = {
  cfg : dead_cfg;
  fi_alias_t : (string, unit) Hashtbl.t;
  redefined_t : (string, unit) Hashtbl.t;
  counted_t : (string, unit) Hashtbl.t;
  w_macro_t : (string, unit) Hashtbl.t;  (** W_MACRO \ redefined \ counted *)
  env0_t : (string, int) Hashtbl.t;
      (** ENV_OK ∪ extra_envs \ removed_envs, with the number of mandatory
          arguments [\begin{E}] takes (ENV0: minipage 1, the others 0) *)
}

let make_dead_rt (cfg : dead_cfg) : dead_rt =
  let redefined_t = str_tbl cfg.redefined in
  let counted_t = str_tbl cfg.counted_ifs in
  let w_macro_t = Hashtbl.create 32 in
  List.iter
    (fun w ->
      if not (Hashtbl.mem redefined_t w || Hashtbl.mem counted_t w) then
        Hashtbl.replace w_macro_t w ())
    readiness_w_macro;
  let env0_t = Hashtbl.create 32 in
  List.iter
    (fun e -> Hashtbl.replace env0_t e (if e = "minipage" then 1 else 0))
    readiness_env_ok;
  List.iter
    (fun e -> if not (Hashtbl.mem env0_t e) then Hashtbl.replace env0_t e 0)
    cfg.extra_envs;
  List.iter (fun e -> Hashtbl.remove env0_t e) cfg.removed_envs;
  {
    cfg;
    fi_alias_t = str_tbl cfg.fi_alias;
    redefined_t;
    counted_t;
    w_macro_t;
    env0_t;
  }

(* ── Parser state ───────────────────────────────────────────── *)

type parse_state = {
  src : string;
  len : int;
  mutable pos : int;
  mutable line : int;
  mutable col : int;
  mutable errors : (string * loc) list;
  (* OPEN-030/d4 guard: lexical if-family nesting depth. An end-of-document
     inside an open iffalse...fi span is DEAD to TeX (measured: the live
     unclosed-center after the fi is the real fatal, error-halt), so the
     tail-stop must not fire there. Any command name starting "if" increments,
     "fi" decrements (floor 0): macro-style ifthenelse never decrements, which
     only SUPPRESSES the stop - the old behaviour, over-rejection at worst. *)
  mutable if_depth : int;
  (* R1 (C-36): an if-family token HIDDEN inside an opaque definition body
     (\newcommand{\dead}{\iffalse}) is invisible to [if_depth], and the
     tail-stop then fired on a TeX-dead end-of-document (measured manufactured
     false-READY). Any definition body containing a raw backslash-if sequence
     permanently poisons the stop — suppression only, the old behaviour,
     over-rejection at worst. *)
  mutable if_poisoned : bool;
  (* Readiness mode (see the note above [dead_cfg]); all inert when [rd] is
     [None]. *)
  rd : readiness option;
  drt : dead_rt option;
  mutable frames : frame list;  (** open env bodies and brace groups *)
  mutable last_dead_end : int;  (** end of the last certified \fi *)
  mutable desync : bool;  (** G1: readiness semantics switched off *)
  mutable fi_clamped : bool;  (** G2: a lexical Extra \fi/\else/\or *)
  mutable certified : int;  (** number of \iffalse spans skipped *)
  mutable cm_idx : int;  (** forward cursor into [rd.comments] *)
  mutable vcu_idx : int;  (** forward cursor into [rd.vcu] (main loop) *)
  (* C2' incremental bracket scope: scanned up to [bs_upto]; [bs_stack] holds
     one "an unclosed '[' is pending" flag per open brace depth (top = current
     depth); [bs_bad] records a group that closed over a pending '['. *)
  mutable bs_upto : int;
  mutable bs_stack : bool list;
  mutable bs_bad : bool;
  mutable bs_vidx : int;
  mutable bs_run : int;
  mutable bs_blank : bool;
  (* G1: the starts of the url-like vcu ranges (\url{..}, \nolinkurl{..},
     \path{..}, \href's first argument) that hold an unescaped '%'. The walker
     reads that '%' as url text; TeX does so only where \url can still change
     catcodes. Inside a macro argument or a collected body it is a comment to
     the end of the line (impl probe i06: \footnote{\url{a%b}} fails, rc 1), so
     the comment model is not TeX's from there on: desync. *)
  url_pct : int array;
  mutable up_idx : int;
}

let make_state ?rd (src : string) : parse_state =
  {
    src;
    len = String.length src;
    pos = 0;
    line = 1;
    col = 0;
    errors = [];
    if_depth = 0;
    if_poisoned = false;
    rd;
    drt =
      (match rd with
      | Some { dead = Some cfg; _ } -> Some (make_dead_rt cfg)
      | _ -> None);
    frames = [];
    last_dead_end = -1;
    desync = false;
    fi_clamped = false;
    certified = 0;
    cm_idx = 0;
    vcu_idx = 0;
    bs_upto = 0;
    bs_stack = [ false ];
    bs_bad = false;
    bs_vidx = 0;
    bs_run = 0;
    bs_blank = false;
    url_pct =
      (match rd with
      | None -> [||]
      | Some rd ->
          let n = String.length src in
          let url_like a =
            let at p =
              let pl = String.length p in
              a + pl <= n && String.sub src a pl = p
            in
            at "\\url{" || at "\\nolinkurl{" || at "\\path{" || at "\\href{"
          in
          let has_pct a e =
            let found = ref false and run = ref 0 in
            for k = a to min n e - 1 do
              let c = String.unsafe_get src k in
              if c = '\\' then incr run
              else (
                if c = '%' && !run land 1 = 0 then found := true;
                run := 0)
            done;
            !found
          in
          Array.of_list
            (List.filter_map
               (fun (a, e) ->
                 if url_like a && has_pct a e then Some a else None)
               (Array.to_list rd.vcu)));
    up_idx = 0;
  }

let current_loc (st : parse_state) : loc =
  { line = st.line; col = st.col; offset = st.pos; end_offset = st.pos }

(** Close [loc] to the parser's current position. Called at each emission site
    so [end_offset] reflects the actual end of the node. *)
let close_loc (loc : loc) (st : parse_state) : loc =
  { loc with end_offset = st.pos }

let peek (st : parse_state) : char option =
  if st.pos < st.len then Some (String.unsafe_get st.src st.pos) else None

let advance (st : parse_state) : unit =
  if st.pos < st.len then (
    if String.unsafe_get st.src st.pos = '\n' then (
      st.line <- st.line + 1;
      st.col <- 0)
    else st.col <- st.col + 1;
    st.pos <- st.pos + 1)

let advance_n (st : parse_state) (n : int) : unit =
  for _ = 1 to n do
    advance st
  done

let starts_with (st : parse_state) (prefix : string) : bool =
  let plen = String.length prefix in
  st.pos + plen <= st.len && String.sub st.src st.pos plen = prefix

let record_error (st : parse_state) (msg : string) : unit =
  st.errors <- (msg, current_loc st) :: st.errors

let is_letter c = ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

(* ── Readiness helpers ──────────────────────────────────────── *)

(* readiness semantics are live: readiness mode and no G1 desync yet *)
let rd_live (st : parse_state) : bool =
  match st.rd with Some _ -> not st.desync | None -> false

(* A': [Some e] iff readiness semantics are live and [pos] lies in the line
   comment [a,e). Forward cursor: the parse only advances, so [pos] never
   decreases across calls. Always [None] outside readiness mode. *)
let comment_end (st : parse_state) (pos : int) : int option =
  match st.rd with
  | Some rd when not st.desync ->
      let a = rd.comments in
      let n = Array.length a in
      while st.cm_idx < n && snd a.(st.cm_idx) <= pos do
        st.cm_idx <- st.cm_idx + 1
      done;
      if st.cm_idx < n && fst a.(st.cm_idx) <= pos then Some (snd a.(st.cm_idx))
      else None
  | _ -> None

(* advance (keeping line and col) up to [e] *)
let advance_to (st : parse_state) (e : int) : unit =
  while st.pos < e && st.pos < st.len do
    advance st
  done

(* the index of the range of [arr] (sorted, disjoint, half-open) containing [k],
   or -1 *)
let range_at (arr : (int * int) array) (k : int) : int =
  let lo = ref 0 and hi = ref (Array.length arr - 1) and res = ref (-1) in
  while !res < 0 && !lo <= !hi do
    let mid = (!lo + !hi) / 2 in
    let a, e = arr.(mid) in
    if k < a then hi := mid - 1
    else if k >= e then lo := mid + 1
    else res := mid
  done;
  !res

(* the index of the first range of [arr] whose end is > [k] *)
let first_range_ending_after (arr : (int * int) array) (k : int) : int =
  let lo = ref 0 and hi = ref (Array.length arr) in
  while !lo < !hi do
    let mid = (!lo + !hi) / 2 in
    if snd arr.(mid) <= k then lo := mid + 1 else hi := mid
  done;
  !lo

let sub_at (s : string) (i : int) (p : string) : bool =
  let pl = String.length p in
  i >= 0 && i + pl <= String.length s && String.sub s i pl = p

(* a vcu range whose braces are TeX braces (the url family: \url{..},
   \nolinkurl{..}, \path{..} and the first argument of \href); the braces of a
   comment, a \verb, a \lstinline or a verbatim environment are not *)
let range_braces_real (s : string) ((a, _) : int * int) : bool =
  sub_at s a "\\url{"
  || sub_at s a "\\nolinkurl{"
  || sub_at s a "\\path{"
  || sub_at s a "\\href{"

(* G1: [pos] is the start of a url-like range holding a '%' (forward cursor; the
   parse only advances) *)
let url_pct_at (st : parse_state) (pos : int) : bool =
  let a = st.url_pct in
  let n = Array.length a in
  while st.up_idx < n && a.(st.up_idx) < pos do
    st.up_idx <- st.up_idx + 1
  done;
  st.up_idx < n && a.(st.up_idx) = pos

(* the same, by binary search (any position) *)
let url_pct_mem (st : parse_state) (a0 : int) : bool =
  let a = st.url_pct in
  let lo = ref 0 and hi = ref (Array.length a - 1) and res = ref false in
  while (not !res) && !lo <= !hi do
    let mid = (!lo + !hi) / 2 in
    if a.(mid) = a0 then res := true
    else if a.(mid) < a0 then lo := mid + 1
    else hi := mid - 1
  done;
  !res

(* How TeX reads a vcu range met inside a macro argument opened at [o]: [`Opaque
   e] a comment (skip to [e]); [`Bytes] url-like text without '%' (its braces
   are TeX braces), or the range that encloses [o] itself (the argument of
   \url); [`Differs] anything else — a \verb, a \lstinline, a verbatim
   environment, or a url holding '%', none of which TeX reads inside an argument
   the way the walker does. A range enclosing [o] that is not url-like is
   opaque. *)
let arg_range_mode (st : parse_state) ((a, e) : int * int) (o : int) =
  if String.unsafe_get st.src a = '%' then `Opaque e
  else if range_braces_real st.src (a, e) then
    if a <= o || not (url_pct_mem st a) then `Bytes else `Differs
  else if a <= o then `Opaque e
  else `Differs

(* G1: where TeX closes the brace group opened at [o] (escaped braces do not
   count; see [arg_range_mode] for vcu ranges). [None] when the group is still
   open at EOF or TeX reads a range inside it differently. *)
let tex_group_close (st : parse_state) (rd : readiness) (o : int) : int option =
  let v = rd.vcu in
  let nv = Array.length v in
  let idx = ref (first_range_ending_after v o) in
  let i = ref (o + 1)
  and depth = ref 1
  and res = ref None
  and stop = ref false in
  while (not !stop) && !res = None && !i < st.len do
    while !idx < nv && snd v.(!idx) <= !i do
      incr idx
    done;
    let mode =
      if !idx < nv && fst v.(!idx) <= !i then arg_range_mode st v.(!idx) o
      else `Bytes
    in
    match mode with
    | `Opaque e -> i := e
    | `Differs -> stop := true
    | `Bytes ->
        let c = String.unsafe_get st.src !i in
        if c = '\\' then i := !i + 2
        else (
          if c = '{' then incr depth
          else if c = '}' then (
            decr depth;
            if !depth = 0 then res := Some !i);
          incr i)
  done;
  if !stop then None else !res

(* G1: where TeX's delimited optional argument opened at [o] ends: the first
   unescaped ']' at brace depth 0 ([arg_range_mode] for vcu ranges). [None] when
   a brace group closes first (TeX: an extra '}'), at EOF, or when TeX reads a
   range inside it differently. *)
let tex_opt_close (st : parse_state) (rd : readiness) (o : int) : int option =
  let v = rd.vcu in
  let nv = Array.length v in
  let idx = ref (first_range_ending_after v o) in
  let i = ref (o + 1)
  and depth = ref 0
  and res = ref None
  and stop = ref false in
  while (not !stop) && !i < st.len do
    while !idx < nv && snd v.(!idx) <= !i do
      incr idx
    done;
    let mode =
      if !idx < nv && fst v.(!idx) <= !i then arg_range_mode st v.(!idx) o
      else `Bytes
    in
    match mode with
    | `Opaque e -> i := e
    | `Differs ->
        res := None;
        stop := true
    | `Bytes ->
        let c = String.unsafe_get st.src !i in
        if c = '\\' then i := !i + 2
        else (
          if c = '{' then incr depth
          else if c = '}' then (
            decr depth;
            if !depth < 0 then stop := true)
          else if c = ']' && !depth = 0 then (
            res := Some !i;
            stop := true);
          incr i)
  done;
  !res

(* G1 catch-all: the main loop stands strictly inside a vcu range, i.e. it is
   reading as live text bytes the walker (and TeX) read as a comment, a \verb, a
   \lstinline, a verbatim-like environment Parser_l2 does not know (alltt,
   comment, verbatim*, ...) or a url argument. From here on Parser_l2's state is
   not TeX's: switch readiness semantics off. *)
let readiness_guard (st : parse_state) : unit =
  match st.rd with
  | Some rd when not st.desync ->
      let v = rd.vcu in
      let n = Array.length v in
      while st.vcu_idx < n && snd v.(st.vcu_idx) <= st.pos do
        st.vcu_idx <- st.vcu_idx + 1
      done;
      if st.vcu_idx < n && fst v.(st.vcu_idx) < st.pos then st.desync <- true
      else if url_pct_at st st.pos then st.desync <- true
  | _ -> ()

(* G1 inside the A' scans: a url-like range holding '%' starts here *)
let url_pct_point (st : parse_state) : unit =
  if rd_live st && url_pct_at st st.pos then st.desync <- true

(* ── Verbatim environments (opaque) ─────────────────────────── *)

let verbatim_envs =
  [ "verbatim"; "lstlisting"; "minted"; "Verbatim"; "tikzpicture" ]

let is_verbatim_env name = List.mem name verbatim_envs

(* ── Math environment names ─────────────────────────────────── *)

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
    "eqnarray*";
    "math";
    "displaymath";
    "flalign";
    "flalign*";
    (* amsmath inner-math environments *)
    "split";
    "cases";
    "matrix";
    "pmatrix";
    "bmatrix";
    "Bmatrix";
    "vmatrix";
    "Vmatrix";
    "smallmatrix";
    "aligned";
    "alignedat";
    "gathered";
  ]

let is_math_env name = List.mem name math_envs

(* ── Comment parsing ────────────────────────────────────────── *)

let parse_comment (st : parse_state) : located_node =
  let loc = current_loc st in
  advance st;
  (* skip % *)
  let start = st.pos in
  (* A'(b), readiness mode only: TeX ends a line, and so a comment, at CR as at
     LF (the walker's comment ranges stop there too) *)
  let cr_ends = rd_live st in
  while
    st.pos < st.len
    &&
    let c = String.unsafe_get st.src st.pos in
    c <> '\n' && not (cr_ends && c = '\r')
  do
    advance st
  done;
  let text = String.sub st.src start (st.pos - start) in
  { node = Comment text; loc = close_loc loc st }

(* ── Math mode parsing ──────────────────────────────────────── *)

let parse_inline_math (st : parse_state) : located_node =
  let loc = current_loc st in
  advance st;
  (* skip opening $ *)
  let buf = Buffer.create 64 in
  let found_close = ref false in
  while st.pos < st.len && not !found_close do
    url_pct_point st;
    match comment_end st st.pos with
    | Some e ->
        (* A': a comment inside math is not math (readiness mode only) *)
        Buffer.add_string buf (String.sub st.src st.pos (e - st.pos));
        advance_to st e
    | None ->
        let c = String.unsafe_get st.src st.pos in
        if c = '$' then (
          found_close := true;
          advance st)
        else if c = '\\' && st.pos + 1 < st.len then (
          Buffer.add_char buf c;
          advance st;
          Buffer.add_char buf (String.unsafe_get st.src st.pos);
          advance st)
        else (
          Buffer.add_char buf c;
          advance st)
  done;
  if not !found_close then record_error st "Unclosed inline math $";
  { node = MathInline (Buffer.contents buf); loc = close_loc loc st }

let parse_display_math_bracket (st : parse_state) : located_node =
  let loc = current_loc st in
  advance_n st 2;
  (* skip \[ *)
  let buf = Buffer.create 64 in
  let found_close = ref false in
  while st.pos < st.len && not !found_close do
    url_pct_point st;
    match comment_end st st.pos with
    | Some e ->
        (* A' (readiness mode only) *)
        Buffer.add_string buf (String.sub st.src st.pos (e - st.pos));
        advance_to st e
    | None ->
        if starts_with st "\\]" then (
          found_close := true;
          advance_n st 2)
        else (
          Buffer.add_char buf (String.unsafe_get st.src st.pos);
          advance st)
  done;
  if not !found_close then record_error st "Unclosed display math \\[";
  { node = MathDisplay (Buffer.contents buf); loc = close_loc loc st }

let parse_paren_math (st : parse_state) : located_node =
  let loc = current_loc st in
  advance_n st 2;
  (* skip \( *)
  let buf = Buffer.create 64 in
  let found_close = ref false in
  while st.pos < st.len && not !found_close do
    url_pct_point st;
    match comment_end st st.pos with
    | Some e ->
        (* A' (readiness mode only) *)
        Buffer.add_string buf (String.sub st.src st.pos (e - st.pos));
        advance_to st e
    | None ->
        if starts_with st "\\)" then (
          found_close := true;
          advance_n st 2)
        else (
          Buffer.add_char buf (String.unsafe_get st.src st.pos);
          advance st)
  done;
  if not !found_close then record_error st "Unclosed paren math \\(";
  { node = MathInline (Buffer.contents buf); loc = close_loc loc st }

(* ── Environment body parsing ───────────────────────────────── *)

let parse_env_body ?(comments_live = false) (st : parse_state)
    (env_name : string) : string =
  let end_tag = "\\end{" ^ env_name ^ "}" in
  let elen = String.length end_tag in
  let buf = Buffer.create 256 in
  let found = ref false in
  while st.pos < st.len && not !found do
    if comments_live then url_pct_point st;
    match if comments_live then comment_end st st.pos else None with
    | Some e ->
        (* A' (readiness mode only): a math environment or a tikzpicture is read
           with normal catcodes, so a commented \end{..} is not its end *)
        Buffer.add_string buf (String.sub st.src st.pos (e - st.pos));
        advance_to st e
    | None ->
        if starts_with st end_tag then (
          found := true;
          advance_n st elen)
        else (
          Buffer.add_char buf (String.unsafe_get st.src st.pos);
          advance st)
  done;
  if not !found then record_error st ("Unclosed environment: " ^ env_name);
  Buffer.contents buf

(* ── Command name parsing ───────────────────────────────────── *)

let parse_cmd_name (st : parse_state) : string =
  let start = st.pos in
  while st.pos < st.len && is_letter (String.unsafe_get st.src st.pos) do
    advance st
  done;
  if st.pos > start then
    (* Check for starred variant: \section* etc. *)
    let name = String.sub st.src start (st.pos - start) in
    if st.pos < st.len && String.unsafe_get st.src st.pos = '*' then (
      advance st;
      name ^ "*")
    else name
  else if st.pos < st.len then (
    let c = String.unsafe_get st.src st.pos in
    advance st;
    String.make 1 c)
  else ""

(* ── Optional argument [..] parsing ─────────────────────────── *)

let parse_opt_arg (st : parse_state) : string option =
  if st.pos < st.len && String.unsafe_get st.src st.pos = '[' then (
    let o = st.pos in
    advance st;
    let buf = Buffer.create 32 in
    let depth = ref 1 in
    while st.pos < st.len && !depth > 0 do
      let c = String.unsafe_get st.src st.pos in
      if c = '[' then incr depth else if c = ']' then decr depth;
      if !depth > 0 then Buffer.add_char buf c;
      advance st
    done;
    (* G1 (readiness mode): the raw extent (nested '[', no brace or comment
       awareness) must be TeX's (first ']' at brace depth 0, \] not a delimiter,
       comments and verbatim opaque); otherwise desync *)
    (match st.rd with
    | Some rd when not st.desync ->
        let raw = if !depth = 0 then Some (st.pos - 1) else None in
        if raw = None || tex_opt_close st rd o <> raw then st.desync <- true
    | _ -> ());
    Some (Buffer.contents buf))
  else None

(* ── Brace argument {...} parsing ───────────────────────────── *)

let parse_brace_arg ?(tex_aware = false) (st : parse_state) : string option =
  (* [tex_aware] — DEFINITION-argument semantics ONLY (the OPEN-041 branch):
     skip a leading %-comment, treat [\{]/[\}] as literal, and treat a [%]
     comment's braces as dead, exactly as TeX reads a definition body. The
     DEFAULT is the historical raw count: generic command arguments include
     verbatim-argument commands ([\url]/[\href]/[\path]) where '%' is a LIVE
     byte — applying the comment skip there overshot the closing brace and both
     MANUFACTURED a false-READY (live fatal swallowed after a %-bearing \url)
     and over-rejected a compiling doc (measured kill pair, C-36). *)
  let skip_ws () =
    while
      st.pos < st.len
      &&
      let c = String.unsafe_get st.src st.pos in
      (* CR counts: CRLF sources put a '\r' before the argument group and the
         skip must cross it (measured: a CRLF \newenvironment body leaked) *)
      c = ' ' || c = '\t' || c = '\n' || c = '\r'
    do
      advance st
    done
  in
  skip_ws ();
  (if tex_aware then
     (* canonical definition style puts a %-comment between the command and its
        body groups: \newenvironment{x}%\n{..}{..} (measured leak) *)
     let progress = ref true in
     while !progress do
       progress := false;
       if st.pos < st.len && String.unsafe_get st.src st.pos = '%' then (
         while
           st.pos < st.len
           &&
           let ch = String.unsafe_get st.src st.pos in
           ch <> '\n' && ch <> '\r'
         do
           advance st
         done;
         skip_ws ();
         progress := true)
     done);
  if st.pos < st.len && String.unsafe_get st.src st.pos = '{' then (
    let o = st.pos in
    advance st;
    let buf = Buffer.create 32 in
    let depth = ref 1 in
    while st.pos < st.len && !depth > 0 do
      let c = String.unsafe_get st.src st.pos in
      if tex_aware && c = '\\' && st.pos + 1 < st.len then (
        Buffer.add_char buf c;
        advance st;
        if !depth > 0 then Buffer.add_char buf (String.unsafe_get st.src st.pos);
        advance st)
      else if tex_aware && c = '%' then
        while
          st.pos < st.len
          &&
          let ch = String.unsafe_get st.src st.pos in
          ch <> '\n' && ch <> '\r'
        do
          if !depth > 0 then
            Buffer.add_char buf (String.unsafe_get st.src st.pos);
          advance st
        done
      else (
        if c = '{' then incr depth else if c = '}' then decr depth;
        if !depth > 0 then Buffer.add_char buf c;
        advance st)
    done;
    (* G1 (readiness mode): a RAW argument (escaped braces, braces in a comment
       or a \verb all count) must end where TeX's group ends; when it does not
       (p55/c29/c31: a commented '}' closed it), Parser_l2's frames are no
       longer TeX's: desync. Definition bodies ([tex_aware]) are read TeX's way
       already and are not checked. *)
    (if not tex_aware then
       match st.rd with
       | Some rd when not st.desync ->
           let raw = if !depth = 0 then Some (st.pos - 1) else None in
           if raw = None || tex_group_close st rd o <> raw then
             st.desync <- true
       | _ -> ());
    Some (Buffer.contents buf))
  else None

(* ── (B) certified \iffalse spans (readiness mode) ──────────── *)

(* the number of backslashes immediately before [k] is odd: [s.[k]] is the name
   of a control symbol *)
let escaped_at (s : string) (k : int) : bool =
  let j = ref (k - 1) in
  while !j >= 0 && String.unsafe_get s !j = '\\' do
    decr j
  done;
  (k - 1 - !j) land 1 = 1

(* CS: the absorption arity of a control symbol \c; [None] fails the window
   (including \@ and every symbol not listed) *)
let cs_arity (c : char) : int option =
  match c with
  | '\\' | ',' | ';' | ':' | '!' | ' ' | '%' | '&' | '#' | '$' | '_' | '{' | '}'
  | '/' | '-' | '[' | ']' | '(' | ')' ->
      Some 0
  | '\'' | '"' | '^' | '~' | '`' | '=' | '.' -> Some 1
  | _ -> None

let is_ws_byte (c : char) : bool =
  c = ' ' || c = '\t' || c = '\n' || c = '\r' || c = '\012'

(* the control word whose name is the letter run ending at [k], as [Some (name,
   backslash_offset)] *)
let cw_ending_at (s : string) (k : int) : (string * int) option =
  if k < 0 || not (is_letter (String.unsafe_get s k)) then None
  else
    let j = ref k in
    while !j > 0 && is_letter (String.unsafe_get s (!j - 1)) do
      decr j
    done;
    let b = !j - 1 in
    if b >= 0 && String.unsafe_get s b = '\\' && not (escaped_at s b) then
      Some (String.sub s !j (k - !j + 1), b)
    else None

(* C2 window_ok: walking left from the \iffalse at [p0], no pending undelimited
   macro argument can reach it. There are at most 9 parameters and each takes at
   least one token, so 9 units of anything certify; every unit is counted at
   most once and \par units are not counted, which only lowers positions (the
   conservative direction). [unit a] counts one unit whose pending arity is [a]:
   the absorber needs [a < pos]. *)
let window_ok (st : parse_state) (rd : readiness) (drt : dead_rt) (p0 : int) :
    bool =
  let s = st.src in
  let cfg = drt.cfg in
  let v = rd.vcu in
  let pos = ref 0 and k = ref (p0 - 1) in
  let result = ref None in
  let budget = ref 20000 in
  let fail () = result := Some false in
  let unit_ a =
    incr pos;
    if a >= !pos then fail ()
  in
  let is_comment_range r = String.unsafe_get s (fst v.(r)) = '%' in
  (* skip whitespace and comment bytes leftwards from [j]; an escaped whitespace
     byte is a control symbol and stops the skip *)
  let skip_ws_left j =
    let j = ref j and go = ref true in
    while !go && !j >= 0 && !budget > 0 do
      decr budget;
      let r = range_at v !j in
      if r >= 0 && is_comment_range r then j := fst v.(r) - 1
      else if is_ws_byte (String.unsafe_get s !j) && not (escaped_at s !j) then
        decr j
      else go := false
    done;
    !j
  in
  while !result = None do
    if !pos >= 9 then result := Some true
    else if !budget <= 0 then fail ()
    else (
      k := skip_ws_left !k;
      if !k < 0 then result := Some true
      else if !k + 1 = st.last_dead_end then
        (* the \fi that closed a certified span: nothing is pending *)
        result := Some true
      else
        let c = String.unsafe_get s !k in
        let r = range_at v !k in
        if
          cfg.shorthand_active
          && c >= '!'
          && c <= '~'
          && (not (is_letter c))
          && not (c >= '0' && c <= '9')
        then fail ()
        else if r >= 0 then (
          (* a verbatim-like or url-like construct: one opaque unit, its own
             arguments inside it; \href{u} still owes its text argument *)
          let a, _ = v.(r) in
          unit_ (if sub_at s a "\\href{" then 1 else 0);
          k := a - 1)
        else if is_letter c then
          match cw_ending_at s !k with
          | Some (w, b) -> (
              if cfg.window_off || Hashtbl.mem drt.redefined_t w then fail ()
              else
                match Hashtbl.find_opt arity_t w with
                | None -> fail ()
                | Some a ->
                    unit_ a;
                    k := b - 1)
          | None ->
              (* plain letters: one unit each *)
              while
                !result = None
                && !pos < 9
                && !k >= 0
                && is_letter (String.unsafe_get s !k)
              do
                incr pos;
                decr k
              done
        else if escaped_at s !k then (
          (* a control symbol \c *)
          match cs_arity c with
          | None -> fail ()
          | Some a ->
              unit_ a;
              k := !k - 2)
        else if c = '}' then (
          (* the matching unescaped '{', vcu ranges opaque, byte budget 4000 *)
          let depth = ref 1
          and j = ref (!k - 1)
          and gb = ref 4000 in
          let o = ref (-1) in
          while !o < 0 && !j >= 0 && !gb > 0 do
            let r = range_at v !j in
            if r >= 0 then (
              gb := !gb - (!j - fst v.(r) + 1);
              j := fst v.(r) - 1)
            else
              let ch = String.unsafe_get s !j in
              if (ch = '{' || ch = '}') && not (escaped_at s !j) then
                if ch = '}' then incr depth
                else (
                  decr depth;
                  if !depth = 0 then o := !j);
              if !o < 0 then (
                decr j;
                decr gb)
          done;
          if !o < 0 then fail ()
          else
            let q = skip_ws_left (!o - 1) in
            match cw_ending_at s q with
            | Some ("begin", b) -> (
                let e = String.sub s (!o + 1) (!k - !o - 1) in
                match Hashtbl.find_opt drt.env0_t e with
                | None -> fail ()
                | Some a ->
                    unit_ a;
                    k := b - 1)
            | Some ("end", b) ->
                unit_ 0;
                k := b - 1
            | _ ->
                (* a plain group *)
                unit_ 0;
                k := !o - 1)
        else if c = ']' then (
          (* zero width: back to the unescaped '['; a brace or BOF first
             fails *)
          let j = ref (!k - 1)
          and found = ref (-1)
          and bad = ref false in
          while !found < 0 && (not !bad) && !j >= 0 do
            let r = range_at v !j in
            if r >= 0 then j := fst v.(r) - 1
            else if escaped_at s !j then j := !j - 2
            else
              let ch = String.unsafe_get s !j in
              if ch = '[' then found := !j
              else if ch = '{' || ch = '}' then bad := true
              else decr j
          done;
          if !found < 0 then fail () else k := !found - 1)
        else if c = '{' || c = '[' || c = '\\' then
          (* an unmatched opener, or an escape char whose name was read as
             something else *)
          fail ()
        else if c = '*' then decr k
        else if c >= '0' && c <= '9' then (
          incr pos;
          decr k)
        else if Char.code c >= 0x80 then (
          if cfg.utf8_active || !pos = 0 then fail ()
          else
            (* one well-formed UTF-8 sequence is one unit *)
            let j = ref !k and cnt = ref 0 in
            while
              !cnt < 3
              && !j > 0
              && Char.code (String.unsafe_get s !j) land 0xC0 = 0x80
            do
              decr j;
              incr cnt
            done;
            if
              Char.code (String.unsafe_get s !j) >= 0xC0
              && String.is_valid_utf_8 (String.sub s !j (!k - !j + 1))
            then (
              incr pos;
              k := !j - 1)
            else fail ())
        else if c >= '!' && c <= '~' then
          if c = '@' || c = '%' then fail ()
          else if c = '~' && cfg.tilde_active then fail ()
          else if !pos = 0 && not (c = '.' || c = ',' || c = ')') then fail ()
          else (
            incr pos;
            decr k)
        else fail ())
  done;
  !result = Some true

(* C2' bracket scope: no unescaped '[' outside vcu ranges, in the paragraph of
   [p0] (or since BOF when [opt_scope_bof]), is still open at [p0] — TeX's
   delimited optional argument would carry the \iffalse (c26, c65). A '[' whose
   brace group closes before its ']' also fails. Incremental: the parse visits
   \iffalse offsets in increasing order. *)
let bracket_scope_ok (st : parse_state) (rd : readiness) (drt : dead_rt)
    (p0 : int) : bool =
  let s = st.src in
  let v = rd.vcu in
  let nv = Array.length v in
  let bof = drt.cfg.opt_scope_bof in
  let i = ref st.bs_upto in
  while !i < p0 do
    while st.bs_vidx < nv && snd v.(st.bs_vidx) <= !i do
      st.bs_vidx <- st.bs_vidx + 1
    done;
    if st.bs_vidx < nv && fst v.(st.bs_vidx) <= !i then (
      (* a comment or verbatim-like range: opaque, and the line is not blank *)
      i := snd v.(st.bs_vidx);
      st.bs_run <- 0;
      st.bs_blank <- false)
    else
      let c = String.unsafe_get s !i in
      if c = '\\' then (
        st.bs_run <- st.bs_run + 1;
        st.bs_blank <- false;
        incr i)
      else
        let escaped = st.bs_run land 1 = 1 in
        st.bs_run <- 0;
        if c = '\n' || c = '\r' then (
          let nxt =
            if
              c = '\r' && !i + 1 < st.len && String.unsafe_get s (!i + 1) = '\n'
            then !i + 2
            else !i + 1
          in
          if st.bs_blank && not bof then (
            (* a blank line: a new paragraph *)
            st.bs_stack <- [ false ];
            st.bs_bad <- false);
          st.bs_blank <- true;
          i := nxt)
        else if c = ' ' || c = '\t' then incr i
        else (
          st.bs_blank <- false;
          (if not escaped then
             match c with
             | '[' -> (
                 match st.bs_stack with
                 | _ :: tl -> st.bs_stack <- true :: tl
                 | [] -> st.bs_stack <- [ true ])
             | ']' -> (
                 match st.bs_stack with
                 | _ :: tl -> st.bs_stack <- false :: tl
                 | [] -> st.bs_stack <- [ false ])
             | '{' -> st.bs_stack <- false :: st.bs_stack
             | '}' -> (
                 match st.bs_stack with
                 | top :: tl ->
                     if top then st.bs_bad <- true;
                     st.bs_stack <- (if tl = [] then [ false ] else tl)
                 | [] -> st.bs_stack <- [ false ])
             | _ -> ());
          incr i)
  done;
  if !i > st.bs_upto then st.bs_upto <- !i;
  (not st.bs_bad) && not (List.mem true st.bs_stack)

(* C3 + C4 forward_match: TeX's skip-mode scan from [q] (just after the
   \iffalse) over the raw bytes — nothing in dead text is verbatim, so vcu is
   ignored — returning the end of the \fi that closes the conditional. It must
   be exact or abort ([None]): stopping early is not safe (c10, c11, c15, c16,
   c35). C4: the skipped span must be brace-balanced, otherwise TeX's live brace
   structure after the \fi differs from the bytes (and from the parse). *)
let forward_match (st : parse_state) (drt : dead_rt) (q : int) : int option =
  let s = st.src and n = st.len in
  let i = ref q and level = ref 0 and braces = ref 0 in
  let res = ref None and stop = ref false in
  while not !stop do
    if !i >= n then stop := true
    else
      let c = String.unsafe_get s !i in
      if c = '^' && !i + 1 < n && String.unsafe_get s (!i + 1) = '^' then
        stop := true
      else if c = '%' then
        (* an unescaped '%' (escape pairs are consumed whole): a comment to the
           end of the line, for every name (F1) *)
        while
          !i < n
          &&
          let ch = String.unsafe_get s !i in
          ch <> '\n' && ch <> '\r'
        do
          incr i
        done
      else if c = '{' then (
        incr braces;
        incr i)
      else if c = '}' then (
        decr braces;
        if !braces < 0 then stop := true else incr i)
      else if
        Char.code c < 0x20
        && c <> '\t'
        && c <> '\n'
        && c <> '\r'
        && c <> '\012'
        || Char.code c = 0x7f
      then
        (* a catcode-15 (invalid) byte errors even in skip mode *)
        stop := true
      else if c = '\\' then
        if !i + 1 >= n then stop := true
        else
          let c1 = String.unsafe_get s (!i + 1) in
          if is_letter c1 then (
            let j = ref (!i + 1) in
            while !j < n && is_letter (String.unsafe_get s !j) do
              incr j
            done;
            let w = String.sub s (!i + 1) (!j - !i - 1) in
            if !j < n && String.unsafe_get s !j = '@' then
              (* F4: under \makeatletter the name runs on *)
              stop := true
            else if w = "fi" then
              if !level = 0 then (
                if !braces = 0 then res := Some !j;
                stop := true)
              else (
                decr level;
                i := !j)
            else if w = "repeat" then
              if !level = 0 then stop := true
              else (
                decr level;
                i := !j)
            else if Hashtbl.mem drt.fi_alias_t w || Hashtbl.mem fi_like_t w then
              stop := true
            else if Hashtbl.mem else_or_t w then
              if !level = 0 then stop := true else i := !j
            else if Hashtbl.mem p_if_t w || Hashtbl.mem drt.counted_t w then (
              incr level;
              i := !j)
            else if
              String.length w >= 2
              && w.[0] = 'i'
              && w.[1] = 'f'
              && not (Hashtbl.mem drt.w_macro_t w)
            then (* F2: an unknown conditional *)
              stop := true
            else i := !j)
          else if c1 = '^' && !i + 2 < n && String.unsafe_get s (!i + 2) = '^'
          then stop := true
          else i := !i + 2
      else incr i
  done;
  !res

(* C0-C4 for the control word [name] whose backslash is at [p0] (the parser
   stands just after the name): [Some f] = skip to [f]. *)
let try_certify (st : parse_state) (p0 : int) (name : string) : int option =
  match (st.rd, st.drt) with
  | Some rd, Some drt when (not st.desync) && name = "iffalse" ->
      let q = st.pos in
      let nx_ok =
        q >= st.len
        ||
        let c = String.unsafe_get st.src q in
        (not (is_letter c)) && c <> '@' && c <> '*'
      in
      if not nx_ok then None
      else if range_at rd.vcu p0 >= 0 then None
      else if
        not
          (List.for_all
             (function F_group -> false | F_env e -> Hashtbl.mem drt.env0_t e)
             st.frames)
      then None
      else if not (window_ok st rd drt p0) then None
      else if not (bracket_scope_ok st rd drt p0) then None
      else forward_match st drt q
  | _ -> None

(* ── Main recursive parser ──────────────────────────────────── *)

let max_nesting_depth = 500

let rec parse_nodes ?(depth = 0) (st : parse_state)
    (stop_at_end : string option) : located_node list =
  if depth > max_nesting_depth then (
    record_error st
      (Printf.sprintf "Maximum nesting depth %d exceeded" max_nesting_depth);
    [])
  else
    let nodes = ref [] in
    let running = ref true in
    while st.pos < st.len && !running do
      readiness_guard st;
      let loc = current_loc st in
      match peek st with
      | None -> running := false
      | Some '%' ->
          let n = parse_comment st in
          nodes := n :: !nodes
      | Some '$' ->
          if st.pos + 1 < st.len && String.unsafe_get st.src (st.pos + 1) = '$'
          then (
            (* Display math $$ *)
            advance_n st 2;
            let buf = Buffer.create 64 in
            let found = ref false in
            while st.pos < st.len && not !found do
              if
                st.pos + 1 < st.len
                && String.unsafe_get st.src st.pos = '$'
                && String.unsafe_get st.src (st.pos + 1) = '$'
              then (
                found := true;
                advance_n st 2)
              else (
                Buffer.add_char buf (String.unsafe_get st.src st.pos);
                advance st)
            done;
            nodes :=
              {
                node = MathDisplay (Buffer.contents buf);
                loc = close_loc loc st;
              }
              :: !nodes)
          else
            let n = parse_inline_math st in
            nodes := n :: !nodes
      | Some '\\' ->
          if starts_with st "\\[" then
            let n = parse_display_math_bracket st in
            nodes := n :: !nodes
          else if starts_with st "\\(" then
            let n = parse_paren_math st in
            nodes := n :: !nodes
          else if starts_with st "\\begin{" then (
            advance_n st 7;
            (* skip \begin{ *)
            let name_start = st.pos in
            while st.pos < st.len && String.unsafe_get st.src st.pos <> '}' do
              advance st
            done;
            let env_name = String.sub st.src name_start (st.pos - name_start) in
            if st.pos < st.len then advance st;
            (* skip } *)
            if is_verbatim_env env_name then
              (* Parse verbatim content as opaque string. A' (readiness mode):
                 tikzpicture is read with normal catcodes, so its comments are
                 comments; the real verbatim envs never skip them. *)
              let content =
                parse_env_body ~comments_live:(env_name = "tikzpicture") st
                  env_name
              in
              nodes :=
                {
                  node = Verbatim { env_name; content };
                  loc = close_loc loc st;
                }
                :: !nodes
            else if is_math_env env_name then
              let content = parse_env_body ~comments_live:true st env_name in
              nodes :=
                { node = MathDisplay content; loc = close_loc loc st } :: !nodes
            else
              (* Parse environment body recursively *)
              let body_lnodes =
                st.frames <- F_env env_name :: st.frames;
                let r = parse_nodes ~depth:(depth + 1) st (Some env_name) in
                st.frames <- (match st.frames with _ :: tl -> tl | [] -> []);
                r
              in
              let body = List.map (fun ln -> ln.node) body_lnodes in
              nodes :=
                {
                  node = Environment { env_name; opts = []; body };
                  loc = close_loc loc st;
                }
                :: !nodes;
              (* OPEN-030/d4: [\end{document}] TERMINATES TeX - every byte after
                 the TOP-LEVEL document environment closes is never read, yet
                 the parser kept parsing tail junk (a second [\end{document}],
                 stray envs, half-deleted paragraphs) and its errors blocked
                 readiness on 2 measured compiling papers. Stop here, exactly
                 where the parser MATCHED the close - a textual [\end{document}]
                 inside a group or a dead branch never reaches this frame at
                 depth 0, so the OPEN-030 truncation-polarity trap (dead-end
                 truncation hiding live fatals) does not arise. Byte-level T5
                 rules still scan the tail; only the NODE stream ends. *)
              if
                env_name = "document"
                && depth = 0
                && stop_at_end = None
                && st.if_depth = 0
                && not st.if_poisoned
              then st.pos <- st.len)
          else if starts_with st "\\end{" then (
            advance_n st 5;
            let name_start = st.pos in
            while st.pos < st.len && String.unsafe_get st.src st.pos <> '}' do
              advance st
            done;
            let env_name = String.sub st.src name_start (st.pos - name_start) in
            if st.pos < st.len then advance st;
            match stop_at_end with
            | Some expected when expected = env_name -> running := false
            | Some expected ->
                record_error st
                  ("Expected \\end{"
                  ^ expected
                  ^ "} but got \\end{"
                  ^ env_name
                  ^ "}");
                running := false
            | None ->
                (* OPEN-010: [\end{document}] reached INSIDE an open brace group
                   is TeX's silently-closed end-group (log note, exit 0), not a
                   stray [\end] — carry the depth>0 evidence in a DISTINCT
                   message so the readiness layer can exonerate exactly this
                   class (in conjunction with the benign-brace verdict; a
                   depth-0 stray [\end{document}] keeps the old message and
                   stays fatal). *)
                if env_name = "document" && depth > 0 then
                  record_error st
                    "Unexpected \\end{document} inside an open group"
                else record_error st ("Unexpected \\end{" ^ env_name ^ "}"))
          else (
            advance st;
            (* skip \ *)
            let name = parse_cmd_name st in
            match try_certify st loc.offset name with
            | Some f ->
                (* (B), readiness mode only: TeX executes this \iffalse and
                   skips to [f], the end of its \fi. No node, and if_depth is
                   untouched (the conditional is complete). *)
                advance_to st f;
                st.last_dead_end <- f;
                st.certified <- st.certified + 1
            | None ->
                (* G2 (B mode): a lexical Extra \fi/\else/\or. A certified span
                   may have removed the fake error that used to catch it (c17),
                   so [parse_located] re-parses without (B). *)
                if
                  st.drt <> None
                  && st.if_depth = 0
                  && (name = "fi"
                     || name = "else"
                     || name = "or"
                     || name = "fi*"
                     || name = "else*"
                     || name = "or*")
                then st.fi_clamped <- true;
                if name = "fi" then st.if_depth <- max 0 (st.if_depth - 1)
                else if
                  String.length name >= 2 && name.[0] = 'i' && name.[1] = 'f'
                then st.if_depth <- st.if_depth + 1;
                if name = "" then
                  nodes :=
                    { node = Word "\\"; loc = close_loc loc st } :: !nodes
                else if name = "verb" || name = "verb*" then
                  if
                    (* \verb|...| — arbitrary delimiter, opaque content *)
                    st.pos < st.len
                  then (
                    let delim = String.unsafe_get st.src st.pos in
                    advance st;
                    let buf = Buffer.create 64 in
                    let found_close = ref false in
                    while st.pos < st.len && not !found_close do
                      let c = String.unsafe_get st.src st.pos in
                      if c = delim then (
                        found_close := true;
                        advance st)
                      else (
                        Buffer.add_char buf c;
                        advance st)
                    done;
                    if not !found_close then record_error st "Unclosed \\verb";
                    (* G1 (readiness mode): TeX skips spaces before the
                       delimiter and ends \verb at the end of a line; this raw
                       scan does neither, so its extent is not TeX's: desync *)
                    if
                      rd_live st
                      && (delim = ' '
                         || delim = '\t'
                         || delim = '\n'
                         || delim = '\r'
                         || String.contains (Buffer.contents buf) '\n'
                         || String.contains (Buffer.contents buf) '\r')
                    then st.desync <- true;
                    nodes :=
                      {
                        node =
                          Verbatim
                            { env_name = name; content = Buffer.contents buf };
                        loc = close_loc loc st;
                      }
                      :: !nodes)
                  else record_error st "\\verb at end of input"
                else if
                  List.mem name
                    [
                      "newenvironment";
                      "newenvironment*";
                      "renewenvironment";
                      "renewenvironment*";
                      "newcommand";
                      "newcommand*";
                      "renewcommand";
                      "renewcommand*";
                      "providecommand";
                      "providecommand*";
                      "DeclareRobustCommand";
                      "DeclareRobustCommand*";
                      "newtheorem";
                      "newtheorem*";
                    ]
                then (
                  (* OPEN-041: LaTeX definition signature — mandatory NAME, then
                     the optionals, THEN the mandatory bodies:
                     [\newenvironment{x}[n][dflt]{begin}{end}]. The generic loop
                     below reads options FIRST and stops at the first '[', so
                     the body groups leaked into LIVE parsing — an env half
                     inside a body ([{\begin{trivlist}}]) then desynced the
                     whole parse ("Unexpected \end{trivlist}", 4 measured
                     compiling papers). Bodies are inert token groups at
                     definition time; consume them with the raw
                     (escape/comment-aware) scanner. *)
                  let args = ref [] in
                  (match parse_brace_arg ~tex_aware:true st with
                  | Some a -> args := [ a ]
                  | None -> ());
                  let opts = ref [] in
                  let more_opts = ref true in
                  while !more_opts do
                    match parse_opt_arg st with
                    | Some o -> opts := o :: !opts
                    | None -> more_opts := false
                  done;
                  let more_args = ref true in
                  while !more_args do
                    match parse_brace_arg ~tex_aware:true st with
                    | Some a -> args := a :: !args
                    | None -> more_args := false
                  done;
                  (* R1 (C-36): an if-family conditional hidden in an opaque
                     body poisons the tail-stop permanently — see
                     [if_poisoned] *)
                  let has_if s =
                    let n = String.length s in
                    let rec go i =
                      i + 3 <= n
                      && ((s.[i] = '\\' && s.[i + 1] = 'i' && s.[i + 2] = 'f')
                         || go (i + 1))
                    in
                    go 0
                  in
                  if List.exists has_if !args || List.exists has_if !opts then
                    st.if_poisoned <- true;
                  nodes :=
                    {
                      node =
                        Cmd
                          { name; opts = List.rev !opts; args = List.rev !args };
                      loc = close_loc loc st;
                    }
                    :: !nodes)
                else
                  let opts = ref [] in
                  let more_opts = ref true in
                  while !more_opts do
                    match parse_opt_arg st with
                    | Some o -> opts := o :: !opts
                    | None -> more_opts := false
                  done;
                  let args = ref [] in
                  let more_args = ref true in
                  while !more_args do
                    match parse_brace_arg st with
                    | Some a -> args := a :: !args
                    | None -> more_args := false
                  done;
                  nodes :=
                    {
                      node =
                        Cmd
                          { name; opts = List.rev !opts; args = List.rev !args };
                      loc = close_loc loc st;
                    }
                    :: !nodes)
      | Some '{' ->
          advance st;
          st.frames <- F_group :: st.frames;
          let inner = parse_nodes ~depth:(depth + 1) st None in
          st.frames <- (match st.frames with _ :: tl -> tl | [] -> []);
          (* Find closing } *)
          (* The recursive call should have consumed up to } *)
          nodes :=
            {
              node = Group (List.map (fun n -> n.node) inner);
              loc = close_loc loc st;
            }
            :: !nodes
      | Some '}' -> (
          advance st;
          match stop_at_end with
          | None -> running := false (* closing a group *)
          | Some _ -> running := false)
      | Some '\n' ->
          advance st;
          nodes := { node = Newline; loc = close_loc loc st } :: !nodes
      | Some c when c = ' ' || c = '\t' ->
          let start = st.pos in
          while
            st.pos < st.len
            &&
            let c = String.unsafe_get st.src st.pos in
            c = ' ' || c = '\t'
          do
            advance st
          done;
          nodes :=
            {
              node = Whitespace (String.sub st.src start (st.pos - start));
              loc = close_loc loc st;
            }
            :: !nodes
      | Some _ ->
          let start = st.pos in
          while
            st.pos < st.len
            &&
            let c = String.unsafe_get st.src st.pos in
            c <> '\\'
            && c <> '{'
            && c <> '}'
            && c <> '$'
            && c <> '%'
            && c <> '\n'
            && c <> ' '
            && c <> '\t'
          do
            advance st
          done;
          if st.pos > start then
            nodes :=
              {
                node = Word (String.sub st.src start (st.pos - start));
                loc = close_loc loc st;
              }
              :: !nodes
    done;
    List.rev !nodes

(* ── Public parse API ───────────────────────────────────────── *)

(* One readiness-mode parse, G2 included: when a certified span exists and the
   parse met a lexical Extra \fi/\else/\or, the parse is redone with (B) off (A'
   stays), because the skip may have removed the fake error that caught it
   (c17). *)
let parse_readiness_state (rd : readiness) (s : string) :
    located_node list * parse_state * bool =
  let st = make_state ~rd s in
  let nodes = parse_nodes st None in
  if rd.dead <> None && st.fi_clamped && st.certified > 0 then
    let st2 = make_state ~rd:{ rd with dead = None } s in
    let nodes2 = parse_nodes st2 None in
    (nodes2, st2, true)
  else (nodes, st, false)

let parse_located ?readiness (s : string) :
    located_node list * (string * loc) list =
  match readiness with
  | None ->
      let st = make_state s in
      let nodes = parse_nodes st None in
      (nodes, List.rev st.errors)
  | Some rd ->
      let nodes, st, _ = parse_readiness_state rd s in
      (nodes, List.rev st.errors)

type readiness_stats = {
  rs_certified : int;  (** \iffalse spans skipped by the returned parse *)
  rs_fi_clamped : bool;  (** the first parse met a lexical Extra \fi *)
  rs_desync : bool;  (** the returned parse switched readiness off (G1) *)
  rs_reparsed : bool;  (** G2 re-parsed without (B) *)
}

let readiness_stats (rd : readiness) (s : string) : readiness_stats =
  let st1 = make_state ~rd s in
  ignore (parse_nodes st1 None);
  let _, st, reparsed = parse_readiness_state rd s in
  {
    rs_certified = st.certified;
    rs_fi_clamped = st1.fi_clamped;
    rs_desync = st.desync;
    rs_reparsed = reparsed;
  }

let parse (s : string) : node list =
  let nodes, _errors = parse_located s in
  List.map (fun ln -> ln.node) nodes

let parse_with_envs (s : string) : node list = parse s

(* ── Document structure extraction ──────────────────────────── *)

let section_level name =
  match name with
  | "part" | "part*" -> Some (-1)
  | "chapter" | "chapter*" -> Some 0
  | "section" | "section*" -> Some 1
  | "subsection" | "subsection*" -> Some 2
  | "subsubsection" | "subsubsection*" -> Some 3
  | "paragraph" | "paragraph*" -> Some 4
  | "subparagraph" | "subparagraph*" -> Some 5
  | _ -> None

let is_float_env name =
  name = "figure"
  || name = "figure*"
  || name = "table"
  || name = "table*"
  || name = "algorithm"
  || name = "algorithm*"

let extract_document (s : string) : document =
  let nodes, errors = parse_located s in
  let preamble = ref [] in
  let body_nodes = ref [] in
  let in_body = ref false in
  let labels = ref [] in
  let refs = ref [] in
  let packages = ref [] in
  let docclass = ref None in
  List.iter
    (fun ln ->
      (match ln.node with
      | Environment { env_name = "document"; body; _ } ->
          in_body := true;
          body_nodes := List.map (fun n -> { node = n; loc = ln.loc }) body
      | Cmd { name = "label"; args = lbl :: _; _ } ->
          labels := (lbl, ln.loc) :: !labels
      | Cmd { name; args = r :: _; _ }
        when name = "ref"
             || name = "eqref"
             || name = "autoref"
             || name = "cref"
             || name = "Cref"
             || name = "pageref"
             || name = "nameref"
             || name = "href" ->
          refs := (r, ln.loc) :: !refs
      | Cmd { name = "usepackage"; args; opts; _ } ->
          let opt_str = match opts with o :: _ -> Some o | [] -> None in
          List.iter
            (fun pkg_str ->
              let pkgs =
                String.split_on_char ',' pkg_str
                |> List.map String.trim
                |> List.filter (fun s -> String.length s > 0)
              in
              List.iter
                (fun pkg -> packages := (pkg, opt_str, ln.loc) :: !packages)
                pkgs)
            args
      | Cmd { name = "documentclass"; args; opts; _ } ->
          let cls = match args with c :: _ -> c | [] -> "" in
          let opt_str = match opts with o :: _ -> Some o | [] -> None in
          docclass := Some (cls, opt_str)
      | Cmd { name = "bibliography"; args = bib :: _; _ } ->
          (* Track bibliography files as package-like metadata *)
          packages := (bib, Some "bibliography", ln.loc) :: !packages
      | Cmd { name = "bibliographystyle"; args = sty :: _; _ } ->
          packages := (sty, Some "bibliographystyle", ln.loc) :: !packages
      | _ -> ());
      if not !in_body then preamble := ln :: !preamble)
    nodes;
  (* Also scan body nodes for labels/refs (they are children of the document
     env) *)
  List.iter
    (fun ln ->
      match ln.node with
      | Cmd { name = "label"; args = lbl :: _; _ } ->
          labels := (lbl, ln.loc) :: !labels
      | Cmd { name; args = r :: _; _ }
        when name = "ref"
             || name = "eqref"
             || name = "autoref"
             || name = "cref"
             || name = "Cref"
             || name = "pageref"
             || name = "nameref"
             || name = "href" ->
          refs := (r, ln.loc) :: !refs
      | _ -> ())
    !body_nodes;
  let elements =
    List.map
      (fun ln ->
        match ln.node with
        | Environment { env_name; body; _ } when is_float_env env_name ->
            let caption =
              List.find_map
                (function
                  | Cmd { name = "caption"; args = c :: _; _ } -> Some c
                  | _ -> None)
                body
            in
            let label =
              List.find_map
                (function
                  | Cmd { name = "label"; args = l :: _; _ } -> Some l
                  | _ -> None)
                body
            in
            Float { kind = env_name; label; caption; body = [ ln ] }
        | Cmd c -> (
            match section_level c.name with
            | Some level ->
                let title = match c.args with t :: _ -> t | [] -> "" in
                Section { level; title; label = None; children = [] }
            | None -> RawNodes [ ln ])
        | MathDisplay content -> MathBlock { env_name = "display"; content }
        | _ -> RawNodes [ ln ])
      !body_nodes
  in
  {
    preamble = List.rev !preamble;
    body = elements;
    labels = List.rev !labels;
    refs = List.rev !refs;
    errors;
    packages = List.rev !packages;
    documentclass = !docclass;
  }

(* ── Parse success metric ───────────────────────────────────── *)

let parse_success (s : string) : bool =
  let _nodes, errors = parse_located s in
  errors = []

(* ── Dirty region tracking for incremental re-parse ─────────── *)

type dirty_region = { dr_start : int; dr_end : int }

let find_dirty_region (old_src : string) (new_src : string) : dirty_region =
  let old_len = String.length old_src in
  let new_len = String.length new_src in
  let min_len = min old_len new_len in
  (* Find first differing position *)
  let start = ref 0 in
  while !start < min_len && old_src.[!start] = new_src.[!start] do
    incr start
  done;
  (* Find last differing position from the end *)
  let old_end = ref (old_len - 1) in
  let new_end = ref (new_len - 1) in
  while
    !old_end >= !start
    && !new_end >= !start
    && old_src.[!old_end] = new_src.[!new_end]
  do
    decr old_end;
    decr new_end
  done;
  { dr_start = !start; dr_end = !new_end + 1 }

(* ── Legacy API compatibility ───────────────────────────────── *)

let normalize_ws (s : string) : string =
  let b = Buffer.create (String.length s) in
  let n = String.length s in
  let in_ws = ref false in
  for i = 0 to n - 1 do
    let c = String.unsafe_get s i in
    if c = ' ' || c = '\n' || c = '\t' then (
      if not !in_ws then Buffer.add_char b ' ';
      in_ws := true)
    else (
      Buffer.add_char b c;
      in_ws := false)
  done;
  String.trim (Buffer.contents b)

let normalize_punct (s : string) : string =
  let b = Buffer.create (String.length s) in
  let n = String.length s in
  let is_close_punct = function
    | ',' | '.' | ';' | ':' | '!' | '?' | ')' | ']' | '}' -> true
    | _ -> false
  in
  let is_open = function '(' | '[' | '{' -> true | _ -> false in
  let prev = ref None in
  for i = 0 to n - 1 do
    let c = String.unsafe_get s i in
    if c = ' ' then (
      let skip =
        (i + 1 < n && is_close_punct (String.unsafe_get s (i + 1)))
        || match !prev with Some p -> is_open p | None -> false
      in
      if not skip then Buffer.add_char b ' ')
    else Buffer.add_char b c;
    prev := Some c
  done;
  String.trim (Buffer.contents b)

let serialize (nodes : node list) : string =
  let b = Buffer.create 256 in
  let rec go = function
    | [] -> ()
    | Word w :: rest ->
        Buffer.add_string b w;
        Buffer.add_char b ' ';
        go rest
    | Cmd c :: rest ->
        Buffer.add_char b '\\';
        Buffer.add_string b c.name;
        List.iter
          (fun o ->
            Buffer.add_char b '[';
            Buffer.add_string b o;
            Buffer.add_char b ']')
          c.opts;
        List.iter
          (fun a ->
            Buffer.add_char b '{';
            Buffer.add_string b a;
            Buffer.add_char b '}')
          c.args;
        Buffer.add_char b ' ';
        go rest
    | Group g :: rest ->
        Buffer.add_char b '{';
        go g;
        Buffer.add_string b "} ";
        go rest
    | Environment { env_name; body; _ } :: rest ->
        Buffer.add_string b ("\\begin{" ^ env_name ^ "} ");
        go body;
        Buffer.add_string b ("\\end{" ^ env_name ^ "} ");
        go rest
    | MathInline s :: rest ->
        Buffer.add_char b '$';
        Buffer.add_string b s;
        Buffer.add_string b "$ ";
        go rest
    | MathDisplay s :: rest ->
        Buffer.add_string b "\\[";
        Buffer.add_string b s;
        Buffer.add_string b "\\] ";
        go rest
    | Comment s :: rest ->
        Buffer.add_char b '%';
        Buffer.add_string b s;
        Buffer.add_char b '\n';
        go rest
    | Verbatim { env_name; content } :: rest ->
        Buffer.add_string b ("\\begin{" ^ env_name ^ "}");
        Buffer.add_string b content;
        Buffer.add_string b ("\\end{" ^ env_name ^ "} ");
        go rest
    | Whitespace s :: rest ->
        Buffer.add_string b s;
        go rest
    | Newline :: rest ->
        Buffer.add_char b '\n';
        go rest
    | Error { message; _ } :: rest ->
        Buffer.add_string b ("(* ERROR: " ^ message ^ " *)");
        go rest
  in
  go nodes;
  normalize_punct (normalize_ws (Buffer.contents b))
