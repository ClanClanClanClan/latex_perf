(* Lr_walk: an exact walker for TeX's \left / \right / \middle conditions
   (DELIM-003, DELIM-004, DELIM-011), 2026-11-27 belt work.

   Specification: ~/.cache/lp-belt-2026-11-27/design/math/design.txt as amended
   by check/math/design_revised.txt (REV 0-REV 17, REV 19; REV 18 is owner-gated
   and NOT implemented). Section numbers in comments refer to those texts. The
   reference model lrwalk_core.py is not the spec (REV 0).

   Outside the exact domain (a guard G1-G15 or a segment abstain) the walker
   reports no event (owner decision D2, positional per REV 4): it never invents
   an event. Any internal failure also abstains.

   2026-11-28 (final fix round, review false_ready F1): an abstention is NOT "no
   error". [result] returns the abstained source regions as data (the whole
   document, a suffix from the trigger on, or the span of an abstaining math
   segment), and the rules fall back to the pre-change per-segment count inside
   them (Validators_l1, DELIM-003/004/011), so an undecided region gets the
   baseline verdict, never silence. *)

type counts = { unclosed_left : int; extra_right : int; extra_middle : int }

let zero = { unclosed_left = 0; extra_right = 0; extra_middle = 0 }

(* ── tables (section 7, REV 3, REV 4b, REV 11) ────────────────────────── *)

let set (l : string list) : (string, unit) Hashtbl.t =
  let t = Hashtbl.create ((2 * List.length l) + 1) in
  List.iter (fun x -> Hashtbl.replace t x ()) l;
  t

let mem t k = Hashtbl.mem t k
let math_disp_envs = set [ "equation"; "equation*"; "displaymath" ]
let math_inline_envs = set [ "math" ]

let align_math_top =
  set
    [
      "align";
      "align*";
      "flalign";
      "flalign*";
      "alignat";
      "alignat*";
      "gather";
      "gather*";
      "multline";
      "multline*";
      "eqnarray";
      "eqnarray*";
      "IEEEeqnarray";
      "IEEEeqnarray*";
    ]

let matrix_cases_l =
  [
    "matrix";
    "pmatrix";
    "bmatrix";
    "Bmatrix";
    "vmatrix";
    "Vmatrix";
    "smallmatrix";
    "matrix*";
    "pmatrix*";
    "bmatrix*";
    "Bmatrix*";
    "vmatrix*";
    "Vmatrix*";
    "psmallmatrix";
    "bsmallmatrix";
    "vsmallmatrix";
    "Vsmallmatrix";
    "Bsmallmatrix";
    "cases";
    "cases*";
    "dcases";
    "dcases*";
    "rcases";
    "rcases*";
  ]

let matrix_cases = set matrix_cases_l

let align_math_inner =
  set
    ([
       "array";
       "subarray";
       "aligned";
       "alignedat";
       "gathered";
       "split";
       "multlined";
       "CD";
     ]
    @ matrix_cases_l)

let align_text = set [ "tabular"; "tabular*"; "tabularx"; "longtable" ]

let para_text =
  set
    [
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
      "minipage";
      "figure";
      "figure*";
      "table";
      "table*";
      "proof";
      "frame";
      (* REV 14: minted's listing is a float, alltt's body is live TeX *)
      "listing";
      "alltt";
    ]

(* REV 2 families of \\ *)
let noskip_envs =
  set
    ([
       "align";
       "align*";
       "flalign";
       "flalign*";
       "alignat";
       "alignat*";
       "gather";
       "gather*";
       "multline";
       "multline*";
       "split";
       "aligned";
       "alignedat";
       "gathered";
       "subarray";
     ]
    @ matrix_cases_l)

let skip_envs =
  set
    [
      "array";
      "tabular";
      "tabular*";
      "tabularx";
      "longtable";
      "eqnarray";
      "eqnarray*";
      "equation";
      "equation*";
      "displaymath";
    ]

let walker_local_verb =
  set
    [
      "filecontents";
      "filecontents*";
      "SaveVerbatim";
      "VerbatimOut";
      "spverbatim";
    ]

let verb_like_envs =
  set
    (Validators_common.verbatim_envs
    @ [
        "filecontents";
        "filecontents*";
        "SaveVerbatim";
        "VerbatimOut";
        "spverbatim";
      ])

let is_math_align_env x =
  mem math_disp_envs x
  || mem math_inline_envs x
  || mem align_math_top x
  || mem align_math_inner x

let is_table_env x = is_math_align_env x || mem align_text x

(* known commands: argument spec (section 7 + REV 11) *)
let cmd : (string, string) Hashtbl.t =
  let t = Hashtbl.create 256 in
  let add spec l = List.iter (fun n -> Hashtbl.replace t n spec) l in
  add "MM"
    [
      "frac";
      "dfrac";
      "tfrac";
      "cfrac";
      "binom";
      "dbinom";
      "tbinom";
      "overset";
      "underset";
      "stackrel";
      "cancelto";
      "sideset";
    ];
  add "oM" [ "sqrt"; "xrightarrow"; "xleftarrow" ];
  add "sM" [ "operatorname" ];
  add "MMMM" [ "mathchoice" ];
  add "KKKKMM" [ "genfrac" ];
  add "M"
    [
      "mathbf";
      "mathrm";
      "mathit";
      "mathsf";
      "mathtt";
      "mathcal";
      "mathbb";
      "mathfrak";
      "mathscr";
      "mathnormal";
      "mathds";
      "mathbbm";
      "boldsymbol";
      "pmb";
      "hat";
      "tilde";
      "bar";
      "vec";
      "dot";
      "ddot";
      "dddot";
      "check";
      "breve";
      "acute";
      "grave";
      "widehat";
      "widetilde";
      "overline";
      "underline";
      "overrightarrow";
      "overleftarrow";
      "overbrace";
      "underbrace";
      "overbracket";
      "underbracket";
      "phantom";
      "vphantom";
      "hphantom";
      "smash";
      "mathop";
      "mathrel";
      "mathbin";
      "mathord";
      "mathopen";
      "mathclose";
      "mathpunct";
      "mathinner";
      "boxed";
      "cancel";
      "bcancel";
      "xcancel";
    ];
  (* REV 11: bm reads its argument token by token and opens no group *)
  add "Q" [ "bm" ];
  add "T"
    [
      "text";
      "mbox";
      "fbox";
      "textrm";
      "textbf";
      "textit";
      "textsf";
      "texttt";
      "textsc";
      "textup";
      "textsl";
      "textmd";
      "textnormal";
      "emph";
    ];
  add "sT" [ "tag" ];
  add "ooT" [ "makebox"; "framebox" ];
  add "KooT" [ "raisebox" ];
  add "KT" [ "colorbox" ];
  add "KM" [ "textcolor" ];
  add "K" [ "color"; "detokenize" ];
  add "sK"
    [
      "ref";
      "eqref";
      "pageref";
      "cref";
      "Cref";
      "autoref";
      "nameref";
      "hspace";
      "vspace";
      "mspace";
      "nocite";
      "bibliographystyle";
      "bibliography";
      "RequirePackage";
      "documentclass";
      "input";
      "include";
      "typeout";
      "message";
      "hypersetup";
      "setlength";
      "addtolength";
      "setcounter";
      "addtocounter";
      "newcounter";
      "tikzset";
      "pgfplotsset";
      "usetikzlibrary";
      "thispagestyle";
      "pagestyle";
      "cline";
    ];
  add "soK" [ "index"; "glossary"; "label"; "includegraphics"; "usepackage" ];
  add "oKK" [ "pdfbookmark" ];
  add "oK" [ "bookmark" ];
  add "sooK"
    [
      "cite";
      "citep";
      "citet";
      "citealt";
      "citealp";
      "citeauthor";
      "citeyear";
      "citeyearpar";
      "Citep";
      "Citet";
      "parencite";
      "textcite";
      "autocite";
      "footcite";
      "Textcite";
      "Parencite";
      "Autocite";
      "smartcite";
      "supercite";
    ];
  add "KU" [ "href"; "hypertarget" ];
  add "A" [ "substack" ];
  add "E" [ "ensuremath" ];
  add "KSU" [ "multicolumn" ];
  add "UK" [ "texorpdfstring" ];
  add "soU"
    [
      "part";
      "chapter";
      "section";
      "subsection";
      "subsubsection";
      "paragraph";
      "subparagraph";
    ];
  add "oU" [ "caption"; "footnote"; "footnotetext"; "marginpar" ];
  add "oooKU" [ "parbox" ];
  add "D" [ "thanks" ];
  add "I" [ "item" ];
  add "KCC"
    [
      "ifthenelse";
      "ifbool";
      "iftoggle";
      "ifdef";
      "ifundef";
      "ifcsdef";
      "ifdefempty";
      "ifblank";
      "IfFileExists";
      "InputIfFileExists";
    ];
  add "KKCC" [ "ifstrequal" ];
  t

(* commands kept as text boxes at text level (section 7) *)
let text_keep_t =
  set [ "text"; "mbox"; "fbox"; "makebox"; "framebox"; "raisebox"; "colorbox" ]

let zero_cmds =
  set
    (String.split_on_char ' '
       "alpha beta gamma delta epsilon varepsilon zeta eta theta vartheta iota \
        kappa lambda mu nu xi pi varpi rho varrho sigma varsigma tau upsilon \
        phi varphi chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Upsilon \
        Phi Psi Omega sin cos tan sec csc cot sinh cosh tanh arcsin arccos \
        arctan log ln lg exp lim limsup liminf max min sup inf det dim ker deg \
        gcd arg hom Pr cdot cdots ldots dots vdots ddots times div pm mp leq \
        geq neq le ge ll gg subset supset subseteq supseteq in notin ni cup \
        cap setminus to mapsto rightarrow leftarrow Rightarrow Leftarrow \
        Leftrightarrow leftrightarrow longrightarrow longleftarrow \
        Longrightarrow Longleftarrow uparrow downarrow infty partial nabla \
        forall exists neg wedge vee oplus otimes circ bullet star ast sum prod \
        coprod int iint iiint oint bigcup bigcap bigoplus bigotimes bigvee \
        bigwedge quad qquad displaystyle textstyle scriptstyle \
        scriptscriptstyle limits nolimits langle rangle lvert rvert lVert \
        rVert vert Vert lbrace rbrace lbrack rbrack lfloor rfloor lceil rceil \
        mid parallel perp approx sim simeq equiv cong propto prime ell hbar \
        emptyset varnothing nonumber notag relax colon hline displaybreak \
        centering noindent par makeatletter makeatother")

let big_cmds =
  set
    [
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
      "bigm";
      "Bigm";
      "biggm";
      "Biggm";
    ]

let prim_if =
  set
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
    ]

(* REV 4b: package conditionals counted like \newif names *)
let pkg_conds =
  set
    [
      "ifpdf";
      "ifxetex";
      "ifluatex";
      "ifvtex";
      "iftutex";
      "ifPDFTeX";
      "ifXeTeX";
      "ifLuaTeX";
    ]

(* REV 4b: conditional MACROS, skipped as ordinary tokens in dead text *)
let cond_macros =
  set
    [
      "ifthenelse";
      "ifboolexpr";
      "ifbool";
      "iftoggle";
      "ifdef";
      "ifundef";
      "ifcsdef";
      "ifcsundef";
      "ifdefempty";
      "ifblank";
      "ifstrequal";
      "ifnumcomp";
      "ifdimcomp";
      "IfFileExists";
      "InputIfFileExists";
      "IfSubStr";
      "IfStrEq";
      "IfBooleanTF";
      "IfNoValueTF";
      "IfValueTF";
    ]

let struct_names =
  set
    [
      "left";
      "right";
      "middle";
      "mleft";
      "mright";
      "mmiddle";
      "bgroup";
      "egroup";
      "begingroup";
      "endgroup";
      "begin";
      "end";
      "\\";
      "cr";
      "crcr";
      "tabularnewline";
      "text";
      "mbox";
      "hbox";
      "ensuremath";
      "iffalse";
      "iftrue";
      "fi";
      "else";
      "or";
      "unless";
      "intertext";
      "shortintertext";
      "endinput";
    ]

let deny_arg =
  set
    [
      "typeout";
      "message";
      "wlog";
      "write";
      "immediate";
      "label";
      "ref";
      "index";
      "glossary";
      "def";
      "gdef";
      "edef";
      "xdef";
      "let";
      "newcommand";
      "renewcommand";
      "providecommand";
      "DeclareRobustCommand";
      "csname";
      "detokenize";
      "string";
      "meaning";
      "unexpanded";
      "noexpand";
      "expandafter";
      "@gobble";
      "@gobbletwo";
    ]

let def_cmds = set [ "def"; "gdef"; "edef"; "xdef" ]

let newcmd_cmds =
  set [ "newcommand"; "renewcommand"; "providecommand"; "DeclareRobustCommand" ]

let xparse_cmds =
  set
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

let newenv_cmds =
  set [ "newenvironment"; "renewenvironment"; "provideenvironment" ]

let xparse_env_cmds =
  set
    [
      "NewDocumentEnvironment";
      "RenewDocumentEnvironment";
      "ProvideDocumentEnvironment";
      "DeclareDocumentEnvironment";
    ]

let environ_cmds = set [ "NewEnviron"; "RenewEnviron" ]

let copy_cmds =
  set
    [
      "NewCommandCopy";
      "RenewCommandCopy";
      "DeclareCommandCopy";
      "LetLtxMacro";
      "GlobalLetLtxMacro";
    ]

(* T9: a body holding any of these defines something when it runs *)
let defining_words =
  set
    ([
       "def";
       "gdef";
       "edef";
       "xdef";
       "let";
       "futurelet";
       "newif";
       "cslet";
       "letcs";
       "csletcs";
       "csdef";
       "csgdef";
       "@namedef";
       "NewEnviron";
       "RenewEnviron";
       "DeclarePairedDelimiter";
       "DeclarePairedDelimiterX";
       "DeclarePairedDelimiterXPP";
       "DeclareMathOperator";
       "newtheorem";
       "newcolumntype";
     ]
    @ Hashtbl.fold (fun k () a -> k :: a) newcmd_cmds []
    @ Hashtbl.fold (fun k () a -> k :: a) xparse_cmds []
    @ Hashtbl.fold (fun k () a -> k :: a) newenv_cmds []
    @ Hashtbl.fold (fun k () a -> k :: a) xparse_env_cmds []
    @ Hashtbl.fold (fun k () a -> k :: a) copy_cmds [])

let lr_words = set [ "left"; "right"; "middle"; "mleft"; "mright"; "mmiddle" ]

(* ── tokens and the reader ─────────────────────────────────────────────── *)

type tk =
  | Cw of string
  | Cs of char
  | Sp of int * bool (* line ends in the run; true = holds a \par *)
  | Ch of char
  | Rng of int * int (* a non-comment vcu range [a, e) of the live view *)
  | Defspan of int (* a recognised definition (index), skipped as a whole *)
  | Open_box of char (* synthetic: push a Brace of that kind *)
  | Close_box (* synthetic: close the nearest Brace *)
  | End_alias of string (* synthetic: pop the Env UserAlias *)
  | Title_on
  | Title_off

type tok = { t : tk; pos : int; e : int }

let ttext (t : tk) : string =
  match t with
  | Cw s -> "\\" ^ s
  | Cs c -> "\\" ^ String.make 1 c
  | Sp _ -> " "
  | Ch c -> String.make 1 c
  | _ -> ""

type rstate = {
  s_k : int;
  s_zone : int;
  s_zone_end : int;
  s_atl : bool;
  s_eaten : bool;
}

type reader = {
  l : string; (* live view: vcu ranges blanked *)
  raw : string;
  cv : string; (* pure %-comment view (TeX's own catcodes) *)
  n : int;
  rng : (int, int) Hashtbl.t; (* non-comment vcu range start -> end, on l *)
  com_l : (int, int) Hashtbl.t; (* vcu comment ranges *)
  com_cv : (int, int) Hashtbl.t; (* pure comment ranges, on cv *)
  spans : (int, int * int) Hashtbl.t; (* definition span start -> (idx, end) *)
  at_ranges : (int * int) list; (* '@' is a letter there (.sty segments) *)
  mutable k : int;
  mutable bound : int;
  mutable zone : int; (* 0 live view, 1 comment view, 2 alltt (raw) *)
  mutable zone_end : int;
  mutable atl : bool;
  mutable eaten : bool; (* a line end was just eaten (comment / state S) *)
  mutable defspans_on : bool;
  mutable inj : (tok list * string option) list;
  mutable la : (tok * rstate) array;
  mutable la_h : int;
  mutable la_n : int;
  mutable rng_arr : (int * int) array option; (* sorted rng, built on demand *)
}

let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
let is_blank c = c = ' ' || c = '\t'
let is_eol c = c = '\n' || c = '\r'
let in_at_ranges r k = List.exists (fun (a, e) -> a <= k && k < e) r.at_ranges
let letter_at r k c = is_letter c || (c = '@' && (r.atl || in_at_ranges r k))

let snapshot r =
  {
    s_k = r.k;
    s_zone = r.zone;
    s_zone_end = r.zone_end;
    s_atl = r.atl;
    s_eaten = r.eaten;
  }

let restore r st =
  r.k <- st.s_k;
  r.zone <- st.s_zone;
  r.zone_end <- st.s_zone_end;
  r.atl <- st.s_atl;
  r.eaten <- st.s_eaten

(* a position where the live-view tokenizer must stop a blank run *)
let special r k =
  r.zone <> 2
  && (Hashtbl.mem (if r.zone = 0 then r.com_l else r.com_cv) k
     || r.zone = 0
        && (Hashtbl.mem r.rng k || (r.defspans_on && Hashtbl.mem r.spans k)))

let view_of r = match r.zone with 0 -> r.l | 1 -> r.cv | _ -> r.raw

(* eat one line end and the next line's leading blanks (a comment's EOL, or
   state S after a control word); returns true if a line end was eaten *)
let eat_eol r view =
  let lim = min r.bound r.n in
  if r.k < lim && is_eol view.[r.k] then (
    if view.[r.k] = '\r' && r.k + 1 < lim && view.[r.k + 1] = '\n' then
      r.k <- r.k + 2
    else r.k <- r.k + 1;
    while r.k < lim && is_blank view.[r.k] && not (special r r.k) do
      r.k <- r.k + 1
    done;
    true)
  else false

let rec src_token (r : reader) : tok option =
  if r.zone <> 0 && r.k >= r.zone_end then r.zone <- 0;
  let lim = min r.bound r.n in
  if r.k >= lim then None
  else
    let k = r.k in
    let view = view_of r in
    let coms = if r.zone = 0 then r.com_l else r.com_cv in
    match if r.zone = 2 then None else Hashtbl.find_opt coms k with
    | Some e ->
        r.k <- max (k + 1) e;
        ignore (eat_eol r view);
        r.eaten <- true;
        src_token r
    | None -> (
        match
          if r.zone = 0 && r.defspans_on then Hashtbl.find_opt r.spans k
          else None
        with
        | Some (idx, e) ->
            r.k <- max (k + 1) e;
            r.eaten <- false;
            Some { t = Defspan idx; pos = k; e = r.k }
        | None -> (
            match if r.zone = 0 then Hashtbl.find_opt r.rng k else None with
            | Some e ->
                r.k <- max (k + 1) e;
                r.eaten <- false;
                Some { t = Rng (k, e); pos = k; e = r.k }
            | None ->
                let c = view.[k] in
                if c = '\\' then
                  if k + 1 >= lim then (
                    r.k <- k + 1;
                    r.eaten <- false;
                    Some { t = Cs ' '; pos = k; e = k + 1 })
                  else
                    let c1 = view.[k + 1] in
                    if letter_at r (k + 1) c1 then (
                      let j = ref (k + 1) in
                      while !j < lim && letter_at r !j view.[!j] do
                        incr j
                      done;
                      let name = String.sub view (k + 1) (!j - k - 1) in
                      if name = "makeatletter" then r.atl <- true
                      else if name = "makeatother" then r.atl <- false;
                      r.k <- !j;
                      (* state S: blanks after a control word are skipped, and
                         so is one line end with the next line's leading
                         blanks *)
                      while
                        r.k < lim && is_blank view.[r.k] && not (special r r.k)
                      do
                        r.k <- r.k + 1
                      done;
                      r.eaten <- eat_eol r view;
                      Some { t = Cw name; pos = k; e = !j })
                    else (
                      r.k <- k + 2;
                      if
                        is_eol c1
                        && c1 = '\r'
                        && k + 2 < lim
                        && view.[k + 2] = '\n'
                      then r.k <- k + 3;
                      r.eaten <- false;
                      Some
                        {
                          t = Cs (if is_eol c1 then ' ' else c1);
                          pos = k;
                          e = r.k;
                        })
                else if
                  r.zone = 2
                  && (String.contains "$&#^_%~" c || is_blank c || is_eol c)
                then (
                  (* alltt: $ & # ^ _ % ~ blanks and line ends are ordinary *)
                  r.k <- k + 1;
                  Some { t = Ch 'x'; pos = k; e = k + 1 })
                else if is_blank c || is_eol c then (
                  let nl = ref 0 and par = ref false in
                  let line_blank = ref r.eaten in
                  let j = ref k in
                  while
                    !j < lim
                    && (is_blank view.[!j] || is_eol view.[!j])
                    && (!j = k || not (special r !j))
                  do
                    let x = view.[!j] in
                    if is_eol x then (
                      if !line_blank then par := true;
                      incr nl;
                      line_blank := true;
                      if x = '\r' && !j + 1 < lim && view.[!j + 1] = '\n' then
                        incr j)
                    else ();
                    incr j
                  done;
                  r.k <- !j;
                  r.eaten <- false;
                  Some { t = Sp (!nl, !par); pos = k; e = !j })
                else (
                  r.k <- k + 1;
                  r.eaten <- false;
                  Some { t = Ch c; pos = k; e = k + 1 })))

let la_push r (t : tok) st =
  if r.la_h + r.la_n >= Array.length r.la then (
    let na = Array.make (max 64 (2 * (r.la_n + 1))) (t, st) in
    Array.blit r.la r.la_h na 0 r.la_n;
    r.la <- na;
    r.la_h <- 0);
  r.la.(r.la_h + r.la_n) <- (t, st);
  r.la_n <- r.la_n + 1

(* drop the lookahead buffer and rewind the tokenizer to its first token *)
let flush_la r =
  if r.la_n > 0 then (
    let _, st = r.la.(r.la_h) in
    restore r st;
    r.la_h <- 0;
    r.la_n <- 0)

let src_next r =
  if r.la_n > 0 then (
    let t, _ = r.la.(r.la_h) in
    r.la_h <- r.la_h + 1;
    r.la_n <- r.la_n - 1;
    if r.la_n = 0 then r.la_h <- 0;
    Some t)
  else src_token r

let src_peek r i =
  while
    r.la_n <= i
    &&
    let st = snapshot r in
    match src_token r with
    | Some t ->
        la_push r t st;
        true
    | None ->
        restore r st;
        false
  do
    ()
  done;
  if i < r.la_n then Some (fst r.la.(r.la_h + i)) else None

let rec next_raw r : tok option =
  match r.inj with
  | ([], _) :: rest ->
      r.inj <- rest;
      next_raw r
  | (t :: tl, nm) :: rest ->
      r.inj <- (tl, nm) :: rest;
      Some t
  | [] -> src_next r

let peek r i : tok option =
  let rec go l i =
    match l with
    | [] -> src_peek r i
    | (toks, _) :: rest ->
        let len = List.length toks in
        if i < len then Some (List.nth toks i) else go rest (i - len)
  in
  go r.inj i

let is_sp = function Some { t = Sp _; _ } -> true | _ -> false

let peek_nonsp r : tok option =
  let rec go i =
    match peek r i with Some { t = Sp _; _ } -> go (i + 1) | x -> x
  in
  go 0

let skip_sp r =
  while is_sp (peek r 0) do
    ignore (next_raw r)
  done

let inject r ?name (l : tok list) =
  if l <> [] || name <> None then r.inj <- (l, name) :: r.inj

let pending_names r = List.filter_map (fun (_, nm) -> nm) r.inj

(* ── the views ────────────────────────────────────────────────────────── *)

(* every unescaped % to the line end: TeX's comments under standard catcodes,
   whatever vcu thinks is verbatim (REV 14 dead-branch skipping) *)
let pure_comment_ranges (s : string) : (int * int) list =
  let n = String.length s in
  let out = ref [] in
  let i = ref 0 in
  while !i < n do
    let c = s.[!i] in
    if c = '\\' then i := !i + 2
    else if c = '%' then (
      let j = ref !i in
      while !j < n && not (is_eol s.[!j]) do
        incr j
      done;
      out := (!i, !j) :: !out;
      i := !j)
    else incr i
  done;
  List.rev !out

let blank_ranges s ranges =
  let b = Bytes.of_string s in
  let n = Bytes.length b in
  List.iter
    (fun (a, e) ->
      for k = max 0 a to min e n - 1 do
        let ch = Bytes.get b k in
        if not (is_eol ch) then Bytes.set b k ' '
      done)
    ranges;
  Bytes.unsafe_to_string b

let make_reader ?(at_ranges = []) ~(raw : string)
    ~(spans : (int, int * int) Hashtbl.t) () : reader =
  let n = String.length raw in
  let vr = Validators_common.find_verbatim_comment_url_ranges raw in
  let l = blank_ranges raw vr in
  let rng = Hashtbl.create 16 and com_l = Hashtbl.create 16 in
  List.iter
    (fun (a, e) ->
      if a < n && raw.[a] = '%' then Hashtbl.replace com_l a e
      else Hashtbl.replace rng a e)
    vr;
  let pc = pure_comment_ranges raw in
  let cv = blank_ranges raw pc in
  let com_cv = Hashtbl.create 16 in
  List.iter (fun (a, e) -> Hashtbl.replace com_cv a e) pc;
  {
    l;
    raw;
    cv;
    n;
    rng;
    com_l;
    com_cv;
    spans;
    at_ranges;
    k = 0;
    bound = n;
    zone = 0;
    zone_end = n;
    atl = false;
    eaten = false;
    defspans_on = false;
    inj = [];
    la = [||];
    la_h = 0;
    la_n = 0;
    rng_arr = None;
  }

(* the non-comment vcu range strictly containing offset [x] (a < x < e) *)
let range_containing (r : reader) (x : int) : (int * int) option =
  let arr =
    match r.rng_arr with
    | Some a -> a
    | None ->
        let a =
          Array.of_list (Hashtbl.fold (fun a e acc -> (a, e) :: acc) r.rng [])
        in
        Array.sort compare a;
        r.rng_arr <- Some a;
        a
  in
  let lo = ref 0 and hi = ref (Array.length arr - 1) and res = ref None in
  while !res = None && !lo <= !hi do
    let mid = (!lo + !hi) / 2 in
    let a, e = arr.(mid) in
    if x <= a then hi := mid - 1
    else if x >= e then lo := mid + 1
    else res := Some (a, e)
  done;
  !res

(* the tokens of [a, b) of the comment view (REV 14) *)
let tokens_of_region (r : reader) (a : int) (b : int) : tok list =
  let r2 =
    {
      r with
      k = a;
      bound = b;
      zone = 1;
      zone_end = max_int;
      inj = [];
      la = [||];
      la_h = 0;
      la_n = 0;
      defspans_on = false;
      eaten = false;
    }
  in
  let out = ref [] in
  let rec go () =
    match src_token r2 with
    | Some t ->
        out := t :: !out;
        go ()
    | None -> ()
  in
  go ();
  List.rev !out

(* a reader over a token list only (sub-walks, opaque analysis) *)
let list_reader (base : reader) (l : tok list) : reader =
  {
    base with
    k = 0;
    bound = 0;
    zone = 0;
    zone_end = 0;
    inj = [ (l, None) ];
    la = [||];
    la_h = 0;
    la_n = 0;
    defspans_on = false;
  }

(* ── definitions (3.2) and their classes (3.3, REV 5, REV 7, REV 8) ──────── *)

type dkind =
  | DK_macro (* \def family, \newcommand family, xparse, \csdef family *)
  | DK_delimited
  | DK_xparse_other
  | DK_paired
  | DK_known0 (* \DeclareMathOperator *)
  | DK_let (* \let and the copy commands of REV 7 *)
  | DK_env (* \newenvironment family, xparse environments *)
  | DK_environ (* \NewEnviron: collecting, opaque *)
  | DK_other (* \newif, \newtheorem, comment.sty, \newcolumntype *)

type mclass =
  | C_alias
  | C_expand0 (* REV 5: arity 0, not tainted: expanded at each use *)
  | C_plain
  | C_paired
  | C_delim
  | C_tainted
  | C_known0
  | C_let
  | C_env_alias
  | C_env_tainted
  | C_env_opaque
  | C_env_group
  | C_env_plain
  | C_none

type mdef = {
  m_name : string;
  m_env : bool;
  m_start : int;
  m_end : int;
  m_global : bool;
  m_kind : dkind;
  m_arity : int;
  m_opt : bool;
  m_body : tok list;
  m_endbody : tok list;
  m_target : tok option;
  m_spec : string; (* xparse: the argument letters (s o O m), else "" *)
  mutable m_class : mclass;
  mutable m_typeset : bool array;
  mutable m_exec : bool;
  mutable m_pre_ok : bool; (* preamble: at live depth 0 or global, not dead *)
  mutable m_dead : bool;
      (* inside a dead \iffalse / \else branch: TeX certainly never runs it, so
         a later use reads the name as undefined, not as TAINTED *)
}

type prepass = {
  defs : mdef array;
  by_name : (string, int list) Hashtbl.t; (* macro name -> def indices *)
  env_by_name : (string, int list) Hashtbl.t;
  b : int; (* walk start (end of \begin{document}), 0 in fragment mode *)
  stop_at : int; (* REV 4: earliest pre-pass guard trigger *)
  newifs : (string, unit) Hashtbl.t;
  thms : (string, unit) Hashtbl.t;
  comment_envs : (string, unit) Hashtbl.t; (* comment.sty envs (REV 14) *)
  excluded : (string, unit) Hashtbl.t;
  included : (string, unit) Hashtbl.t;
  beamer : bool;
  pkgs : (string, unit) Hashtbl.t;
  maketitle_ok : bool; (* REV 13 *)
  pre_title : tok list option;
  pre_author : tok list option;
  pre_date : tok list option;
}

let is_cond_name (newifs : (string, unit) Hashtbl.t) (w : string) =
  mem prim_if w
  || mem newifs w
  || mem pkg_conds w
  || (String.length w >= 3 && String.sub w 0 3 = "if@")

(* the structural-token ALIAS body of 3.3 (non-space tokens) *)
let is_alias_body (toks : tok list) : bool =
  let a =
    Array.of_list
      (List.filter (fun t -> match t.t with Sp _ -> false | _ -> true) toks)
  in
  let n = Array.length a in
  n > 0
  &&
  let i = ref 0 and ok = ref true in
  while !ok && !i < n do
    match a.(!i).t with
    | Cw ("begin" | "end") ->
        if !i + 1 < n && a.(!i + 1).t = Ch '{' then (
          let j = ref (!i + 2) in
          while !j < n && a.(!j).t <> Ch '}' do
            incr j
          done;
          i := !j + 1)
        else ok := false
    | Cw ("left" | "right" | "middle" | "mleft" | "mright") ->
        i := !i + if !i + 1 < n then 2 else 1
    | Cs ('(' | ')' | '[' | ']') | Ch '$' | Cw ("nonumber" | "notag") -> incr i
    | Cw "label" ->
        let j = ref (!i + 1) in
        if !j < n && a.(!j).t = Ch '{' then
          while !j < n && a.(!j).t <> Ch '}' do
            incr j
          done;
        i := !j + 1
    | _ -> ok := false
  done;
  !ok

(* T2-T5, T7 (by kind), T9: the syntactic taints of a body *)
let rng_is_verbatim (raw : string) (a : int) : bool =
  Validators_common.sub_eq raw a "\\verb"
  || Validators_common.sub_eq raw a "\\lstinline"
  || Validators_common.sub_eq raw a "\\begin"

let syntactic_taint ~raw ~newifs (toks : tok list) : bool =
  let a = Array.of_list toks in
  let n = Array.length a in
  let singles = ref 0 and doubles = ref 0 in
  let po = ref 0 and pc = ref 0 and bo = ref 0 and bc = ref 0 in
  let conds = ref 0 and fis = ref 0 in
  let bad = ref false in
  let envbal = Hashtbl.create 8 in
  let i = ref 0 in
  let group_name j =
    (* tokens after \begin/\end: optional Sp then {name} *)
    let j = ref j in
    while !j < n && match a.(!j).t with Sp _ -> true | _ -> false do
      incr j
    done;
    if !j < n && a.(!j).t = Ch '{' then (
      let b = Buffer.create 16 in
      let k = ref (!j + 1) in
      while !k < n && a.(!k).t <> Ch '}' do
        Buffer.add_string b (ttext a.(!k).t);
        incr k
      done;
      Some (String.trim (Buffer.contents b)))
    else None
  in
  while !i < n do
    (match a.(!i).t with
    | Ch '$' ->
        if !i + 1 < n && a.(!i + 1).t = Ch '$' then (
          incr doubles;
          incr i)
        else incr singles
    | Cs '(' -> incr po
    | Cs ')' -> incr pc
    | Cs '[' -> incr bo
    | Cs ']' -> incr bc
    | Rng (a, _) -> if rng_is_verbatim raw a then bad := true (* T3/T5 *)
    | Cw (("begin" | "end") as be) -> (
        match group_name (!i + 1) with
        | Some nm ->
            if nm = "document" && be = "end" then bad := true;
            if mem verb_like_envs nm then bad := true;
            if is_table_env nm then
              Hashtbl.replace envbal nm
                (Option.value (Hashtbl.find_opt envbal nm) ~default:0
                + if be = "begin" then 1 else -1)
        | None -> if be = "end" then bad := true (* primitive \end *))
    | Cw
        ("endinput" | "catcode" | "verb" | "lstinline" | "scantokens" | "csname")
      ->
        bad := true
    | Cw "fi" -> incr fis
    | Cw w ->
        if is_cond_name newifs w then incr conds;
        if mem defining_words w then bad := true (* T9 *)
    | _ -> ());
    incr i
  done;
  !bad
  || !singles land 1 = 1
  || !doubles land 1 = 1
  || !po <> !pc
  || !bo <> !bc
  || !conds <> !fis
  || Hashtbl.fold (fun _ v acc -> acc || v <> 0) envbal false

let body_uses_names (toks : tok list) : string list =
  List.filter_map
    (fun t ->
      match t.t with
      | Cw w -> Some w
      | Cs c -> Some (String.make 1 c)
      | _ -> None)
    toks

let typeset_flags ~newifs (m : mdef) : bool array =
  (* indexed by parameter number 1..arity (index 0 unused) *)
  let denied =
    List.exists
      (fun t ->
        match t.t with
        | Cw w ->
            mem deny_arg w
            || is_cond_name newifs w
            || w = "else"
            || w = "fi"
            || w = "or"
            ||
            let l = String.length w in
            List.exists
              (fun suf ->
                let ls = String.length suf in
                l > ls && String.sub w (l - ls) ls = suf)
              [ "Warning"; "Info"; "Error" ]
        | _ -> false)
      m.m_body
  in
  let refs = Array.make 10 false in
  let a = Array.of_list m.m_body in
  Array.iteri
    (fun i t ->
      match t.t with
      | Ch '#' when i + 1 < Array.length a -> (
          match a.(i + 1).t with
          | Ch c when c >= '1' && c <= '9' -> refs.(Char.code c - 48) <- true
          | _ -> ())
      | _ -> ())
    a;
  Array.init
    (max 1 (m.m_arity + 1))
    (fun k -> k >= 1 && k <= 9 && (not denied) && refs.(k))

(* ── the pre-pass (3.1, 3.2, 3.4) ─────────────────────────────────────── *)

exception Abstain

let tokenize_all (r : reader) : tok array =
  let out = ref [] in
  let rec go () =
    match src_token r with
    | Some t ->
        out := t :: !out;
        go ()
    | None -> ()
  in
  go ();
  Array.of_list (List.rev !out)

let prepass ?(at_ranges = []) (raw : string) : prepass * reader =
  let r0 = make_reader ~at_ranges ~raw ~spans:(Hashtbl.create 1) () in
  let ta = tokenize_all r0 in
  let nt = Array.length ta in
  let tkat i = if i < nt then Some ta.(i).t else None in
  let skipsp i =
    let i = ref i in
    while !i < nt && match ta.(!i).t with Sp _ -> true | _ -> false do
      incr i
    done;
    !i
  in
  (* group at token i (a '{'): (content tokens, index after, end offset) *)
  let group_at i =
    if i < nt && ta.(i).t = Ch '{' then (
      let d = ref 0 and j = ref i and res = ref None in
      while !res = None && !j < nt do
        (match ta.(!j).t with
        | Ch '{' -> incr d
        | Ch '}' ->
            decr d;
            if !d = 0 then
              res :=
                Some
                  ( Array.to_list (Array.sub ta (i + 1) (!j - i - 1)),
                    !j + 1,
                    ta.(!j).e )
        | _ -> ());
        incr j
      done;
      !res)
    else None
  in
  let bracket_at i =
    if i < nt && ta.(i).t = Ch '[' then (
      let d = ref 0
      and j = ref (i + 1)
      and res = ref None
      and dead = ref false in
      while (not !dead) && !res = None && !j < nt do
        (match ta.(!j).t with
        | Ch '{' -> incr d
        | Ch '}' -> if !d = 0 then dead := true else decr d
        | Ch ']' when !d = 0 ->
            res :=
              Some
                ( Array.to_list (Array.sub ta (i + 1) (!j - i - 1)),
                  !j + 1,
                  ta.(!j).e )
        | Sp (_, true) -> dead := true
        | _ -> ());
        incr j
      done;
      !res)
    else None
  in
  let text_of toks = String.concat "" (List.map (fun t -> ttext t.t) toks) in
  let name_at i =
    let i = skipsp i in
    match group_at i with
    | Some (inner, j, _) -> (
        match
          List.filter
            (fun t -> match t.t with Sp _ -> false | _ -> true)
            inner
        with
        | [ { t = Cw w; _ } ] -> (Some w, j)
        | [ { t = Cs c; _ } ] -> (Some (String.make 1 c), j)
        | _ -> (None, j))
    | None -> (
        match tkat i with
        | Some (Cw w) -> (Some w, i + 1)
        | Some (Cs c) -> (Some (String.make 1 c), i + 1)
        | _ -> (None, i))
  in
  let lit_name s =
    s <> "" && String.for_all (fun c -> is_letter c || c = '@') s
  in
  let defs = ref [] in
  let ndefs = ref 0 in
  let triggers = ref [] in
  let trigger pos = triggers := pos :: !triggers in
  let g3 = ref false in
  let newifs = Hashtbl.create 8 and thms = Hashtbl.create 8 in
  let comment_envs = set [ "comment" ] in
  let excluded = Hashtbl.create 4 and included = Hashtbl.create 4 in
  let pkgs = Hashtbl.create 16 in
  let add ?(env = false) ?(global = false) ?(arity = 0) ?(opt = false)
      ?(body = []) ?(endbody = []) ?target ?(spec = "") ~start ~stop ~kind name
      =
    defs :=
      {
        m_name = name;
        m_env = env;
        m_start = start;
        m_end = stop;
        m_global = global;
        m_kind = kind;
        m_arity = arity;
        m_opt = opt;
        m_body = body;
        m_endbody = endbody;
        m_target = target;
        m_spec = spec;
        m_class = C_none;
        m_typeset = [||];
        m_exec = false;
        m_pre_ok = false;
        m_dead = false;
      }
      :: !defs;
    incr ndefs
  in
  let g7 pos = trigger pos in
  (* the token index range [i, j) a recognised definition covers *)
  let i = ref 0 in
  let span_start = ref (-1) and span_global = ref false in
  let after_expandafter i =
    let j = ref (i - 1) in
    while !j >= 0 && match ta.(!j).t with Sp _ -> true | _ -> false do
      decr j
    done;
    !j >= 0
    && ta.(!j).t = Cw "expandafter"
    && tkat (skipsp (i + 1)) = Some (Cw "csname")
  in
  while !i < nt do
    let t = ta.(!i) in
    let st = if !span_start >= 0 then !span_start else t.pos in
    let global = !span_global in
    let reset () =
      span_start := -1;
      span_global := false
    in
    (match t.t with
    | Cw (("long" | "outer" | "protected" | "global") as p) ->
        (* prefixes: the span starts at the first prefix *)
        if !span_start < 0 then span_start := t.pos;
        if p = "global" then span_global := true;
        let j = skipsp (!i + 1) in
        (match tkat j with
        | Some (Cw w)
          when mem def_cmds w
               || w = "let"
               || w = "long"
               || w = "outer"
               || w = "protected"
               || w = "global" ->
            ()
        | _ -> reset ());
        ()
    | Cw w when (mem def_cmds w || w = "let") && after_expandafter !i ->
        reset ()
    | Cw w when mem def_cmds w -> (
        let gl = global || w = "gdef" || w = "xdef" in
        let k1 = skipsp (!i + 1) in
        match tkat k1 with
        | Some (Cw "csname") -> (
            (* \def\csname NAME\endcsname{BODY} *)
            let j = ref (k1 + 1) in
            while !j < nt && ta.(!j).t <> Cw "endcsname" do
              incr j
            done;
            let inner =
              text_of
                (Array.to_list
                   (Array.sub ta (k1 + 1) (max 0 (min !j nt - k1 - 1))))
            in
            let nm = String.trim inner in
            match group_at (skipsp (!j + 1)) with
            | None -> g7 st
            | Some (body, _, e) ->
                if lit_name nm then
                  add ~global:gl ~body ~start:st ~stop:e ~kind:DK_macro nm
                else if
                  syntactic_taint ~raw ~newifs body
                  || List.exists
                       (fun t ->
                         match t.t with Cw x -> mem lr_words x | _ -> false)
                       body
                then trigger st (* G6 *);
                reset ())
        | _ -> (
            let nm, k2 = name_at (!i + 1) in
            match nm with
            | None ->
                g7 st;
                reset ()
            | Some nm -> (
                let k3 = ref k2 and pt = Buffer.create 8 in
                while !k3 < nt && ta.(!k3).t <> Ch '{' do
                  (match ta.(!k3).t with
                  | Sp _ -> ()
                  | x -> Buffer.add_string pt (ttext x));
                  incr k3
                done;
                match group_at !k3 with
                | None ->
                    g7 st;
                    reset ()
                | Some (body, _, e) ->
                    let p = Buffer.contents pt in
                    let ok =
                      String.length p mod 2 = 0
                      &&
                      let r = ref true in
                      for q = 0 to (String.length p / 2) - 1 do
                        if
                          p.[2 * q] <> '#'
                          || p.[(2 * q) + 1] < '1'
                          || p.[(2 * q) + 1] > '9'
                        then r := false
                      done;
                      !r
                    in
                    if ok then
                      add ~global:gl
                        ~arity:(String.length p / 2)
                        ~body ~start:st ~stop:e ~kind:DK_macro nm
                    else
                      add ~global:gl ~body ~start:st ~stop:e ~kind:DK_delimited
                        nm;
                    reset ())))
    | Cw "expandafter" -> (
        (* \expandafter\def|\let\csname NAME\endcsname ... *)
        let k1 = skipsp (!i + 1) in
        let k2 = skipsp (k1 + 1) in
        match (tkat k1, tkat k2) with
        | Some (Cw w), Some (Cw "csname") when mem def_cmds w || w = "let" ->
            let j = ref (k2 + 1) in
            while !j < nt && ta.(!j).t <> Cw "endcsname" do
              incr j
            done;
            let nm =
              String.trim
                (text_of
                   (Array.to_list
                      (Array.sub ta (k2 + 1) (max 0 (min !j nt - k2 - 1)))))
            in
            if mem lr_words nm then trigger 0 (* G15, moved to B below *);
            (if w = "let" then (
               let k3 = ref (skipsp (!j + 1)) in
               if tkat !k3 = Some (Ch '=') then k3 := skipsp (!k3 + 1);
               if !k3 < nt then
                 let tg = ta.(!k3) in
                 if lit_name nm then
                   add ~target:tg ~start:t.pos ~stop:tg.e ~kind:DK_let nm
                 else trigger t.pos)
             else
               match group_at (skipsp (!j + 1)) with
               | None -> g7 t.pos
               | Some (body, _, e) ->
                   if lit_name nm then
                     add
                       ~global:(w = "gdef" || w = "xdef")
                       ~body ~start:t.pos ~stop:e ~kind:DK_macro nm
                   else if syntactic_taint ~raw ~newifs body then
                     trigger t.pos (* G6 *));
            reset ()
        | _ -> reset ())
    | Cw w when mem newcmd_cmds w || mem xparse_cmds w -> (
        let k2 = if tkat (!i + 1) = Some (Ch '*') then !i + 2 else !i + 1 in
        let nm, k2 = name_at k2 in
        match nm with
        | None ->
            g7 st;
            reset ()
        | Some nm -> (
            if mem newcmd_cmds w then (
              let k2 = ref (skipsp k2) and arity = ref 0 and opt = ref false in
              (match bracket_at !k2 with
              | Some (b, j, _) -> (
                  (arity :=
                     match int_of_string_opt (String.trim (text_of b)) with
                     | Some x -> x
                     | None -> -1);
                  k2 := skipsp j;
                  match bracket_at !k2 with
                  | Some (_, j2, _) ->
                      opt := true;
                      k2 := skipsp j2
                  | None -> ())
              | None -> ());
              match group_at !k2 with
              | Some (body, _, e) when !arity >= 0 ->
                  add ~arity:!arity ~opt:!opt ~body ~start:st ~stop:e
                    ~kind:DK_macro nm;
                  reset ()
              | _ ->
                  g7 st;
                  reset ())
            else
              match group_at (skipsp k2) with
              | None ->
                  g7 st;
                  reset ()
              | Some (spec, j, _) -> (
                  match group_at (skipsp j) with
                  | None ->
                      g7 st;
                      reset ()
                  | Some (body, _, e) ->
                      (* m o O{..} s + ! only *)
                      let sp = text_of spec in
                      let b = Buffer.create 8 and d = ref 0 in
                      String.iter
                        (fun c ->
                          if c = '{' then incr d
                          else if c = '}' then decr d
                          else if !d = 0 && c <> ' ' then Buffer.add_char b c)
                        sp;
                      let sp = Buffer.contents b in
                      let ok =
                        String.for_all (fun c -> String.contains "mosO+!" c) sp
                      in
                      let ar =
                        String.fold_left
                          (fun a c -> if c = '+' || c = '!' then a else a + 1)
                          0 sp
                      in
                      if ok then
                        add ~arity:ar
                          ~spec:
                            (String.concat ""
                               (List.filter_map
                                  (fun c ->
                                    if c = '+' || c = '!' then None
                                    else
                                      Some
                                        (String.make 1
                                           (if c = 'O' then 'o' else c)))
                                  (List.of_seq (String.to_seq sp))))
                          ~body ~start:st ~stop:e ~kind:DK_macro nm
                      else add ~body ~start:st ~stop:e ~kind:DK_xparse_other nm;
                      reset ())))
    | Cw
        (( "DeclarePairedDelimiter" | "DeclarePairedDelimiterX"
         | "DeclarePairedDelimiterXPP" | "DeclareMathOperator" ) as w) ->
        let k2 = if tkat (!i + 1) = Some (Ch '*') then !i + 2 else !i + 1 in
        let nm, k2 = name_at k2 in
        let k2 = ref (skipsp k2)
        and e = ref t.e
        and ar = ref 1
        and go = ref true in
        while !go do
          match bracket_at !k2 with
          | Some (b, j, ee) ->
              (match int_of_string_opt (String.trim (text_of b)) with
              | Some x when w <> "DeclareMathOperator" -> ar := x
              | _ -> ());
              e := ee;
              k2 := skipsp j
          | None -> (
              match group_at !k2 with
              | Some (_, j, ee) ->
                  e := ee;
                  k2 := skipsp j
              | None -> go := false)
        done;
        (match nm with
        | Some nm ->
            if w = "DeclareMathOperator" then
              add ~start:st ~stop:!e ~kind:DK_known0 nm
            else add ~arity:!ar ~start:st ~stop:!e ~kind:DK_paired nm
        | None -> g7 st);
        reset ()
    | Cw w when mem newenv_cmds w || mem xparse_env_cmds w || mem environ_cmds w
      -> (
        match group_at (skipsp (!i + 1)) with
        | None ->
            g7 st;
            reset ()
        | Some (nmt, j, _) -> (
            let name = String.trim (text_of nmt) in
            let k2 = ref (skipsp j) and arity = ref 0 and opt = ref false in
            (if mem xparse_env_cmds w then
               match group_at !k2 with
               | Some (_, j2, _) ->
                   k2 := skipsp j2 (* spec: arguments read as K *)
               | None -> ()
             else
               match bracket_at !k2 with
               | Some (b, j2, _) -> (
                   arity :=
                     Option.value
                       (int_of_string_opt (String.trim (text_of b)))
                       ~default:(-1);
                   k2 := skipsp j2;
                   match bracket_at !k2 with
                   | Some (_, j3, _) ->
                       opt := true;
                       k2 := skipsp j3
                   | None -> ())
               | None -> ());
            match group_at !k2 with
            | None ->
                g7 st;
                reset ()
            | Some (gb, j4, e4) ->
                (if mem environ_cmds w then (
                   let e = ref e4 in
                   (match bracket_at (skipsp j4) with
                   | Some (_, _, ee) -> e := ee
                   | None -> ());
                   add ~env:true ~body:gb ~start:st ~stop:!e ~kind:DK_environ
                     name)
                 else
                   match group_at (skipsp j4) with
                   | None -> g7 st
                   | Some (ge, _, e5) ->
                       if !arity < 0 then g7 st
                       else
                         add ~env:true ~arity:!arity ~opt:!opt ~body:gb
                           ~endbody:ge ~start:st ~stop:e5 ~kind:DK_env name);
                reset ()))
    | Cw (("let" | "futurelet") as w) -> (
        let nm, k2 = name_at (!i + 1) in
        let k3 = ref (skipsp k2) in
        if tkat !k3 = Some (Ch '=') then (
          incr k3;
          match tkat !k3 with Some (Sp (0, _)) -> incr k3 | _ -> ());
        k3 := skipsp !k3;
        if w = "futurelet" then k3 := skipsp (!k3 + 1);
        match nm with
        | Some nm when !k3 < nt ->
            let tg = ta.(!k3) in
            add ~global
              ~target:
                (if w = "futurelet" then { tg with t = Cw "\001unknown" }
                 else tg)
              ~start:st ~stop:tg.e ~kind:DK_let nm;
            reset ()
        | _ ->
            g7 st;
            reset ())
    | Cw w when mem copy_cmds w -> (
        let nm, k2 = name_at (!i + 1) in
        let tg, k3 = name_at k2 in
        match (nm, tg) with
        | Some nm, Some tg ->
            let e = if k3 > 0 && k3 - 1 < nt then ta.(k3 - 1).e else t.e in
            add ~global:(w = "GlobalLetLtxMacro")
              ~target:
                {
                  t with
                  t =
                    (if String.length tg = 1 && not (is_letter tg.[0]) then
                       Cs tg.[0]
                     else Cw tg);
                }
              ~start:st ~stop:e ~kind:DK_let nm;
            reset ()
        | _ ->
            g7 st;
            reset ())
    | Cw (("cslet" | "letcs" | "csletcs") as w) ->
        (* \cslet{name}\T, \letcs\N{target}, \csletcs{name}{target} *)
        let first, k2 =
          if w = "letcs" then name_at (!i + 1)
          else
            match group_at (skipsp (!i + 1)) with
            | Some (g, j, _) -> (Some (String.trim (text_of g)), j)
            | None -> (None, !i + 1)
        in
        let second, k3 =
          if w = "cslet" then name_at k2
          else
            match group_at (skipsp k2) with
            | Some (g, j, _) -> (Some (String.trim (text_of g)), j)
            | None -> (None, k2)
        in
        (match (first, second) with
        | Some a, Some b ->
            if
              (w <> "letcs" && mem lr_words a)
              || (w <> "cslet" && mem lr_words b)
            then trigger 0;
            let e = if k3 > 0 && k3 - 1 < nt then ta.(k3 - 1).e else t.e in
            add
              ~target:
                {
                  t with
                  t =
                    (if String.length b = 1 && not (is_letter b.[0]) then
                       Cs b.[0]
                     else Cw b);
                }
              ~start:st ~stop:e ~kind:DK_let a
        | _ -> g7 st);
        reset ()
    | Cw (("csdef" | "csgdef" | "@namedef") as w) -> (
        match group_at (skipsp (!i + 1)) with
        | Some (g, j, _) -> (
            let nm = String.trim (text_of g) in
            if mem lr_words nm then trigger 0;
            match group_at (skipsp j) with
            | Some (body, _, e) ->
                add ~global:(w = "csgdef") ~body ~start:st ~stop:e
                  ~kind:DK_macro nm;
                reset ()
            | None ->
                g7 st;
                reset ())
        | None ->
            g7 st;
            reset ())
    | Cw "newif" ->
        let k2 = skipsp (!i + 1) in
        (match tkat k2 with
        | Some (Cw w) ->
            Hashtbl.replace newifs w ();
            add ~start:st ~stop:ta.(k2).e ~kind:DK_other ("\001newif:" ^ w)
        | _ -> ());
        reset ()
    | Cw
        (( "newtheorem" | "excludecomment" | "includecomment" | "specialcomment"
         | "processcomment" | "newcolumntype" ) as w) ->
        let k2 = if tkat (!i + 1) = Some (Ch '*') then !i + 2 else !i + 1 in
        let k2 = ref (skipsp k2)
        and e = ref t.e
        and go = ref true
        and first = ref None in
        let groups = ref [] in
        while !go do
          match group_at !k2 with
          | Some (g, j, ee) ->
              if !first = None then first := Some (String.trim (text_of g));
              groups := g :: !groups;
              e := ee;
              k2 := skipsp j
          | None -> (
              match bracket_at !k2 with
              | Some (_, j, ee) when w = "newtheorem" || w = "newcolumntype" ->
                  e := ee;
                  k2 := skipsp j
              | _ -> go := false)
        done;
        (match !first with
        | Some nm -> (
            match w with
            | "newtheorem" -> Hashtbl.replace thms nm ()
            | "excludecomment" ->
                Hashtbl.replace excluded nm ();
                Hashtbl.replace comment_envs nm ()
            | "newcolumntype" ->
                if
                  List.exists
                    (List.exists (fun t ->
                         match t.t with Cw x -> mem lr_words x | _ -> false))
                    !groups
                then trigger st (* G12 *)
            | _ ->
                Hashtbl.replace included nm ();
                Hashtbl.replace comment_envs nm ())
        | None -> ());
        add ~start:st ~stop:!e ~kind:DK_other ("\001" ^ w);
        reset ()
    | Cw "csname" ->
        (* G15: \csname left\endcsname *)
        let j = ref (!i + 1) in
        while !j < nt && ta.(!j).t <> Cw "endcsname" do
          incr j
        done;
        let nm =
          String.trim
            (text_of
               (Array.to_list
                  (Array.sub ta (!i + 1) (max 0 (min !j nt - !i - 1)))))
        in
        if mem lr_words nm then trigger 0;
        reset ()
    | Cw ("usepackage" | "RequirePackage") ->
        let k2 = ref (skipsp (!i + 1)) in
        (match bracket_at !k2 with
        | Some (_, j, _) -> k2 := skipsp j
        | None -> ());
        (match group_at !k2 with
        | Some (g, _, _) ->
            List.iter
              (fun p ->
                let p = String.trim p in
                Hashtbl.replace pkgs p ();
                if p = "nath" then trigger 0 (* G5 *))
              (String.split_on_char ',' (text_of g))
        | None -> ());
        reset ()
    | Cw "mleftright" ->
        trigger 0;
        reset ()
    | Cw "catcode" ->
        (* G2: the target on the same line *)
        let j = ref (!i + 1) in
        let line_ok = ref true and found = ref false in
        let txt = Buffer.create 16 in
        while !line_ok && !j < nt && Buffer.length txt < 12 do
          (match ta.(!j).t with
          | Sp (nl, _) when nl > 0 -> line_ok := false
          | Sp _ -> ()
          | x -> Buffer.add_string txt (ttext x));
          incr j
        done;
        let s = Buffer.contents txt in
        let structural c = String.contains "$&{}\\^_#" c in
        (if String.length s >= 2 && s.[0] = '`' then (
           if s.[1] = '\\' && String.length s >= 3 && structural s.[2] then
             found := true
           else if structural s.[1] then found := true)
         else
           let dg = ref 0 in
           while !dg < String.length s && s.[!dg] >= '0' && s.[!dg] <= '9' do
             incr dg
           done;
           if
             List.mem (String.sub s 0 !dg)
               [ "36"; "38"; "123"; "125"; "92"; "94"; "95"; "35" ]
           then found := true);
        if !found then trigger t.pos;
        reset ()
    | Cw "@makeother" -> (
        match tkat (skipsp (!i + 1)) with
        | Some (Cs c) when String.contains "$&{}\\^_#" c ->
            trigger t.pos;
            reset ()
        | _ -> reset ())
    | Sp _ -> ()
    | _ -> reset ());
    incr i
  done;
  let defs = Array.of_list (List.rev !defs) in
  (* B: the first live \begin{document} outside definition spans and \iffalse
     dead blocks (3.1) *)
  let in_span p = Array.exists (fun d -> d.m_start <= p && p < d.m_end) defs in
  let dead = ref [] in
  (let i = ref 0 in
   while !i < nt do
     (match ta.(!i).t with
     | Cw "iffalse" when not (in_span ta.(!i).pos) ->
         let st = ta.(!i).pos in
         let d = ref 0 and j = ref (!i + 1) and fin = ref (-1) in
         while !fin < 0 && !j < nt do
           (match ta.(!j).t with
           | Cw w when is_cond_name newifs w -> incr d
           | Cw "fi" -> if !d = 0 then fin := !j else decr d
           | Cw "else" when !d = 0 -> fin := !j
           | _ -> ());
           incr j
         done;
         let e = if !fin >= 0 then ta.(!fin).e else max_int in
         dead := (st, e) :: !dead;
         i := if !fin >= 0 then !fin else nt
     | _ -> ());
     incr i
   done);
  let in_dead p = List.exists (fun (a, e) -> a <= p && p < e) !dead in
  Array.iter (fun d -> if in_dead d.m_start then d.m_dead <- true) defs;
  let b =
    let res = ref (-1) and i = ref 0 in
    while !res < 0 && !i < nt do
      (match ta.(!i).t with
      | Cw "begin" when not (in_span ta.(!i).pos || in_dead ta.(!i).pos) -> (
          match group_at (skipsp (!i + 1)) with
          | Some (g, _, e) when String.trim (text_of g) = "document" -> res := e
          | _ -> ())
      | _ -> ());
      incr i
    done;
    if !res < 0 then 0 else !res
  in
  (* preamble depth and execution eligibility (REV 6) *)
  (let depth = ref 0 in
   let next_def = ref 0 in
   let ndef = Array.length defs in
   let order = Array.init ndef (fun i -> i) in
   Array.sort (fun x y -> compare defs.(x).m_start defs.(y).m_start) order;
   let i = ref 0 in
   while !i < nt && ta.(!i).pos < b do
     let p = ta.(!i).pos in
     while !next_def < ndef && defs.(order.(!next_def)).m_start <= p do
       let d = defs.(order.(!next_def)) in
       let nested =
         Array.exists
           (fun o -> o != d && o.m_start < d.m_start && d.m_start < o.m_end)
           defs
       in
       d.m_pre_ok <-
         (not nested) && (not (in_dead d.m_start)) && (!depth = 0 || d.m_global);
       incr next_def
     done;
     (if not (in_span p || in_dead p) then
        match ta.(!i).t with
        | Ch '{' | Cw ("begingroup" | "bgroup") -> incr depth
        | Ch '}' | Cw ("endgroup" | "egroup") -> decr depth
        | _ -> ());
     incr i
   done;
   while !next_def < ndef do
     let d = defs.(order.(!next_def)) in
     (if d.m_start < b then
        let nested =
          Array.exists
            (fun o -> o != d && o.m_start < d.m_start && d.m_start < o.m_end)
            defs
        in
        d.m_pre_ok <-
          (not nested) && (not (in_dead d.m_start)) && (!depth = 0 || d.m_global));
     incr next_def
   done);
  (* G15: a live \left etc. in the preamble outside definition spans and title
     arguments *)
  let pre_title = ref None and pre_author = ref None and pre_date = ref None in
  let title_spans = ref [] in
  (let i = ref 0 in
   while !i < nt && ta.(!i).pos < b do
     (match ta.(!i).t with
     | Cw (("title" | "author" | "date" | "thanks") as w)
       when not (in_span ta.(!i).pos) -> (
         let k = ref (skipsp (!i + 1)) in
         (match bracket_at !k with
         | Some (_, j, _) -> k := skipsp j
         | None -> ());
         match group_at !k with
         | Some (g, _, e) ->
             title_spans := (ta.(!i).pos, e) :: !title_spans;
             if w = "title" then pre_title := Some g
             else if w = "author" then pre_author := Some g
             else if w = "date" then pre_date := Some g
         | None -> ())
     | _ -> ());
     incr i
   done);
  let in_title p = List.exists (fun (a, e) -> a <= p && p < e) !title_spans in
  Array.iter
    (fun t ->
      match t.t with
      | Cw w
        when mem lr_words w && t.pos < b && not (in_span t.pos || in_title t.pos)
        ->
          trigger 0
      | _ -> ())
    ta;
  (* G3: definitions of structural names, of known math/alignment environments
     or their command forms; \( \) \[ \] only as ALIAS bodies before B *)
  Array.iter
    (fun d ->
      if d.m_kind <> DK_other then
        if d.m_env then (if is_table_env d.m_name then g3 := true)
        else
          let nm = d.m_name in
          let endless =
            String.length nm > 3
            && String.sub nm 0 3 = "end"
            && is_table_env (String.sub nm 3 (String.length nm - 3))
          in
          if mem struct_names nm || is_table_env nm || endless then g3 := true
          else if nm = "(" || nm = ")" || nm = "[" || nm = "]" then
            if
              not
                (d.m_kind = DK_macro
                && d.m_arity = 0
                && is_alias_body d.m_body
                && d.m_start < b)
            then g3 := true)
    defs;
  if !g3 then trigger 0;
  let by_name = Hashtbl.create 16 and env_by_name = Hashtbl.create 8 in
  Array.iteri
    (fun i d ->
      if d.m_kind <> DK_other then
        let tbl = if d.m_env then env_by_name else by_name in
        Hashtbl.replace tbl d.m_name
          (i :: Option.value (Hashtbl.find_opt tbl d.m_name) ~default:[]))
    defs;
  let beamer =
    let res = ref false in
    Array.iteri
      (fun i t ->
        match t.t with
        | Cw "documentclass" -> (
            let k = ref (skipsp (i + 1)) in
            (match bracket_at !k with
            | Some (_, j, _) -> k := skipsp j
            | None -> ());
            match group_at !k with
            | Some (g, _, _) ->
                if String.trim (text_of g) = "beamer" then res := true
            | None -> ())
        | _ -> ())
      ta;
    !res
  in
  let maketitle_ok = (not beamer) && not (Hashtbl.mem by_name "maketitle") in
  let stop_at =
    List.fold_left
      (fun acc t -> min acc (if t < b then b else t))
      max_int !triggers
  in
  let spans = Hashtbl.create ((2 * Array.length defs) + 1) in
  Array.iteri
    (fun i d ->
      if not (Hashtbl.mem spans d.m_start) then
        Hashtbl.replace spans d.m_start (i, d.m_end))
    defs;
  let pp =
    {
      defs;
      by_name;
      env_by_name;
      b;
      stop_at;
      newifs;
      thms;
      comment_envs;
      excluded;
      included;
      beamer;
      pkgs;
      maketitle_ok;
      pre_title = !pre_title;
      pre_author = !pre_author;
      pre_date = !pre_date;
    }
  in
  ({ pp with defs }, { r0 with spans })

(* ── the walker (sections 4-6) ────────────────────────────────────────── *)

type bk =
  | B_plain
  | B_matharg
  | B_script
  | B_textbox
  | B_textgroup
  | B_unktext
  | B_transparent
  | B_alignarg

type ek =
  | K_mathdisp
  | K_mathinline
  | K_alignmath
  | K_aligntext
  | K_para
  | K_unktext
  | K_usergroup
  | K_useralias

type opener = O_dollar | O_ddollar | O_paren | O_brack | O_ensure

type fk =
  | F_doc
  | F_math of bool * opener (* display, opener *)
  | F_env of string * ek
  | F_left
  | F_mleft
  | F_semi
  | F_brace of bk

type frame = {
  fid : int;
  fk : fk;
  mutable guard : bool;
  mutable unk : bool;
  saved : char list;
  mutable regs : (bool * string) list; (* definitions made in this frame *)
}

type seg = {
  s_depth : int;
  s_start : int; (* source offset of the token that opened the segment *)
  mutable s_abst : bool;
  mutable s_ev : (int * int) list;
  mutable s_unk : bool; (* REV 17: an unknown control word in math *)
}

type cst = C_true | C_live | C_elselive
type lres = LR_tok of tk | LR_user of int | LR_unknown | LR_tainted

type walker = {
  pp : prepass;
  r : reader;
  mutable st : frame list; (* head = top *)
  mutable depth : int;
  mutable seg : seg option;
  mutable pending : char list;
  mutable cond : cst list;
  mutable ev : (int * int) list; (* committed (kind, pos) *)
  next_fid : int ref;
  sub : int; (* 0 = the main walk *)
  classify : bool; (* the T1 sub-walk of a definition body *)
  menv : (string, (int * int) list) Hashtbl.t; (* name -> (def, frame) *)
  eenv : (string, (int * int) list) Hashtbl.t;
  lets : (int, lres) Hashtbl.t; (* \let definitions, resolved at execution *)
  mutable title_inj : int;
  mutable maketitle_done : bool;
  mutable last_title : tok list option;
  mutable last_author : tok list option;
  mutable last_date : tok list option;
  budget : int ref; (* REV 5: injected tokens *)
  steps : int ref;
  mutable nonplain : bool; (* 6.10(b): a non-PLAIN user macro was used *)
  mutable stopped : bool;
  mutable last_pos : int;
  mutable skipping : int; (* > 0: skipped region, definitions are not run *)
  mutable any_abst : bool; (* a segment abstain happened (sub-walks) *)
  mutable abst : (int * int) list;
      (* source spans of the segments that abstained (main walk) *)
}

let is_mathish = function
  | F_math _ | F_env (_, (K_mathdisp | K_mathinline | K_alignmath)) -> true
  | _ -> false

let new_frame w fk saved =
  incr w.next_fid;
  { fid = !(w.next_fid); fk; guard = false; unk = false; saved; regs = [] }

let mode_is_math w =
  let rec go = function
    | [] -> false
    | f :: rest -> (
        match f.fk with
        | F_math _ -> true
        | F_env (_, (K_mathdisp | K_mathinline | K_alignmath)) -> true
        | F_env (_, (K_usergroup | K_useralias)) -> go rest
        | F_env _ -> false
        | F_brace (B_textbox | B_unktext) -> false
        | F_doc -> false
        | _ -> go rest)
  in
  go w.st

let restricted w =
  let rec go = function
    | [] -> false
    | f :: rest -> (
        match f.fk with
        | F_brace B_textbox -> true
        | F_env (_, (K_usergroup | K_useralias)) -> go rest
        | F_env _ | F_doc | F_math _ | F_brace B_unktext -> false
        | _ -> go rest)
  in
  go w.st

let live_cond w = List.mem C_live w.cond

let event w k pos =
  match w.seg with
  | None -> if not (live_cond w) then w.ev <- (k, pos) :: w.ev
  | Some s -> if not s.s_abst then s.s_ev <- (k, pos) :: s.s_ev

let seg_abstain w =
  w.any_abst <- true;
  match w.seg with Some s -> s.s_abst <- true | None -> ()

let push w ?(saved = []) fk =
  if w.seg = None && is_mathish fk then
    w.seg <-
      Some
        {
          s_depth = w.depth;
          s_start = w.last_pos;
          s_abst = live_cond w;
          s_ev = [];
          s_unk = false;
        };
  w.st <- new_frame w fk saved :: w.st;
  w.depth <- w.depth + 1

let unregister w (f : frame) =
  List.iter
    (fun (is_env, nm) ->
      let tbl = if is_env then w.eenv else w.menv in
      match Hashtbl.find_opt tbl nm with
      | Some ((_, fid) :: rest) when fid = f.fid -> Hashtbl.replace tbl nm rest
      | Some l ->
          Hashtbl.replace tbl nm (List.filter (fun (_, fid) -> fid <> f.fid) l)
      | None -> ())
    f.regs

let after_pop w =
  match w.seg with
  | Some s when w.depth <= s.s_depth ->
      if not s.s_abst then w.ev <- s.s_ev @ w.ev
      else w.abst <- (s.s_start, max (s.s_start + 1) (w.last_pos + 1)) :: w.abst;
      w.seg <- None
  | _ -> ()

let pop_top w pos =
  match w.st with
  | f :: rest when f.fk <> F_doc ->
      w.st <- rest;
      w.depth <- w.depth - 1;
      (match f.fk with F_left | F_mleft -> event w 3 pos | _ -> ());
      unregister w f;
      after_pop w;
      Some f
  | _ -> None

(* pop the frames above the frame [fid] (E3 for each Left / MLeftGroup) *)
let pop_above w fid pos =
  let rec go () =
    match w.st with
    | f :: _ when f.fid <> fid && f.fk <> F_doc ->
        ignore (pop_top w pos);
        go ()
    | _ -> ()
  in
  go ()

let pop_frame w fid pos =
  pop_above w fid pos;
  match w.st with
  | f :: _ when f.fid = fid ->
      (* the frame itself: no E3 for it (a Left popped by its own boundary does
         not exist) *)
      w.st <- List.tl w.st;
      w.depth <- w.depth - 1;
      unregister w f;
      after_pop w;
      Some f
  | _ -> None

let find w ?(stop = fun _ -> false) pred =
  let rec go = function
    | [] -> None
    | f :: rest -> if pred f then Some f else if stop f then None else go rest
  in
  go w.st

let remove_frame w fid =
  let f = List.find_opt (fun f -> f.fid = fid) w.st in
  w.st <- List.filter (fun f -> f.fid <> fid) w.st;
  w.depth <- List.length w.st;
  match f with Some f -> unregister w f | None -> ()

let top_nontransp w =
  let rec go = function
    | { fk = F_brace B_transparent; _ } :: rest -> go rest
    | f :: _ -> Some f
    | [] -> None
  in
  go w.st

(* ── macro environment (REV 6) ── *)

let in_effect w ~env name =
  match Hashtbl.find_opt (if env then w.eenv else w.menv) name with
  | Some ((idx, _) :: _) -> Some idx
  | _ -> None

let skipped_before w ~env name pos =
  match
    Hashtbl.find_opt (if env then w.pp.env_by_name else w.pp.by_name) name
  with
  | Some l ->
      List.exists
        (fun i ->
          let d = w.pp.defs.(i) in
          d.m_start < pos && (not d.m_exec) && not d.m_dead)
        l
  | None -> false

let register w idx =
  let d = w.pp.defs.(idx) in
  d.m_exec <- true;
  let tbl = if d.m_env then w.eenv else w.menv in
  let cur = Option.value (Hashtbl.find_opt tbl d.m_name) ~default:[] in
  let global_ = d.m_global || w.depth <= 1 in
  if global_ then
    Hashtbl.replace tbl d.m_name
      ((idx, 0) :: List.filter (fun (_, f) -> f <> 0) cur)
  else
    match w.st with
    | f :: _ ->
        f.regs <- (d.m_env, d.m_name) :: f.regs;
        Hashtbl.replace tbl d.m_name ((idx, f.fid) :: cur)
    | [] -> Hashtbl.replace tbl d.m_name ((idx, 0) :: cur)

let known_cw (w : string) =
  Hashtbl.mem cmd w
  || mem zero_cmds w
  || mem big_cmds w
  || mem struct_names w
  || mem lr_words w
  || List.mem w
       [
         "begin";
         "end";
         "bgroup";
         "egroup";
         "begingroup";
         "endgroup";
         "cr";
         "crcr";
         "tabularnewline";
         "intertext";
         "shortintertext";
         "hbox";
         "vbox";
         "vtop";
         "title";
         "author";
         "date";
         "maketitle";
         "endinput";
         "url";
         "path";
       ]

let exec_def w idx =
  let d = w.pp.defs.(idx) in
  if d.m_kind <> DK_other then (
    (if d.m_kind = DK_let then
       let res =
         match d.m_target with
         | None -> LR_unknown
         | Some tg -> (
             let tname =
               match tg.t with
               | Cw x -> Some x
               | Cs c -> Some (String.make 1 c)
               | _ -> None
             in
             let redefined_after =
               match tname with
               | Some x -> (
                   match Hashtbl.find_opt w.pp.by_name x with
                   | Some l ->
                       List.exists
                         (fun i -> w.pp.defs.(i).m_start > d.m_start)
                         l
                   | None -> false)
               | None -> false
             in
             if redefined_after then LR_tainted
             else
               match tg.t with
               | Cw "\001unknown" -> LR_unknown
               | Ch c -> LR_tok (Ch c)
               | Cw x -> (
                   match in_effect w ~env:false x with
                   | Some j -> (
                       match w.pp.defs.(j).m_class with
                       | C_tainted -> LR_tainted
                       | C_let -> (
                           match Hashtbl.find_opt w.lets j with
                           | Some r -> r
                           | None -> LR_tainted)
                       | _ -> LR_user j)
                   | None ->
                       if skipped_before w ~env:false x d.m_start then
                         LR_tainted
                       else if
                         mem prim_if x
                         || x = "else"
                         || x = "fi"
                         || x = "or"
                         || is_cond_name w.pp.newifs x
                       then LR_tainted
                       else if known_cw x then LR_tok (Cw x)
                       else LR_unknown)
               | Cs c -> (
                   match in_effect w ~env:false (String.make 1 c) with
                   | Some j -> (
                       match w.pp.defs.(j).m_class with
                       | C_tainted -> LR_tainted
                       | _ -> LR_user j)
                   | None -> LR_tok (Cs c))
               | _ -> LR_unknown)
       in
       Hashtbl.replace w.lets idx res);
    register w idx)

(* ── tokens with the positional guard ── *)

let rec next_tok w : tok option =
  incr w.steps;
  if !(w.steps) > 4_000_000 then raise Abstain;
  match next_raw w.r with
  | None -> None
  | Some t -> (
      if w.sub = 0 && (not w.classify) && t.pos >= w.pp.stop_at then
        raise Abstain;
      match t.t with
      | Defspan idx ->
          if w.sub = 0 && (not w.classify) && w.skipping = 0 then exec_def w idx;
          next_tok w
      | _ ->
          w.last_pos <- t.pos;
          Some t)

(* group content after its '{' was consumed: tokens through the matching '}' *)
let read_group_rest w : tok list =
  w.skipping <- w.skipping + 1;
  let d = ref 1 and out = ref [] and fin = ref false in
  while not !fin do
    match next_tok w with
    | None -> fin := true
    | Some t -> (
        match t.t with
        | Ch '{' ->
            incr d;
            out := t :: !out
        | Ch '}' ->
            decr d;
            if !d = 0 then fin := true else out := t :: !out
        | _ -> out := t :: !out)
  done;
  w.skipping <- w.skipping - 1;
  List.rev !out

(* 6.11: number of tokens from the current position through the ']' of a bounded
   bracket group, if the next non-space token opens one *)
let bracket_len w : int option =
  let r = w.r in
  let rec go i started d =
    if i > 20000 then None
    else
      match peek r i with
      | None -> None
      | Some t -> (
          match t.t with
          | Sp (_, true) -> None
          | Sp _ when not started -> go (i + 1) false d
          | _ when not started ->
              if t.t = Ch '[' then go (i + 1) true 0 else None
          | Ch '{' -> go (i + 1) true (d + 1)
          | Ch '}' -> if d = 0 then None else go (i + 1) true (d - 1)
          | Ch ']' when d = 0 -> Some (i + 1)
          | _ -> go (i + 1) true d)
  in
  go 0 false 0

let take w n : tok list =
  w.skipping <- w.skipping + 1;
  let out = ref [] in
  for _ = 1 to n do
    match next_tok w with Some t -> out := t :: !out | None -> ()
  done;
  w.skipping <- w.skipping - 1;
  List.rev !out

(* the content of a taken bracket group (without leading blanks and [ ]) *)
let bracket_inner (l : tok list) : tok list =
  let rec drop = function
    | { t = Sp _; _ } :: rest -> drop rest
    | { t = Ch '['; _ } :: rest -> rest
    | l -> l
  in
  match List.rev (drop l) with
  | { t = Ch ']'; _ } :: rest -> List.rev rest
  | x -> List.rev x

(* 6.10(a): math shifts and math/alignment environments balanced *)
let balanced (l : tok list) : bool =
  let a = Array.of_list l in
  let n = Array.length a in
  let singles = ref 0 and doubles = ref 0 in
  let po = ref 0 and bo = ref 0 in
  let envbal = Hashtbl.create 4 in
  let i = ref 0 in
  while !i < n do
    (match a.(!i).t with
    | Ch '$' ->
        if !i + 1 < n && a.(!i + 1).t = Ch '$' then (
          incr doubles;
          incr i)
        else incr singles
    | Cs '(' -> incr po
    | Cs ')' -> decr po
    | Cs '[' -> incr bo
    | Cs ']' -> decr bo
    | Cw (("begin" | "end") as be) ->
        let j = ref (!i + 1) in
        while !j < n && match a.(!j).t with Sp _ -> true | _ -> false do
          incr j
        done;
        if !j < n && a.(!j).t = Ch '{' then (
          let b = Buffer.create 8 in
          let k = ref (!j + 1) in
          while !k < n && a.(!k).t <> Ch '}' do
            Buffer.add_string b (ttext a.(!k).t);
            incr k
          done;
          let nm = String.trim (Buffer.contents b) in
          if is_table_env nm then
            Hashtbl.replace envbal nm
              (Option.value (Hashtbl.find_opt envbal nm) ~default:0
              + if be = "begin" then 1 else -1))
    | _ -> ());
    incr i
  done;
  !singles land 1 = 0
  && !doubles land 1 = 0
  && !po = 0
  && !bo = 0
  && Hashtbl.fold (fun _ v acc -> acc && v = 0) envbal true

let new_walker ~pp ~r ~sub ~classify ~menv ~eenv ~lets ~budget ~steps ~next_fid
    =
  let w =
    {
      pp;
      r;
      st = [];
      depth = 0;
      seg = None;
      pending = [];
      cond = [];
      ev = [];
      next_fid;
      sub;
      classify;
      menv;
      eenv;
      lets;
      title_inj = 0;
      maketitle_done = false;
      last_title = pp.pre_title;
      last_author = pp.pre_author;
      last_date = pp.pre_date;
      budget;
      steps;
      nonplain = false;
      stopped = false;
      last_pos = 0;
      skipping = 0;
      any_abst = false;
      abst = [];
    }
  in
  w.st <- [ new_frame w F_doc [] ];
  w.depth <- 1;
  w

let synth w (tk : tk) pos =
  ignore w;
  { t = tk; pos; e = pos }

let is_iflike (nm : string) =
  let nm =
    if String.length nm > 0 && nm.[0] = '@' then
      String.sub nm 1 (String.length nm - 1)
    else nm
  in
  String.length nm >= 2 && (nm.[0] = 'i' || nm.[0] = 'I') && nm.[1] = 'f'

let has_lr (l : tok list) =
  List.exists (fun t -> match t.t with Cw x -> mem lr_words x | _ -> false) l

let structural_tok (t : tok) =
  match t.t with
  | Cw ("left" | "right" | "middle" | "mleft" | "mright" | "begin" | "end") ->
      true
  | Ch ('$' | '&' | '}') -> true
  | Cs ('(' | ')' | '[' | ']' | '\\') -> true
  | _ -> false

let opening_delim (t : tok) =
  match t.t with
  | Ch ('(' | '[' | '|' | '<') -> true
  | Cs ('{' | '|') -> true
  | Cw ("langle" | "lvert" | "lVert" | "lbrack" | "lbrace" | "lfloor" | "lceil")
    ->
      true
  | _ -> false

let innermost_align w =
  find w (fun f ->
      match f.fk with
      | F_env (_, (K_alignmath | K_aligntext)) | F_brace B_alignarg -> true
      | _ -> false)

(* the first frame from the top that defines the mode (REV 16) *)
let mode_frame w =
  find w (fun f ->
      match f.fk with
      | F_math _ | F_doc -> true
      | F_env (_, (K_usergroup | K_useralias)) -> false
      | F_env _ -> true
      | F_brace (B_textbox | B_unktext) -> true
      | _ -> false)

let textbox_certain w =
  match w.st with
  | { fk = F_brace B_textbox; unk; _ } :: _ -> not unk
  | _ -> false

(* REV 2: the family of the \\ that applies here *)
let family w =
  let rec go = function
    | [] -> `Skip
    | f :: rest -> (
        match f.fk with
        | F_env (nm, K_alignmath) ->
            if mem noskip_envs nm then `Noskip (mem matrix_cases nm)
            else if mem skip_envs nm then `Skip
            else `Unpinned
        | F_env (_, K_aligntext) -> `Skip
        | F_brace B_alignarg -> `Noskip false
        | F_env (_, K_unktext) -> `Unpinned
        | F_env (_, (K_mathdisp | K_mathinline | K_para)) | F_math _ | F_doc ->
            `Skip
        | _ -> go rest)
  in
  go w.st

let cell_boundary w pos =
  match innermost_align w with
  | None -> ()
  | Some a ->
      let rec ok = function
        | f :: rest when f.fid <> a.fid -> (
            match f.fk with
            | F_left | F_mleft | F_semi -> ok rest
            | F_math (_, op) when op <> O_ensure -> ok rest
            | _ -> false)
        | _ -> true
      in
      if ok w.st then pop_above w a.fid pos

let close_brace w pos =
  let stop f =
    f.fk = F_doc
    || is_mathish f.fk
       && match f.fk with F_math (_, O_ensure) -> false | _ -> true
  in
  let is_brace f = match f.fk with F_brace _ -> true | _ -> false in
  match find w ~stop is_brace with
  | None -> (
      match
        find w
          ~stop:(fun f -> f.fk = F_doc)
          (fun f -> f.fk = F_math (false, O_ensure))
      with
      | Some m -> (
          ignore (pop_frame w m.fid pos);
          match find w is_brace with
          | Some b -> (
              match pop_frame w b.fid pos with
              | Some f -> w.pending <- f.saved
              | None -> ())
          | None -> ())
      | None -> ())
  | Some f ->
      (match f.fk with
      | F_brace B_transparent -> remove_frame w f.fid
      | _ -> ignore (pop_frame w f.fid pos));
      w.pending <- f.saved

let push_box w (k : char) =
  let bk =
    match k with
    | 'M' -> B_matharg
    | 'T' -> B_textbox
    | 'G' -> B_textgroup
    | 'A' -> B_alignarg
    | _ -> B_unktext
  in
  let saved = w.pending in
  w.pending <- [];
  push w ~saved (F_brace bk)

let env_args w (name : string) : char list =
  match name with
  | "array" -> [ 'o'; 'S' ]
  | "subarray" -> [ 'S' ]
  | "alignat" | "alignat*" -> [ 'K' ]
  | "alignedat" -> [ 'o'; 'K' ]
  | "IEEEeqnarray" | "IEEEeqnarray*" -> [ 'o'; 'K' ]
  | "aligned" | "gathered" -> [ 'o' ]
  | "multlined" -> [ 'o'; 'o' ]
  | "matrix*" | "pmatrix*" | "bmatrix*" | "Bmatrix*" | "vmatrix*" | "Vmatrix*"
    ->
      [ 'o' ]
  | "tabular" | "longtable" -> [ 'o'; 'S' ]
  | "tabular*" | "tabularx" -> [ 'K'; 'o'; 'S' ]
  | "minipage" -> [ 'o'; 'o'; 'o'; 'K' ]
  | "figure" | "figure*" | "table" | "table*" -> [ 'o' ]
  | "proof" -> [ 'I' ]
  | "frame" when w.pp.beamer -> [ 'o' ]
  | ("itemize" | "enumerate" | "description")
    when mem w.pp.pkgs "enumitem"
         || mem w.pp.pkgs "paralist"
         || mem w.pp.pkgs "enumerate" ->
      [ 'o' ]
  | _ -> if mem w.pp.thms name then [ 'I' ] else []

let lookup_user w (nm : string) : int option =
  if w.classify then
    match Hashtbl.find_opt w.pp.by_name nm with
    | Some l ->
        List.fold_left
          (fun acc i ->
            if w.pp.defs.(i).m_class = C_alias then
              match acc with Some j when j > i -> acc | _ -> Some i
            else acc)
          None l
    | None -> None
  else in_effect w ~env:false nm

let line_end (s : string) (p : int) =
  let n = String.length s in
  let j = ref p in
  while !j < n && not (is_eol s.[!j]) do
    incr j
  done;
  !j

let line_start (s : string) (p : int) =
  let j = ref p in
  while !j > 0 && not (is_eol s.[!j - 1]) do
    decr j
  done;
  !j

let all_blank (s : string) a b =
  let ok = ref true in
  for k = a to b - 1 do
    if not (is_blank s.[k]) then ok := false
  done;
  !ok

let find_from (s : string) (p : int) (sub : string) : int option =
  let n = String.length s and m = String.length sub in
  let rec go i =
    if i + m > n then None
    else if Validators_common.sub_eq s i sub then Some i
    else go (i + 1)
  in
  go (max 0 p)

(* REV 14: comment.sty ends an environment only at a line holding \end{NAME}
   alone, and the \begin{NAME} line must carry no trailing text *)
let comment_env_ok (raw : string) ~(begin_pos : int) (name : string) : bool =
  let n = String.length raw in
  match find_from raw begin_pos ("{" ^ name ^ "}") with
  | None -> false
  | Some q -> (
      let after_begin = q + String.length name + 2 in
      all_blank raw after_begin (line_end raw after_begin)
      &&
      match find_from raw after_begin ("\\end{" ^ name ^ "}") with
      | None -> false
      | Some k ->
          let ke = k + String.length name + 6 in
          ke <= n
          && all_blank raw (line_start raw k) k
          && all_blank raw ke (line_end raw ke))

let jump w k =
  let r = w.r in
  flush_la r;
  r.k <- k;
  r.eaten <- false

(* [true] while [walk] runs over a spliced closure ([result_in_ranges]) *)
let spliced_walk = ref false

(* [tex_stop] of the walked string, memoised on its physical identity *)
let _ts_cache : (string * (int, string) Stdlib.result) option ref = ref None

let tex_stop_of (raw : string) =
  match !_ts_cache with
  | Some (s, r) when s == raw -> r
  | _ ->
      let r =
        try Validators_common.tex_stop ~children:[] raw
        with _ -> Error "internal"
      in
      _ts_cache := Some (raw, r);
      r

let proven_stop w =
  w.r.inj = []
  &&
  match tex_stop_of w.r.raw with Ok c -> c - 1 = w.last_pos | Error _ -> false

let rec go w =
  while not w.stopped do
    step w
  done

and step w =
  match w.pending with
  | (('u' | 'c') as p) :: rest -> (
      match peek_nonsp w.r with
      | Some { t = Ch '{'; _ } ->
          w.pending <- (if p = 'u' then 'U' else 'C') :: rest
      | _ -> w.pending <- [])
  | 's' :: rest -> (
      w.pending <- rest;
      match peek_nonsp w.r with
      | Some { t = Ch '*'; _ } ->
          skip_sp w.r;
          ignore (next_tok w)
      | _ -> ())
  | (('o' | 'I') as p) :: rest -> (
      w.pending <- rest;
      match bracket_len w with
      | Some n ->
          let l = take w n in
          let inner = bracket_inner l in
          if p = 'o' then opaque w inner ~in_math:(mode_is_math w) ~c:false
          else
            let pos = match l with t :: _ -> t.pos | [] -> w.last_pos in
            inject w.r
              ((synth w (Open_box 'U') pos :: inner) @ [ synth w Close_box pos ])
      | None -> ())
  | 'K' :: _
    when (match peek_nonsp w.r with
         | Some { t = Ch '['; _ } -> true
         | _ -> false)
         && bracket_len w <> None -> (
      (* REV 11: a [..] before a K group, with opaque analysis *)
      match bracket_len w with
      | Some n ->
          let l = take w n in
          opaque w (bracket_inner l) ~in_math:(mode_is_math w) ~c:false
      | None -> ())
  | _ -> (
      match next_tok w with None -> w.stopped <- true | Some t -> dispatch w t)

and dispatch w t =
  match t.t with
  | Sp _ | Defspan _ -> ()
  | Open_box k -> push_box w k
  | Close_box -> close_brace w t.pos
  | End_alias nm -> (
      match
        find w (fun f ->
            match f.fk with F_env (x, K_useralias) -> x = nm | _ -> false)
      with
      | Some f -> ignore (pop_frame w f.fid t.pos)
      | None -> ())
  | Title_on -> w.title_inj <- w.title_inj + 1
  | Title_off -> w.title_inj <- max 0 (w.title_inj - 1)
  | _ when w.pending <> [] -> argument w t
  | Ch c -> handle_char w t c
  | Cs c -> handle_cs w t c
  | Cw nm -> handle_cw w t nm
  | Rng (a, e) -> handle_rng w t a e

and argument w t =
  let spec = List.hd w.pending in
  w.pending <- List.tl w.pending;
  let md = mode_is_math w in
  match t.t with
  | Ch '{' -> (
      match spec with
      | 'S' ->
          let g = read_group_rest w in
          if has_lr g then if md then seg_abstain w else raise Abstain (* G13 *)
      | 'K' -> ignore (read_group_rest w)
      | 'D' ->
          if w.title_inj > 0 then push_box w 'U' else ignore (read_group_rest w)
      | 'Q' -> opaque w (read_group_rest w) ~in_math:md ~c:false
      | 'C' -> opaque w (read_group_rest w) ~in_math:md ~c:true
      | 'E' ->
          let saved = w.pending in
          w.pending <- [];
          if md then push w ~saved (F_brace B_transparent)
          else (
            push w ~saved (F_brace B_textgroup);
            push w (F_math (false, O_ensure)))
      | 'M' | 'T' | 'G' | 'U' | 'A' -> push_box w spec
      | _ -> ())
  | _ -> (
      (* a single-token argument *)
      if spec <> 'K' && spec <> 'D' then (
        if structural_tok t then seg_abstain w;
        match t.t with
        | Cw x -> (
            match lookup_user w x with Some _ -> seg_abstain w | None -> ())
        | Cs c -> (
            match lookup_user w (String.make 1 c) with
            | Some _ -> seg_abstain w
            | None -> ())
        | _ -> ());
      match t.t with
      | Ch '}' ->
          w.pending <- [];
          handle_char w t '}'
      | _ -> ())

and handle_char w t c =
  let md = mode_is_math w in
  match c with
  | '$' -> (
      let dbl =
        match peek w.r 0 with Some { t = Ch '$'; _ } -> true | _ -> false
      in
      if not md then
        if dbl && not (restricted w) then (
          ignore (next_tok w);
          let in_aligntext =
            match mode_frame w with
            | Some { fk = F_env (_, K_aligntext); _ } -> true
            | _ -> false
          in
          push w (F_math (true, O_ddollar));
          if in_aligntext then seg_abstain w (* REV 16 *))
        else push w (F_math (false, O_dollar))
      else
        match mode_frame w with
        | Some { fk = F_env (_, K_alignmath); _ } -> seg_abstain w (* REV 16 *)
        | _ -> (
            match find w (fun f -> is_mathish f.fk) with
            | Some ({ fk = F_math (false, op); _ } as f) when op <> O_ensure ->
                ignore (pop_frame w f.fid t.pos)
            | Some ({ fk = F_math (true, _); _ } as f) when dbl ->
                ignore (next_tok w);
                ignore (pop_frame w f.fid t.pos)
            | _ -> ()))
  | '{' -> push w (F_brace (if md then B_plain else B_textgroup))
  | '}' -> close_brace w t.pos
  | '^' | '_' -> (
      (* G14 (REV 15): ^^ notation *)
      if
        c = '^'
        && match peek w.r 0 with Some { t = Ch '^'; _ } -> true | _ -> false
      then raise Abstain;
      if md then
        match peek_nonsp w.r with
        | Some { t = Ch '{'; _ } ->
            skip_sp w.r;
            ignore (next_tok w);
            push w (F_brace B_script)
        | _ -> ())
  | '&' -> cell_boundary w t.pos
  | _ -> ()

and handle_cs w t c =
  let nm = String.make 1 c in
  match lookup_user w nm with
  | Some idx -> user_macro w t idx
  | None -> (
      if (not w.classify) && skipped_before w ~env:false nm t.pos then
        raise Abstain;
      let md = mode_is_math w in
      match c with
      | '\\' -> backslash w t
      | '(' -> if not md then push w (F_math (false, O_paren))
      | '[' -> if not md then push w (F_math (true, O_brack))
      | ')' | ']' -> (
          if md then
            match find w (fun f -> is_mathish f.fk) with
            | Some ({ fk = F_math (disp, op); _ } as f)
              when disp = (c = ']') && op <> O_ensure ->
                ignore (pop_frame w f.fid t.pos)
            | _ -> ())
      | _ -> ())

and backslash w t =
  cell_boundary w t.pos;
  let fam = family w in
  (* star *)
  (match peek w.r 0 with
  | Some { t = Ch '*'; _ } -> ignore (next_tok w)
  | Some { t = Sp (_, false); _ } -> (
      match peek w.r 1 with
      | Some { t = Ch '*'; _ } -> (
          (match peek w.r 2 with
          | Some { t = Ch '['; _ } -> seg_abstain w
          | _ -> ());
          match fam with
          | `Noskip true -> ()
          | _ ->
              ignore (next_tok w);
              ignore (next_tok w))
      | _ -> ())
  | _ -> ());
  (* bracket *)
  let optional =
    match peek w.r 0 with
    | Some { t = Ch '['; _ } -> true
    | Some { t = Sp (nl, false); _ } -> (
        match peek w.r 1 with
        | Some { t = Ch '['; _ } -> (
            match fam with
            | `Skip -> nl <= 1
            | `Unpinned ->
                seg_abstain w;
                false
            | `Noskip _ -> false)
        | _ -> false)
    | _ -> false
  in
  if optional then
    match bracket_len w with
    | Some n ->
        let l = take w n in
        let inner = bracket_inner l in
        let md = mode_is_math w in
        if md then
          if not (balanced inner) then seg_abstain w
          else if subwalk w inner ~count11:false = `Unclear then seg_abstain w
    | None -> ()

and read_delim w =
  let rec skip () =
    match peek w.r 0 with
    | Some { t = Sp _ | Cw "relax"; _ } ->
        ignore (next_tok w);
        skip ()
    | _ -> ()
  in
  skip ();
  match peek w.r 0 with
  | None | Some { t = Ch ('{' | '}' | '$' | '&'); _ } -> ()
  | Some _ -> (
      match next_tok w with
      | None -> ()
      | Some tk -> (
          (* REV 12: TeX expands a macro while it scans the delimiter *)
          let nm =
            match tk.t with
            | Cw x -> Some x
            | Cs c -> Some (String.make 1 c)
            | _ -> None
          in
          match nm with
          | Some x -> (
              match lookup_user w x with
              | Some j ->
                  let d = w.pp.defs.(j) in
                  let nonsp =
                    List.filter
                      (fun t -> match t.t with Sp _ -> false | _ -> true)
                      d.m_body
                  in
                  if not (d.m_class = C_expand0 && List.length nonsp = 1) then
                    seg_abstain w
              | None ->
                  if (not w.classify) && skipped_before w ~env:false x tk.pos
                  then raise Abstain)
          | None -> ()))

and unknown_cw w _t (nm : string) =
  (match w.st with
  | f :: _ when f.fk = F_brace B_textbox -> f.unk <- true
  | _ -> ());
  let md = mode_is_math w in
  (if md then match w.seg with Some s -> s.s_unk <- true | None -> ());
  if is_iflike nm then
    match peek_nonsp w.r with
    | Some { t = Ch '{'; _ } -> w.pending <- List.init 9 (fun _ -> 'c')
    | _ -> ()
  else (
    (if w.pp.beamer then
       match peek w.r 0 with
       | Some { t = Ch '<'; _ } -> (
           let rec scan i acc =
             if i > 40 then None
             else
               match peek w.r i with
               | Some { t = Ch '>'; _ } -> Some (i + 1, acc)
               | Some { t = Ch c; _ }
                 when (c >= '0' && c <= '9')
                      || (c >= 'a' && c <= 'z')
                      || String.contains "+-,|.()@ <" c ->
                   scan (i + 1) acc
               | Some { t = Sp _; _ } -> scan (i + 1) acc
               | _ -> None
           in
           match scan 1 () with Some (n, ()) -> ignore (take w n) | None -> ())
       | _ -> ());
    match peek_nonsp w.r with
    | None -> ()
    | Some nt -> (
        if md then (
          (if opening_delim nt then
             match w.st with f :: _ -> f.guard <- true | [] -> ());
          let continue_ = ref true in
          while !continue_ do
            match peek w.r 0 with
            | Some { t = Ch '*'; _ } -> ignore (next_tok w)
            | _ -> (
                match bracket_len w with
                | Some n ->
                    let l = take w n in
                    opaque w (bracket_inner l) ~in_math:true ~c:false
                | None -> (
                    match peek_nonsp w.r with
                    | Some { t = Ch '{'; _ } ->
                        skip_sp w.r;
                        ignore (next_tok w);
                        opaque w (read_group_rest w) ~in_math:true ~c:false
                    | _ -> continue_ := false))
          done)
        else
          match nt.t with
          | Ch '{' -> w.pending <- List.init 9 (fun _ -> 'u')
          | _ -> ()))

and user_macro w t idx =
  let d = w.pp.defs.(idx) in
  let md = mode_is_math w in
  if w.sub > 0 && not (List.mem d.m_class [ C_plain; C_expand0; C_known0 ]) then
    w.nonplain <- true;
  match d.m_class with
  | C_alias | C_expand0 ->
      if List.mem d.m_name (pending_names w.r) then
        raise Abstain (* recursion *);
      let body =
        List.map (fun x -> { x with pos = t.pos; e = t.pos }) d.m_body
      in
      w.budget := !(w.budget) - List.length body - 1;
      if !(w.budget) < 0 then raise Abstain;
      inject w.r ~name:d.m_name body
  | C_tainted -> raise Abstain (* G4 *)
  | C_delim -> if md then seg_abstain w else raise Abstain (* G11 *)
  | C_plain ->
      let arg k =
        if md then 'Q'
        else if k < Array.length d.m_typeset && d.m_typeset.(k) then 'U'
        else 'K'
      in
      if d.m_spec <> "" then
        w.pending <-
          List.mapi
            (fun i c ->
              match c with 's' -> 's' | 'o' -> 'o' | _ -> arg (i + 1))
            (List.of_seq (String.to_seq d.m_spec))
      else
        let first = if d.m_opt then 2 else 1 in
        w.pending <-
          (if d.m_opt then [ 'o' ] else [])
          @ List.init (max 0 (d.m_arity - first + 1)) (fun j -> arg (first + j))
  | C_paired ->
      w.pending <-
        's'
        :: 'o'
        :: List.init (max 1 d.m_arity) (fun _ -> if md then 'Q' else 'U')
  | C_known0 -> ()
  | C_let -> (
      match Hashtbl.find_opt w.lets idx with
      | Some (LR_tok tk) -> inject w.r [ { t = tk; pos = t.pos; e = t.pos } ]
      | Some (LR_user j) -> user_macro w t j
      | Some LR_unknown -> unknown_cw w t d.m_name
      | Some LR_tainted | None -> raise Abstain)
  | _ -> ()

and handle_cw w t nm =
  match lookup_user w nm with
  | Some idx -> user_macro w t idx
  | None -> (
      if (not w.classify) && skipped_before w ~env:false nm t.pos then
        raise Abstain (* G4 *);
      let md = mode_is_math w in
      match nm with
      | "begin" | "end" -> (
          match peek_nonsp w.r with
          | Some { t = Ch '{'; _ } ->
              skip_sp w.r;
              ignore (next_tok w);
              let g = read_group_rest w in
              let name =
                String.trim (String.concat "" (List.map (fun t -> ttext t.t) g))
              in
              if nm = "begin" then do_begin w t name else do_end w t name
          | _ -> ())
      | "left" | "mleft" ->
          if not md then (if textbox_certain w then event w 3 t.pos)
          else (
            if nm = "mleft" then push w F_mleft;
            read_delim w;
            push w F_left)
      | "right" | "mright" ->
          if not md then (if textbox_certain w then event w 4 t.pos)
          else (
            read_delim w;
            match top_nontransp w with
            | Some ({ fk = F_left; _ } as f) -> (
                remove_frame w f.fid;
                if nm = "mright" then
                  (* REV 10 *)
                  match top_nontransp w with
                  | Some ({ fk = F_mleft; _ } as g) -> remove_frame w g.fid
                  | _ -> event w 4 t.pos)
            | _ -> event w 4 t.pos)
      | "middle" | "mmiddle" ->
          if not md then (if textbox_certain w then event w 11 t.pos)
          else (
            read_delim w;
            let unk = match w.seg with Some s -> s.s_unk | None -> false in
            match top_nontransp w with
            | Some { fk = F_left; _ } -> ()
            | Some f when f.guard -> ()
            | _ -> if not unk then event w 11 t.pos (* REV 17 *))
      | "bgroup" -> push w (F_brace (if md then B_plain else B_textgroup))
      | "egroup" -> close_brace w t.pos
      | "begingroup" -> push w F_semi
      | "endgroup" -> (
          match
            find w
              ~stop:(fun f -> is_mathish f.fk || f.fk = F_doc)
              (fun f -> f.fk = F_semi)
          with
          | Some f -> ignore (pop_frame w f.fid t.pos)
          | None -> ())
      | "cr" | "crcr" | "tabularnewline" -> cell_boundary w t.pos
      | "intertext" | "shortintertext" ->
          cell_boundary w t.pos;
          w.pending <- [ 'U' ]
      | "iffalse" -> skip_dead w ~else_stop:true
      | "iftrue" -> w.cond <- C_true :: w.cond
      | "else" | "or" -> (
          if md then seg_abstain w;
          match w.cond with
          | C_true :: rest when nm = "else" ->
              w.cond <- rest;
              skip_dead w ~else_stop:false
          | _ -> ())
      | "fi" -> (
          if md then seg_abstain w;
          match w.cond with _ :: rest -> w.cond <- rest | [] -> ())
      | _ when nm = "unless" || is_cond_name w.pp.newifs nm ->
          if md then seg_abstain w
          else if nm <> "unless" then (
            g9_check w;
            w.cond <- C_live :: w.cond)
      | "endinput" ->
          (* REV 9: TeX finishes the current line. 2026-11-28 (final fix round):
             in the main walk an \endinput inside a live conditional may not
             run, and in a closure walk it may end an \input child spliced into
             the root, where it stops only that child: undecided, abstain from
             here (the rules fall back to the old count over the rest). *)
          if w.sub = 0 && (not w.classify) && (live_cond w || !spliced_walk)
          then raise Abstain;
          let j = line_end w.r.raw t.pos in
          flush_la w.r;
          w.r.bound <- min w.r.bound j
      | "hbox" | "vbox" | "vtop" ->
          let rec skipto i =
            if i > 200 then ()
            else
              match peek w.r 0 with
              | Some { t = Ch '{'; _ } | None | Some { t = Sp (_, true); _ } ->
                  ()
              | Some _ ->
                  ignore (next_tok w);
                  skipto (i + 1)
          in
          skipto 0;
          w.pending <- [ (if nm = "hbox" then 'T' else 'U') ]
      | "url" | "path" -> (
          match peek_nonsp w.r with
          | Some { t = Ch '{'; _ } ->
              skip_sp w.r;
              ignore (next_tok w);
              ignore (read_group_rest w)
          | Some { t = Ch d; pos = q; _ } when w.r.inj = [] ->
              if mem w.pp.pkgs "url" || mem w.pp.pkgs "hyperref" then
                match String.index_from_opt w.r.raw (q + 1) d with
                | Some j when j < w.r.n -> jump w (j + 1)
                | _ -> raise Abstain
              else raise Abstain
          | _ -> raise Abstain)
      | "title" | "author" | "date" ->
          if w.title_inj > 0 then w.pending <- [ 'o'; 'K' ]
          else (
            (match bracket_len w with
            | Some n -> ignore (take w n)
            | None -> ());
            match peek_nonsp w.r with
            | Some { t = Ch '{'; _ } ->
                skip_sp w.r;
                ignore (next_tok w);
                let g = read_group_rest w in
                if nm = "title" then w.last_title <- Some g
                else if nm = "author" then w.last_author <- Some g
                else w.last_date <- Some g
            | _ -> ())
      | "maketitle" ->
          if
            w.pp.maketitle_ok
            && (not w.maketitle_done)
            && w.sub = 0
            && not w.classify
          then (
            w.maketitle_done <- true;
            let grp = function
              | Some l ->
                  (synth w (Open_box 'U') t.pos :: l)
                  @ [ synth w Close_box t.pos ]
              | None -> []
            in
            inject w.r
              ((synth w Title_on t.pos :: grp w.last_title)
              @ grp w.last_author
              @ grp w.last_date
              @ [ synth w Title_off t.pos ]))
      | "string" -> (* REV 11: \string takes one token, K *) ignore (next_tok w)
      | _ when mem big_cmds nm -> read_delim w
      | _ -> (
          if
            md
            && List.mem nm
                 [ "input"; "include"; "subfile"; "import"; "subimport" ]
          then seg_abstain w;
          match Hashtbl.find_opt cmd nm with
          | Some spec ->
              let spec =
                if nm = "substack" then "A"
                else if nm = "multicolumn" then
                  match innermost_align w with
                  | Some { fk = F_env (_, K_alignmath); _ } ->
                      "KSM" (* REV 16 *)
                  | _ -> spec
                else if md || mem text_keep_t nm then spec
                else
                  String.map
                    (fun c -> match c with 'T' -> 'G' | 'M' -> 'U' | x -> x)
                    spec
              in
              w.pending <- List.of_seq (String.to_seq spec)
          | None -> if mem zero_cmds nm then () else unknown_cw w t nm))

and handle_rng w t a e =
  let raw = w.r.raw in
  ignore t;
  if Validators_common.sub_eq raw a "\\begin" then
    let name =
      match String.index_from_opt raw a '{' with
      | Some q -> (
          match String.index_from_opt raw (q + 1) '}' with
          | Some j -> String.sub raw (q + 1) (j - q - 1)
          | None -> "")
      | None -> ""
    in
    if (name = "listing" || name = "alltt") && w.r.inj = [] && w.r.zone = 0 then (
      (* REV 14: their bodies are live TeX *)
      flush_la w.r;
      w.r.k <- a;
      w.r.zone <- (if name = "alltt" then 2 else 1);
      w.r.zone_end <- e;
      w.r.eaten <- false)
    else if name = "comment" then (
      if not (comment_env_ok raw ~begin_pos:a "comment") then raise Abstain)
    else ()
  else if
    Validators_common.sub_eq raw a "\\verb"
    || Validators_common.sub_eq raw a "\\lstinline"
  then
    (* REV 14: \verb inside an argument was tokenised with the argument *)
    match w.st with
    | {
        fk =
          F_brace
            ( B_matharg | B_script | B_textbox | B_unktext | B_alignarg
            | B_transparent );
        _;
      }
      :: _ ->
        let is_lst = Validators_common.sub_eq raw a "\\lstinline" in
        let q = ref (a + if is_lst then 10 else 5) in
        if !q < e && raw.[!q] = '*' then incr q;
        while !q < e && is_blank raw.[!q] do
          incr q
        done;
        if !q < e then
          let ca = !q + 1 in
          let ce =
            if
              e - 1 > !q
              && (raw.[e - 1] = raw.[!q]
                 || (raw.[!q] = '{' && raw.[e - 1] = '}'))
            then e - 1
            else e
          in
          let toks = tokens_of_region w.r ca ce in
          let d =
            List.fold_left
              (fun d t ->
                match t.t with Ch '{' -> d + 1 | Ch '}' -> d - 1 | _ -> d)
              0 toks
          in
          if d <> 0 then seg_abstain w
          else
            inject w.r
              ((synth w (Open_box 'T') a :: List.map (fun x -> x) toks)
              @ [ synth w Close_box a ])
    | _ -> ()
  else ()

and do_begin w t name =
  let md = mode_is_math w in
  if name = "document" then ()
  else if mem walker_local_verb name then (
    if w.r.inj = [] then
      match find_from w.r.raw t.e ("\\end{" ^ name ^ "}") with
      | Some j -> jump w (j + String.length name + 6)
      | None -> jump w w.r.n)
  else
    match if w.classify then None else in_effect w ~env:true name with
    | Some idx -> (
        let d = w.pp.defs.(idx) in
        if w.sub > 0 && d.m_class <> C_env_plain && d.m_class <> C_env_group
        then w.nonplain <- true;
        match d.m_class with
        | C_env_opaque ->
            if
              mem w.pp.comment_envs name
              && not (comment_env_ok w.r.raw ~begin_pos:t.pos name)
            then raise Abstain;
            skip_env w name ~in_math:md
        | C_env_tainted -> raise Abstain (* G4 *)
        | C_env_alias ->
            push w (F_env (name, K_useralias));
            inject w.r
              (List.map (fun x -> { x with pos = t.pos; e = t.pos }) d.m_body)
        | C_env_group -> push w (F_env (name, K_usergroup))
        | _ ->
            if md then skip_env w name ~in_math:true
            else (
              push w (F_env (name, K_unktext));
              w.pending <-
                (if d.m_opt then [ 'o' ] else [])
                @ List.init
                    (max 0 (d.m_arity - if d.m_opt then 1 else 0))
                    (fun _ -> 'K')))
    | None ->
        if (not w.classify) && skipped_before w ~env:true name t.pos then
          raise Abstain
        else if mem w.pp.excluded name then (
          if not (comment_env_ok w.r.raw ~begin_pos:t.pos name) then
            raise Abstain;
          skip_env w name ~in_math:md)
        else if mem w.pp.included name then (
          if not (comment_env_ok w.r.raw ~begin_pos:t.pos name) then
            raise Abstain;
          push w (F_env (name, K_para)))
        else if mem math_disp_envs name then push w (F_env (name, K_mathdisp))
        else if mem math_inline_envs name then
          push w (F_env (name, K_mathinline))
        else if mem align_math_top name || mem align_math_inner name then (
          push w (F_env (name, K_alignmath));
          w.pending <- env_args w name)
        else if mem align_text name then (
          push w (F_env (name, K_aligntext));
          w.pending <- env_args w name)
        else if mem para_text name || mem w.pp.thms name then (
          push w (F_env (name, K_para));
          w.pending <- env_args w name)
        else if md then skip_env w name ~in_math:true
        else push w (F_env (name, K_unktext))

and do_end w t name =
  if name = "document" then (
    (* 2026-11-28 (final fix round, review false_ready F4): the main walk stops
       only at the \end{document} that [Validators_common.tex_stop] proves TeX
       executes (its closing brace is the token just read). Any other one may be
       swallowed by a macro (\@gobble\end{document}) or sit in a live
       conditional (\ifshort\end{document}\fi): abstain from here. *)
    if w.sub = 0 && (not w.classify) && not (proven_stop w) then raise Abstain;
    w.stopped <- true)
  else
    match if w.classify then None else in_effect w ~env:true name with
    | Some idx when w.pp.defs.(idx).m_class = C_env_alias ->
        let d = w.pp.defs.(idx) in
        inject w.r
          (List.map (fun x -> { x with pos = t.pos; e = t.pos }) d.m_endbody
          @ [ synth w (End_alias name) t.pos ])
    | _ -> (
        match
          find w (fun f ->
              match f.fk with F_env (x, _) -> x = name | _ -> false)
        with
        | Some f -> ignore (pop_frame w f.fid t.pos)
        | None -> ())

and skip_env w name ~in_math =
  w.skipping <- w.skipping + 1;
  let depth = ref 1 and out = ref [] and fin = ref false in
  while not !fin do
    match next_tok w with
    | None -> fin := true
    | Some t -> (
        match t.t with
        | Cw (("begin" | "end") as be) -> (
            match peek_nonsp w.r with
            | Some { t = Ch '{'; _ } ->
                skip_sp w.r;
                let ob = match next_tok w with Some x -> [ x ] | None -> [] in
                let g = read_group_rest w in
                let nm =
                  String.trim
                    (String.concat "" (List.map (fun t -> ttext t.t) g))
                in
                if nm = name then
                  if be = "begin" then incr depth else decr depth;
                if !depth = 0 then fin := true
                else
                  out :=
                    List.rev_append
                      ((t :: ob) @ g @ [ synth w (Ch '}') t.pos ])
                      !out
            | _ -> out := t :: !out)
        | _ -> out := t :: !out)
  done;
  w.skipping <- w.skipping - 1;
  opaque w (List.rev !out) ~in_math ~c:false

and skip_dead w ~else_stop =
  let r = w.r in
  let switched = r.inj = [] && r.zone <> 2 in
  if switched then (
    flush_la r;
    r.zone <- 1;
    r.zone_end <- max_int);
  w.skipping <- w.skipping + 1;
  let p0 = r.k in
  let d = ref 0 and fin = ref false in
  while not !fin do
    match next_tok w with
    | None -> fin := true
    | Some t -> (
        match t.t with
        | Cw x when mem cond_macros x && lookup_user w x = None -> ()
        | Cw x when is_cond_name w.pp.newifs x -> incr d
        | Cw x when String.length x >= 2 && String.sub x 0 2 = "if" ->
            raise Abstain (* G8 *)
        | Cw "fi" -> if !d = 0 then fin := true else decr d
        | Cw "else" when !d = 0 && else_stop ->
            w.cond <- C_elselive :: w.cond;
            fin := true
        | _ -> ())
  done;
  w.skipping <- w.skipping - 1;
  (* definitions in the skipped text are dead (never executed) *)
  (if switched then
     let p1 = r.k in
     Array.iter
       (fun dd -> if p0 <= dd.m_start && dd.m_start < p1 then dd.m_dead <- true)
       w.pp.defs);
  if switched then (
    flush_la r;
    match range_containing r r.k with
    | Some (_, e) ->
        r.zone <- 1;
        r.zone_end <- e
    | None ->
        r.zone <- 0;
        r.zone_end <- r.n)

and g9_check w =
  (* G9: each branch of a live text-level conditional balanced *)
  let rec scan i d branch acc =
    if i > 20000 then raise Abstain
    else
      match peek w.r i with
      | None -> raise Abstain
      | Some t -> (
          match t.t with
          | Cw x when is_cond_name w.pp.newifs x ->
              scan (i + 1) (d + 1) (t :: branch) acc
          | Cw "fi" when d = 0 -> branch :: acc
          | Cw "fi" -> scan (i + 1) (d - 1) (t :: branch) acc
          | Cw ("else" | "or") when d = 0 -> scan (i + 1) d [] (branch :: acc)
          | _ -> scan (i + 1) d (t :: branch) acc)
  in
  let branches = scan 0 0 [] [] in
  if List.exists (fun b -> not (balanced (List.rev b))) branches then
    raise Abstain

and opaque w toks ~in_math ~c =
  if not (balanced toks) then (if in_math || c then raise Abstain (* G10 *))
  else if in_math then
    match subwalk w toks ~count11:false with
    | `Unclear -> seg_abstain w
    | `Clean -> ()

and subwalk w toks ~count11 =
  if w.sub >= 6 then `Unclear
  else
    let r2 = list_reader w.r toks in
    let w2 =
      new_walker ~pp:w.pp ~r:r2 ~sub:(w.sub + 1) ~classify:w.classify
        ~menv:w.menv ~eenv:w.eenv ~lets:w.lets ~budget:w.budget ~steps:w.steps
        ~next_fid:w.next_fid
    in
    push w2 (F_math (false, O_dollar));
    let ok =
      try
        go w2;
        true
      with Abstain -> false
    in
    if not ok then `Unclear
    else
      let left_open =
        List.exists (fun f -> f.fk = F_left || f.fk = F_mleft) w2.st
      in
      let doc = List.nth w2.st (List.length w2.st - 1) in
      pop_above w2 doc.fid w2.last_pos;
      let bad = List.exists (fun (k, _) -> count11 || k <> 11) w2.ev in
      if left_open || bad || w2.nonplain || w2.any_abst then `Unclear
      else `Clean

(* ── classification (3.3 with REV 5) ─────────────────────────────────── *)

let classify_defs (pp : prepass) (r : reader) =
  let defs = pp.defs in
  let newifs = pp.newifs in
  let raw = r.raw in
  let nonsp l =
    List.filter (fun t -> match t.t with Sp _ -> false | _ -> true) l
  in
  Array.iter
    (fun d ->
      d.m_class <-
        (match d.m_kind with
        | DK_other -> C_none
        | DK_delimited -> C_delim
        | DK_xparse_other -> C_tainted (* T7 *)
        | DK_paired -> C_paired
        | DK_known0 -> C_known0
        | DK_let -> C_let
        | DK_environ -> C_env_opaque
        | DK_env ->
            if List.exists (fun t -> t.t = Cw "comment") d.m_body then
              C_env_opaque
            else if
              d.m_arity = 0
              && is_alias_body d.m_body
              && is_alias_body d.m_endbody
            then C_env_alias
            else if
              d.m_arity = 0 && nonsp d.m_body = [] && nonsp d.m_endbody = []
            then C_env_group
            else if syntactic_taint ~raw ~newifs (d.m_body @ d.m_endbody) then
              C_env_tainted
            else C_env_plain
        | DK_macro ->
            if d.m_arity = 0 && is_alias_body d.m_body then C_alias
            else if syntactic_taint ~raw ~newifs d.m_body then C_tainted
            else if d.m_arity = 0 then C_expand0
            else C_plain);
      d.m_typeset <- typeset_flags ~newifs d)
    defs;
  (* T1: a fresh math-mode sub-walk of every PLAIN body of arity >= 1 (REV 5)
     and of every PLAIN environment's BEGIN^END, ALIASes expanded *)
  let base =
    new_walker ~pp ~r:(list_reader r []) ~sub:0 ~classify:true
      ~menv:(Hashtbl.create 1) ~eenv:(Hashtbl.create 1) ~lets:(Hashtbl.create 1)
      ~budget:(ref 100_000) ~steps:(ref 0) ~next_fid:(ref 0)
  in
  Array.iter
    (fun d ->
      match d.m_class with
      | C_plain ->
          if subwalk base d.m_body ~count11:true = `Unclear then
            d.m_class <- C_tainted
      | C_env_plain ->
          let sp = { t = Sp (0, false); pos = d.m_start; e = d.m_start } in
          if
            subwalk base (d.m_body @ (sp :: d.m_endbody)) ~count11:true
            = `Unclear
          then d.m_class <- C_env_tainted
      | _ -> ())
    defs;
  let taint d = d.m_class <- (if d.m_env then C_env_tainted else C_tainted) in
  (* T8: two definitions of one name differ in class or arity *)
  let t8 tbl =
    Hashtbl.iter
      (fun _ l ->
        match l with
        | i :: rest ->
            let sg j = (defs.(j).m_class, defs.(j).m_arity, defs.(j).m_opt) in
            if List.exists (fun j -> sg j <> sg i) rest then
              List.iter (fun j -> taint defs.(j)) l
        | [] -> ())
      tbl
  in
  t8 pp.by_name;
  t8 pp.env_by_name;
  (* T6: uses a TAINTED macro (fixpoint); a cycle of uses is TAINTED *)
  let expandable d =
    match d.m_class with
    | C_alias | C_expand0 | C_plain | C_paired | C_env_alias | C_env_plain
    | C_env_group ->
        true
    | _ -> false
  in
  let name_tainted nm =
    match Hashtbl.find_opt pp.by_name nm with
    | Some l -> List.exists (fun j -> defs.(j).m_class = C_tainted) l
    | None -> false
  in
  let changed = ref true and rounds = ref 0 in
  while !changed && !rounds < 64 do
    changed := false;
    incr rounds;
    Array.iter
      (fun d ->
        if
          expandable d
          && List.exists name_tainted (body_uses_names (d.m_body @ d.m_endbody))
        then (
          taint d;
          changed := true))
      defs
  done;
  (* cycles among the user names a body uses *)
  let uses nm =
    match Hashtbl.find_opt pp.by_name nm with
    | Some l ->
        List.concat_map
          (fun j ->
            if expandable defs.(j) then
              List.filter
                (fun x -> Hashtbl.mem pp.by_name x)
                (body_uses_names defs.(j).m_body)
            else [])
          l
    | None -> []
  in
  Hashtbl.iter
    (fun nm l ->
      let seen = Hashtbl.create 8 in
      let rec reach x depth =
        depth < 64
        && List.exists
             (fun y ->
               y = nm
               || (not (Hashtbl.mem seen y))
                  &&
                  (Hashtbl.replace seen y ();
                   reach y (depth + 1)))
             (uses x)
      in
      if reach nm 0 then List.iter (fun j -> taint defs.(j)) l)
    pp.by_name

(* ── entry points ─────────────────────────────────────────────────────── *)

type result = { counts : counts; abst : (int * int) list }

let walk ?(at_ranges = []) ?(in_range = fun (_ : int) -> true) (raw : string) :
    result =
  let n = String.length raw in
  let whole = { counts = zero; abst = [ (0, max 1 n) ] } in
  if raw = "" then { counts = zero; abst = [] }
  else if n > 10 * 1024 * 1024 then whole
  else if Validators_common.comment_blanking_breakers [ raw ] then whole
    (* G1 *)
  else
    try
      let pp, r = prepass ~at_ranges raw in
      classify_defs pp r;
      (* '@' at B: the last \makeatletter / \makeatother of the preamble *)
      let atl_at_b =
        let r0 = make_reader ~at_ranges ~raw ~spans:(Hashtbl.create 1) () in
        r0.bound <- pp.b;
        ignore (tokenize_all r0);
        r0.atl
      in
      r.k <- pp.b;
      r.bound <- r.n;
      r.zone <- 0;
      r.zone_end <- r.n;
      r.atl <- atl_at_b;
      r.eaten <- false;
      r.defspans_on <- true;
      r.inj <- [];
      r.la_h <- 0;
      r.la_n <- 0;
      let w =
        new_walker ~pp ~r ~sub:0 ~classify:false ~menv:(Hashtbl.create 32)
          ~eenv:(Hashtbl.create 8) ~lets:(Hashtbl.create 8)
          ~budget:(ref 100_000) ~steps:(ref 0) ~next_fid:(ref 0)
      in
      (* REV 6: preamble definitions take effect at B, in source order *)
      let order = Array.init (Array.length pp.defs) (fun i -> i) in
      Array.sort
        (fun x y -> compare pp.defs.(x).m_start pp.defs.(y).m_start)
        order;
      Array.iter
        (fun i ->
          let d = pp.defs.(i) in
          if d.m_start < pp.b && d.m_pre_ok && d.m_kind <> DK_other then
            exec_def w i)
        order;
      let tail_abst =
        try
          if pp.b >= pp.stop_at then raise Abstain;
          go w;
          (* end of input or \end{document}: every frame closes (E3) *)
          let doc = List.nth w.st (List.length w.st - 1) in
          pop_above w doc.fid w.last_pos;
          []
        with Abstain ->
          (* undecided from the trigger on: the open math segment, if any, is
             undecided from its start; a trigger before the body start B leaves
             the whole document undecided *)
          let t =
            match w.seg with
            | Some sg -> min sg.s_start w.last_pos
            | None -> w.last_pos
          in
          let t = if t <= pp.b then 0 else t in
          [ (t, max (t + 1) n) ]
      in
      let counts =
        List.fold_left
          (fun acc (k, pos) ->
            if not (in_range pos) then acc
            else
              match k with
              | 3 -> { acc with unclosed_left = acc.unclosed_left + 1 }
              | 4 -> { acc with extra_right = acc.extra_right + 1 }
              | _ -> { acc with extra_middle = acc.extra_middle + 1 })
          zero w.ev
      in
      { counts; abst = tail_abst @ w.abst }
    with _ -> whole

let _cache : (string * result) option ref = ref None

let result (s : string) : result =
  match !_cache with
  | Some (s', c) when s' == s -> c
  | _ ->
      let c = walk s in
      _cache := Some (s, c);
      c

let counts (s : string) : counts = (result s).counts

let result_in_ranges ~(ranges : (int * int) list) ?(atletter = []) (p : string)
    : result =
  spliced_walk := true;
  Fun.protect
    ~finally:(fun () -> spliced_walk := false)
    (fun () ->
      walk ~at_ranges:atletter
        ~in_range:(fun pos ->
          List.exists (fun (a, e) -> a <= pos && pos < e) ranges)
        p)

let counts_in_ranges ~(ranges : (int * int) list) ?(atletter = []) (p : string)
    : counts =
  (result_in_ranges ~ranges ~atletter p).counts
