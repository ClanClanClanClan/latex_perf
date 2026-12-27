(* ══════════════════════════════════════════════════════════════════════
   Readiness_cfg — the source scans behind the readiness parse (2026-11-27 belt
   work, design prt REVISED, section 2).

   [readiness_breakers] (A2) is the extra fail-closed gate of the comment
   channel inside the parse: where it holds, [Validators.readiness_parse_errors]
   parses exactly as before (no readiness mode at all).

   [dead_cfg_of_sources] reads the definitions in the probed sources (root and
   closure) that the \iffalse skip (B) depends on: aliases of \fi, conditionals
   declared by \newif or \let, redefined control words and environments, and the
   constructs that switch (B) off entirely ([None]).

   Both read the comment-blanked view of each source. Every detection here can
   only RESTRICT readiness mode (more breakers, more redefined names, B off),
   except [counted_ifs], where an over-count would be unsafe; that one is read
   with escape-aware tokenisation and only from exact \newif / \let forms.
   ══════════════════════════════════════════════════════════════════════ *)

let is_letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')

(* allocation-free substring test *)
let sub_eq (s : string) (i : int) (p : string) : bool =
  let pl = String.length p in
  if i < 0 || i + pl > String.length s then false
  else
    let k = ref 0 in
    while !k < pl && String.unsafe_get s (i + !k) = String.unsafe_get p !k do
      incr k
    done;
    !k = pl

(* [\name] occurs as a control word: followed by a byte that is not a letter.
   Escapes are ignored on purpose (a hit can only restrict). Used on short
   strings (single lines). *)
let has_cw (s : string) (name : string) : bool =
  let n = String.length s and nl = String.length name in
  let rec go i =
    if i >= n then false
    else
      match String.index_from_opt s i '\\' with
      | None -> false
      | Some b ->
          sub_eq s (b + 1) name
          && (b + 1 + nl >= n
             || not (is_letter (String.unsafe_get s (b + 1 + nl))))
          || go (b + 1)
  in
  go 0

let has_sub (s : string) (p : string) : bool =
  let n = String.length s in
  String.length p > 0
  &&
  let c0 = p.[0] in
  let rec go i =
    if i >= n then false
    else
      match String.index_from_opt s i c0 with
      | None -> false
      | Some b -> sub_eq s b p || go (b + 1)
  in
  go 0

(* every occurrence of the control word [\name] (escape-unaware): the offset
   just after the name *)
let cw_ends (s : string) (name : string) : int list =
  let n = String.length s and nl = String.length name in
  let acc = ref [] in
  let i = ref 0 in
  while !i < n do
    match String.index_from_opt s !i '\\' with
    | None -> i := n
    | Some b ->
        let e = b + 1 + nl in
        if
          sub_eq s (b + 1) name
          && (e >= n || not (is_letter (String.unsafe_get s e)))
        then acc := e :: !acc;
        i := b + 1
  done;
  List.rev !acc

(* the comment-blanked view, memoised on physical equality (two entries: the
   root and the closure probe), shared by the A2 scan and the dead_cfg scan *)
let _blank_cache : (string * string) list ref = ref []

let blanked (s : string) : string =
  match List.find_opt (fun (k, _) -> k == s) !_blank_cache with
  | Some (_, v) -> v
  | None ->
      let v = Validators_common.blank_line_comments s in
      _blank_cache :=
        (s, v) :: (match !_blank_cache with a :: _ -> [ a ] | [] -> []);
      v

(* ── A2: readiness_breakers ─────────────────────────────────── *)

let a2_control_words =
  [
    "catcode";
    "dospecials";
    "mintinline";
    "newmintinline";
    "newmint";
    "spverb";
    "BVerb";
    "UseVerb";
    "DeclareUrlCommand";
    "urldef";
    "cprotect";
    "Cprotect";
  ]

(* url-like commands the walker models only in the exact [\name{] form *)
let a2_url_words = [ "url"; "path"; "nolinkurl"; "href" ]

let a2_cw_t : (string, unit) Hashtbl.t =
  let t = Hashtbl.create 16 in
  List.iter (fun w -> Hashtbl.replace t w ()) a2_control_words;
  t

let a2_url_t : (string, unit) Hashtbl.t =
  let t = Hashtbl.create 8 in
  List.iter (fun w -> Hashtbl.replace t w ()) a2_url_words;
  t

(* one pass over the backslashes of the comment-blanked view (escapes ignored: a
   hit can only restrict) *)
let readiness_breaker_one (s0 : string) : bool =
  let s = blanked s0 in
  let n = String.length s in
  let hathat =
    let rec go i =
      match String.index_from_opt s i '^' with
      | Some j -> (j + 1 < n && String.unsafe_get s (j + 1) = '^') || go (j + 1)
      | None -> false
    in
    n > 0 && go 0
  in
  hathat
  ||
  let hit = ref false in
  let i = ref 0 in
  while (not !hit) && !i < n do
    match String.index_from_opt s !i '\\' with
    | None -> i := n
    | Some b ->
        let j = ref (b + 1) in
        while !j < n && is_letter (String.unsafe_get s !j) do
          incr j
        done;
        if !j > b + 1 then (
          let w = String.sub s (b + 1) (!j - b - 1) in
          if Hashtbl.mem a2_cw_t w then hit := true
          else if Hashtbl.mem a2_url_t w then
            if !j >= n || String.unsafe_get s !j <> '{' then hit := true)
        else if
          sub_eq s (b + 1) "@makeother"
          && (b + 11 >= n
             ||
             let c = String.unsafe_get s (b + 11) in
             not (is_letter c || c = '@'))
        then hit := true;
        i := max (b + 1) !j
  done;
  !hit

(** [readiness_breakers sources] — A2: true when any source, outside its line
    comments, holds '^^', the control words \catcode, \dospecials or
    \@makeother, a verbatim-capable command the vcu walker does not model
    (\mintinline, \newmintinline, \newmint, \spverb, \BVerb, \UseVerb,
    \DeclareUrlCommand, \urldef, \cprotect, \Cprotect), or \url, \path,
    \nolinkurl or \href not IMMEDIATELY followed by an open brace (the walker
    models only that form; the design allowed spaces before the brace, this is
    stricter). *)
let readiness_breakers (sources : string list) : bool =
  List.exists readiness_breaker_one sources

(* ── dead_cfg_of_sources ────────────────────────────────────── *)

let definers =
  [
    "newcommand";
    "renewcommand";
    "providecommand";
    "DeclareRobustCommand";
    "NewDocumentCommand";
    "RenewDocumentCommand";
    "ProvideDocumentCommand";
    "DeclareDocumentCommand";
    "newrobustcmd";
    "renewrobustcmd";
    "providerobustcmd";
    "DeclareMathOperator";
    "newcommandx";
    "renewcommandx";
    "def";
    "gdef";
    "edef";
    "xdef";
    "let";
    "futurelet";
    "NewCommandCopy";
    "RenewCommandCopy";
    "DeclareCommandCopy";
    "LetLtxMacro";
    "GlobalLetLtxMacro";
  ]

let definers_t : (string, unit) Hashtbl.t =
  let t = Hashtbl.create 32 in
  List.iter (fun w -> Hashtbl.replace t w ()) definers;
  t

let def_forms = [ "def"; "gdef"; "edef"; "xdef" ]

let copy_forms =
  [
    "NewCommandCopy";
    "RenewCommandCopy";
    "DeclareCommandCopy";
    "LetLtxMacro";
    "GlobalLetLtxMacro";
  ]

let xparse_cmd =
  [
    "NewDocumentCommand";
    "RenewDocumentCommand";
    "ProvideDocumentCommand";
    "DeclareDocumentCommand";
  ]

let xparse_env =
  [
    "NewDocumentEnvironment";
    "RenewDocumentEnvironment";
    "ProvideDocumentEnvironment";
    "DeclareDocumentEnvironment";
  ]

(* LaTeX definers whose [n][default] form gives an optional argument *)
let opt_definers =
  [
    "newcommand";
    "renewcommand";
    "providecommand";
    "DeclareRobustCommand";
    "newcommandx";
    "renewcommandx";
    "newenvironment";
    "renewenvironment";
  ]

let window_off_words =
  [
    "csname"; "csdef"; "csgdef"; "csedef"; "csxdef"; "cslet"; "csletcs"; "letcs";
  ]

let let_like_words =
  [
    "let";
    "futurelet";
    "NewCommandCopy";
    "RenewCommandCopy";
    "DeclareCommandCopy";
    "LetLtxMacro";
    "GlobalLetLtxMacro";
    "cslet";
  ]

(* the control words whose meaning a \let can give to a \fi-like token *)
let fi_sources = [ "fi"; "else"; "or"; "repeat" ]

(* F3: redefining any of these switches (B) off *)
let f3_names =
  Parser_l2.readiness_p_if @ [ "fi"; "else"; "or"; "repeat"; "begin"; "end" ]

let skip_sp (s : string) (i : int) : int =
  let n = String.length s in
  let i = ref i in
  while
    !i < n && (s.[!i] = ' ' || s.[!i] = '\t' || s.[!i] = '\n' || s.[!i] = '\r')
  do
    incr i
  done;
  !i

(* spaces and tabs, and at most one line end (TeX's space skipping) *)
let skip_sp1 (s : string) (i : int) : int =
  let n = String.length s in
  let i = ref i and nl = ref false and go = ref true in
  while !go && !i < n do
    match s.[!i] with
    | ' ' | '\t' -> incr i
    | ('\n' | '\r') when not !nl ->
        nl := true;
        if s.[!i] = '\r' && !i + 1 < n && s.[!i + 1] = '\n' then i := !i + 2
        else incr i
    | _ -> go := false
  done;
  !i

(* a control sequence at [i]: [Some (name, end, is_word)] *)
let read_cs (s : string) (i : int) : (string * int * bool) option =
  let n = String.length s in
  if i + 1 < n && s.[i] = '\\' then
    if is_letter s.[i + 1] then (
      let j = ref (i + 1) in
      while !j < n && is_letter s.[!j] do
        incr j
      done;
      Some (String.sub s (i + 1) (!j - i - 1), !j, true))
    else Some (String.make 1 s.[i + 1], i + 2, false)
  else None

type target = Name of string * int * bool | Nonname of int

(* the definition target after a definer: \X, {\X}, ~ or {~} *)
let read_target (s : string) (i : int) : target =
  let n = String.length s in
  let i = skip_sp s i in
  if i < n && s.[i] = '{' then
    let j = skip_sp s (i + 1) in
    let inner =
      match read_cs s j with
      | Some (nm, e, w) -> Some (nm, e, w)
      | None -> if j < n && s.[j] = '~' then Some ("~", j + 1, false) else None
    in
    match inner with
    | Some (nm, e, w) ->
        let e' = skip_sp s e in
        if e' < n && s.[e'] = '}' then Name (nm, e' + 1, w) else Nonname i
    | None -> Nonname i
  else
    match read_cs s i with
    | Some (nm, e, w) -> Name (nm, e, w)
    | None ->
        if i < n && s.[i] = '~' then Name ("~", i + 1, false) else Nonname i

(* the right operand of \let: after <optional spaces>[=<one optional space>] *)
let read_let_operand (s : string) (i : int) : string option =
  let n = String.length s in
  let i = skip_sp1 s i in
  let i =
    if i < n && s.[i] = '=' then
      let j = i + 1 in
      if j < n && (s.[j] = ' ' || s.[j] = '\t') then j + 1
      else if j < n && s.[j] = '\n' then j + 1
      else j
    else i
  in
  match read_cs s i with
  | Some (nm, _, _) -> Some nm
  | None -> if i < n then Some (String.make 1 s.[i]) else None

(* the operand of a copy form: {\Y} or \Y *)
let read_copy_operand (s : string) (i : int) : string option =
  match read_target s i with Name (nm, _, _) -> Some nm | Nonname _ -> None

(* the end of the brace group opened at [i] (escape-aware), or None *)
let group_end (s : string) (i : int) : int option =
  let n = String.length s in
  if i >= n || s.[i] <> '{' then None
  else
    let depth = ref 0 and j = ref i and res = ref None in
    while !res = None && !j < n do
      (match s.[!j] with
      | '\\' -> incr j
      | '{' -> incr depth
      | '}' ->
          decr depth;
          if !depth = 0 then res := Some !j
      | _ -> ());
      incr j
    done;
    !res

(* revised design: the parameter text of a \def-form is exactly #1..#k *)
let exact_params (s : string) (i : int) (after_word : bool) : bool =
  let n = String.length s in
  let i = ref (if after_word then skip_sp1 s i else i) in
  let k = ref 1 and ok = ref true and fin = ref false in
  while !ok && not !fin do
    if !i >= n then ok := false
    else if s.[!i] = '{' then fin := true
    else if
      s.[!i] = '#'
      && !i + 1 < n
      && s.[!i + 1] = Char.chr (Char.code '0' + !k)
      && !k <= 9
    then (
      incr k;
      i := !i + 2)
    else ok := false
  done;
  !ok

(* an xparse argument specification holds a delimited, verbatim or body argument
   (u r R d D e E b, and also l and v), at spec depth 0 *)
let xparse_spec_bad_and_opt (spec : string) : bool * bool =
  let n = String.length spec in
  let bad = ref false and opt = ref false in
  let depth = ref 0 in
  for i = 0 to n - 1 do
    match spec.[i] with
    | '{' -> incr depth
    | '}' -> decr depth
    | c when !depth = 0 -> (
        match c with
        | 'u' | 'r' | 'R' | 'd' | 'D' | 'e' | 'E' | 'b' | 'l' | 'v' ->
            bad := true
        | 'o' | 'O' -> opt := true
        | _ -> ())
    | _ -> ()
  done;
  (!bad, !opt)

(* the escape-aware control words of [s]: (name, backslash offset, end) *)
let iter_cw (s : string) (f : string -> int -> int -> unit) : unit =
  let n = String.length s in
  let i = ref 0 in
  while !i < n do
    if s.[!i] = '\\' && !i + 1 < n then
      if is_letter s.[!i + 1] then (
        let j = ref (!i + 1) in
        while !j < n && is_letter s.[!j] do
          incr j
        done;
        f (String.sub s (!i + 1) (!j - !i - 1)) !i !j;
        i := !j)
      else i := !i + 2
    else incr i
  done

let lines_of (s : string) : string list =
  String.split_on_char '\n' s |> List.concat_map (String.split_on_char '\r')

let starts_if (w : string) : bool =
  String.length w >= 2 && w.[0] = 'i' && w.[1] = 'f'

(** [dead_cfg_of_sources sources] — the configuration of the \iffalse skip, or
    [None] when (B) must be off for these sources. *)
let dead_cfg_of_sources (sources : string list) : Parser_l2.dead_cfg option =
  let views = List.map blanked sources in
  let none = ref false in
  let redefined = Hashtbl.create 64 in
  let target_count = Hashtbl.create 64 in
  let window_off = ref false in
  let tilde_active = ref false in
  let utf8_active = ref false in
  let shorthand_active = ref false in
  let opt_scope_bof = ref false in
  let extra_envs = ref [] in
  let newif_names = ref [] in
  let lets = ref [] in
  (* (target, operand) of \let and the copy forms *)
  let futurelet_targets = ref [] in
  let add_target nm =
    Hashtbl.replace redefined nm ();
    Hashtbl.replace target_count nm
      (1 + Option.value ~default:0 (Hashtbl.find_opt target_count nm));
    if nm = "~" then tilde_active := true
  in
  let scan s =
    let n = String.length s in
    (* the control words present (escape-aware), one pass *)
    let present = Hashtbl.create 256 in
    iter_cw s (fun w _ _ -> Hashtbl.replace present w ());
    let has w = Hashtbl.mem present w in
    if has "outer" then none := true;
    if has "ExplSyntaxOn" && has_sub s "_eq:" then none := true;
    if has "csletcs" || has "letcs" then none := true;
    (* a \let-like line with a computed operand (\csname / \expandafter, or an
       etoolbox \cslet) that also names a \fi-like or \if-like word, as a
       control word or as a \csname body (the design named only the control
       word; a computed RIGHT operand such as \csname fi\endcsname is the same
       hazard). A \csname body that is itself computed also switches (B) off. *)
    let fi_like_name w =
      List.mem w fi_sources
      || List.mem w Parser_l2.readiness_fi_like
      || List.mem w Parser_l2.readiness_else_or
      || starts_if w
    in
    if
      List.exists has let_like_words
      && (has "csname" || has "expandafter" || has "cslet")
    then
      List.iter
        (fun line ->
          let lw = List.exists (has_cw line) let_like_words in
          let computed =
            has_cw line "csname"
            || has_cw line "expandafter"
            || has_cw line "cslet"
          in
          if lw && computed then (
            iter_cw line (fun w _ _ -> if fi_like_name w then none := true);
            List.iter
              (fun e ->
                match String.index_from_opt line e '\\' with
                | None -> ()
                | Some b ->
                    let body = String.trim (String.sub line e (b - e)) in
                    if fi_like_name body then none := true;
                    if not (sub_eq line b "\\endcsname") then none := true)
              (cw_ends line "csname")))
        (lines_of s);
    if List.exists has window_off_words then window_off := true;
    if has "DeclareUnicodeCharacter" || has "newunicodechar" then
      utf8_active := true;
    if
      has "useshorthands"
      || has "defineshorthand"
      || has "shorthandon"
      || has_sub s "\\declare@shorthand"
      || has_sub s "\\initiate@active@char"
    then shorthand_active := true;
    iter_cw s (fun w _bs e ->
        if w = "newif" then
          match read_cs s (skip_sp1 s e) with
          | Some (nm, _, true) -> newif_names := nm :: !newif_names
          | _ -> window_off := true
        else if w = "newtheorem" then
          let i = if e < n && s.[e] = '*' then e + 1 else e in
          let i = skip_sp s i in
          match group_end s i with
          | Some j when j > i + 1 ->
              extra_envs :=
                String.trim (String.sub s (i + 1) (j - i - 1)) :: !extra_envs
          | _ -> ()
        else if List.mem w xparse_env then
          (* \NewDocumentEnvironment{E}{spec}: the spec *)
          let i = skip_sp s e in
          match group_end s i with
          | Some j -> (
              let k = skip_sp s (j + 1) in
              match group_end s k with
              | Some l ->
                  let bad, opt =
                    xparse_spec_bad_and_opt (String.sub s (k + 1) (l - k - 1))
                  in
                  if bad then none := true;
                  if opt then opt_scope_bof := true
              | None -> none := true)
          | None -> ()
        else if w = "newenvironment" || w = "renewenvironment" then
          (* \newenvironment{E}[n][default] *)
          let i = if e < n && s.[e] = '*' then e + 1 else e in
          let i = skip_sp s i in
          match group_end s i with
          | Some j -> (
              let k = skip_sp s (j + 1) in
              if k < n && s.[k] = '[' then
                match String.index_from_opt s k ']' with
                | Some m ->
                    let k2 = skip_sp s (m + 1) in
                    if k2 < n && s.[k2] = '[' then opt_scope_bof := true
                | None -> ())
          | None -> ()
        else if Hashtbl.mem definers_t w then
          let i = if e < n && s.[e] = '*' then e + 1 else e in
          match read_target s i with
          | Nonname j ->
              window_off := true;
              if j < n && Char.code s.[j] >= 0x80 then utf8_active := true
          | Name (x, xe, is_word) -> (
              add_target x;
              if List.mem w def_forms then (
                if not (exact_params s xe is_word) then none := true)
              else if w = "let" then
                match read_let_operand s xe with
                | Some y -> lets := (x, y) :: !lets
                | None -> ()
              else if List.mem w copy_forms then
                match read_copy_operand s xe with
                | Some y -> lets := (x, y) :: !lets
                | None -> window_off := true
              else if w = "futurelet" then
                (* \futurelet\X\Y\Z: X gets the meaning of Z; both operands are
                   checked *)
                let ops =
                  match read_cs s (skip_sp1 s xe) with
                  | Some (y, ye, _) -> (
                      match read_let_operand s ye with
                      | Some z -> [ y; z ]
                      | None -> [ y ])
                  | None -> []
                in
                futurelet_targets := (x, ops) :: !futurelet_targets
              else if List.mem w xparse_cmd then
                let k = skip_sp s xe in
                match group_end s k with
                | Some l ->
                    let bad, opt =
                      xparse_spec_bad_and_opt (String.sub s (k + 1) (l - k - 1))
                    in
                    if bad then none := true;
                    if opt then opt_scope_bof := true
                | None -> none := true
              else if List.mem w opt_definers then
                (* \newcommand{\X}[n][default] *)
                let k = skip_sp s xe in
                if k < n && s.[k] = '[' then
                  match String.index_from_opt s k ']' with
                  | Some m ->
                      let k2 = skip_sp s (m + 1) in
                      if k2 < n && s.[k2] = '[' then opt_scope_bof := true
                  | None -> ()))
  in
  List.iter scan views;
  if !shorthand_active then window_off := true;
  let in_tbl t x = Hashtbl.mem t x in
  (* counted_ifs: \newif names with no other definition, then \let aliases of a
     conditional (fixpoint); a let target defined more than once is not
     counted *)
  let counted = Hashtbl.create 32 in
  List.iter (fun x -> Hashtbl.replace counted x ()) Parser_l2.readiness_p_if;
  let user_counted = Hashtbl.create 32 in
  List.iter
    (fun x ->
      if not (in_tbl target_count x) then (
        Hashtbl.replace counted x ();
        Hashtbl.replace user_counted x ()))
    !newif_names;
  let fi_alias = Hashtbl.create 32 in
  let fi_src = Hashtbl.create 32 in
  List.iter
    (fun x -> Hashtbl.replace fi_src x ())
    (fi_sources @ Parser_l2.readiness_fi_like @ Parser_l2.readiness_else_or);
  let w_macro = Hashtbl.create 32 in
  List.iter (fun x -> Hashtbl.replace w_macro x ()) Parser_l2.readiness_w_macro;
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter
      (fun (x, y) ->
        if (in_tbl fi_src y || in_tbl fi_alias y) && not (in_tbl fi_alias x)
        then (
          Hashtbl.replace fi_alias x ();
          changed := true)
        else if in_tbl counted y && not (in_tbl counted x || in_tbl fi_alias x)
        then
          if Hashtbl.find_opt target_count x = Some 1 then (
            Hashtbl.replace counted x ();
            Hashtbl.replace user_counted x ();
            changed := true)
          else (
            (* defined more than once, once as a conditional: unknown at T *)
            Hashtbl.replace fi_alias x ();
            changed := true)
        else if
          starts_if y
          && (not (in_tbl counted y))
          && (not (in_tbl w_macro y))
          && not (in_tbl fi_alias x)
        then (
          (* an alias of a conditional we do not know: abort on it *)
          Hashtbl.replace fi_alias x ();
          changed := true))
      !lets
  done;
  List.iter
    (fun (x, ops) ->
      if
        List.exists
          (fun y ->
            in_tbl fi_src y
            || in_tbl fi_alias y
            || starts_if y
            || in_tbl counted y)
          ops
      then Hashtbl.replace fi_alias x ())
    !futurelet_targets;
  (* a counted name that is ALSO a fi alias stays an abort *)
  Hashtbl.iter (fun x () -> Hashtbl.remove user_counted x) fi_alias;
  if List.exists (in_tbl redefined) f3_names then none := true;
  if !none then None
  else
    (* removed_envs, generic rule: E or its starred form is the whole content of
       a brace group not directly after \begin, \end, \newtheorem or its starred
       form, or a '/'-separated component of one, or E / endE is a definer
       target *)
    let env_set = Hashtbl.create 32 in
    List.iter
      (fun e -> Hashtbl.replace env_set e ())
      (Parser_l2.readiness_env_ok @ !extra_envs);
    let removed = Hashtbl.create 16 in
    let consider c =
      let c = String.trim c in
      if in_tbl env_set c then Hashtbl.replace removed c ();
      let l = String.length c in
      if l > 1 && c.[l - 1] = '*' then
        let base = String.sub c 0 (l - 1) in
        if in_tbl env_set base then (
          Hashtbl.replace removed base ();
          Hashtbl.replace removed c ())
    in
    let allowed_ctx s i =
      (* the '{' at [i] directly follows \begin, \end, \newtheorem or
         \newtheorem* (spaces and tabs allowed) *)
      let k0 = ref (i - 1) in
      while !k0 >= 0 && (s.[!k0] = ' ' || s.[!k0] = '\t') do
        decr k0
      done;
      let starred = !k0 >= 0 && s.[!k0] = '*' in
      let k = if starred then !k0 - 1 else !k0 in
      let word_ok w =
        let wl = String.length w in
        k - wl >= 0
        && String.sub s (k - wl + 1) wl = w
        && s.[k - wl] = '\\'
        && (k - wl = 0 || s.[k - wl - 1] <> '\\')
      in
      ((not starred) && (word_ok "begin" || word_ok "end"))
      || word_ok "newtheorem"
    in
    List.iter
      (fun s ->
        let n = String.length s in
        let run = ref 0 in
        for i = 0 to n - 1 do
          let c = s.[i] in
          if c = '\\' then incr run
          else (
            if c = '{' && !run land 1 = 0 then (
              (* the next unescaped brace *)
              let j = ref (i + 1)
              and r = ref 0
              and stop = ref (-1) in
              while !stop < 0 && !j < n do
                let d = s.[!j] in
                if d = '\\' then incr r
                else (
                  if (d = '{' || d = '}') && !r land 1 = 0 then stop := !j;
                  r := 0);
                if !stop < 0 then incr j
              done;
              if !stop >= 0 && s.[!stop] = '}' then (
                let content = String.sub s (i + 1) (!stop - i - 1) in
                if String.contains content '/' then
                  List.iter consider (String.split_on_char '/' content);
                let tc = String.trim content in
                let is_env =
                  in_tbl env_set tc
                  ||
                  let l = String.length tc in
                  l > 1
                  && tc.[l - 1] = '*'
                  && in_tbl env_set (String.sub tc 0 (l - 1))
                in
                if is_env && not (allowed_ctx s i) then consider tc));
            run := 0)
        done)
      views;
    Hashtbl.iter
      (fun e () ->
        if in_tbl redefined e || in_tbl redefined ("end" ^ e) then
          Hashtbl.replace removed e ())
      env_set;
    let keys t =
      Hashtbl.fold (fun k () acc -> k :: acc) t [] |> List.sort compare
    in
    let user_counted_l = keys user_counted in
    Some
      {
        Parser_l2.fi_alias = keys fi_alias;
        redefined = keys redefined;
        counted_ifs = user_counted_l;
        window_off = !window_off;
        tilde_active = !tilde_active;
        utf8_active = !utf8_active;
        shorthand_active = !shorthand_active;
        opt_scope_bof = !opt_scope_bof;
        extra_envs = List.sort_uniq compare !extra_envs;
        removed_envs = keys removed;
      }
