(* The counting program for the places of findings.

   Called with --places, the command-line program prints, after each finding,
   one line per place: the byte range of the text where the finding is. Such a
   line starts with two spaces and AT. This program checks those lines on short
   hand-made texts and counts them rule by rule.

   It starts the BUILT command-line program for every text and reads what it
   prints. It links the checker's library for two things only: the names of the
   rules that exist, and the function that says which rules show a place.

   The texts are the lines of places_inputs.txt. Each line names the rule the
   text was written for and the way to run it. Each text is written alone, as
   input.tex, into a new empty folder, and the program is started in that
   folder.

   What is checked.

   First, the option adds lines and changes nothing else. For every text the
   output with --places, without the AT lines, equals the output without the
   option, byte for byte; the error output and the exit code are equal too. This
   is done twice for each text: alone in its folder, and with a build log beside
   it, because the option's code has one branch for each case.

   Second, every place lies inside the text: its start is below its stop, its
   stop is not past the end, and the line and column printed are those of the
   offset module of this folder.

   Third, no finding has more places than its count.

   Fourth, the blanking. On a text written for a rule, each place of that rule
   is blanked in turn: its bytes are replaced by a filler, line ends are kept,
   the length stays. On the blanked text the rule's count must be one lower; if
   it was one, the finding must be gone. The filler is a space. If the space
   fails for a rule, the letter x is used for that rule. One filler must work
   for every place of the rule.

   A rule passes when it shows one place or more on its own texts, and the
   second, third and fourth checks hold for it. Nine rules are left out whatever
   they do: their correction is written somewhere else than the problem (a
   package line in the preamble).

   Three modes, chosen with PLACES_CENSUS_MODE.

   "check", the default, is the test: places_expected.txt names the rules that
   show a place, each with its filler. The test fails unless these rules pass,
   the library's list is the same list, no other rule prints a place, and the
   nine fire and print none.

   "discover" only counts and reports. It is meant for a program in which every
   rule shows its places, and it gives the list that the test then holds.

   "lists" starts no program. It compares the library's list with the list of
   places_expected.txt and counts the rules. It takes no time, so it can run
   with every other test; the two other modes start the program many thousand
   times.

   A check that saw nothing must not pass. So the test also fails when it saw
   fewer rules, texts, findings, places or blankings than the floors written in
   places_expected.txt, or when the report lacks a rule.

   Before it reads any real output, the program gives each of its checks made-up
   data with a fault in it, and stops if a check does not see the fault.

   Other variables: PLACES_CENSUS_CLI (the program to start; by default the one
   built beside this folder), PLACES_CENSUS_INPUTS and PLACES_CENSUS_EXPECTED
   (the two data files; by default those of the current folder),
   PLACES_CENSUS_REPORT (a file for the table, one line per rule),
   PLACES_CENSUS_DETAILS (a file with one line per blanking), PLACES_CENSUS_JOBS
   (how many programs run at once; 2 by default). *)

open Latex_parse_lib
open Latex_parse_live
module Names = Set.Make (String)

(* ── What is read and what is observed ─────────────────────────────── *)

(* How a text is run: with --advisory or not, with the pilot rules or not. *)
type kind = { advisory : bool; pilot : bool }
type input = { rule : string; kind : kind; origin : string; text : string }

(* One AT line: the byte range, and the "file:line:column" printed after it. *)
type place = { start : int; stop : int; where : string }

(* One finding line with the AT lines that follow it. *)
type finding = { rule_name : string; count : int; places : place list }

(* What one run of the program gave. The code is -1 when the run was stopped by
   a signal or took too long. *)
type output = { out : string; err : string; code : int }

(* The findings of one run, and the lines that could not be read: an AT line
   before any finding, or an AT line that is not of the form above. *)
type parsed = { findings : finding list; strays : string list }

let file_name = "input.tex"
let at_prefix = "  AT\t"

(* The nine rules whose correction is written elsewhere than the problem. *)
let nine =
  [
    "CJK-004";
    "CJK-006";
    "PKG-002";
    "PKG-007";
    "PKG-011";
    "PKG-012";
    "PKG-023";
    "REF-011";
    "TIKZ-007";
  ]

(* A build log made by hand. It is written beside the text for the second
   comparison of the default output. *)
let log_text =
  "This is pdfTeX, Version 3.141592653-2.6-1.40.25 (TeX Live 2023) (preloaded \
   format=pdflatex 2023.5.1)  1 JAN 2024 10:00\n\
   entering extended mode\n\
  \ restricted \\write18 enabled.\n\
  \ %&-line parsing enabled.\n\
   **input.tex\n\
   (./input.tex\n\
   LaTeX2e <2023-06-01> patch level 1\n\
   (/usr/share/texmf/tex/latex/base/article.cls\n\
   Document Class: article 2023/05/17 v1.4n Standard LaTeX document class\n\
   )\n\n\
   LaTeX Warning: Reference `sec:two' on page 1 undefined on input line 11.\n\n\n\
   LaTeX Warning: Citation `a' on page 1 undefined on input line 12.\n\n\
   Overfull \\hbox (12.34pt too wide) in paragraph at lines 11--12\n\
   []\\OT1/cmr/m/n/10 Hello world\n\
   Underfull \\hbox (badness 10000) in paragraph at lines 13--14\n\n\
   LaTeX Font Warning: Font shape `OT1/cmr/m/sc' undefined\n\
   (Font)              using `OT1/cmr/m/n' instead on input line 15.\n\n\
   ! Undefined control sequence.\n\
   l.16 \\foo\n\
  \            {bold}\n\n\
   LaTeX Warning: There were undefined references.\n\n\n\
   LaTeX Warning: Label(s) may have changed. Rerun to get cross-references \
   right.\n\n\
   Output written on input.pdf (1 page, 12345 bytes).\n"

(* ── Small helpers ─────────────────────────────────────────────────── *)

let read_file (file : string) : string =
  In_channel.with_open_bin file In_channel.input_all

let write_file (file : string) (s : string) : unit =
  Out_channel.with_open_bin file (fun oc -> Out_channel.output_string oc s)

let hex_digit (c : char) : int =
  match c with
  | '0' .. '9' -> Char.code c - Char.code '0'
  | 'a' .. 'f' -> Char.code c - Char.code 'a' + 10
  | 'A' .. 'F' -> Char.code c - Char.code 'A' + 10
  | _ -> failwith "a character that is not a hex digit"

let of_hex (h : string) : string =
  if String.length h mod 2 <> 0 then failwith "an odd number of hex digits"
  else
    String.init
      (String.length h / 2)
      (fun i ->
        Char.chr ((16 * hex_digit h.[2 * i]) + hex_digit h.[(2 * i) + 1]))

let to_hex (s : string) : string =
  String.concat ""
    (List.map
       (fun c -> Printf.sprintf "%02x" (Char.code c))
       (List.of_seq (String.to_seq s)))

let kind_of_string (s : string) : kind =
  match s with
  | "plain" -> { advisory = false; pilot = false }
  | "pilot" -> { advisory = false; pilot = true }
  | "advisory" -> { advisory = true; pilot = false }
  | "advisory+pilot" -> { advisory = true; pilot = true }
  | other -> failwith ("an unknown way to run a text: " ^ other)

let string_of_kind (k : kind) : string =
  match (k.advisory, k.pilot) with
  | false, false -> "plain"
  | false, true -> "pilot"
  | true, false -> "advisory"
  | true, true -> "advisory+pilot"

(* The lines of a data file that are neither empty nor a comment. *)
let data_lines (file : string) : string list =
  List.filter
    (fun l -> l <> "" && not (String.starts_with ~prefix:"#" l))
    (String.split_on_char '\n' (read_file file))

let read_inputs (file : string) : input list =
  List.map
    (fun l ->
      match String.split_on_char '\t' l with
      | [ rule; kind; origin; hex ] ->
          { rule; kind = kind_of_string kind; origin; text = of_hex hex }
      | _ -> failwith (file ^ ": a line that does not have four fields"))
    (data_lines file)

(* The expected file: floors, and the rules that show a place with the filler of
   each. *)
type expected = { floors : (string * int) list; shown : (string * char) list }

let filler_of_string (s : string) : char =
  match s with
  | "space" -> ' '
  | "x" -> 'x'
  | other -> failwith ("an unknown filler: " ^ other)

let string_of_filler (c : char) : string = if c = ' ' then "space" else "x"

let read_expected (file : string) : expected =
  List.fold_left
    (fun e l ->
      match String.split_on_char '\t' l with
      | [ "floor"; name; n ] -> (
          match int_of_string_opt n with
          | Some n ->
              if List.mem_assoc name e.floors then
                failwith (file ^ ": a floor is given twice: " ^ name)
              else { e with floors = e.floors @ [ (name, n) ] }
          | None -> failwith (file ^ ": a floor that is not a number: " ^ l))
      | [ "place"; rule; filler ] ->
          if List.mem_assoc rule e.shown then
            failwith (file ^ ": a rule is named twice: " ^ rule)
          else { e with shown = e.shown @ [ (rule, filler_of_string filler) ] }
      | _ -> failwith (file ^ ": a line that cannot be read: " ^ l))
    { floors = []; shown = [] }
    (data_lines file)

(* ── Reading what the program prints ───────────────────────────────── *)

(* A finding line is: rule name, severity, count, message, with a tab between
   them. The message may hold further tabs. *)
let finding_of_line (line : string) : (string * int) option =
  match String.split_on_char '\t' line with
  | name :: _severity :: count :: _message :: _ when name <> "" -> (
      match int_of_string_opt count with
      | Some c -> Some (name, c)
      | None -> None)
  | _ -> None

let place_of_line (line : string) : place option =
  match String.split_on_char '\t' line with
  | [ _; a; b; where ] -> (
      match (int_of_string_opt a, int_of_string_opt b) with
      | Some start, Some stop -> Some { start; stop; where }
      | _ -> None)
  | _ -> None

let parse_output (out : string) : parsed =
  let findings = ref [] and strays = ref [] in
  let current = ref None in
  let close () =
    match !current with
    | Some (name, count, places) ->
        findings :=
          { rule_name = name; count; places = List.rev places } :: !findings;
        current := None
    | None -> ()
  in
  List.iter
    (fun line ->
      if String.starts_with ~prefix:at_prefix line then
        match (place_of_line line, !current) with
        | Some p, Some (name, count, places) ->
            current := Some (name, count, p :: places)
        | Some _, None ->
            strays := ("an AT line before any finding: " ^ line) :: !strays
        | None, _ ->
            strays := ("an AT line that cannot be read: " ^ line) :: !strays
      else (
        close ();
        match finding_of_line line with
        | Some (name, count) -> current := Some (name, count, [])
        | None -> ()))
    (String.split_on_char '\n' out);
  close ();
  { findings = List.rev !findings; strays = List.rev !strays }

(* The output without its AT lines. *)
let without_places (out : string) : string =
  String.concat "\n"
    (List.filter
       (fun l -> not (String.starts_with ~prefix:at_prefix l))
       (String.split_on_char '\n' out))

(* The count of a rule in a run: the sum over its finding lines. [None] when the
   run has no finding of the rule. *)
let rule_count (p : parsed) (rule : string) : int option =
  match List.filter (fun f -> f.rule_name = rule) p.findings with
  | [] -> None
  | fs -> Some (List.fold_left (fun acc f -> acc + f.count) 0 fs)

(* The places of a rule in a run, in rising order, equal ones once. *)
let rule_places (p : parsed) (rule : string) : (int * int) list =
  List.sort_uniq compare
    (List.concat_map
       (fun f ->
         if f.rule_name = rule then
           List.map (fun pl -> (pl.start, pl.stop)) f.places
         else [])
       p.findings)

(* ── The checks, each a function from data to a list of faults ─────── *)

(* A place must lie inside the text, and its line and column must be those of
   the offset module. *)
let place_problems ~(text : string) (p : place) : string list =
  let n = String.length text in
  if not (0 <= p.start && p.start < p.stop && p.stop <= n) then
    [
      Printf.sprintf "the place %d-%d does not lie inside the text of %d bytes"
        p.start p.stop n;
    ]
  else
    match
      Text_position.line_column_from_1 (Text_position.of_string text) p.start
    with
    | None ->
        [ Printf.sprintf "the offset module has no position for %d" p.start ]
    | Some (line, col) ->
        let want = Printf.sprintf "%s:%d:%d" file_name line col in
        if p.where = want then []
        else
          [
            Printf.sprintf
              "the place %d-%d is printed at %s; the offset module says %s"
              p.start p.stop p.where want;
          ]

(* A finding must not have more places than its count. *)
let count_problems (f : finding) : string list =
  let n = List.length f.places in
  if n > f.count then
    [
      Printf.sprintf "%s has %d places for a count of %d" f.rule_name n f.count;
    ]
  else []

(* The option must only add AT lines. *)
let same_default_problems ~(plain : output) ~(with_places : output) :
    string list =
  (if without_places with_places.out = plain.out then []
   else
     [ "the output without the AT lines is not the output without the option" ])
  @ (if with_places.err = plain.err then []
     else [ "the error output differs under the option" ])
  @
  if with_places.code = plain.code then []
  else
    [
      Printf.sprintf "the exit code is %d without the option and %d with it"
        plain.code with_places.code;
    ]

(* After one place was blanked: the count is one lower, or the finding is gone
   if the count was one. *)
let blanking_holds ~(rule : string) ~(before : int) ~(after : parsed) : bool =
  match rule_count after rule with
  | None -> before = 1
  | Some c -> before > 1 && c = before - 1

(* The report must have a row for every rule, and there must be as many rules as
   the floor says. *)
let report_problems ~(names : string list) ~(rows : string list) ~(floor : int)
    : string list =
  let have = Names.of_list rows in
  (if List.length names < floor then
     [
       Printf.sprintf "the library lists %d rules, fewer than the floor of %d"
         (List.length names) floor;
     ]
   else [])
  @ List.filter_map
      (fun n ->
        if Names.mem n have then None
        else Some ("the report has no row for the rule " ^ n))
      names

(* A number that was seen must not be below its floor. *)
let floor_problems ~(floors : (string * int) list) ~(seen : (string * int) list)
    : string list =
  List.concat_map
    (fun (name, least) ->
      match List.assoc_opt name seen with
      | None ->
          [ "a floor names a number this program does not count: " ^ name ]
      | Some n ->
          if n < least then
            [
              Printf.sprintf "%s: %d seen, fewer than the floor of %d" name n
                least;
            ]
          else [])
    floors

(* ── One row of the report per rule ────────────────────────────────── *)

type row = {
  name : string;
  mutable texts : int; (* texts written for the rule *)
  mutable own_fired : int; (* of these, texts on which it fired *)
  mutable runs_fired : int; (* texts of any rule on which it fired *)
  mutable with_place : int; (* findings with one place or more *)
  mutable without_place : int; (* findings with none *)
  mutable places : int; (* places in all *)
  mutable items_without : int; (* count minus places, summed *)
  mutable own_places : int; (* places on its own texts *)
  mutable any_places : int; (* AT lines in any run, blanked texts included *)
  mutable too_many : int; (* findings with more places than their count *)
  mutable outside : int; (* places that fail the second check *)
  mutable examined : int; (* places that were blanked *)
  ok : int array; (* blankings that hold, for the space and for the x *)
  tried : int array; (* blankings made, for the space and for the x *)
  same : int array; (* of these, the rule's other places stayed the same *)
  mutable notes : string list; (* the first faults, in words *)
}

type census = {
  rows : (string, row) Hashtbl.t;
  mutable faults : string list; (* faults of the program, not of one rule *)
}

let new_census () : census = { rows = Hashtbl.create 1024; faults = [] }

let row_of (c : census) (name : string) : row =
  match Hashtbl.find_opt c.rows name with
  | Some r -> r
  | None ->
      let r =
        {
          name;
          texts = 0;
          own_fired = 0;
          runs_fired = 0;
          with_place = 0;
          without_place = 0;
          places = 0;
          items_without = 0;
          own_places = 0;
          any_places = 0;
          too_many = 0;
          outside = 0;
          examined = 0;
          ok = [| 0; 0 |];
          tried = [| 0; 0 |];
          same = [| 0; 0 |];
          notes = [];
        }
      in
      Hashtbl.add c.rows name r;
      r

let note (r : row) (s : string) : unit =
  if List.length r.notes < 3 then r.notes <- r.notes @ [ s ]

let fault (c : census) (s : string) : unit = c.faults <- s :: c.faults

(* What every run with the option is checked for, whatever the text: lines that
   cannot be read, places outside the text, more places than the count. *)
let tally_any_run (c : census) ~(what : string) ~(text : string) (p : parsed) :
    unit =
  List.iter (fun s -> fault c (what ^ ": " ^ s)) p.strays;
  List.iter
    (fun f ->
      let r = row_of c f.rule_name in
      r.any_places <- r.any_places + List.length f.places;
      List.iter
        (fun s ->
          r.too_many <- r.too_many + 1;
          note r (what ^ ": " ^ s))
        (count_problems f);
      List.iter
        (fun pl ->
          List.iter
            (fun s ->
              r.outside <- r.outside + 1;
              note r (what ^ ": " ^ s))
            (place_problems ~text pl))
        f.places)
    p.findings

(* The counts of the report, taken from the run of a text as it is, alone in its
   folder. *)
let tally_base_run (c : census) ~(own : string) (p : parsed) : unit =
  let fired = ref Names.empty in
  List.iter
    (fun f ->
      let r = row_of c f.rule_name in
      let n = List.length f.places in
      fired := Names.add f.rule_name !fired;
      if n > 0 then r.with_place <- r.with_place + 1
      else r.without_place <- r.without_place + 1;
      r.places <- r.places + n;
      r.items_without <- r.items_without + max 0 (f.count - n))
    p.findings;
  Names.iter
    (fun name ->
      let r = row_of c name in
      r.runs_fired <- r.runs_fired + 1)
    !fired;
  let r = row_of c own in
  r.texts <- r.texts + 1;
  if Names.mem own !fired then r.own_fired <- r.own_fired + 1;
  r.own_places <- r.own_places + List.length (rule_places p own)

(* Each of the nine must fire on a text of its own and must print no place in
   any run. *)
let nine_problems (c : census) : string list =
  List.concat_map
    (fun name ->
      let r = row_of c name in
      (if r.own_fired = 0 then
         [ name ^ " is one of the nine and did not fire on a text of its own" ]
       else [])
      @
      if r.any_places > 0 then
        [ name ^ " is one of the nine and prints a place" ]
      else [])
    nine

(* The rules that show a place must be the expected ones, and no other rule may
   print a place. *)
let list_problems (c : census) ~(names : string list) ~(shown : string -> bool)
    ~(expected : string list) : string list =
  let exp = Names.of_list expected and known = Names.of_list names in
  let all = Names.union exp known in
  List.concat_map
    (fun n ->
      let listed = Names.mem n exp in
      (if listed && not (Names.mem n known) then
         [ n ^ " is expected to show a place and is not a rule of the library" ]
       else [])
      @ (if listed && List.mem n nine then
           [ n ^ " is one of the nine and is expected to show a place" ]
         else [])
      @ (if listed && not (shown n) then
           [
             n
             ^ " is expected to show a place, and the library does not show it";
           ]
         else [])
      @ (if shown n && not listed then
           [ n ^ " shows a place in the library and is not expected to" ]
         else [])
      @
      if (not listed) && (row_of c n).any_places > 0 then
        [ n ^ " prints a place and is not expected to" ]
      else [])
    (Names.elements all)
  @ List.filter_map
      (fun (r : row) ->
        if (not (Names.mem r.name all)) && r.any_places > 0 then
          Some (r.name ^ " prints a place and is not a rule of the library")
        else None)
      (List.of_seq (Hashtbl.to_seq_values c.rows))

let filler_index (filler : char) : int = if filler = ' ' then 0 else 1

(* Does the rule pass with this filler? Every place on its own texts must have
   been blanked, and every blanking must hold. *)
let passes_with (r : row) (filler : char) : bool =
  let i = filler_index filler in
  r.examined > 0
  && r.examined = r.own_places
  && r.tried.(i) = r.examined
  && r.ok.(i) = r.examined

(* Why a rule does not pass; the empty list when it passes. The filler is the
   one to judge the blanking with; [None] means: the space, or else the x. *)
let rule_problems (r : row) ~(filler : char option) : string list =
  if List.mem r.name nine then
    [ "one of the nine: its correction is written elsewhere" ]
  else if r.texts = 0 then
    if r.any_places > 0 then
      [ "prints a place, and no text was written for it" ]
    else [ "no text was written for it" ]
  else if r.own_fired = 0 then [ "did not fire on its own texts" ]
  else if r.own_places = 0 then
    [ "fired, and showed no place on its own texts" ]
  else
    (if r.too_many > 0 then [ "more places than its count" ] else [])
    @ (if r.outside > 0 then
         [ "a place outside the text, or with a wrong line or column" ]
       else [])
    @
    let blanking =
      match filler with
      | Some f -> passes_with r f
      | None -> passes_with r ' ' || passes_with r 'x'
    in
    if blanking then [] else [ "the blanking fails" ]

(* The filler a passing rule passes with: the space if it works, else the x. *)
let passing_filler (r : row) : char = if passes_with r ' ' then ' ' else 'x'

(* ── Starting the program ──────────────────────────────────────────── *)

type job = { j_text : string; j_kind : kind; j_places : bool; j_log : bool }

let seconds_allowed = 120.0

let child_env (k : kind) : string array =
  let pass name =
    match Sys.getenv_opt name with Some v -> [ name ^ "=" ^ v ] | None -> []
  in
  Array.of_list
    ([ "PATH=/usr/bin:/bin"; "LC_ALL=C" ]
    @ (if k.pilot then [ "L0_VALIDATORS=pilot" ] else [])
    @ pass "LP_RULE_CONTRACTS_JSON"
    @ pass "LP_RULES_YAML"
    @ pass "LP_RULE_REMEDIATION_YAML")

let remove_tree (dir : string) : unit =
  let rec go p =
    match Unix.lstat p with
    | { Unix.st_kind = Unix.S_DIR; _ } ->
        Array.iter (fun f -> go (Filename.concat p f)) (Sys.readdir p);
        Unix.rmdir p
    | _ -> Sys.remove p
    | exception Unix.Unix_error _ -> ()
  in
  try go dir with Sys_error _ | Unix.Unix_error _ -> ()

(* Runs every job, a few at a time. Each text is alone in a new folder, and the
   program is started in that folder. *)
let run_jobs ~(cli : string) ~(scratch : string) ~(at_once : int)
    (jobs : job array) : output array =
  let n = Array.length jobs in
  let results = Array.make n { out = ""; err = ""; code = -1 } in
  let running = Hashtbl.create 16 in
  let next = ref 0 in
  let serial = ref 0 in
  let launch i =
    let j = jobs.(i) in
    incr serial;
    let base = Filename.concat scratch (Printf.sprintf "run-%d-%d" i !serial) in
    Unix.mkdir base 0o700;
    write_file (Filename.concat base file_name) j.j_text;
    if j.j_log then write_file (Filename.concat base "input.log") log_text;
    let out_file = base ^ ".out" and err_file = base ^ ".err" in
    let flags = [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] in
    let fd_in = Unix.openfile "/dev/null" [ Unix.O_RDONLY ] 0 in
    let fd_out = Unix.openfile out_file flags 0o600 in
    let fd_err = Unix.openfile err_file flags 0o600 in
    let args =
      [ cli ]
      @ (if j.j_places then [ "--places" ] else [])
      @ (if j.j_kind.advisory then [ "--advisory" ] else [])
      @ [ file_name ]
    in
    Unix.chdir base;
    let pid =
      Unix.create_process_env cli (Array.of_list args) (child_env j.j_kind)
        fd_in fd_out fd_err
    in
    Unix.chdir scratch;
    Unix.close fd_in;
    Unix.close fd_out;
    Unix.close fd_err;
    Hashtbl.replace running pid (i, base, Unix.gettimeofday ())
  in
  let collect i base (code : int) =
    results.(i) <-
      { out = read_file (base ^ ".out"); err = read_file (base ^ ".err"); code };
    remove_tree base;
    remove_tree (base ^ ".out");
    remove_tree (base ^ ".err")
  in
  while !next < n || Hashtbl.length running > 0 do
    while !next < n && Hashtbl.length running < at_once do
      launch !next;
      incr next
    done;
    match Unix.waitpid [ Unix.WNOHANG ] (-1) with
    | 0, _ ->
        let now = Unix.gettimeofday () in
        Hashtbl.iter
          (fun pid (_, _, since) ->
            if now -. since > seconds_allowed then
              try Unix.kill pid Sys.sigkill with Unix.Unix_error _ -> ())
          running;
        Unix.sleepf 0.0005
    | pid, status -> (
        match Hashtbl.find_opt running pid with
        | Some (i, base, _) ->
            Hashtbl.remove running pid;
            collect i base
              (match status with
              | Unix.WEXITED code -> code
              | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> -1)
        | None -> ())
    | exception Unix.Unix_error (Unix.EINTR, _, _) -> ()
  done;
  results

(* ── The census itself ─────────────────────────────────────────────── *)

(* The text with the bytes of one place replaced by the filler. Line ends are
   kept, so the length and the lines stay as they are. *)
let blank (text : string) ((a, b) : int * int) (filler : char) : string =
  String.mapi
    (fun i ch ->
      if i >= a && i < b && ch <> '\n' && ch <> '\r' then filler else ch)
    text

type blanking = {
  b_input : input;
  b_place : int * int;
  b_filler : char;
  b_before : int; (* the rule's count before *)
  b_others : (int * int) list; (* the rule's other places before *)
}

type totals = {
  t_texts : int;
  t_findings : int;
  t_fired : int;
  t_places : int;
  t_blanked : int;
  t_comparisons : int;
  t_log_findings : int; (* findings that only a build log can give *)
  t_runs : int;
}

(* Runs every text and every blanking, fills the rows. [fillers rule] says which
   fillers to blank the places of a rule with. *)
let run_census ~(cli : string) ~(scratch : string) ~(at_once : int)
    ~(inputs : input list) ~(fillers : string -> char list)
    ~(details : Buffer.t) : census * totals =
  let c = new_census () in
  let inputs = Array.of_list inputs in
  let n = Array.length inputs in
  (* Four runs per text: alone without and with the option, then with a log
     beside it without and with the option. *)
  let jobs =
    Array.init (4 * n) (fun k ->
        let x = inputs.(k / 4) in
        {
          j_text = x.text;
          j_kind = x.kind;
          j_places = k mod 2 = 1;
          j_log = k mod 4 >= 2;
        })
  in
  let outs = run_jobs ~cli ~scratch ~at_once jobs in
  let findings = ref 0 and places = ref 0 and log_findings = ref 0 in
  let fired = ref Names.empty in
  let blankings = ref [] in
  Array.iteri
    (fun i (x : input) ->
      let what =
        Printf.sprintf "text %d (%s, %s, %s)" (i + 1) x.rule
          (string_of_kind x.kind) x.origin
      in
      let plain = outs.(4 * i) and with_places = outs.((4 * i) + 1) in
      let log_plain = outs.((4 * i) + 2) and log_with = outs.((4 * i) + 3) in
      List.iter
        (fun (o : output) ->
          if o.code = -1 then
            fault c (what ^ ": a run was stopped by a signal or took too long"))
        [ plain; with_places; log_plain; log_with ];
      List.iter
        (fun s -> fault c (what ^ ": " ^ s))
        (same_default_problems ~plain ~with_places);
      List.iter
        (fun s -> fault c (what ^ ", with a log beside it: " ^ s))
        (same_default_problems ~plain:log_plain ~with_places:log_with);
      let p = parse_output with_places.out in
      let p_log = parse_output log_with.out in
      tally_any_run c ~what ~text:x.text p;
      tally_any_run c ~what:(what ^ ", with a log beside it") ~text:x.text p_log;
      tally_base_run c ~own:x.rule p;
      findings := !findings + List.length p.findings;
      List.iter
        (fun f ->
          fired := Names.add f.rule_name !fired;
          places := !places + List.length f.places)
        p.findings;
      log_findings :=
        !log_findings
        + max 0 (List.length p_log.findings - List.length p.findings);
      (* The blankings of this text: every place of its own rule. *)
      match rule_count p x.rule with
      | None -> ()
      | Some before ->
          let own = rule_places p x.rule in
          let size = String.length x.text in
          List.iter
            (fun ((a, b) as pl) ->
              if 0 <= a && a < b && b <= size then (
                let r = row_of c x.rule in
                r.examined <- r.examined + 1;
                List.iter
                  (fun filler ->
                    blankings :=
                      {
                        b_input = x;
                        b_place = pl;
                        b_filler = filler;
                        b_before = before;
                        b_others = List.filter (fun q -> q <> pl) own;
                      }
                      :: !blankings)
                  (fillers x.rule)))
            own)
    inputs;
  let blankings = Array.of_list (List.rev !blankings) in
  let blank_jobs =
    Array.map
      (fun b ->
        {
          j_text = blank b.b_input.text b.b_place b.b_filler;
          j_kind = b.b_input.kind;
          j_places = true;
          j_log = false;
        })
      blankings
  in
  let blank_outs = run_jobs ~cli ~scratch ~at_once blank_jobs in
  Array.iteri
    (fun k b ->
      let x = b.b_input in
      let a, z = b.b_place in
      let what =
        Printf.sprintf "%s, %s, %s, place %d-%d blanked with %s" x.rule
          (string_of_kind x.kind) x.origin a z
          (string_of_filler b.b_filler)
      in
      let o = blank_outs.(k) in
      if o.code = -1 then
        fault c (what ^ ": a run was stopped by a signal or took too long");
      let after = parse_output o.out in
      tally_any_run c ~what ~text:blank_jobs.(k).j_text after;
      let r = row_of c x.rule in
      let i = filler_index b.b_filler in
      let holds = blanking_holds ~rule:x.rule ~before:b.b_before ~after in
      let same = rule_places after x.rule = b.b_others in
      r.tried.(i) <- r.tried.(i) + 1;
      if holds then r.ok.(i) <- r.ok.(i) + 1
      else
        note r
          (Printf.sprintf "%s: the count was %d and is %s" what b.b_before
             (match rule_count after x.rule with
             | None -> "gone"
             | Some n -> string_of_int n));
      if same then r.same.(i) <- r.same.(i) + 1;
      Buffer.add_string details
        (Printf.sprintf "%s\t%s\t%s\t%d\t%d\t%s\t%s\t%d\t%s\t%s\t%s\t%s\n"
           x.rule (string_of_kind x.kind) x.origin a z
           (to_hex (String.sub x.text a (z - a)))
           (string_of_filler b.b_filler)
           b.b_before
           (match rule_count after x.rule with
           | None -> "gone"
           | Some n -> string_of_int n)
           (if holds then "holds" else "fails")
           (if same then "others-same" else "others-moved")
           (if blank_jobs.(k).j_text = x.text then "text-unchanged"
            else "text-changed")))
    blankings;
  let examined =
    Hashtbl.fold (fun _ (r : row) acc -> acc + r.examined) c.rows 0
  in
  ( c,
    {
      t_texts = n;
      t_findings = !findings;
      t_fired = Names.cardinal !fired;
      t_places = !places;
      t_blanked = examined;
      t_comparisons = 2 * n;
      t_log_findings = !log_findings;
      t_runs = Array.length jobs + Array.length blank_jobs;
    } )

(* ── The rules that exist ──────────────────────────────────────────── *)

type known = {
  all : string list; (* every name, sorted, once *)
  default : Names.t; (* run by a plain run *)
  pilot : Names.t; (* run with the pilot switch *)
  advisory : Names.t; (* run by the advisory run only *)
  log : Names.t; (* need a build log *)
}

let known_rules () : known =
  let names (rules : Validators.rule list) =
    Names.of_list (List.map (fun (r : Validators.rule) -> r.id) rules)
  in
  (* The library reads the switch each time it is asked. An empty value counts
     as no switch. *)
  Unix.putenv "L0_VALIDATORS" "";
  let default = names (Validators.get_rules ()) in
  Unix.putenv "L0_VALIDATORS" "pilot";
  let pilot = names (Validators.get_rules ()) in
  Unix.putenv "L0_VALIDATORS" "";
  let log = names Validators.rules_class_c in
  let advisory = names Validators.rules_class_d in
  let all =
    Names.elements
      (Names.union (Names.union default pilot) (Names.union log advisory))
  in
  { all; default; pilot; advisory; log }

let reached_by (k : known) (name : string) : string =
  if Names.mem name k.default then "plain"
  else if Names.mem name k.pilot then "pilot"
  else if Names.mem name k.advisory then "advisory"
  else if Names.mem name k.log then "log"
  else "unknown"

(* ── The report ────────────────────────────────────────────────────── *)

let report_header =
  String.concat "\t"
    [
      "rule";
      "reached by";
      "texts";
      "own texts fired";
      "runs fired";
      "findings with a place";
      "findings without";
      "places";
      "items without a place";
      "places on own texts";
      "places blanked";
      "space holds";
      "x holds";
      "others same (space)";
      "others same (x)";
      "more places than count";
      "places outside or with a wrong line or column";
      "filler";
      "verdict";
      "first faults";
    ]

let report_line (k : known) (r : row) ~(filler : char option) ~(unlisted : bool)
    : string =
  let problems =
    if
      Names.mem r.name k.log
      && (not (Names.mem r.name k.default))
      && not (Names.mem r.name k.pilot)
    then [ "needs a build log: not run here" ]
    else
      match rule_problems r ~filler with
      | [ "fired, and showed no place on its own texts" ] when unlisted ->
          (* In the test a rule that is not on the list shows no place by
             design; the reason it is not on the list is in the first count. *)
          [ "not on the list: shows no place" ]
      | problems -> problems
  in
  let passes = problems = [] in
  let frac a b = Printf.sprintf "%d/%d" a b in
  String.concat "\t"
    [
      r.name;
      reached_by k r.name;
      string_of_int r.texts;
      string_of_int r.own_fired;
      string_of_int r.runs_fired;
      string_of_int r.with_place;
      string_of_int r.without_place;
      string_of_int r.places;
      string_of_int r.items_without;
      string_of_int r.own_places;
      string_of_int r.examined;
      frac r.ok.(0) r.tried.(0);
      frac r.ok.(1) r.tried.(1);
      frac r.same.(0) r.tried.(0);
      frac r.same.(1) r.tried.(1);
      string_of_int r.too_many;
      string_of_int r.outside;
      (if passes then
         string_of_filler
           (match filler with Some f -> f | None -> passing_filler r)
       else "-");
      (if passes then "passes" else String.concat "; " problems);
      String.concat " | " r.notes;
    ]

(* ── The program tests its own checks ──────────────────────────────── *)

(* Each entry is a name and whether the check behaved. A check must report a
   fault on the bad data and none on the good data beside it. *)
let self_test () : string list =
  let text = "ab\ncd \"e\" f\n" in
  let good_out =
    "TYPO-001\terror\t2\tquotes\n\
    \  AT\t6\t7\tinput.tex:2:4\n\
    \  AT\t8\t9\tinput.tex:2:6\n\
     STRUCT-005\tinfo\t1\tstructure\n"
  in
  let plain_out =
    "TYPO-001\terror\t2\tquotes\nSTRUCT-005\tinfo\t1\tstructure\n"
  in
  let good = parse_output good_out in
  let place start stop where = { start; stop; where } in
  let o out = { out; err = "# profile\n"; code = 0 } in
  let census_of (outs : (string * string) list) : census =
    let c = new_census () in
    List.iter
      (fun (own, out) ->
        let p = parse_output out in
        tally_any_run c ~what:"made-up" ~text p;
        tally_base_run c ~own p)
      outs;
    c
  in
  let nine_fire = List.map (fun n -> (n, n ^ "\twarning\t1\tm\n")) nine in
  let row_with ~own_places ~examined ~ok_space ~ok_x ~too_many ~outside : row =
    let r = row_of (new_census ()) "TYPO-001" in
    r.texts <- 1;
    r.own_fired <- 1;
    r.own_places <- own_places;
    r.examined <- examined;
    r.tried.(0) <- examined;
    r.tried.(1) <- examined;
    r.ok.(0) <- ok_space;
    r.ok.(1) <- ok_x;
    r.too_many <- too_many;
    r.outside <- outside;
    r
  in
  let fine =
    row_with ~own_places:2 ~examined:2 ~ok_space:2 ~ok_x:0 ~too_many:0
      ~outside:0
  in
  let listed_census =
    census_of [ ("TYPO-001", good_out); ("STRUCT-005", plain_out) ]
  in
  let checks =
    [
      (* The reader of the output. *)
      ( "the reader finds two findings and two places in the good output",
        List.length good.findings = 2
        && rule_places good "TYPO-001" = [ (6, 7); (8, 9) ]
        && rule_count good "TYPO-001" = Some 2
        && good.strays = [] );
      ( "the reader reports an AT line before any finding",
        (parse_output "  AT\t0\t1\tinput.tex:1:1\nX-001\tinfo\t1\tm\n").strays
        <> [] );
      ( "the reader reports an AT line that cannot be read",
        (parse_output "X-001\tinfo\t1\tm\n  AT\tzero\t1\tinput.tex:1:1\n")
          .strays
        <> [] );
      (* A place inside the text. *)
      ( "a good place is accepted",
        place_problems ~text (place 6 7 "input.tex:2:4") = [] );
      ( "a place that ends after the text is refused",
        place_problems ~text (place 6 (String.length text + 1) "input.tex:2:4")
        <> [] );
      ( "a place without width is refused",
        place_problems ~text (place 6 6 "input.tex:2:4") <> [] );
      ( "a place printed with line 0 is refused",
        place_problems ~text (place 6 7 "input.tex:0:0") <> [] );
      ( "a place with a wrong column is refused",
        place_problems ~text (place 6 7 "input.tex:2:5") <> [] );
      (* Places and count. *)
      ( "two places for a count of two are accepted",
        List.concat_map count_problems good.findings = [] );
      ( "two places for a count of one are refused",
        List.concat_map count_problems
          (parse_output
             "X-001\tinfo\t1\tm\n\
             \  AT\t0\t1\tinput.tex:1:1\n\
             \  AT\t1\t2\tinput.tex:1:2\n")
            .findings
        <> [] );
      (* The default output under the option. *)
      ( "an output that differs by AT lines only is accepted",
        same_default_problems ~plain:(o plain_out) ~with_places:(o good_out)
        = [] );
      ( "a default line that differs under the option is refused",
        same_default_problems ~plain:(o plain_out)
          ~with_places:
            (o "TYPO-001\terror\t3\tquotes\nSTRUCT-005\tinfo\t1\tstructure\n")
        <> [] );
      ( "a missing default line under the option is refused",
        same_default_problems ~plain:(o plain_out)
          ~with_places:(o "TYPO-001\terror\t2\tquotes\n")
        <> [] );
      ( "an error output that differs is refused",
        same_default_problems ~plain:(o plain_out)
          ~with_places:{ (o good_out) with err = "" }
        <> [] );
      ( "an exit code that differs is refused",
        same_default_problems ~plain:(o plain_out)
          ~with_places:{ (o good_out) with code = 2 }
        <> [] );
      (* The blanking. *)
      ( "a count that drops from two to one holds",
        blanking_holds ~rule:"TYPO-001" ~before:2
          ~after:(parse_output "TYPO-001\terror\t1\tquotes\n") );
      ( "a finding that is gone after a count of one holds",
        blanking_holds ~rule:"TYPO-001" ~before:1
          ~after:(parse_output "STRUCT-005\tinfo\t1\tstructure\n") );
      ( "a count that does not drop is refused",
        not (blanking_holds ~rule:"TYPO-001" ~before:2 ~after:good) );
      ( "a count that drops by two is refused",
        not
          (blanking_holds ~rule:"TYPO-001" ~before:3
             ~after:(parse_output "TYPO-001\terror\t1\tquotes\n")) );
      ( "a finding that is gone after a count of two is refused",
        not
          (blanking_holds ~rule:"TYPO-001" ~before:2
             ~after:(parse_output "STRUCT-005\tinfo\t1\tstructure\n")) );
      ( "a finding that stays after a count of one is refused",
        not
          (blanking_holds ~rule:"TYPO-001" ~before:1
             ~after:(parse_output "TYPO-001\terror\t1\tquotes\n")) );
      (* The report and the floors. *)
      ( "a report with a row for every rule is accepted",
        report_problems ~names:[ "A"; "B"; "C" ] ~rows:[ "A"; "B"; "C" ]
          ~floor:3
        = [] );
      ( "a report with one rule missing is refused",
        report_problems ~names:[ "A"; "B"; "C" ] ~rows:[ "A"; "C" ] ~floor:3
        <> [] );
      ( "fewer rules than the floor are refused",
        report_problems ~names:[ "A"; "B" ] ~rows:[ "A"; "B" ] ~floor:3 <> [] );
      ( "a number at its floor is accepted",
        floor_problems ~floors:[ ("texts", 5) ] ~seen:[ ("texts", 5) ] = [] );
      ( "a number below its floor is refused",
        floor_problems ~floors:[ ("texts", 5) ] ~seen:[ ("texts", 4) ] <> [] );
      ( "a floor for a number that is not counted is refused",
        floor_problems ~floors:[ ("text", 5) ] ~seen:[ ("texts", 9) ] <> [] );
      (* The nine. *)
      ( "the nine that fire and print no place are accepted",
        nine_problems (census_of nine_fire) = [] );
      ( "one of the nine with a place is refused",
        nine_problems
          (census_of
             (("CJK-004", "CJK-004\twarning\t1\tm\n  AT\t0\t1\tinput.tex:1:1\n")
             :: nine_fire))
        <> [] );
      ( "one of the nine that never fires is refused",
        nine_problems (census_of (List.tl nine_fire)) <> [] );
      (* The list. *)
      ( "a list that is the library's list is accepted",
        list_problems listed_census
          ~names:[ "STRUCT-005"; "TYPO-001" ]
          ~shown:(fun n -> n = "TYPO-001")
          ~expected:[ "TYPO-001" ]
        = [] );
      ( "a rule that prints a place and is not expected to is refused",
        list_problems listed_census
          ~names:[ "STRUCT-005"; "TYPO-001" ]
          ~shown:(fun _ -> false)
          ~expected:[]
        <> [] );
      ( "an expected rule that the library does not show is refused",
        list_problems listed_census
          ~names:[ "STRUCT-005"; "TYPO-001" ]
          ~shown:(fun _ -> false)
          ~expected:[ "TYPO-001" ]
        <> [] );
      ( "a rule that the library shows and is not expected is refused",
        list_problems listed_census
          ~names:[ "STRUCT-005"; "TYPO-001" ]
          ~shown:(fun _ -> true)
          ~expected:[ "TYPO-001" ]
        <> [] );
      ( "an expected name that is not a rule is refused",
        list_problems listed_census
          ~names:[ "STRUCT-005"; "TYPO-001" ]
          ~shown:(fun n -> n = "TYPO-001" || n = "TYPO-999")
          ~expected:[ "TYPO-001"; "TYPO-999" ]
        <> [] );
      ( "one of the nine on the expected list is refused",
        list_problems (census_of nine_fire) ~names:nine
          ~shown:(fun n -> n = "CJK-004")
          ~expected:[ "CJK-004" ]
        <> [] );
      (* The verdict on a rule. *)
      ( "a rule whose blankings all hold passes",
        rule_problems fine ~filler:None = []
        && rule_problems fine ~filler:(Some ' ') = []
        && passing_filler fine = ' ' );
      ( "a rule that passes with the space does not pass when judged with x",
        rule_problems fine ~filler:(Some 'x') <> [] );
      ( "a rule that passes with the x only is given the x",
        let r =
          row_with ~own_places:2 ~examined:2 ~ok_space:1 ~ok_x:2 ~too_many:0
            ~outside:0
        in
        rule_problems r ~filler:None = [] && passing_filler r = 'x' );
      ( "a rule with one blanking that fails with both fillers does not pass",
        rule_problems
          (row_with ~own_places:2 ~examined:2 ~ok_space:1 ~ok_x:1 ~too_many:0
             ~outside:0)
          ~filler:None
        <> [] );
      ( "a rule with a place that was not blanked does not pass",
        rule_problems
          (row_with ~own_places:3 ~examined:2 ~ok_space:2 ~ok_x:2 ~too_many:0
             ~outside:0)
          ~filler:None
        <> [] );
      ( "a rule with no place on its own texts does not pass",
        rule_problems
          (row_with ~own_places:0 ~examined:0 ~ok_space:0 ~ok_x:0 ~too_many:0
             ~outside:0)
          ~filler:None
        <> [] );
      ( "a rule with more places than its count does not pass",
        rule_problems
          (row_with ~own_places:2 ~examined:2 ~ok_space:2 ~ok_x:2 ~too_many:1
             ~outside:0)
          ~filler:None
        <> [] );
      ( "a rule with a place outside the text does not pass",
        rule_problems
          (row_with ~own_places:2 ~examined:2 ~ok_space:2 ~ok_x:2 ~too_many:0
             ~outside:1)
          ~filler:None
        <> [] );
      ( "one of the nine does not pass",
        let c = new_census () in
        let r = row_of c "CJK-004" in
        r.texts <- 1;
        r.own_fired <- 1;
        r.own_places <- 1;
        r.examined <- 1;
        r.tried.(0) <- 1;
        r.ok.(0) <- 1;
        rule_problems r ~filler:None <> [] );
      (* The blanking of a text. *)
      ( "blanking keeps line ends and the length",
        blank "a\r\nb c" (0, 6) 'x' = "x\r\nxxx"
        && blank "abc" (1, 2) ' ' = "a c" );
      ( "the output without its AT lines is the plain output",
        without_places good_out = plain_out );
    ]
  in
  List.filter_map (fun (name, ok) -> if ok then None else Some name) checks

(* ── Main ──────────────────────────────────────────────────────────── *)

let env_or (name : string) (default : string) : string =
  match Sys.getenv_opt name with Some v when v <> "" -> v | _ -> default

let absolute (p : string) : string =
  if Filename.is_relative p then Filename.concat (Sys.getcwd ()) p else p

let () =
  let started = Unix.gettimeofday () in
  let tag = "[places-census]" in
  let stop (lines : string list) =
    List.iter (fun l -> Printf.eprintf "%s FAIL: %s\n" tag l) lines;
    Printf.eprintf "%s %d failure(s)\n%!" tag (List.length lines);
    exit 1
  in
  (* 1. The checks are tried on made-up data. *)
  (match self_test () with
  | [] -> ()
  | bad -> stop (List.map (fun n -> "self-test: " ^ n) bad));
  let mode = env_or "PLACES_CENSUS_MODE" "check" in
  if not (List.mem mode [ "check"; "discover"; "lists" ]) then
    stop [ "PLACES_CENSUS_MODE must be check, discover or lists, not " ^ mode ];
  let discover = mode = "discover" in
  let expected =
    read_expected (env_or "PLACES_CENSUS_EXPECTED" "places_expected.txt")
  in
  let known = known_rules () in
  let shown = Validators_common.places_shown in
  let expected_names = List.map fst expected.shown in
  let rule_floor =
    match List.assoc_opt "rules" expected.floors with Some n -> n | None -> 0
  in
  (* The mode that starts no program: the two lists and the number of rules. *)
  (if mode = "lists" then
     let listed_floor =
       match List.assoc_opt "rules-shown" expected.floors with
       | Some n -> n
       | None -> 0
     in
     match
       report_problems ~names:known.all ~rows:known.all ~floor:rule_floor
       @ (if List.mem_assoc "rules" expected.floors then []
          else [ "places_expected.txt has no floor for the number of rules" ])
       @ floor_problems
           ~floors:[ ("rules-shown", listed_floor) ]
           ~seen:[ ("rules-shown", List.length expected_names) ]
       @ list_problems (new_census ()) ~names:known.all ~shown
           ~expected:expected_names
     with
     | [] ->
         Printf.printf
           "%s PASS (lists only, no program started): rules %d, rules on the \
            list %d\n\
            %!"
           tag (List.length known.all)
           (List.length expected_names);
         exit 0
     | bad -> stop bad);
  let cli =
    absolute
      (env_or "PLACES_CENSUS_CLI"
         (Filename.concat
            (Filename.dirname Sys.executable_name)
            "../src/validators_cli.exe"))
  in
  let at_once =
    match int_of_string_opt (env_or "PLACES_CENSUS_JOBS" "2") with
    | Some n when n >= 1 && n <= 64 -> n
    | _ -> stop [ "PLACES_CENSUS_JOBS must be a number from 1 to 64" ]
  in
  let report_file =
    Option.map absolute (Sys.getenv_opt "PLACES_CENSUS_REPORT")
  in
  let details_file =
    Option.map absolute (Sys.getenv_opt "PLACES_CENSUS_DETAILS")
  in
  if not (Sys.file_exists cli) then stop [ "the program is not there: " ^ cli ];
  let inputs =
    read_inputs (env_or "PLACES_CENSUS_INPUTS" "places_inputs.txt")
  in
  (* 2. Every text is run, and every place of its own rule is blanked. *)
  let fillers (rule : string) : char list =
    if discover then [ ' '; 'x' ]
    else
      match List.assoc_opt rule expected.shown with
      | Some f -> [ f ]
      | None -> []
  in
  let here = Sys.getcwd () in
  let scratch = Filename.temp_dir "places_census_" "" in
  let details = Buffer.create 65536 in
  let c, t =
    Fun.protect
      ~finally:(fun () ->
        Unix.chdir here;
        remove_tree scratch)
      (fun () -> run_census ~cli ~scratch ~at_once ~inputs ~fillers ~details)
  in
  (* 3. The report: one row per rule. *)
  List.iter (fun n -> ignore (row_of c n)) known.all;
  let rows =
    List.sort
      (fun (a : row) (b : row) -> compare a.name b.name)
      (List.of_seq (Hashtbl.to_seq_values c.rows))
  in
  let filler_for (r : row) : char option =
    if discover then None else List.assoc_opt r.name expected.shown
  in
  let lines =
    List.map
      (fun (r : row) ->
        report_line known r ~filler:(filler_for r)
          ~unlisted:
            ((not discover) && not (List.mem_assoc r.name expected.shown)))
      rows
  in
  let passing =
    List.filter
      (fun (r : row) ->
        (not
           (Names.mem r.name known.log
           && (not (Names.mem r.name known.default))
           && not (Names.mem r.name known.pilot)))
        && rule_problems r ~filler:(filler_for r) = [])
      rows
  in
  (match report_file with
  | Some f -> write_file f (String.concat "\n" (report_header :: lines) ^ "\n")
  | None -> ());
  (match details_file with
  | Some f ->
      write_file f
        ("rule\trun\torigin\tstart\tstop\tbytes\tfiller\tcount before\tcount \
          after\tblanking\tother places\ttext\n"
        ^ Buffer.contents details)
  | None -> ());
  let seen =
    [
      ("rules", List.length known.all);
      ("texts", t.t_texts);
      ("findings", t.t_findings);
      ("rules-fired", t.t_fired);
      ("places", t.t_places);
      ("blanked", t.t_blanked);
      ("comparisons", t.t_comparisons);
      ("rules-shown", List.length passing);
    ]
  in
  (* 4. What makes the run fail, in both modes. *)
  let always =
    List.rev c.faults
    @ report_problems ~names:known.all
        ~rows:(List.map (fun (r : row) -> r.name) rows)
        ~floor:rule_floor
    @ (if List.mem_assoc "rules" expected.floors then []
       else [ "places_expected.txt has no floor for the number of rules" ])
    @ List.filter_map
        (fun (r : row) ->
          if Names.mem r.name (Names.of_list known.all) then None
          else Some (r.name ^ " has a finding and is not a rule of the library"))
        rows
    @
    if t.t_log_findings = 0 then
      [ "no run with a log beside the text gave a finding from the log" ]
    else []
  in
  (* 5. What makes the test fail. *)
  let in_check =
    if discover then []
    else
      floor_problems ~floors:expected.floors ~seen
      @ list_problems c ~names:known.all ~shown ~expected:expected_names
      @ nine_problems c
      @ List.concat_map
          (fun (name, filler) ->
            List.map
              (fun s ->
                Printf.sprintf "%s is expected to show a place: %s%s" name s
                  (match (row_of c name).notes with
                  | [] -> ""
                  | notes -> " (" ^ String.concat " | " notes ^ ")"))
              (rule_problems (row_of c name) ~filler:(Some filler)))
          expected.shown
  in
  let elapsed = Unix.gettimeofday () -. started in
  let summary =
    String.concat ", "
      (List.map (fun (name, n) -> Printf.sprintf "%s %d" name n) seen)
  in
  match always @ in_check with
  | [] ->
      if discover then (
        Printf.printf "%s discover: %s\n" tag summary;
        Printf.printf
          "%s places outside their text or with a wrong line or column: %d\n"
          tag
          (List.fold_left (fun acc (r : row) -> acc + r.outside) 0 rows);
        List.iter
          (fun (r : row) ->
            Printf.printf "place\t%s\t%s\n" r.name
              (string_of_filler (passing_filler r)))
          passing)
      else Printf.printf "%s PASS: %s\n" tag summary;
      Printf.printf "%s %d runs of the program, about %.0f seconds\n%!" tag
        t.t_runs elapsed
  | bad ->
      Printf.eprintf "%s seen: %s\n" tag summary;
      stop bad
