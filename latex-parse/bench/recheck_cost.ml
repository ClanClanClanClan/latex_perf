(* recheck_cost: what one check of a document costs after one edit.

   Today nothing re-checks only the part of a document that changed, so the cost
   of a check after an edit is the cost of a whole check. This program measures
   that cost on given files, for eight kinds of edit, in three ways:

   "sequence": the library calls that [validators_cli --compile-check] makes
   between reading the file and printing its answer, in the same order, inside
   this running program. Three things the command line does there are left out.
   It scans the document's files once more to write the line that says why an
   answer is not proved ([Strict_boundary.scan]); that scan cannot change the
   answer. It hands a neighbouring .aux file to the check when there is one;
   this program never looks at it. It lists the labels that are defined twice,
   to print them. One more difference: the edited text is in memory, and the
   list of the project's files is read from the file on disk, which is not
   edited. The made-up files include no other file, so for them this makes no
   difference. In a file that includes others, an edit can change what is
   included, and this program does not see it.

   "deciding": the rules that decide "will not compile", alone
   ([Validators.run_compile_blocking]).

   "all_rules": the set-up the command line does, then every default rule
   ([Validators.run_all]). "deciding" has no set-up, so the two are not like for
   like.

   With [--cli PATH] it also starts the command-line program as a separate
   process, and checks that its answer equals the answer of "sequence".

   Two kinds of figure come out. Counts (bytes, rules, words of memory
   allocated) do not depend on how busy the machine is: the output gives the
   smallest and the largest count over the repetitions, so a reader can see
   whether they are stable. Counts of words do depend on the compiler, on the
   versions of the libraries and on the name under which a file is given
   (strings made from that name are counted), so counts are to be compared
   within one run. Times depend on how busy the machine is: a time is only fit
   for the record when it comes from an idle machine of the automatic checks,
   never from a laptop. The output carries the name given after [--machine]; the
   program does not check it.

   Every repetition gets its own copy of the text, made before the clock starts,
   and a line that differs per repetition. Several parts of the checker keep the
   result of an earlier call on the same text; without this, all repetitions but
   the first would measure that memory and not the check.

   Usage: recheck_cost --machine NAME --reps N --out FILE.json [--cli PATH]
   [--book DIR] [--no-times] FILE.tex... *)

module L = Latex_parse_lib

let read_file p =
  let ic = open_in_bin p in
  Fun.protect
    ~finally:(fun () -> close_in_noerr ic)
    (fun () -> really_input_string ic (in_channel_length ic))

let write_file p s =
  let oc = open_out_bin p in
  output_string oc s;
  close_out oc

let median (a : float array) : float =
  let a = Array.copy a in
  Array.sort compare a;
  let n = Array.length a in
  if n = 0 then 0.0
  else if n mod 2 = 1 then a.(n / 2)
  else (a.((n / 2) - 1) +. a.(n / 2)) /. 2.0

let words_allocated () : float =
  Gc.allocated_bytes () /. float_of_int (Sys.word_size / 8)

(* ── The edits ───────────────────────────────────────────────────── *)

let index_from (s : string) (sub : string) (from : int) : int option =
  let n = String.length s and m = String.length sub in
  let rec go i =
    if i + m > n then None
    else if String.sub s i m = sub then Some i
    else go (i + 1)
  in
  go (max 0 from)

let is_lower c = c >= 'a' && c <= 'z'
let is_letter c = is_lower c || (c >= 'A' && c <= 'Z')

(* A place between two lower-case letters, at or after [from]: the start of a
   later line that begins with a letter, is long, and is not a line of a
   verbatim block of the made-up book; then some characters in. Most often this
   is inside a word of running text. It can also fall inside the name of a
   command, a formula or a label, and then the typed letter breaks that name.
   When no such line or no such pair is found, the place is the middle of the
   text or the start of that line. *)
let prose_place (s : string) (from : int) : int =
  let n = String.length s in
  let rec line_start i =
    if i >= n - 60 then max 1 (n / 2)
    else if s.[i] = '\n' then
      let j = i + 1 in
      let e = try String.index_from s j '\n' with Not_found -> n in
      if
        j < n
        && is_letter s.[j]
        && e - j > 40
        && not (e - j > 5 && String.sub s j 5 = "step ")
      then j
      else line_start (i + 1)
    else line_start (i + 1)
  in
  let j = line_start (max 0 (min from (n - 1))) in
  let rec inside k =
    if k >= n - 1 then j
    else if is_lower s.[k] && is_lower s.[k - 1] then k
    else inside (k + 1)
  in
  inside (min (n - 1) (j + 20))

type edit = { kind : string; where : [ `Start | `Middle | `End ]; ins : string }

let edits : edit list =
  [
    { kind = "letter-near-start"; where = `Start; ins = "q" };
    { kind = "letter-in-middle"; where = `Middle; ins = "q" };
    { kind = "letter-near-end"; where = `End; ins = "q" };
    { kind = "blank-line-in-middle"; where = `Middle; ins = "\n\n" };
    { kind = "dollar-in-middle"; where = `Middle; ins = "$" };
    { kind = "percent-in-middle"; where = `Middle; ins = "%" };
    { kind = "open-brace-in-middle"; where = `Middle; ins = "{" };
    {
      kind = "verbatim-begin-in-middle";
      where = `Middle;
      ins = "\\begin{verbatim}";
    };
  ]

let place (s : string) (e : edit) : int =
  let n = String.length s in
  match e.where with
  | `Start ->
      let b =
        match index_from s "\\begin{document}" 0 with Some i -> i | None -> 0
      in
      prose_place s (b + 200)
  | `Middle -> prose_place s (n / 2)
  | `End ->
      (* 3,000 characters before the end, but never before the last quarter of a
         small file. *)
      prose_place s (max (n - 3000) (n * 3 / 4))

(* The text after the edit, as a new string. [rep] adds a comment line after the
   first line that differs for each repetition. *)
let edited (s : string) (pos : int) (ins : string) ~(rep : int) : string =
  let n = String.length s in
  let nl = try String.index s '\n' + 1 with Not_found -> 0 in
  let b = Buffer.create (n + 64) in
  Buffer.add_string b (String.sub s 0 nl);
  Buffer.add_string b (Printf.sprintf "%%r%d\n" rep);
  if pos >= nl then (
    Buffer.add_string b (String.sub s nl (pos - nl));
    Buffer.add_string b ins;
    Buffer.add_string b (String.sub s pos (n - pos)))
  else Buffer.add_string b (String.sub s nl (n - nl));
  Buffer.contents b

(* ── The three operations ────────────────────────────────────────── *)

(* The parts of "sequence", measured one by one when [recording] is on: the name
   of the part, the words it allocated, and its time in milliseconds. *)
let recording = ref false
let stage_log : (string * float * float) list ref = ref []

let stage (name : string) (f : unit -> 'a) : 'a =
  if not !recording then f ()
  else
    let w0 = words_allocated () in
    let t0 = Unix.gettimeofday () in
    let r = f () in
    let ms = (Unix.gettimeofday () -. t0) *. 1000.0 in
    stage_log := (name, words_allocated () -. w0, ms) :: !stage_log;
    r

(* A copy of [setup_command_spans] in validators_cli.ml. It lives there, in a
   program and not in the library, so it cannot be called from here. *)
let setup_command_spans src =
  let module T = L.Tokenizer_lite in
  let toks = T.tokenize src in
  let n = String.length src in
  let cmd_spans =
    List.fold_left
      (fun acc (t : T.tok) ->
        match t.kind with
        | T.Command ->
            let i' = t.s + 1 in
            let k = ref i' in
            while
              !k < n
              &&
              let ch = String.unsafe_get src !k in
              (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z')
            do
              incr k
            done;
            if !k > i' then
              ({
                 L.Validators_context.name = String.sub src i' (!k - i');
                 s = t.s;
                 e = t.e;
               }
                : L.Validators_context.post_command)
              :: acc
            else acc
        | _ -> acc)
      [] toks
    |> List.rev
  in
  L.Validators_context.set_post_commands cmd_spans

let cleanup () =
  L.Validators_context.clear ();
  L.File_context.clear_file_context ();
  L.Build_artifact_state.clear ();
  L.User_macro_context.clear ();
  L.Language_profile.Context.clear ()

(* The set-up the command line does before any check ([setup_all] there). *)
let setup_all ~path ~src =
  let base_dir = Filename.dirname path in
  stage "files named in the text" (fun () ->
      let fc =
        L.File_analyzer.analyze_files ~base_dir ~tex_path:path ~source:src ()
      in
      L.File_context.set_file_context fc);
  stage "list of commands" (fun () -> setup_command_spans src);
  stage "log of the last compile" (fun () ->
      let bp = L.Build_profile.create ~tex_path:path ~base_dir in
      let bp = L.Build_profile.load_log bp in
      match L.Build_artifact_state.from_profile bp with
      | Some state -> L.Build_artifact_state.set state
      | None -> ());
  stage "table of the author's own commands" (fun () ->
      L.User_macro_context.set (L.User_macro_registry.create src))

type answer = Ready | Not_ready | No_project

let answer_to_string = function
  | Ready -> "READY"
  | Not_ready -> "NOT-READY"
  | No_project -> "NO-PROJECT"

(* The calls of [run_compile_check] in validators_cli.ml, without printing and
   without the three things named at the top of this file. "Sorting" below is
   the tool's own sorting of a document into inside or outside the part of LaTeX
   it supports. It is not the document's [\documentclass]. When the tool cannot
   open the project this program answers NO-PROJECT; what the command line
   answers then has not been compared. *)
let sequence ~path ~src : answer =
  stage "sorting the document" (fun () ->
      let tier, _ = L.Language_profile.classify_source src in
      L.Language_profile.Context.set tier);
  Fun.protect ~finally:cleanup (fun () ->
      setup_all ~path ~src;
      let profile =
        L.Build_profile.create ~tex_path:path ~base_dir:(Filename.dirname path)
      in
      match
        stage "files of the project" (fun () -> L.Project_model.of_root path)
      with
      | Error _ -> No_project
      | Ok proj -> (
          let result =
            stage "the compile check itself" (fun () ->
                L.Compile_contract.check_ready_to_compile ~fast:true ~source:src
                  proj profile)
          in
          stage "sorting the document, second time" (fun () ->
              ignore
                (L.Language_profile.classify_source
                   (L.Compile_contract.classification_view ~source:src ())));
          let closure =
            stage "joining the included files" (fun () ->
                L.Compile_contract.read_closure_source proj ~root_src:src)
          in
          let r =
            stage "link to the proved model" (fun () ->
                let p, pf, order =
                  L.Compile_evidence.extract_of_project ~breaker_probe:closure
                    ~source:src proj
                in
                L.Compile_evidence.report p pf order)
          in
          match (result, L.Compile_evidence.compile_premises_hold r) with
          | L.Compile_contract.Ready, true -> Ready
          | _ -> Not_ready))

let deciding ~path:_ ~src : unit =
  ignore (L.Validators.run_compile_blocking src)

let all_rules ~path ~src : unit =
  let tier, _ = L.Language_profile.classify_source src in
  L.Language_profile.Context.set tier;
  Fun.protect ~finally:cleanup (fun () ->
      setup_all ~path ~src;
      ignore (L.Validators.run_all src))

(* ── Measuring ───────────────────────────────────────────────────── *)

type measure = { ms : float; words_min : float; words_max : float }

(* Run [f] once per repetition on texts made beforehand. [first_rep] keeps the
   per-repetition line different across the three operations too. *)
let measure ~reps ~first_rep (mk : int -> string) (f : string -> unit) : measure
    =
  let inputs = Array.init reps (fun k -> mk (first_rep + k)) in
  f (mk (first_rep + reps));
  let ms = Array.make reps 0.0 and w = Array.make reps 0.0 in
  for k = 0 to reps - 1 do
    let w0 = words_allocated () in
    let t0 = Unix.gettimeofday () in
    f inputs.(k);
    ms.(k) <- (Unix.gettimeofday () -. t0) *. 1000.0;
    w.(k) <- words_allocated () -. w0
  done;
  {
    ms = median ms;
    words_min = Array.fold_left min infinity w;
    words_max = Array.fold_left max neg_infinity w;
  }

(* With [--no-times] the output holds counts only. That is the form to keep from
   a laptop. *)
let with_times = ref true

let json_of_measure (m : measure) : Yojson.Safe.t =
  `Assoc
    ((if !with_times then
        [ ("ms_median", `Float (Float.round (m.ms *. 1000.0) /. 1000.0)) ]
      else [])
    @ [
        ("words_min", `Intlit (Printf.sprintf "%.0f" m.words_min));
        ("words_max", `Intlit (Printf.sprintf "%.0f" m.words_max));
      ])

(* Start the command-line program on [file]; return its exit code and the time
   it took. *)
let run_cli ~cli ~flag (file : string) : int * float =
  let null = Unix.openfile "/dev/null" [ Unix.O_RDWR ] 0 in
  let t0 = Unix.gettimeofday () in
  let args =
    match flag with Some f -> [| cli; f; file |] | None -> [| cli; file |]
  in
  let pid = Unix.create_process cli args null null null in
  let _, status = Unix.waitpid [] pid in
  let ms = (Unix.gettimeofday () -. t0) *. 1000.0 in
  Unix.close null;
  ((match status with Unix.WEXITED c -> c | _ -> 255), ms)

(* One "sequence" with its parts recorded. *)
let parts_of ~path ~src : Yojson.Safe.t list =
  stage_log := [];
  recording := true;
  ignore (sequence ~path ~src);
  recording := false;
  List.rev_map
    (fun (name, words, ms) ->
      `Assoc
        ([
           ("part", `String name);
           ("words", `Intlit (Printf.sprintf "%.0f" words));
         ]
        @
        if !with_times then
          [ ("ms", `Float (Float.round (ms *. 1000.0) /. 1000.0)) ]
        else []))
    !stage_log

let measure_file ~reps ~cli ~tmp (path : string) : Yojson.Safe.t =
  let src = read_file path in
  let n = String.length src in
  let tier, _ = L.Language_profile.classify_source src in
  let default_rules =
    let _, _, per_rule = L.Validators.run_all_with_timings src in
    List.length per_rule
  in
  let deciding_rules =
    List.length
      (List.filter
         (fun (r : L.Validators.rule) -> L.Validators.is_compile_blocking r.id)
         (L.Validators.get_rules ()))
  in
  let base_answer = sequence ~path ~src in
  let rep_base = ref 1000 in
  let one (e : edit) : Yojson.Safe.t =
    let pos = place src e in
    let mk rep = edited src pos e.ins ~rep in
    let next () =
      let r = !rep_base in
      rep_base := r + reps + 1;
      r
    in
    let ans = sequence ~path ~src:(mk 0) in
    let m_seq =
      measure ~reps ~first_rep:(next ()) mk (fun s ->
          ignore (sequence ~path ~src:s))
    in
    let m_dec =
      measure ~reps ~first_rep:(next ()) mk (fun s -> deciding ~path ~src:s)
    in
    let m_all =
      measure ~reps ~first_rep:(next ()) mk (fun s -> all_rules ~path ~src:s)
    in
    let cli_fields =
      match cli with
      | None -> []
      | Some cli ->
          let file = Filename.concat tmp (Filename.basename path) in
          write_file file (mk 0);
          let cli_reps = if !with_times then reps else 1 in
          let codes_and_ms =
            Array.init cli_reps (fun _ ->
                run_cli ~cli ~flag:(Some "--compile-check") file)
          in
          let code = fst codes_and_ms.(0) in
          let cli_answer =
            match code with 0 -> "READY" | 1 -> "NOT-READY" | _ -> "OTHER"
          in
          [
            ("cli_answer", `String cli_answer);
            ("answers_agree", `Bool (cli_answer = answer_to_string ans));
          ]
          @
          if !with_times then
            let all_ms =
              Array.init reps (fun _ -> snd (run_cli ~cli ~flag:None file))
            in
            [
              ( "cli_compile_check_ms_median",
                `Float (Float.round (median (Array.map snd codes_and_ms))) );
              ("cli_all_rules_ms_median", `Float (Float.round (median all_ms)));
            ]
          else []
    in
    `Assoc
      ([
         ("kind", `String e.kind);
         ("position", `Int pos);
         ("bytes_inserted", `Int (String.length e.ins));
         ("answer", `String (answer_to_string ans));
         ("sequence", json_of_measure m_seq);
         ("deciding", json_of_measure m_dec);
         ("all_rules", json_of_measure m_all);
       ]
      @ cli_fields)
  in
  let per_edit = List.map one edits in
  (* The parts of one "sequence", on the text with one letter typed in the
     middle. *)
  let stages =
    let e = List.nth edits 1 in
    parts_of ~path ~src:(edited src (place src e) e.ins ~rep:(!rep_base + 1))
  in
  `Assoc
    [
      ("file", `String (Filename.basename path));
      ("bytes", `Int n);
      ("sorted_as", `String (L.Language_profile.tier_to_string tier));
      ("answer_before_any_edit", `String (answer_to_string base_answer));
      ("deciding_rules", `Int deciding_rules);
      ("default_rules_run", `Int default_rules);
      ("bytes_handed_to_deciding_rules_computed", `Int (deciding_rules * n));
      ("parts_of_one_sequence", `List stages);
      ("edits", `List per_edit);
    ]

(* A book in several files: how much of it does a check read? The rules that
   decide are given the text of the main file only (see
   [Compile_contract.check_ready_to_compile]); the files it includes are joined
   for a second group of checks, and that join is what is counted here. *)
let measure_book ~reps (dir : string) : Yojson.Safe.t =
  let root = Filename.concat dir "main.tex" in
  let src = read_file root in
  let files =
    Sys.readdir dir
    |> Array.to_list
    |> List.filter (fun f -> Filename.check_suffix f ".tex")
    |> List.sort compare
  in
  let total =
    List.fold_left
      (fun acc f -> acc + String.length (read_file (Filename.concat dir f)))
      0 files
  in
  let in_model, closure_bytes, closure_count =
    match L.Project_model.of_root root with
    | Error _ -> (0, 0, 0)
    | Ok proj ->
        ( List.length proj.L.Project_model.files,
          String.length
            (L.Compile_contract.read_closure_source proj ~root_src:src),
          List.length (L.Compile_contract.closure_files proj ~root_src:src) )
  in
  let mk rep = edited src (String.length src) "" ~rep in
  let ans = sequence ~path:root ~src in
  let m =
    measure ~reps ~first_rep:5000 mk (fun s ->
        ignore (sequence ~path:root ~src:s))
  in
  `Assoc
    [
      ("files_in_the_book", `Int (List.length files));
      ("bytes_in_the_book", `Int total);
      ("bytes_of_the_main_file", `Int (String.length src));
      ("files_the_project_model_lists", `Int in_model);
      ( "files_joined_for_the_checks_that_read_included_files",
        `Int closure_count );
      ("bytes_joined_for_those_checks", `Int closure_bytes);
      ("answer", `String (answer_to_string ans));
      ("sequence", json_of_measure m);
      ("parts_of_one_sequence", `List (parts_of ~path:root ~src:(mk 4999)));
    ]

let () =
  let machine = ref "" and reps = ref 5 and out = ref "" in
  let cli = ref None and book = ref None and files = ref [] in
  let rec parse = function
    | "--machine" :: v :: rest ->
        machine := v;
        parse rest
    | "--reps" :: v :: rest ->
        reps := int_of_string v;
        parse rest
    | "--out" :: v :: rest ->
        out := v;
        parse rest
    | "--cli" :: v :: rest ->
        cli := Some v;
        parse rest
    | "--no-times" :: rest ->
        with_times := false;
        parse rest
    | "--book" :: v :: rest ->
        book := Some v;
        parse rest
    | f :: rest ->
        files := f :: !files;
        parse rest
    | [] -> ()
  in
  parse (List.tl (Array.to_list Sys.argv));
  let files = List.rev !files in
  if !machine = "" || !out = "" || (files = [] && !book = None) || !reps < 1
  then (
    prerr_endline
      "usage: recheck_cost --machine NAME --reps N --out FILE.json [--cli \
       PATH] [--book DIR] [--no-times] FILE.tex...";
    exit 2);
  let tmp = Filename.concat (Filename.dirname !out) "recheck_cost_tmp" in
  if !cli <> None && not (Sys.file_exists tmp) then Sys.mkdir tmp 0o755;
  let per_file = List.map (measure_file ~reps:!reps ~cli:!cli ~tmp) files in
  let book_fields =
    match !book with
    | None -> []
    | Some dir -> [ ("book", measure_book ~reps:!reps dir) ]
  in
  let doc : Yojson.Safe.t =
    `Assoc
      ([
         ( "what",
           `String
             "Cost of one whole check after one edit. Counts do not depend on \
              how busy the machine is. Counts of words depend on the compiler, \
              on the versions of the libraries and on the name under which a \
              file is given. Times are for the record only when the machine is \
              an idle machine of the automatic checks." );
         ("machine", `String !machine);
         ("ocaml", `String Sys.ocaml_version);
         ("word_size_bits", `Int Sys.word_size);
         ("repetitions", `Int !reps);
         ("times_included", `Bool !with_times);
         ("files_measured", `Int (List.length per_file));
         ("files", `List per_file);
       ]
      @ book_fields)
  in
  write_file !out (Yojson.Safe.pretty_to_string doc ^ "\n");
  Printf.printf
    "[recheck-cost] %d file(s) measured, %d kind(s) of edit, %d repetition(s); \
     written to %s\n"
    (List.length per_file) (List.length edits) !reps !out
