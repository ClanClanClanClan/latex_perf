(* Known faults of the per-paragraph re-check.

   [Validators.run_all_incremental] and [Validators.run_all_scheduled] re-check
   a document paragraph by paragraph. Only tests call them. This test gives
   small documents to those functions and to the whole-document check, and
   compares the two answers.

   An answer here is the sorted list of rule names that report an error among
   the rules that decide "will not compile". The whole-document answer comes
   from [Validators.run_compile_blocking]. It never comes from
   [Validators.run_all], which keeps the result of an earlier call on the same
   text.

   Each document below records both answers as they are today. The test passes
   while today's answers are unchanged. It fails when an answer moves, in either
   direction, so a repair of the per-paragraph functions must update this file
   in the same change. It also fails when no recorded difference is left: at
   that point it must become a plain equality test.

   The per-paragraph functions keep their state in values that live as long as
   the program, and offer no way to reset them. Each document therefore runs in
   a fresh copy of this program, started with [--case N]. *)

open Latex_parse_lib

type fn = Incremental | Scheduled

type case = {
  name : string;
  shows : string;
  fn : fn;
  steps : string list;
      (* The texts handed to the per-paragraph function, one call each, in
         order. The last one is the document that both answers are about. *)
  per_paragraph : string list;
  whole : string list;
}

(* A first paragraph must keep at least 64 characters, or the next paragraph is
   joined onto it. Since a paragraph also loses its last character, the first
   paragraphs below are at least 65 characters long. *)
let x64 = String.make 64 'x'

let cases : case list =
  [
    {
      name = "dropped-paragraph";
      shows =
        "a one-character paragraph is dropped, so its closing brace is never \
         checked";
      fn = Incremental;
      steps = [ "}\n\nb" ];
      per_paragraph = [];
      whole = [ "DELIM-001"; "DELIM-002" ];
    };
    {
      name = "edit-not-seen";
      shows =
        "the last character of a paragraph is left out, so an edit there is \
         not seen";
      fn = Incremental;
      steps = [ x64 ^ ".\n\ny"; x64 ^ "}\n\ny" ];
      per_paragraph = [];
      whole = [ "DELIM-001"; "DELIM-002" ];
    };
    {
      name = "formula-across-blank-line";
      shows =
        "a dollar sign typed in one paragraph changes how the next paragraph \
         reads";
      fn = Incremental;
      steps =
        [
          x64 ^ " .a\n\nb$ and $\\left( x$ z";
          x64 ^ " $a\n\nb$ and $\\left( x$ z";
        ];
      per_paragraph = [];
      whole = [ "DELIM-003" ];
    };
    {
      name = "verbatim-across-blank-line";
      shows =
        "a paragraph that starts inside a verbatim block is read as normal text";
      fn = Incremental;
      steps = [ x64 ^ "\\begin{verbatim} a\n\n50% \\end{verbatim} }" ];
      per_paragraph = [];
      whole = [ "DELIM-001"; "DELIM-002" ];
    };
    {
      name = "byte-order-mark-in-second-paragraph";
      shows =
        "a rule that asks where in the document something is gets the place in \
         the paragraph";
      fn = Incremental;
      steps = [ x64 ^ ".\n\n\xEF\xBB\xBFtext" ];
      per_paragraph = [];
      whole = [ "ENC-002" ];
    };
    {
      name = "reader-errors";
      shows =
        "the two rules that pass on the errors found while the text is read \
         never report anything, because nothing gives them the result of that \
         reading";
      fn = Incremental;
      steps = [ x64 ^ " \\begin{itemize} \\item a \\end{enumerate}" ];
      per_paragraph = [];
      whole = [ "PRT-001" ];
    };
    {
      name = "second-call-of-the-scheduled-variant";
      shows =
        "the scheduled variant answers correctly once; a second call on the \
         same text returns nothing";
      fn = Scheduled;
      steps =
        (let t = x64 ^ " } .\n\n" ^ x64 ^ " ok ." in
         [ t; t ]);
      per_paragraph = [];
      whole = [ "DELIM-001"; "DELIM-002" ];
    };
    {
      name = "short-paragraphs-glued";
      shows =
        "short paragraphs are joined with nothing between them after the first \
         lost its last character";
      fn = Incremental;
      steps = [ "a{\n\n}b" ];
      per_paragraph = [ "DELIM-001"; "DELIM-002" ];
      whole = [];
    };
    {
      name = "group-across-blank-line";
      shows =
        "a group that is opened in one paragraph and closed in the next is \
         reported as two errors (a false alarm, the safe direction)";
      fn = Incremental;
      steps = [ x64 ^ " { a .\n\nb } ." ];
      per_paragraph = [ "DELIM-001"; "DELIM-002" ];
      whole = [];
    };
  ]

(* The answer carried by a list of findings. *)
let answer (rs : Validators.result list) : string list =
  rs
  |> List.filter (fun (r : Validators.result) ->
         r.severity = Validators.Error && Validators.is_compile_blocking r.id)
  |> List.map (fun (r : Validators.result) -> r.id)
  |> List.sort_uniq compare

let per_paragraph_answer (c : case) : string list =
  let call ?prev_src src =
    match c.fn with
    | Incremental -> Validators.run_all_incremental ?prev_src src
    | Scheduled -> Validators.run_all_scheduled ?prev_src src
  in
  let rec go prev last = function
    | [] -> last
    | src :: rest -> go (Some src) (call ?prev_src:prev src) rest
  in
  answer (go None [] c.steps)

let whole_answer (c : case) : string list =
  match List.rev c.steps with
  | [] -> []
  | doc :: _ -> answer (Validators.run_compile_blocking doc)

let show (ids : string list) : string = "[" ^ String.concat "," ids ^ "]"

(* Child mode: run one document in this fresh process and print both answers on
   one line. *)
let run_child (i : int) : unit =
  match List.nth_opt cases i with
  | None ->
      prerr_endline "no such case";
      exit 2
  | Some c ->
      let a = per_paragraph_answer c in
      let b = whole_answer c in
      Printf.printf "%s|%s\n%!" (String.concat "," a) (String.concat "," b)

let split_ids (s : string) : string list =
  if s = "" then [] else String.split_on_char ',' s

(* Start a fresh copy of this program for document [i] and read its line. *)
let observe (i : int) : (string list * string list, string) result =
  let exe = Sys.executable_name in
  let ic = Unix.open_process_args_in exe [| exe; "--case"; string_of_int i |] in
  let line = try Some (input_line ic) with End_of_file -> None in
  match (Unix.close_process_in ic, line) with
  | Unix.WEXITED 0, Some l -> (
      match String.split_on_char '|' l with
      | [ a; b ] -> Ok (split_ids a, split_ids b)
      | _ -> Error ("unreadable line: " ^ l))
  | _, _ -> Error "the child process failed"

(* True when what was observed equals what is recorded. *)
let agrees ~(recorded : string list * string list)
    ~(observed : string list * string list) : bool =
  recorded = observed

let () =
  match Array.to_list Sys.argv with
  | [ _; "--case"; i ] -> run_child (int_of_string i)
  | [ _; "--observe" ] ->
      (* Print today's answers, for recording them above. Compares nothing. *)
      List.iteri
        (fun i (c : case) ->
          match observe i with
          | Ok (a, b) ->
              Printf.printf "%-40s per_paragraph=%s whole=%s\n" c.name (show a)
                (show b)
          | Error e -> Printf.printf "%-40s ERROR %s\n" c.name e)
        cases
  | _ ->
      let fails = ref 0 in
      let compared = ref 0 in
      let differing = ref 0 in
      let blind = ref 0 in
      List.iteri
        (fun i (c : case) ->
          let recorded = (c.per_paragraph, c.whole) in
          match observe i with
          | Error e ->
              incr fails;
              Printf.eprintf "FAIL %s: %s\n%!" c.name e
          | Ok observed ->
              incr compared;
              if c.per_paragraph <> c.whole then incr differing;
              if not (agrees ~recorded ~observed) then (
                incr fails;
                Printf.eprintf
                  "FAIL %s (%s)\n\
                  \  recorded: per-paragraph %s, whole document %s\n\
                  \  observed: per-paragraph %s, whole document %s\n\
                  \  If the per-paragraph functions were repaired, update the \
                   record in this file in the same change.\n\
                   %!"
                  c.name c.shows (show c.per_paragraph) (show c.whole)
                  (show (fst observed))
                  (show (snd observed)));
              (* The comparison must be able to fail: an answer with one more
                 name must not agree with the record. *)
              let altered = ("SELF-CHECK" :: fst observed, snd observed) in
              if agrees ~recorded ~observed:altered then incr blind)
        cases;
      if !compared = 0 then (
        incr fails;
        prerr_endline "FAIL: no document was compared");
      if !blind > 0 then (
        incr fails;
        Printf.eprintf
          "FAIL: the comparison accepted an altered answer on %d document(s)\n\
           %!"
          !blind);
      if !fails = 0 && !differing = 0 then (
        incr fails;
        prerr_endline
          "FAIL: no recorded difference is left. Turn this test into an \
           equality test.");
      if !fails > 0 then (
        Printf.eprintf "[recheck-known-faults] %d failure(s)\n%!" !fails;
        exit 1)
      else
        Printf.printf
          "[recheck-known-faults] PASS %d documents compared, %d with a \
           recorded difference\n\
           %!"
          !compared !differing
