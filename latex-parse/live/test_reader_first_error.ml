(* Test of [Reader_first_error.first]: the first error of the checker's reader.

   It checks three things on texts written by hand, with no error, with one
   error and with several.

   First, [first] gives the error recorded first, with the message and the byte
   offset written in the table below.

   Second, [first] comes from the same list as the compile check uses: the
   reader's errors after the removal of the one harmless kind.

   Third, the sentence of the compile check is built from the LAST error of that
   list, not from the first.

   The third point is a known fault of the compile check, recorded here as it is
   today: its interface says "first" and its code takes the last. The test
   passes while that stays so. A repair of the compile check must update this
   file in the same change. The test also fails when no text is left on which
   the first and the last error differ, because then it could not tell the two
   apart.

   Run with [--show] to print what is observed for each text. *)

open Latex_parse_lib
open Latex_parse_live

type case = {
  name : string;
  text : string;
  recorded : int; (* How many errors the reader records, before the removal. *)
  kept : int; (* How many are left after the removal. *)
  first : (string * int) option;
      (* The message and the byte offset of the first error that is left. *)
  last : (string * int) option; (* The same for the last one. *)
}

let article (body : string) : string =
  "\\documentclass{article}\n\\begin{document}\n" ^ body ^ "\\end{document}\n"

let cases : case list =
  [
    {
      name = "none-empty";
      text = "";
      recorded = 0;
      kept = 0;
      first = None;
      last = None;
    };
    {
      name = "none-article";
      text = article "Hello $x$ and \\emph{more}.\n";
      recorded = 0;
      kept = 0;
      first = None;
      last = None;
    };
    {
      (* Nothing after the top-level end of the document is read, so the open
         formula there is no error. *)
      name = "none-after-the-end";
      text = article "Hello.\n" ^ "$ never closed\n\\end{itemize}\n";
      recorded = 0;
      kept = 0;
      first = None;
      last = None;
    };
    {
      (* The end of the document inside an open group is the one harmless kind:
         the reader records it and the removal takes it out. The group stands
         after plain words, which is one of the conditions of the removal. *)
      name = "none-after-removal";
      text = article "Some words {\\em open group\n";
      recorded = 1;
      kept = 0;
      first = None;
      last = None;
    };
    {
      (* The error is recorded where the reader gave up looking for the end of
         the formula: at the end of the text, offset 75. *)
      name = "one-open-formula";
      text = article "A $x never closes.\n";
      recorded = 1;
      kept = 1;
      first = Some ("Unclosed inline math $", 75);
      last = Some ("Unclosed inline math $", 75);
    };
    {
      (* The error is recorded just after the wrong end, offset 59. *)
      name = "one-wrong-end";
      text = article "text\n\\end{itemize}\nmore\n";
      recorded = 1;
      kept = 1;
      first = Some ("Expected \\end{document} but got \\end{itemize}", 59);
      last = Some ("Expected \\end{document} but got \\end{itemize}", 59);
    };
    {
      name = "several-three-kinds";
      text = "a\n\\end{itemize}\nb\n\\end{center}\nc $d\n";
      recorded = 3;
      kept = 3;
      first = Some ("Unexpected \\end{itemize}", 15);
      last = Some ("Unclosed inline math $", 36);
    };
    {
      name = "several-before-and-inside";
      text =
        "\\documentclass{article}\n\\end{a}\n\\begin{document}\nx\n\\end{b}\n";
      recorded = 2;
      kept = 2;
      first = Some ("Unexpected \\end{a}", 31);
      last = Some ("Expected \\end{document} but got \\end{b}", 58);
    };
    {
      (* Twice the same message: only the offsets tell the two apart. *)
      name = "several-same-message";
      text = "x\n\\end{a}\ny\n\\end{a}\nz\n";
      recorded = 2;
      kept = 2;
      first = Some ("Unexpected \\end{a}", 9);
      last = Some ("Unexpected \\end{a}", 19);
    };
    {
      (* The harmless kind is removed only when it is the only kind. Here a
         second error keeps both. *)
      name = "several-harmless-kind-kept";
      text = "\\end{a}\n" ^ article "Some words {\\em open group\n";
      recorded = 2;
      kept = 2;
      first = Some ("Unexpected \\end{a}", 7);
      last = Some ("Unexpected \\end{document} inside an open group", 90);
    };
  ]

let fails = ref 0
let checks = ref 0

let check (what : string) (ok : bool) : unit =
  incr checks;
  if not ok then (
    incr fails;
    Printf.eprintf "FAIL %s\n%!" what)

let show_error = function
  | None -> "none"
  | Some (m, off) -> Printf.sprintf "%S at offset %d" m off

let short (e : (string * Parser_l2.loc) option) : (string * int) option =
  Option.map (fun (m, (loc : Parser_l2.loc)) -> (m, loc.offset)) e

let rec last_of = function [] -> None | [ e ] -> Some e | _ :: t -> last_of t

(* The sentence of the compile check for one error, as its code writes it. *)
let sentence ((m, loc) : string * Parser_l2.loc) : string =
  Printf.sprintf "%s (line %d, offset %d)" m loc.line loc.offset

(* A fresh folder for the texts: the compile check wants a file on disk. *)
let folder : string =
  let d = Filename.temp_file "test_reader_first_error_" "" in
  Sys.remove d;
  Sys.mkdir d 0o755;
  d

let written : string list ref = ref []

let write (name : string) (text : string) : string =
  let file = Filename.concat folder (name ^ ".tex") in
  let oc = open_out_bin file in
  output_string oc text;
  close_out oc;
  written := file :: !written;
  file

let clean_up () : unit =
  List.iter (fun f -> if Sys.file_exists f then Sys.remove f) !written;
  if Sys.file_exists folder then Sys.rmdir folder

(* The reader sentences of the compile check on a text. [Error] if the check
   could not be run. *)
let compile_check_sentences ~(fast : bool) (c : case) :
    (string list, string) result =
  let file = write c.name c.text in
  match Project_model.of_root file with
  | Error _ -> Error "the project could not be set up"
  | Ok proj -> (
      let profile =
        Build_profile.create ~tex_path:file ~base_dir:(Filename.dirname file)
      in
      match
        Compile_contract.check_ready_to_compile ~fast ~source:c.text proj
          profile
      with
      | Compile_contract.Ready -> Ok []
      | Compile_contract.NotReady reasons ->
          Ok
            (List.filter_map
               (function
                 | Compile_contract.T0_parse_fails { message; _ } ->
                     Some message
                 | _ -> None)
               reasons))

let show_mode () : unit =
  List.iter
    (fun (c : case) ->
      let _nodes, raw = Parser_l2.parse_located c.text in
      let kept = Validators.exonerate_benign_end_in_group ~source:c.text raw in
      Printf.printf "%s: length %d, recorded %d, kept %d\n" c.name
        (String.length c.text) (List.length raw) (List.length kept);
      List.iter
        (fun ((m, (loc : Parser_l2.loc)) as e) ->
          Printf.printf "  %S offset %d line %d col %d -> %S\n" m loc.offset
            loc.line loc.col (sentence e))
        raw;
      Printf.printf "  first: %s\n"
        (show_error (short (Reader_first_error.first c.text)));
      List.iter
        (fun fast ->
          match compile_check_sentences ~fast c with
          | Error e ->
              Printf.printf "  compile check (fast %b): ERROR %s\n" fast e
          | Ok l ->
              Printf.printf "  compile check (fast %b): [%s]\n" fast
                (String.concat "; " (List.map (Printf.sprintf "%S") l)))
        [ true; false ])
    cases

let test_mode () : unit =
  let with_none = ref 0 and with_one = ref 0 and with_several = ref 0 in
  (* Texts on which the sentence of the first error and of the last differ. *)
  let tells_apart = ref 0 in
  List.iter
    (fun (c : case) ->
      let tag = c.name in
      let _nodes, raw = Parser_l2.parse_located c.text in
      let kept = Validators.exonerate_benign_end_in_group ~source:c.text raw in
      check
        (Printf.sprintf "%s: the reader records %d error(s), expected %d" tag
           (List.length raw) c.recorded)
        (List.length raw = c.recorded);
      check
        (Printf.sprintf "%s: %d error(s) left after the removal, expected %d"
           tag (List.length kept) c.kept)
        (List.length kept = c.kept);
      (match List.length kept with
      | 0 -> incr with_none
      | 1 -> incr with_one
      | _ -> incr with_several);
      let got = Reader_first_error.first c.text in
      (* 1. The first error, as written in the table. *)
      check
        (Printf.sprintf "%s: first is %s, expected %s" tag
           (show_error (short got))
           (show_error c.first))
        (short got = c.first);
      check
        (Printf.sprintf "%s: last is %s, expected %s" tag
           (show_error (short (last_of kept)))
           (show_error c.last))
        (short (last_of kept) = c.last);
      (* 2. The same list as the compile check uses: its head, position
         included. *)
      check
        (Printf.sprintf "%s: first is the head of the list" tag)
        (got = match kept with [] -> None | e :: _ -> Some e);
      (* With several errors, the first is recorded before the last: it is not
         further in the text. *)
      (match (got, last_of kept) with
      | Some (_, a), Some (_, b) ->
          check
            (Printf.sprintf "%s: the first error is not after the last" tag)
            (a.offset <= b.offset)
      | _ -> ());
      (* The reader's line and column agree with the offset on these texts: none
         of the errors is recorded after the top-level end of the document. *)
      let position = Text_position.of_string c.text in
      List.iter
        (fun (_, (loc : Parser_l2.loc)) ->
          check
            (Printf.sprintf "%s: line and column at offset %d" tag loc.offset)
            (Text_position.line_column_from_1 position loc.offset
            = Some (loc.line, loc.col + 1)))
        kept;
      (* 3. The compile check's sentence is the one of the LAST error. *)
      let want =
        match last_of kept with None -> [] | Some e -> [ sentence e ]
      in
      let differs =
        match (got, last_of kept) with
        | Some a, Some b -> sentence a <> sentence b
        | _ -> false
      in
      if differs then incr tells_apart;
      List.iter
        (fun fast ->
          match compile_check_sentences ~fast c with
          | Error e ->
              check
                (Printf.sprintf "%s: compile check (fast %b): %s" tag fast e)
                false
          | Ok sentences ->
              check
                (Printf.sprintf
                   "%s: compile check (fast %b) says [%s], expected [%s]. If \
                    the compile check was repaired to name the first error, \
                    update this file in the same change."
                   tag fast
                   (String.concat "; " sentences)
                   (String.concat "; " want))
                (sentences = want);
              if differs then
                check
                  (Printf.sprintf
                     "%s: compile check (fast %b) does not name the first error"
                     tag fast)
                  (match got with
                  | Some e -> not (List.mem (sentence e) sentences)
                  | None -> false))
        [ true; false ])
    cases;
  check
    (Printf.sprintf "texts with no error: %d, expected 2 or more" !with_none)
    (!with_none >= 2);
  check
    (Printf.sprintf "texts with one error: %d, expected 2 or more" !with_one)
    (!with_one >= 2);
  check
    (Printf.sprintf "texts with several errors: %d, expected 2 or more"
       !with_several)
    (!with_several >= 2);
  check
    "no text is left on which the first and the last error differ: the known \
     fault can no longer be told from a repair"
    (!tells_apart >= 2);
  if !fails > 0 then (
    Printf.eprintf "[reader-first-error] %d failure(s) in %d checks\n%!" !fails
      !checks;
    clean_up ();
    exit 1)
  else
    Printf.printf
      "[reader-first-error] PASS %d checks on %d texts (%d with several \
       errors; the compile check names the last error on %d of them)\n\
       %!"
      !checks (List.length cases) !with_several !tells_apart

let () =
  (match Array.to_list Sys.argv with
  | [ _; "--show" ] -> show_mode ()
  | _ -> test_mode ());
  clean_up ()
