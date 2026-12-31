(* gen_book: write a made-up LaTeX book of a chosen size.

   The text is invented: words from a short list, formulas from single letters.
   Nothing in it comes from a real paper. For the same seed and size the program
   writes the same bytes every time: it uses its own small random-number
   generator and not the standard library's. That was compared on one machine
   only. Several draws stand in one expression in places, and the language does
   not fix the order in which they are made, so another compiler could give
   other bytes.

   One file of about BYTES bytes: gen_book SEED BYTES OUT.tex

   A book in several files: gen_book --split CHAPTERS SEED BYTES OUTDIR

   The second form writes OUTDIR/main.tex, which only includes the chapters, and
   one file per chapter. The files together hold about BYTES bytes. OUTDIR must
   exist already. *)

let state = ref 0L

let next () =
  state :=
    Int64.add (Int64.mul !state 6364136223846793005L) 1442695040888963407L;
  Int64.to_int (Int64.shift_right_logical !state 33)

let pick n = next () mod n
let one_of a = a.(pick (Array.length a))

let vocabulary =
  [|
    "the";
    "a";
    "of";
    "and";
    "we";
    "that";
    "for";
    "with";
    "this";
    "from";
    "bound";
    "measure";
    "process";
    "limit";
    "space";
    "value";
    "function";
    "estimate";
    "argument";
    "result";
    "proof";
    "claim";
    "family";
    "sequence";
    "condition";
    "solution";
    "problem";
    "operator";
    "kernel";
    "density";
    "holds";
    "follows";
    "gives";
    "implies";
    "shows";
    "yields";
    "remains";
    "converges";
    "exists";
    "depends";
    "small";
    "large";
    "uniform";
    "local";
    "global";
    "continuous";
    "bounded";
    "smooth";
    "optimal";
    "strict";
    "weak";
    "strong";
    "first";
    "second";
    "next";
    "above";
    "below";
    "hence";
    "moreover";
    "finally";
  |]

let letters = [| "a"; "b"; "c"; "f"; "g"; "h"; "k"; "m"; "n"; "u"; "v"; "x" |]
let labels = ref 0

let formula () =
  let term () =
    match pick 4 with
    | 0 -> one_of letters ^ "_{" ^ string_of_int (1 + pick 9) ^ "}"
    | 1 -> one_of letters ^ "^{" ^ string_of_int (2 + pick 3) ^ "}"
    | 2 -> "\\alpha " ^ one_of letters
    | _ -> one_of letters
  in
  let op () = one_of [| " + "; " - "; " = "; " \\leq " |] in
  term () ^ op () ^ term () ^ if pick 2 = 0 then op () ^ term () else ""

let capitalise w = String.capitalize_ascii w

let sentence () =
  let n = 6 + pick 13 in
  let b = Buffer.create 128 in
  for i = 0 to n - 1 do
    if i > 0 then Buffer.add_char b ' ';
    let w = one_of vocabulary in
    let w = if i = 0 then capitalise w else w in
    match pick 60 with
    | 0 | 1 | 2 -> Buffer.add_string b ("$" ^ formula () ^ "$")
    | 3 | 4 -> Buffer.add_string b ("\\emph{" ^ w ^ "}")
    | 5 when !labels > 0 ->
        Buffer.add_string b
          (w
          ^ " (see Section~\\ref{sec:"
          ^ string_of_int (1 + pick !labels)
          ^ "})")
    | _ -> Buffer.add_string b w
  done;
  Buffer.add_char b '.';
  Buffer.contents b

(* Break a long string into source lines of at most 78 characters. *)
let wrap (s : string) : string =
  let b = Buffer.create (String.length s + 16) in
  let col = ref 0 in
  List.iter
    (fun w ->
      let l = String.length w in
      if !col > 0 && !col + 1 + l > 78 then (
        Buffer.add_char b '\n';
        col := 0)
      else if !col > 0 then (
        Buffer.add_char b ' ';
        incr col);
      Buffer.add_string b w;
      col := !col + l)
    (String.split_on_char ' ' s);
  Buffer.contents b

let paragraph (out : Buffer.t) =
  let n = 3 + pick 5 in
  let s = String.concat " " (List.init n (fun _ -> sentence ())) in
  Buffer.add_string out (wrap s);
  Buffer.add_char out '\n';
  if pick 6 = 0 then
    Buffer.add_string out ("% note: " ^ one_of vocabulary ^ " to check\n");
  Buffer.add_char out '\n'

let equation (out : Buffer.t) =
  Buffer.add_string out "\\begin{equation}\n  ";
  Buffer.add_string out (formula ());
  Buffer.add_string out "\n\\end{equation}\n\n"

let itemize (out : Buffer.t) =
  Buffer.add_string out "\\begin{itemize}\n";
  for _ = 1 to 3 + pick 3 do
    Buffer.add_string out ("  \\item " ^ sentence () ^ "\n")
  done;
  Buffer.add_string out "\\end{itemize}\n\n"

let verbatim (out : Buffer.t) =
  Buffer.add_string out "\\begin{verbatim}\n";
  for i = 1 to 3 do
    Buffer.add_string out
      (Printf.sprintf "step %d: rate = 50%% of {x} at cost $%d\n" i (pick 90))
  done;
  Buffer.add_string out "\\end{verbatim}\n\n"

let section (out : Buffer.t) =
  incr labels;
  Buffer.add_string out
    (Printf.sprintf "\\section{%s %s}\\label{sec:%d}\n\n"
       (capitalise (one_of vocabulary))
       (one_of vocabulary) !labels);
  for _ = 1 to 4 + pick 6 do
    match pick 12 with
    | 0 -> equation out
    | 1 -> itemize out
    | 2 -> verbatim out
    | _ -> paragraph out
  done

let chapter (out : Buffer.t) ~(until : int) =
  Buffer.add_string out
    (Printf.sprintf "\\chapter{%s %s %s}\n\n"
       (capitalise (one_of vocabulary))
       (one_of vocabulary) (one_of vocabulary));
  let first = ref true in
  while !first || Buffer.length out < until do
    first := false;
    section out
  done

let preamble =
  "\\documentclass{book}\n\\usepackage{amsmath}\n\\begin{document}\n\n"

let closing = "\\end{document}\n"

let write path s =
  let oc = open_out_bin path in
  output_string oc s;
  close_out oc

let single ~bytes ~out_path =
  let out = Buffer.create (bytes + 4096) in
  Buffer.add_string out preamble;
  let room = bytes - String.length closing in
  while Buffer.length out < room do
    (* A chapter of about 40,000 bytes, or what is left. *)
    chapter out ~until:(min room (Buffer.length out + 40_000))
  done;
  Buffer.add_string out closing;
  write out_path (Buffer.contents out);
  Printf.printf "%s %d bytes\n" out_path (Buffer.length out)

let split ~chapters ~bytes ~dir =
  let per = bytes / chapters in
  let main = Buffer.create 4096 in
  Buffer.add_string main preamble;
  let total = ref 0 in
  for i = 1 to chapters do
    let name = Printf.sprintf "ch%02d" i in
    let out = Buffer.create (per + 4096) in
    chapter out ~until:per;
    write (Filename.concat dir (name ^ ".tex")) (Buffer.contents out);
    total := !total + Buffer.length out;
    Buffer.add_string main (Printf.sprintf "\\include{%s}\n" name)
  done;
  Buffer.add_string main ("\n" ^ closing);
  write (Filename.concat dir "main.tex") (Buffer.contents main);
  total := !total + Buffer.length main;
  Printf.printf "%s %d files %d bytes\n" dir (chapters + 1) !total

let () =
  match Array.to_list Sys.argv with
  | [ _; seed; bytes; out_path ] ->
      state := Int64.of_string seed;
      single ~bytes:(int_of_string bytes) ~out_path
  | [ _; "--split"; chapters; seed; bytes; dir ] ->
      state := Int64.of_string seed;
      split ~chapters:(int_of_string chapters) ~bytes:(int_of_string bytes) ~dir
  | _ ->
      prerr_endline
        "usage: gen_book SEED BYTES OUT.tex | gen_book --split CHAPTERS SEED \
         BYTES OUTDIR";
      exit 2
