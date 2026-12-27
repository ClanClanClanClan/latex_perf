(** Unit tests for [Lr_walk] (2026-11-27 belt work, design math as revised by
    its check). With arguments, prints the counts for FILE instead (a probe
    tool): "d3 d4 d11", and on stderr the abstained spans and the stop proof. *)

open Latex_parse_lib
open Test_helpers

let read_file p =
  let ic = open_in_bin p in
  Fun.protect
    ~finally:(fun () -> close_in_noerr ic)
    (fun () -> really_input_string ic (in_channel_length ic))

let () =
  if Array.length Sys.argv > 1 then (
    let src = read_file Sys.argv.(1) in
    let r = Lr_walk.result src in
    let c = r.Lr_walk.counts in
    Printf.printf "%d %d %d\n" c.Lr_walk.unclosed_left c.Lr_walk.extra_right
      c.Lr_walk.extra_middle;
    (* 2026-11-28: the abstained spans and the stop proof, on stderr *)
    List.iter
      (fun (a, e) -> Printf.eprintf "abstained [%d, %d)\n" a e)
      r.Lr_walk.abst;
    (match Validators_common.tex_stop ~children:[] src with
    | Ok k -> Printf.eprintf "tex_stop Ok %d\n" k
    | Error m -> Printf.eprintf "tex_stop Error %s\n" m);
    exit 0)

let is c (a, b, m) =
  c.Lr_walk.unclosed_left = a
  && c.Lr_walk.extra_right = b
  && c.Lr_walk.extra_middle = m

let show c =
  Printf.sprintf "(%d, %d, %d)" c.Lr_walk.unclosed_left c.Lr_walk.extra_right
    c.Lr_walk.extra_middle

let check name src want =
  run name (fun tag ->
      let c = Lr_walk.counts src in
      expect (is c want) (tag ^ ": counts " ^ show c))

let () =
  (* REV 17: an unknown package macro may hide a \left (x56: lrpkg.sty outside
     the project defines \lb as \left( and \rb as \right); laptop pdflatex rc 0
     with TEXINPUTS *)
  check "x56 root without the package"
    "\\documentclass{article}\n\
     \\usepackage{lrpkg}\n\
     \\begin{document}\n\
     $\\lb a \\middle| b \\rb$\n\
     \\end{document}\n"
    (0, 0, 0);
  (* REV 4: an event before the trigger of a positional guard is kept *)
  check "positional G2 keeps the earlier event" "$\\left( y$ \\catcode`\\$=12 $"
    (1, 0, 0);
  check "positional G2 drops the later event" "\\catcode`\\$=12 $\\left( y$"
    (0, 0, 0);
  (* the root alone does not know a child's macro *)
  check "child macro unknown to the root" "$\\lb x \\right)$" (0, 1, 0);
  (* abstaining inputs: comment breaker (G1), nath (G5), a tainted macro use
     (G4, here T5 \csname in the body) *)
  check "G1 breaker abstains"
    "\\documentclass{article}\n\
     \\usepackage{fancyvrb}\n\
     \\DefineShortVerb{\\|}\n\
     \\begin{document}\n\
     $\\left( x$\n\
     \\end{document}\n"
    (0, 0, 0);
  check "G5 nath abstains"
    "\\documentclass{article}\n\
     \\usepackage{nath}\n\
     \\begin{document}\n\
     $\\left( x$\n\
     \\end{document}\n"
    (0, 0, 0);
  check "G4 tainted use abstains"
    "\\documentclass{article}\n\
     \\newcommand{\\cs}{\\csname relax\\endcsname}\n\
     \\begin{document}\n\
     $\\cs \\left( x$\n\
     \\end{document}\n"
    (0, 0, 0);
  check "empty" "" (0, 0, 0);
  (* REV 6, closure filter: the spliced closure, events counted in the root's
     ranges only *)
  run "closure: a child definition before the use" (fun tag ->
      let child = "\\newcommand{\\lb}{\\left(}\n" in
      let root = "$\\lb x \\right)$\n" in
      let p = child ^ "\n" ^ root in
      let c =
        Lr_walk.counts_in_ranges
          ~ranges:[ (String.length child + 1, String.length p) ]
          p
      in
      expect (is c (0, 0, 0)) (tag ^ ": counts " ^ show c));
  run "closure: a child definition after the use (x42)" (fun tag ->
      let r1 = "$\\lb x \\right)$\n"
      and child = "\\newcommand{\\lb}{\\left(}\n" in
      let r2 = "$\\lb y \\right)$\n" in
      let p = r1 ^ "\n" ^ child ^ "\n" ^ r2 in
      let o2 = String.length r1 + 1 + String.length child + 1 in
      let c =
        Lr_walk.counts_in_ranges
          ~ranges:[ (0, String.length r1); (o2, String.length p) ]
          p
      in
      expect (is c (0, 1, 0)) (tag ^ ": counts " ^ show c));
  run "memo: physical identity" (fun tag ->
      let s = "$\\left( x$" in
      let a = Lr_walk.counts s and b = Lr_walk.counts s in
      expect (a == b) (tag ^ ": same record");
      expect (is a (1, 0, 0)) (tag ^ ": counts " ^ show a))

let () = finalise "lr_walk"
