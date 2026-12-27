(** Unit tests for [Validators_common.tex_stop] (2026-11-27 belt work, design
    eod as revised by its check). With arguments, prints the locator's answer
    for ROOT [CHILD ...] instead (a probe tool). *)

open Latex_parse_lib
open Test_helpers

let read_file p =
  let ic = open_in_bin p in
  Fun.protect
    ~finally:(fun () -> close_in_noerr ic)
    (fun () -> really_input_string ic (in_channel_length ic))

let () =
  if Array.length Sys.argv > 1 then (
    let root = read_file Sys.argv.(1) in
    let kids =
      Array.to_list (Array.sub Sys.argv 2 (Array.length Sys.argv - 2))
      |> List.map read_file
    in
    (match Validators_common.tex_stop ~children:kids root with
    | Ok c -> Printf.printf "SOME\t%d\n" c
    | Error m -> Printf.printf "NONE\t%s\n" m);
    exit 0)

(* Cases: (name, root, children, expected). [Some c]: pdfTeX reads no root byte
   at offset >= c; [None]: undecided (the caller keeps today's verdict). H*/N*
   are the designer's cases (design/eod/tools/unit_cases.txt; H07-H10 and H17
   padded so that the bytes they test lie outside the 12-unit window),
   W*/O*/B*/M*/V*/F*/K*/C*/U*/Z*/OK* the check's revised cases (check/eod
   revised_tests), S* the implementer's stricter cases (each a false READY of
   the revised prototype or a refusal it does not make; see the S-probes in
   impl/delim/probes.tsv). Every expectation agrees with the revised prototype
   rev_cut.py except S1, S2, S4-S7, where this implementation refuses and the
   prototype answers Ok. *)
let cases =
  [
    ( "H01",
      "\\documentclass{article}\n\\begin{document}\nx\n\\end{document}\n}\n",
      [],
      Some 57 );
    ( "H02",
      "\\documentclass{article}\n\\begin{document}\nx\n\\end{document}}\xff\n",
      [],
      Some 57 );
    ( "H03",
      "\\documentclass{article}\n\\begin{document}\nx\n\\end {document}\n}\n",
      [],
      Some 58 );
    ( "H04",
      "\\documentclass{article}\n\\begin{document}\nx\n\\end%\n{document}\n}\n",
      [],
      Some 59 );
    ( "H05",
      "\\documentclass{article}\n\\begin{document}\nx\n\\end\n{document}\n}\n",
      [],
      Some 58 );
    ( "H06",
      "\\documentclass{article}\r\\begin{document}\rx\r\\end{document}\r}\r",
      [],
      Some 57 );
    ( "H07",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       %\\end{document}\n\
       \xff z\n\
       a b c d e f g h i j k l m\n\
       \\end{document}\n\
       }\n",
      [],
      Some 103 );
    ( "H08",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\iffalse\n\
       \\end{document}\n\
       \\fi\n\
       \xff z\n\
       a b c d e f g h i j k l m\n\
       \\end{document}\n\
       }\n",
      [],
      Some 115 );
    ( "H09",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x \\verb|\\end{document}|\n\
       \xff z\n\
       a b c d e f g h i j k l m\n\
       \\end{document}\n\
       }\n",
      [],
      Some 109 );
    ( "H10",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\begin{verbatim}\n\
       \\end{document}\n\
       \\end{verbatim}\n\
       \xff z\n\
       a b c d e f g h i j k l m\n\
       \\end{document}\n\
       }\n",
      [],
      Some 132 );
    ( "H11",
      "\\documentclass{article}\n\
       \\begin{filecontents}{x.tex}\n\
       \\end{document} }\n\
       \\end{filecontents}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      Some 121 );
    ( "H12",
      "\\documentclass{article}\n\
       \\newif\\ifdraft\n\
       \\begin{document}\n\
       x\n\
       \\ifdraft \\end{document} \\fi\n\
       \\end{document}\n\
       }\n",
      [],
      Some 100 );
    ( "H13",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\bibliography{refs}\n\
       \\end{document}\n\
       }\n",
      [],
      Some 77 );
    ( "H14",
      "\\documentclass{article}\n\
       \\newcommand{\\fin}{\\begin{center}x\\end{center}}\n\
       \\begin{document}\n\
       x\n\
       \\fin\n\
       \\end{document}\n\
       }\n",
      [],
      Some 109 );
    ( "H15",
      "\\documentclass{article}\n\
       \\newcommand{\\foo}[1]{\\textbf{#1}}\n\
       \\begin{document}\n\
       x\n\
       \\foo{a}\n\
       \\end{document}\n\
       }\n",
      [],
      Some 99 );
    ( "H16",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\\footnote{\\href{http://a.b/}{c}}\n\
       \\end{document}\n\
       }\n",
      [],
      Some 89 );
    ( "H17",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\expandafter\\ifx\\csname foo\\endcsname\\relax x\\fi\n\
       a b c d e f g h i j k l m\n\
       \\end{document}\n\
       }\n",
      [],
      Some 130 );
    ( "H18",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       $a\\iff b$\n\
       \\end{document}\n\
       }\n",
      [],
      Some 65 );
    ( "H19",
      "\\documentclass{article}\n\
       \\catcode`\\@=11\n\
       \\catcode`\\@=12\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      Some 87 );
    ( "H20",
      "\\documentclass{article}\n\
       \\newenvironment{eqn}{\\[}{\\]}\n\
       \\begin{document}\n\
       \\begin{eqn}x\\end{eqn}\n\
       \\end{document}\n\
       }\n",
      [],
      Some 106 );
    ( "H21",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\input{body}\n\
       \\end{document}\n\
       }\n",
      [ "Some text.\n" ],
      Some 68 );
    ( "N01",
      "\\documentclass{article}\n\\begin{document}\nx\n{\\end{document}}\n}\n",
      [],
      None );
    ( "N02",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\textbf{oops \\end{document}\n\
       }\n",
      [],
      None );
    ( "N03",
      "\\documentclass{article}\n\
       \\newcommand{\\fin}{\\end{document}}\n\
       \\begin{document}\n\
       x\n\
       \\fin\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N04a",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\enddocument\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N04b",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\stop\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N04c",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\makeatletter\\@@end\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N04d",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\endinput\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N05",
      "\\documentclass{article}\n\
       \\newcommand{\\hide}{\\iffalse}\n\
       \\begin{document}\n\
       x\n\
       \\hide \\end{document}\\fi\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N06",
      "\\documentclass{article}\n\
       \\let\\skipit\\iffalse\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N07",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\\csname iffalse\\endcsname\n\
       \\end{document}\n\
       \\fi\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N08",
      "\\documentclass{article}\n\
       \\def\\foo#1.{#1}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N09",
      "\\documentclass{article}\n\
       \\usepackage{xparse}\\NewDocumentCommand{\\foo}{u;}{#1}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N10",
      "\\documentclass{article}\n\
       \\usepackage{comment}\\excludecomment{hid}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N11",
      "\\documentclass{article}\n\
       \\usepackage{comment}\n\
       \\begin{document}\n\
       \\begin{comment}\n\
       blah \\end{comment}\n\
       \\end{comment}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N12",
      "\\documentclass{article}\n\
       \\usepackage{verbatim}\n\
       \\begin{document}\n\
       \\begin{verbatim}\n\
       a \\end {verbatim}\n\
       \\end{verbatim}\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N13",
      "\\documentclass{article}\n\
       \\usepackage{alltt}\n\
       \\begin{document}\n\
       \\begin{alltt}\n\
       x\n\
       \\end{alltt}\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N14",
      "\\documentclass{article}\n\
       \\usepackage{amsmath}\n\
       \\begin{document}\n\
       \\begin{align}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N15",
      "\\documentclass{article}\n\
       \\usepackage{amsmath}\\newenvironment{myal}{\\begin{align}}{\\end{align}}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N16",
      "\\documentclass{article}\n\
       \\newcommand{\\gob}[1]{}\n\
       \\begin{document}\n\
       x\\gob \\end{document}\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N17",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\iffalse \\verb|\\ifx| \\fi\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N18",
      "\\documentclass{article}\n\
       \\usepackage{hyperref}\\newcommand{\\mail}{\\href{mailto:a%40b}{c}}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N19",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       ^^5cend{document}\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N20",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\input{kid}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [ "\\catcode`\\_=12\n" ],
      None );
    ( "N21",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\input{kid}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [ "y\n\\end{document}\n" ],
      None );
    ( "N22",
      "\\documentclass{article}\n\\begin{document}\nx"
      ^ String.make 10001 ' '
      ^ "\\end{document}\n}\n",
      [],
      None );
    ( "N23",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\iftrue \\end{document} \\fi\n\
       }\n",
      [],
      None );
    ( "N24",
      "\\documentclass{article}\n\
       \\end{document}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N25",
      "\\documentclass{article}\n\\begin{document}\nx\n\\end{ document}\n}\n",
      [],
      None );
    ( "N26",
      "\\documentclass{article}\n\\begin{document}\nx}\n\\end{document}\n}\n",
      [],
      None );
    ( "N27",
      "\\documentclass{article}\n\
       \\usepackage{fancyvrb}\\DefineShortVerb{\\|}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N28",
      "%&pdflatex\n\
       \\documentclass{article}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N29",
      "\\documentclass{article}\n\
       \\usepackage{url}\n\
       \\begin{document}\n\
       \\url|x|\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N30",
      "\\documentclass{article}\n\\begin{document}\nx\n\\end\n\n{document}\n}\n",
      [],
      None );
    ( "N31",
      "\\documentclass{article}\n\\begin{document}\nx $y \\end{document}\n$}\n",
      [],
      None );
    ( "N32",
      "\\documentclass{article}\n\
       \\newcommand{\\be}{\\begin{equation}}\n\
       \\begin{document}\n\
       \\be x\n\
       \\end{document}\n\
       \\end{equation}}\n",
      [],
      None );
    ( "N33",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\begin{itemize}\\item a\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N34",
      "\\documentclass{article}\n\
       \\newcommand{\\foo}{}\\def\\foo.{}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "N34b",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\\foo.\\end{document}.\n\
       }\n",
      [],
      None );
    ( "W1",
      "\\documentclass{article}\n\
       \\newcommand{\\foo}[2]{}\n\
       \\begin{document}\n\
       x\n\
       \\foo y\\end{document}\n\
       }\n",
      [],
      None );
    ( "W2",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\IfFileExists{article.cls} y\\end{document}\n\
       }\n",
      [],
      None );
    ( "W3",
      "\\documentclass{article}\n\
       \\newcommand{\\foo}[4]{}\n\
       \\begin{document}\n\
       x\n\
       \\foo{a}\\textbf{b}\\end{document}\n\
       }\n",
      [],
      None );
    ( "W4",
      "\\documentclass{article}\n\
       \\makeatletter\\newcommand{\\fin}{\\@gobbletwo x}\\makeatother\n\
       \\begin{document}\n\
       x\n\
       \\fin\\end{document}\n\
       }\n",
      [],
      None );
    ( "W5",
      "\\documentclass{article}\n\
       \\usepackage{hyperref}\n\
       \\begin{document}\n\
       x \\href{http://a.b/}\\end{document}\n\
       }\n",
      [],
      None );
    ( "W6",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       x\\kern 1\\end{document}\n\
       }\n",
      [],
      None );
    ( "W7",
      "\\documentclass{article}\n\
       \\def~#1{}\n\
       \\begin{document}\n\
       x~\\end{document}\n\
       }\n",
      [],
      None );
    ( "W8",
      "\\documentclass{article}\n\
       \\DeclareUnicodeCharacter{00E9}{\\textbf}\n\
       \\begin{document}\n\
       x \xc3\xa9\\end{document}\n\
       }\n",
      [],
      None );
    ( "W9",
      "\\documentclass{article}\n\
       \\newcommand{\\gobble}[1]{}\n\
       \\begin{document}\n\
       x\n\
       \\gobble\\begin{verbatim}\n\
       \\iffalse\n\
       \\end{verbatim}\n\
       y\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "O1",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\section[a \\end{document}\n\
       }\n\
       ]{b}\n\
       \\end{document}",
      [],
      None );
    ( "O2",
      "\\documentclass{article}\n\
       \\newcommand{\\foo}[1][x]{#1}\n\
       \\begin{document}\n\
       \\foo[a \\end{document}\n\
       }]\n\
       \\end{document}",
      [],
      None );
    ( "B1",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\hbox\\bgroup y\n\
       \\end{document}\n\
       \\egroup}\n",
      [],
      None );
    ( "M1",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       $$ y\n\
       \\end{document}\n\
       $$}\n",
      [],
      None );
    ( "M2",
      "\\documentclass{article}\n\
       \\let\\m=$ \\let\\n=$\n\
       \\begin{document}\n\
       x \\m y \\n\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "V1",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\minipage{3cm} y\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "V2",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\figure y\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "V3",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\csname minipage\\endcsname{3cm} y\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "F1",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\begin{filecontents}{a.dat}\n\
       abc\n\
       \\end{filecontents}\\end{document}\n\
       }\n\
       \\end{document}",
      [],
      None );
    ( "K1",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\input{kid}\n\
       \\end{document}\n\
       }\n",
      [ "y \\textbf" ],
      None );
    ( "K2",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\input{kid}\n\
       \\end{document}\n\
       }\n",
      [ "\\begin{minipage}{3cm} y\n" ],
      None );
    ( "K3",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\input{kid}\n\
       x\n\
       \\clearpage\\end{document}\n\
       }\n",
      [ "\\renewcommand{\\clearpage}[1]{}\n" ],
      None );
    ( "K4",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\input {kid}\n\
       \\end{document}\n\
       }\n",
      [ "y\n" ],
      None );
    ( "K5",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\InputIfFileExists{kid}{}{}\n\
       \\end{document}\n\
       }\n",
      [ "y\n" ],
      None );
    ( "K6",
      "\\documentclass{article}\n\
       \\newcommand{\\inc}[1]{\\input{#1}}\n\
       \\begin{document}\n\
       \\inc{kid}\n\
       \\end{document}\n\
       }\n",
      [ "y\n" ],
      None );
    ( "C1",
      "\\documentclass{article}\n\
       \\usepackage{environ}\\NewEnviron{foo}{\\BODY}\n\
       \\begin{document}\n\
       \\begin{foo}\n\
       \\begin{verbatim}\n\
       v\n\
       \\end{verbatim}\n\
       \\end{foo}\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "C2",
      "\\documentclass{article}\n\
       \\usepackage{xparse}\\NewDocumentEnvironment{foo}{+b}{#1}{}\n\
       \\begin{document}\n\
       \\begin{foo}\n\
       \\begin{verbatim}\n\
       v\n\
       \\end{verbatim}\n\
       \\end{foo}\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "U1",
      "\\documentclass{article}\n\
       \\newcommand{\\url}[1]{#1}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "U2",
      "\\documentclass{article}\n\
       \\usepackage{comment}\\renewenvironment{comment}{}{}\n\
       \\begin{document}\n\
       x\n\
       \\end{document}\n\
       }\n",
      [],
      None );
    ( "Z1",
      "\\documentclass{article}\n\\begin{document}\n\\end{document}\n}\n",
      [],
      None );
    ( "OK1",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       caf\xc3\xa9\\end{document}\n\
       }\n",
      [],
      Some 60 );
    ( "OK2",
      "\\documentclass{article}\n\\begin{document}\n100\\%\\end{document}\n}\n",
      [],
      Some 60 );
    ( "OK3",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\begingroup y \\endgroup\n\
       \\end{document}\n\
       }\n",
      [],
      Some 79 );
    ( "OK4",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\ifx\\a\\b x\\fi \\end{document}\n\
       }\n",
      [],
      Some 69 );
    ( "OK5",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       $a\\iff b$\\end{document}\n\
       }\n",
      [],
      Some 64 );
    ( "OK6",
      "\\documentclass{article}\n\
       \\newenvironment{foo}{\\center}{\\endcenter}\n\
       \\begin{document}\n\
       \\begin{foo}x\\end{foo}\n\
       \\end{document}\n\
       }\n",
      [],
      Some 119 );
    ( "OK7",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       $x\\in[0,1)$.\\end{document}\n\
       }\n",
      [],
      Some 67 );
    ( "OK8",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\begin{figure}[h]x\\end{figure}\\end{document}\n\
       }\n",
      [],
      Some 85 );
    ( "OK9",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       \\begin{itemize}\\item a\\end{itemize}\\end{document}\n\
       }\n",
      [],
      Some 90 );
    ( "S1",
      "\\documentclass{article}\n\
       \\makeatletter\\newcommand{\\foo}[1]{#1 x}\\makeatother\n\
       \\begin{document}\n\
       y\n\
       \\foo{\\@gobbletwo}\\end{document}\n\
       }\n",
      [],
      None );
    ( "S2",
      "\\documentclass{article}\n\
       \\newcommand{\\b}[1]{#1}\\newcommand{\\a}[1]{\\b{#1}}\\makeatletter\n\
       \\begin{document}\n\
       y\n\
       \\a{\\@gobble}\\end{document}\n\
       }\n",
      [],
      None );
    ( "S3",
      "\\documentclass{article}\n\
       \\makeatletter\\newcommand{\\bar}{\\@gobble}\\newcommand{\\foo}[1]{#1}\\makeatother\n\
       \\begin{document}\n\
       y\n\
       \\foo{\\bar}\\end{document}\n\
       }\n",
      [],
      None );
    ( "S4",
      "\\documentclass{article}\n\
       \\providecommand{\\clearpage}{}\n\
       \\begin{document}\n\
       y\n\
       \\clearpage\\end{document}\n\
       }\n",
      [],
      None );
    ( "S5",
      "\\documentclass{article}\n\
       \\makeatletter\\newcommand{\\foo}[2][\\@gobble]{#1}\\makeatother\n\
       \\begin{document}\n\
       y\n\
       \\foo{a}\\end{document}\n\
       }\n",
      [],
      None );
    ( "S6",
      "\\documentclass{article}\n\
       \\begin{document}\n\
       y \\\xc3\xa9\\end{document}\n\
       }\n",
      [],
      None );
    ( "S7",
      "\\documentclass{article}\n\\begin{document}\nx\\^^5c\\end{document}\n}\n",
      [],
      None );
  ]

let () =
  List.iter
    (fun (name, root, children, want) ->
      run ("tex_stop " ^ name) (fun tag ->
          let got = Validators_common.tex_stop_offset ~children root in
          expect (got = want)
            (Printf.sprintf "%s: got %s, want %s" tag
               (match got with Some c -> string_of_int c | None -> "Error")
               (match want with Some c -> string_of_int c | None -> "Error"))))
    cases;
  run "tex_stop size cap equals the validator cap" (fun tag ->
      expect
        (Validators_common.tex_stop_max_bytes = Validators.max_input_bytes)
        (tag ^ ": tex_stop_max_bytes = Validators.max_input_bytes"));
  (* the locator never writes the memoised vcu cache (check/eod memo hazard):
     after it ran on a filecontents document, the shared ranges of that string
     are still computed without filecontents *)
  run "tex_stop leaves the vcu memo alone" (fun tag ->
      let s =
        "\\documentclass{article}\n\
         \\begin{filecontents}{a.tex}\n\
         }\n\
         \\end{filecontents}\n\
         \\begin{document}\n\
         x\n\
         \\end{document}\n"
      in
      let before = Validators_common.compute_verbatim_comment_url_ranges s in
      ignore (Validators_common.find_verbatim_comment_url_ranges s);
      ignore (Validators_common.tex_stop ~children:[] s);
      expect
        (Validators_common.find_verbatim_comment_url_ranges s = before)
        (tag ^ ": memoised ranges unchanged"))

let () = finalise "tex_stop"
