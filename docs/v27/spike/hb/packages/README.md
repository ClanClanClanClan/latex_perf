# Which C functions do common packages need before the first page?

The model stops when pdfTeX calls a C function that has not been modelled. To find those
functions without running the slow model again and again, real pdfTeX was asked instead.

- `articles.txt`: 197 hand-written articles. Each loads one class or package, or a long typical
  preamble, and then uses the same ten commands (`\emph`, `\textbf`, a formula, `\cite`, `\ref`,
  `\label`, `\section`, `\item`, `\footnote`, a paragraph end) twice. No published paper was used.
- `functions.txt`: the 127 C functions that the model did not have when this was measured.
- `first.py`: runs pdfTeX under the debugger gdb with a stop at each of these functions, and notes
  which ones are called before the first page is written.
- `calls.tsv`: the result. For each function, how many of the 197 articles call it, and which.

24 of the 127 names are not functions that gdb can stop at (they are macros, or were inlined):
`putbyte`, `pdfmarkchar`, `fabs`, `round`, `getlpcode`, `getrpcode`, `getefcode`, `getknbscode`,
`getstbscode`, `getshbscode`, `getknbccode`, `getknaccode`, `writedvi`, `conststringcast`,
`bopenout`, `flushdvi`, `writepdf`, `vfbopenin`, `texbopenin`, `kpseinitprog`, `kpsepkformat`,
`kpsesrccompile`, `kpsesetprogramenabled`, `pdfcharmarked`. Their calls were found by reading the
program: the `get…code` ones, `fabs` and `round` are used when margins, letter spacing or `\showbox`
need them, `bopenout` when the PDF file is opened, the others only when a page or a DVI file is
written.

How it was run (2026-12-25): in the pinned container image with gdb added, on the unstripped build
of the same pdfTeX (sha256 `b23c26d6…`), each article twice without the debugger so that its
`.aux` file exists, then once as

```sh
FOUT=NAME.json gdb -batch -nx -x first.py --args pdflatex -interaction=nonstopmode doc.tex
```

## Whole articles through the model

`whole-articles.tsv`: eight of these preambles, each with the ten commands used twice, run through
the model itself. The folder held only the article, no `.aux` file. Every one got through
the preamble and all the commands and stopped when the first page was to be written into the PDF.
Up to there each file, and the terminal output, was the beginning of what real pdfTeX wrote (columns
4 and 5 count the bytes). Column 3 says which build of the model ran it.

## One more article, which used to stop earlier

A hand-written article with `hyperref` and a `thebibliography` list at the end used to stop before
the page was written, with "read of an uninitialised value". This was found on 25 December 2026 and
repaired the next day.

`hyperref` puts invisible link targets (`\pdfdest`) into the text. A link target has fields for its
position on the page, and pdfTeX fills them in only when it writes the page. When TeX copies a box,
it copies its contents cell by cell, unfilled fields too. Real pdfTeX copies whatever the memory
holds and never looks at it. The model refused to read a cell that was never set, so it stopped.

Now copying a cell that was never set gives a cell that is not set. Using the value of such a cell
still stops the model. `../../H-boundary-report.md`, "Unset memory", gives the C rule behind this.
