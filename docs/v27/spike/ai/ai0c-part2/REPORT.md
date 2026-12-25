# AI-0c, parts 2 and 3: the result

24 December 2026.

**The result is gray.** Three of the five situations meet the pass rule: A, C and E. Two do
not: B, where the `.aux` file never settles, and D, labels and references. In each of the
two, the simplest document depends on the layout.

It is not a kill, because other documents of both situations can be decided. The test's own
rule says that a gray result stops and goes to the owner.

No answer was contradicted by a real compile. But one answer turned out to be wrong by the
statements' own definition, and both readers had given it. It is the simplest document of D.

`README.md` explains the words used here and what the 56 documents are.

## The figures

| | situation | documents | decided | layout-dependent | its simplest document | result |
|---|---|---|---|---|---|---|
| A | the `.aux` file settles | 9 | 9 | 0 | decided | pass |
| B | the `.aux` file never settles | 8 | 6 | 2 | **layout-dependent** | **gray** |
| C | page number, footer or running head redefined | 15 | 10 | 5 | decided | pass |
| D | labels and references with undefined commands | 12 | 9 | 3 | **layout-dependent** | **gray** |
| E | `\catcode` changes inside an argument | 12 | 12 | 0 | decided | pass |
| | **all** | **56** | **46** | **10** | | |

This table includes the correction to D's simplest document. The answers written before
compiling had 47 decided and 9 layout-dependent.

"Decided" means answered READY or NOT READY. All 47 answers of that kind agree with the
reference procedure: same verdict, same exit code, same PDF flag, same number of runs and
same first error message. The answers were committed before any document was compiled.

## Why situation B is gray

Its simplest document is this one, which was already in the project's records:

```latex
\documentclass{article}
\begin{document}
\expandafter\ifx\csname r@a\endcsname\relax x\fi\label{a}
\end{document}
```

It prints an `x` only when the label `a` is not yet known. The first run prints a page.
The second run finds the label, prints nothing, and writes no PDF. So the reference
procedure answers NOT READY.

But that second run still puts something on the page: the invisible instruction that
writes the label to the `.aux` file. If the page is allowed to end just after such an
instruction, TeX ships a page with no text on it, only the footer, and a PDF exists. The answer
is then READY. With a page height of 5pt, real pdfTeX does exactly this. So the answer
depends on the layout, and an honest method that ignores the layout must say so.

The other layout-dependent document of B is not the simplest one and does not affect the
result.

## Why situation D is gray

Its simplest document is this one:

```latex
\documentclass{article}
\begin{document}
\label{a\protect\zzz}ok
\end{document}
```

It fails under every layout, with the same message, "Undefined control sequence". But under
the message TeX quotes the line of the `.aux` file it was reading, and that line holds the
label's page number. If one more page is shipped before the text, the quoted line changes:

```
l.2 \newlabel{a\zzz }{{}{1}{}{}{}}      pdfTeX's own layout
l.2 \newlabel{a\zzz }{{}{2}{}{}{}}      one more page before the text
```

The short note defines the cause of a failure as the message, the lines TeX quotes under it,
and the line number. You accepted on 24 December that a different cause alone makes a
document layout-dependent. So this document is layout-dependent, although every layout gives
the same verdict and the same message.

Both readers had answered NOT READY, because "the label is on page 1 under every layout".
That is false, as the next section explains.

## What compiling showed that both readers had missed

Loading the `article` class already runs `\clearpage` once. That leaves an invisible
instruction at the top of the first page. So a page may end there, before the first line of
text, or even while the class is still loading. Such a page holds only its footer, and every
later page number goes up by one.

This is not only a matter of absurd page heights. Real pdfTeX ships such a page at the
normal height when the first thing on the page is taller than the page.

This had four consequences.

- **One answer was wrong:** the simplest document of D, described above.
- **One expectation was wrong.** For `b08-page-oscillation-error` both readers expected
  pdfLaTeX's own layout to fail. It compiles, because the label lands on page 3 and not
  on page 2. The agreed answer was OUTSIDE, so nothing is contradicted. The first
  reader's own answer, NOT READY, would have been a contradiction. The second reader's
  answer, written without seeing the first, prevented it.
- **One sentence of `README.md` is wrong.** It says that real pdfTeX ends a page after
  such an instruction only if the page height is negative. A small positive height is
  enough: anything below 10pt, the room TeX keeps for the first line. So the two meanings
  of "permitted" agree on `b01-q1` and on `c08`, and there is no disagreement between them
  to bring to the owner.
- **The decided answers had to be checked again**, because neither reader had considered
  this layout. That check is the next section.

## A further check: the decided answers under forced layouts

This check was not planned. It was added after the first results.

All 56 documents were compiled again under seven forced layouts:

- pages 5pt, 15pt and 100pt high;
- lines 1pt wide, so that every line breaks wherever it can;
- 15pt pages together with 1pt lines;
- a page shipped while the class loads;
- the same, together with 5pt pages.

For each document I compared the verdict, the exit code, whether a PDF exists, and the whole
first error as TeX prints it.

- Of the 47 decided answers, 46 did not change under any of the seven. The one that changed
  is the simplest document of D. This check is how the mistake was found.
- Of the 9 layout-dependent documents, 8 changed under at least one. The ninth is `b08`,
  which needs its own stand-in (next section).

I also went back over the 23 decided answers whose written reasons mention pages. Only that
one relied on the mistaken belief about page 1.

This is evidence, not a proof. It tries seven layouts, while a permitted layout can make a
different choice at every page and every line.

## The stand-ins

For each layout-dependent answer, one extra document forces the other layout in real
pdfTeX. The nine were written with predictions before anything was compiled. Eight
predicted results held. One did not: in the stand-in for `d11`, the label landed on page 3
instead of page 2, again because of the invisible instruction. Four more stand-ins were
then written and committed before being run, and all four predictions held. So for each
of the nine documents, two real layouts with two different outcomes have been seen.

For three of the nine (`c06`, `c13` and `d07`) both layouts fail with the same message. Only
the line number or the quoted line differs, as for the simplest document of D.

## What this does not show

- No program produced these answers. Two readers argued them by hand. The result says
  what a method that ignores the layout could answer, not that it can be built.
- The documents are small and use only the `article` class, without floats or packages.
- The two readers were both AI agents, so they can share blind spots. They did share one,
  the invisible instruction at the top of the first page, and it cost one wrong answer. No
  third reader has checked this report.

## The decision for the owner

**Decided on 25 December 2026: the owner accepts the gray result and the work goes on
(option 1). The owner's words: "Accept, go on". The text below is as the owner read it.**

Does this gray result stop the work on this method, or do we go on to the other two cheap
tests chosen on 6 October? Those two ask whether work can be reused between documents, and
whether line breaking can be bounded. Neither has been started. The next stage needs a pass,
or a gray you accept, on all three.

Going on does not mean that those two tests start tomorrow. Both need the Coq version of
pdfTeX to read files, such as fonts and packages. That work is unfinished and comes first.

1. **Accept the gray and go on (recommended).** Both documents stay outside the proved part
   for now. Neither gray shows that the method cannot work. In B, the document produces no
   page at all in its last run, so nobody would send it to a publisher. In D, the verdict and
   the message are known; only a page number inside a quoted line is not. Nothing has to be
   redone.
2. **First loosen what counts as the cause:** the message and the line number, without the
   quoted lines. The simplest document of D would then be decided, and so would `d07`. The
   tool would promise a little less. It changes the Coq statements; I estimate a few days of
   agent work and one review. B would stay gray. If you want this, I suggest doing it when
   the Coq is next edited, together with the leftover of choice 4, and not now.
3. **First rule out the layout that makes B gray:** the statements would say that an empty box
   never starts a new page. I estimate several days and one review. It needs care, because
   real pdfTeX does ship empty pages of this kind when the next thing on the page is too tall.
   Ruling out all of them would make the proofs wrong.

I advise against a fourth way, naming other documents as the simplest ones of B and D. It
costs nothing, but it changes the rule after seeing the result.

## Where the evidence is

- `results/results.tsv`: what the reference procedure gave for each of the 56 documents.
- `results/comparison.tsv`: each answer beside the reference.
- `results/standins.tsv` and `results/standins2.tsv`: the thirteen stand-ins.
- `results/forced-layouts/`: the seven forced layouts, one table each, and
  `whole-errors.txt`, the comparison of the whole first errors.
- `results/provenance.json`: the exact TeX Live image and pdfTeX version.
- `tools/`: the scripts. `forced_layouts.py` rebuilds the forced layouts. The comparison
  scripts also need TeX's logs, which are not in the repository because of their size.
