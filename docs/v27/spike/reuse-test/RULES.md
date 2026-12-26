# Reuse test: what is recorded and how two recordings are compared

Status: rules fixed on 26 December 2026, before any real paper was looked at. The rules were first
written before any recording was made. They were then corrected on recordings of a few hand-written
articles (last section). The project's owner accepted two changes to the approved definition on
26 December 2026; the section "Two changes to the approved comparison" gives them and the reasons.

## The question

The plan is to prove once what a command such as `\emph{x}` does, and to reuse that result in
other documents. This only pays if the command looks at the same things in different documents.
The test runs the Coq pdfTeX on 20 package configurations and records what each of ten commands
looks at. No proof is involved.

The ten commands: `\emph{x}`, `\textbf{x}`, `$x+1$`, `\cite{k}`, `\ref{k}`, `\label{k}`,
`\section{T}`, `\item`, `\footnote{x}`, and the end of a paragraph.

The approved lines (7 November 2026):

- For each command, take the share of the 20 configurations whose recording equals that of at
  least one other configuration. **Pass** needs a median share of at least 0.8. A median below
  0.5 **stops** the route.
- Within one document, compare a command's second use with its first. **Pass** needs equality for
  at least 9 of the 10 commands. Fewer than 5 **stops** the route.

## What is recorded

pdfTeX's main loop fetches one token after another and expands macros on the way. A recording
starts when the main loop is about to fetch the first character of the command from the source
file. It ends when the main loop next fetches a character from the source at or after a planned
place, just behind the command and the space that follows it. `\section`, `\item` and the end of a
paragraph read one or two characters further, because LaTeX looks ahead there. Where a recording
really started and ended is saved, and two recordings only match if this agrees too.

In between, these things are written down, in order:

1. each procedure entered and left;
2. the outcome of each test (`if`, `case`, and loop conditions);
3. each memory cell read. If its value dates from before the recording started, the value is
   written down as well. Otherwise the value follows from the other entries, and only the place is
   noted;
4. each memory cell written;
5. each call of a function of the C library, its answer, and what it writes into pdfTeX's memory.
   Everything that comes in from a file enters here.

Left out: the local variables of the procedures, which follow from the rest, and repeated reads of
a variable that is not an array, which are the same whenever the tests are.

## The sample article

`sample.py` puts the same text behind every preamble. It uses each command three times, and each
use has the same neighbours. Before the run that is recorded, the real pdfTeX runs the article
twice, so that `\ref` and `\cite` know their targets as they do in a finished document. The
bibliography has one full entry, `\bibitem[R(2020)]{k}`, because `natbib` and the `pagebackref` option
of `hyperref` report an error without it.

Comment lines are added after the preamble, so that `\begin{document}` stands on line 2000 in every
document. pdfTeX reads the current line number for almost every command, and a first use that loads
a font prints it to the log. Without the added lines, two preambles of different length would never
give equal values, for a reason that has nothing to do with the packages.

## What is ignored, and why

Some differences between two documents say nothing about the command. The plan assumes that
later proofs will remove them, so the test removes them now. This makes the test generous: a
failure would be conclusive, a pass only says that the route is still open.

| Difference | Treatment |
|---|---|
| Where free memory is found | The work inside the memory procedures (`getavail`, `getnode`, `freenode`, `flushlist`) is dropped. What stays is how many cells were asked for, and which cell was given back. Taking a cell straight from the list of free cells is treated in the same way. |
| The address at which a macro or a list is stored | Addresses are renamed in order of first appearance, one-to-one. The few cells at both ends of the memory that have a fixed meaning keep their number. The text pool is treated in the same way. New text is counted from where the pool ended when the recording started. |
| The slot at which a command's name is stored | The slot is replaced by the name. The search for the slot (`idlookup`) is dropped, and so is the search for a stored text (`searchstring`); their answers stay. pdfTeX's own unnamed slots keep their number. |
| How full pdfTeX's stacks are (groups, input files, macro arguments, lists) | Positions are counted from where the stack stood when the recording started. |
| The number given to a font | The number is replaced by the font's name and size. A cell of the font table is named by its font and its place within that font. |
| The number given to a PDF object | Treated like an address. Packages such as `hyperref` make such objects for links. |

The variables that say where the used part of a table ends (`avail`, `strptr`, `poolptr` and the
like) are dropped with the first rows, reads and writes.

A rule for numbers applies only to cells that hold such a number. For example, the font rule is
not applied to a character code that happens to equal a font number. The address rule is the one
exception: which cells hold addresses is not always known. It compares only numbers that were used
as addresses in the same recording.

The last two rows are additions. The approved definition does not name fonts or PDF objects. Both
numbers depend only on how many were made before, so they are the same kind of difference as an
address. Results are reported with and without them (`compare.py --approved`).

One difference is not removed. pdfTeX keeps the greatest height each stack has ever had, and tests
against it. The answer depends on what the preamble did. In the plain article this only touched
first uses.

## Two changes to the approved comparison

The approved comparison cannot be passed.

The approved text asks that a command reads exactly the same values at its second use as at its
first. Three things make that impossible, whatever the truth about reuse.

- **Line numbers.** pdfTeX reads the number of the current source line for almost every command.
  Two uses on different lines never read the same value.
- **Counters.** The second `\section` reads the section number 1, the first read 0. The same
  holds for `\footnote`.
- **First use.** The first `\emph` in a document loads the italic font. The second finds it
  loaded, so it does different work.

On the plain hand-written article, 0 of the 10 commands passed the approved comparison. This
would have stopped the route for a reason that has nothing to do with it.

The comparison between documents has the same problem. pdfTeX remembers the length of the longest
source line it has read so far, and looks at that number each time it reads a line. The number
depends on the packages. Two articles that differ only in one unused macro disagreed on it in every
command, so none of their values agreed completely, although all the work was the same.

*Change 1: compare the work, not every number.* Two recordings count as equal, within a
document or between two documents, if they run the same procedures, all their tests come out the
same, and they read and write the same places. A number that is only carried along, such as a line
number, may differ. The design note already plans for such numbers (sections 3.5 and 4.5): a proof
can treat them as unknown.

*Change 2: compare the third use with the second,* not the second with the first. This
only means that two results are kept per command, one for the first use and one for later uses.

The owner accepted both changes on 26 December 2026. The pass and stop lines stay as approved. The
changed comparison decides the result. The approved one is reported beside it.

The changed rules are easier to pass, and they were not chosen blind. When they were accepted, seven
hand-written articles had been compared. Within each of them 7 of the 10 commands did the same work,
which neither passes nor stops. Between them almost no command did.

The approved text leaves two details open. The owner was not asked about them before. They are
settled here, also before any real paper is looked at:

- **Between documents, the third use counts.** The approved text says "one occurrence" and does not
  say which. The first use is reported beside it.
- **Within a document, the commands are counted in each of the 20 documents.** The median of these 20
  counts is held against the lines (9 to pass, below 5 to stop). All 20 counts are reported.

The test passes only if both parts pass, and stops the route if either part does. Anything else is
undecided.

## How the 20 papers are chosen

Written on 26 December 2026, after the owner allowed sample 1 to be read and before any of its
papers was opened. Sample 1 is the first 200 papers of the project's fixed order. No other paper is
opened.

- **Configurations.** The approved text asks for the 20 most frequent combinations of document class
  and packages that matter for `\emph` (mostly font packages). `choose.py` finds them with the same
  reading and the same package list as the scoping study's `census.py`. Papers that bring their own
  class file count as one class, and papers that bring their own package files are kept apart from
  those that do not. Among equally frequent combinations, the one that appears first in the sample's
  order goes first.
- **The paper that stands for a combination** is the first one in the sample's order behind whose
  preamble the real pdfTeX accepts the sample article without an error. The preamble is everything
  before `\begin{document}` in the paper's main file. The files it loads from the paper's own folder
  come with it. If no paper of the combination works, the combination is reported as missing.
- **Only the real pdfTeX decides this.** A paper is never exchanged because of what the Coq pdfTeX or
  the comparison does with it.
- **Missing recordings.** The shares are always out of 20. Suppose m recordings are missing. The
  lowest possible count takes them as equal to nothing. The highest possible count adds 2m, because
  each missing one could equal one other that now stands alone. The test passes only if the lowest
  count passes, and stops the route only if the highest count still does. The same holds within a
  document: the missing documents count as 0 of 10, or as 10 of 10.

Papers are named here by their place in sample 1, from 1 to 200.

## Checks on the recorder itself

- The recorder is the extracted program with added logging. The logging must not change what the
  program does. So on every measured document, everything it writes must be, byte for byte, the
  beginning of what the real pdfTeX writes.
- Two recordings of the same document must be equal.
- Planted differences must be found, and nothing else. Three copies of the plain article are used:
  one with an extra macro that nobody uses (no command may differ), one with another value of
  `\tolerance` (only the commands that break a paragraph into lines may differ), and one with
  `\emph` redefined (only `\emph` may do different work).
- A document that stops at an unmodelled function before its last command is reported as
  missing. It is not replaced by another one.

## What the hand-written articles showed

They were used to find errors in the recorder and in these rules. Changes made because of them:

- The end of a recording was moved from "the main loop asks for a token" to "the next character
  is fetched". Otherwise a command that ends in an empty macro runs into the next one.
- Memory cells that are handed out during a recording are treated as new, even if the same cell
  was used and freed earlier in the same recording.
- The references are settled first. Otherwise `\ref` and `\cite` print a warning that contains the
  line number.

An independent reader then checked the recorder and the comparison. The first version could miss
differences: it did not note repeated reads or what came in from files, it named the cells of the
font table too loosely, and it applied the rules for numbers to every number. All of this is
corrected above.

The planted differences, with the corrected rules (30 recordings per article: ten commands, three
uses each):

- **The same article recorded twice.** The two sets of files are equal byte for byte.
- **An extra macro that nobody uses.** All 30 do the same work as in the plain article. In a first
  try two of them differed, the first `$x+1$` and the first `\footnote`. They load fonts and print
  the line number to the log, and the extra macro had moved the text down by one line. This is why
  every article now starts on line 2000.
- **Another value of `\tolerance`.** All 30 do the same work. The changed number is seen where
  pdfTeX reads it, in `\footnote`. The paragraphs of the sample fit on one line, and pdfTeX does
  not look at `\tolerance` then.
- **`\emph` redefined.** The three uses of `\emph` are reported as different, and no others.
- **The reader's two articles.** They differ in `\section{122}` against `\section{121}`, and in two
  versions of `\emph` that write the same numbers but read different ones. All uses of these two
  commands are reported as different, and no others.

In all these runs, every byte written by the recorded program is what the real pdfTeX writes at
that place.

With the corrected rules, the plain article (`\documentclass{article}` and nothing else) gives this
for the third use against the second:

- 7 of the 10 commands do exactly the same work: `\emph`, `\textbf`, `$x+1$`, `\cite`, `\ref`,
  `\label` and the end of a paragraph. Between 3 and 7 of the numbers they read differ. Examples are
  the line number, the height of the page so far, and an address that is only carried along.
- `\footnote` differs at 6 of 323,000 entries, `\section` at 4 of 299,000, `\item` at 2 of 91,000.
  There are two causes. `\footnote` and `\section` print their number, so they look up the digit 3
  in tables where the second use looked up the digit 2. `\section` and `\item` ask whether the page
  is full, and the answer depends on how much is on it.

The 7 of 10 lies between the two lines: the approved text asks for 9 to pass, and stops below 5.
Two more articles gave the same 7 commands, one with `amsmath`, `amssymb` and `graphicx`, one with
`hyperref`.

The articles were also compared with one another, at the third use. There are only three different
preambles (plain, `amsmath`+`amssymb`+`graphicx`, `hyperref`), so this shows that the comparison
works and says nothing about real papers:

- all three do the same work in `\emph`, `\textbf` and at the end of a paragraph;
- `$x+1$` differs only with `amsmath`+`amssymb`+`graphicx`; `\cite`, `\ref`, `\label` and `\item`
  differ only with `hyperref`;
- `\footnote` and `\section` are different in all three.

At first the run of the `hyperref` article stopped after the last recording, but before the first
page. `docs/v27/spike/hb/packages/README.md` says why. Since 26 December 2026 it reaches the first
page like the others.

## A rehearsal on twelve longer hand-written articles

On 26 December 2026 the whole test was rehearsed on twelve articles, still without a real paper. Their
preambles imitate different kinds of papers: plain `article`, a 1990s `\documentstyle` article, and
typical set-ups for mathematics, machine learning, physics, astronomy, engineering and linguistics,
with up to 17 packages. All twelve ran to the first page, and every byte they wrote is real pdfTeX's.
The author of these rules chose the preambles, partly to be different from one another. So the
numbers below are not an estimate for real papers.

**Within an article** (third use against second): 7 of the 10 commands do the same work in eleven
articles, 8 in one. This neither passes nor stops.

- `\section` and `\footnote` differ in all twelve, `\item` in nine, `\label` in two.
- `\footnote` differs because it prints another digit. The other causes seen are: the test whether
  the page is full, a stack that reaches a new record height, and section numbers in Roman numerals.
  A longer number gives `\label` one more character to copy.

**Between articles** (third use): the number of articles, out of twelve, that do the same work as at
least one other.

| Command | Articles |
|---|---|
| `\label` | 6 |
| `\emph`, `\textbf`, end of a paragraph | 4 each |
| `$x+1$`, `\cite`, `\ref`, `\item` | 2 each |
| `\section`, `\footnote` | 0 |

The median share is 2 of 12, or 0.17. On real papers a median below 0.5 stops the route.

Fonts are one cause. The four articles that agree on `\emph`, `\textbf` and the end of a paragraph
all use TeX's standard fonts at 10 points. LaTeX builds the name of a font character by character,
so another font means other steps, and every font has its own tables. Packages are the other cause:
`hyperref` and `cleveref` change what `\label`, `\ref` and `\cite` do.

Under the approved comparison, no command matches anywhere, neither within one of the twelve articles
nor between two of them.
