# Paragraph test: rules

Status: rules only, written on 26 December 2026 before any paragraph of a real paper was looked at.
No paragraph is drawn yet, and neither the prototype nor the instrumented pdfTeX is built. This test
starts only if the reuse test (`docs/v27/spike/reuse-test/RULES.md`) does not stop the route.

## The question

The plan is to prove once what a piece of LaTeX does, and to reuse the result with other text. Then
the text is only known approximately when the paragraph ends and pdfTeX breaks it into lines. Can
that step still be described well enough for the rest of the document to go on?

Example: `\emph{some words}` stands in a paragraph. The reusable result does not know the words, only
that there are between one and nine of them, and roughly how wide they are.

The approved test (7 November 2026) takes 100 paragraphs from sample 1. An unproved prototype
describes each paragraph approximately, breaks it into lines on that description, and is compared with
what the real pdfTeX did. A paragraph succeeds if

- (a) the prototype shows that pdfTeX cannot stop with an error in this step, and
- (b) it gives a usable answer for each value the following text can look at: the depth of the last
  line, the number of lines, the kind of the last item, and the last space and last penalty. Usable
  means at most 64 different cases, none of them "unknown".

**Pass** needs at least 90 of the 100 paragraphs. Fewer than 50 **stops** the route.

## What is approximate

As approved: the width of every box that came from the argument of a command becomes a range of 10 %
either way, and the number of words of each argument a range from one to three times the real number.

Settled here:

- **"Came from an argument"** is decided by pdfTeX's own bookkeeping. An item of the paragraph came
  from an argument if pdfTeX was reading the text of a macro argument when it made the item. If
  arguments are nested, the outermost one counts. Text typed directly into the paragraph is known
  exactly.
- **A stricter reading is reported beside it.** Many paragraphs may contain no argument at all. For
  them the approved test asks nothing new. So every paragraph is also tried with all its text treated
  as an argument. The approved reading decides the result. The report says how many of the 100
  paragraphs contain an argument.
- **Width of the answers.** An answer such as "between 1 and 40 lines" counts as usable under the
  approved text, although it may help little. The report therefore also gives how wide the answers
  are.

## How the 100 paragraphs are drawn

- **Sample 1 only**, the first 200 papers of the project's fixed order.
- Python's `random.Random(20261226)` shuffles the places 1 to 200. The papers are taken in that order,
  and one paragraph is drawn from each until there are 100.
- The paper is run by an instrumented copy of the real pdfTeX, as often as its references need, at
  most three times. The last run counts. A paper that does not compile is skipped and listed.
- **A paragraph** is anything that pdfTeX breaks into lines between `\begin{document}` and the end of
  the run. That includes headings, footnotes, captions, list items and bibliography entries. All of
  a paper's paragraphs are equally likely. The same random generator draws the number.
- The instrumented copy is built from the sources of the pinned pdfTeX. It must write the same log
  and the same PDF as the pinned one, for each of the 100 papers.

## Checks on the prototype

- The real result (number of lines, depth, last item) must lie inside the prototype's answer, for
  each paragraph. One miss means the prototype is wrong, and it is repaired before anything counts.
- The same must hold for texts that fit the approximate description but differ from the real one:
  other widths within the range, other numbers of words.
