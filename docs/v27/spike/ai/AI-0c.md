# AI-0c, part 1: what the Coq statements say

A short note for the owner, written 2026-12-18. The owner's decisions of 2026-12-24 are
recorded in section 2. A review on the same day corrected the text, and appendix D says
what changed. The note is meant to be read from start to finish without
opening any other file. "AI-0c" is the label of the third of the three cheap tests
chosen on 6 October. "I" is the assistant that wrote the statements, and "you" is the
owner.

## 1. The point, in six sentences

1. **The question.** LaTeX compiles a document in several runs, and it runs macro code
   every time a page is finished. Can a method that never computes line breaks or page
   breaks still say, correctly, "this compiles" or "this fails, for this reason"?
2. **What part 1 was.** Write down in Coq what "correctly" means. No proof was asked for.
   The only criterion was that Coq accepts the statements.
3. **Where it stands.** Coq accepts them, so part 1 meets its criterion. Beyond what was
   asked, the two theorems that show the statements mean what we want are proved.
4. **What it is not.** Nothing here is about a real document yet. The statements speak of
   "any program that behaves like this", and pdfTeX is to be plugged in later. Parts 2
   and 3, which use real documents, have not started.
5. **Why it took so long.** The statements and their theorems have not changed since
   24 November. The seven review rounds since then worked on the checking script, on
   guard examples (until 26 November), on measurements and on prose. No round ended
   without a serious remark.
6. **What was decided.** This note put five choices to you, each with a recommendation
   (section 2). On 24 December 2026 you accepted all five. That means no change of the
   Coq, one review of this note, and then the actual test.

## 2. The five choices at a glance

**Decided on 24 December 2026: all five recommendations are accepted.** Section 8 gives
each choice in full, with an example.

| | the question | recommendation (accepted) | can it change the result of the test? | can it be undone later? |
|---|---|---|---|---|
| 1 | Which layouts must an answer hold for: every layout TeX's rules allow, or only those its optimiser can produce? | Use both. A positive result counts only under the first, a negative one only under the second. | Only where the two disagree. Those cases come to you. | No proof has to be redone: every theorem is proved for both. A change made after grading must be reported as one. |
| 2 | Should layouts that make a box or a page taller than TeX's largest length be ignored? | No change for this test. | I expect not. The test's documents are small. | Changing it later means reworking the statements. |
| 3 | If two layouts fail in the same way but with a different first error message, does the document count as depending on the layout? | Yes. | Possibly, for documents that fail inside page-finishing code. | Yes. Both forms are proved. |
| 4 | What to do with a leftover condition that neither main theorem uses? | Leave it out of the grading now. Edit the Coq later, only if this route survives. | No. | Yes. |
| 5 | Accept that a document which reads TeX's internal numbers, or its own log, may be wrongly counted as depending on the layout? | Accept. | I expect not. | Changing it later means reworking a definition. |

Two smaller points were listed as open in the long note. I have settled them, and you
can still override me.

- One corner, never observed, where the order in which fonts are loaded could matter.
  It stays written down as a known limit.
- I will not build more guard examples for the statements (appendix B says what these
  are).

## 3. The test, and what its result leads to

**The method under test.** The project's route to a proved verdict while the author
types is this. Work out once, and prove, a summary of what each command does. Then
combine the summaries as the author types, without running pdfTeX. A summary knows what
a command does to TeX's state. It does not know where lines and pages break, because
that depends on the whole document. The test asks whether this ignorance is fatal for
the parts of LaTeX that depend on pages and on several runs: page numbers, running
heads, cross-references, the `.aux` file.

**The three parts.** They were fixed on 6 October, before any work.

1. Write the Coq statements. They must typecheck.
2. Fix a set of test documents: six existing ones and at least forty variants. They cover
   five situations:
   - a document that settles after one, two or three runs because it writes to its
     `.aux` file;
   - a document whose `.aux` file never settles;
   - `\thepage`, the page footer or `\markboth` redefined in the body;
   - `\label`, `\ref` and `\pageref` whose text contains undefined commands behind
     `\protect`;
   - `\catcode` changes inside the argument of `\emph`, `\textbf` or `\label`.

   Each document is compiled by real pdfLaTeX under our reference procedure.
3. Apply the method by hand to each document. The answer is READY, NOT READY or
   OUTSIDE ("I cannot say").

**The three possible results.**

- *The test passes* if the statements typecheck, the hand answers never contradict
  pdfLaTeX, and in each of the five situations the simplest document gets an answer
  other than OUTSIDE.
- *The test is killed* if, in one of the situations, every document that produces at
  least one page can only be answered OUTSIDE.
- Anything in between is *gray* and comes to you.

**What the result leads to.** If all three cheap tests pass, the research milestones of
this route open. If one is killed, this route is retired. The goal is not, and another
route is needed. A gray result stops the work until you decide.

The estimate for all three parts was one to two weeks of agent work. Part 1 alone has
taken five weeks.

## 4. Six terms

**A run.** One execution of pdfLaTeX on the document. Our reference procedure does up to
three runs and stops at the first one that ends without error. It then does one more run
to confirm, and that run gives the verdict. If all three runs end with an error, the
third one gives the verdict.

**Verdict and cause.** The verdict is "compiles" (no error, and a PDF was written) or
"fails" (with the exit code, and whether a PDF exists). The cause is the first error
of the run that gave the verdict: its message, the context lines TeX prints under it,
and the line number.

**A layout decision.** TeX has three places where it chooses among several options:

- breaking a paragraph into lines;
- choosing where the current page ends, which includes whether a footnote is split
  across two pages;
- cutting a box in two with `\vsplit`. `multicol` cuts its columns this way, and
  `longtable` uses it once at the start of a table.

At each place TeX's rules say which options are allowed, and an optimiser picks one of
them. For a paragraph, every space between two words is an allowed place to break, and
so is every hyphenation point. So "a break at every allowed place" is an allowed layout,
although the optimiser never picks it at a normal line width.

**A dictated layout.** We say a layout is dictated when pdfTeX is made to take given
breaks, with its optimiser switched off. Everything else runs as usual.

**pdfTeX with free layout.** The same program, except that at each layout decision any
permitted option may be dictated. This is the central object of the statements. The
reason is simple. The method under test does not compute line breaks or page breaks. It
cannot know which option pdfTeX really takes. Its answer is safe only if it holds for
every option pdfTeX could take.

"Permitted" has two candidate meanings, and choosing between them is choice 1.

- *Wide:* every option that TeX's rules allow.
- *Narrow:* only the options that pdfTeX's own optimiser picks for some values of its
  parameters (line width, tolerances, penalties, page height and so on).

One kind of layout is left out under both meanings (section 5 names a second). A layout
is called *absurd* if the decision itself produces a line, a box or a page of 32,768 pt
(11.5 m) or more, or one whose total stretch or shrink reaches that size. Absurd layouts
are ignored. Choice 2 is about this rule.

**A method, and a fair method.** A method looks at a document and answers READY, NOT
READY (with exit code and cause) or OUTSIDE. A method that secretly ran the whole
program would always be right and would tell us nothing. So the statements only count
*fair* methods. A fair method must meet three conditions.

- Its building blocks are sound (a list of conditions in the Coq). From them Coq proves
  that its answer is never wrong for pdfTeX's own layout.
- It starts its analysis at `\begin{document}` at the latest, and before TeX's first
  layout decision. It may not wait until the pages exist, which would amount to running
  the document.
- At every layout decision, its answer covers every permitted option, not just one.

(A fourth condition is a leftover that neither main theorem uses. Choice 4 is about it.)

## 5. What it means for a document to be decided

The Coq and the long note call this a PASS of the document.

**Statement.** A list of documents is *decided* if one fair method exists such that:

- its verdict never contradicts pdfLaTeX's on any test document (the cause is not
  compared here);
- on each document of the list, it answers READY or NOT READY, not OUTSIDE;
- each document of the list has `\begin{document}` exactly once in its main file, and
  every run gets past it;
- each document of the list terminates under free layout, whatever options are taken;
- no document of the list reaches a decision where a layout that is not absurd makes
  the Coq model of pdfTeX stop. (The model computes with exact 32-bit integers. It stops
  when a sum leaves that range. Real pdfTeX wraps around silently there.)

In the test, the list holds the simplest document of each of the five situations.

**What this buys.** This is the first of the two theorems. If a fair method answers READY
or NOT READY on a document, then every free-layout execution of the procedure that ends,
ends with the verdict the method gave. If the answer is NOT READY, it also ends with the
same cause. At least one such execution exists.

In one sentence: *the layout cannot change the answer.*

For a decided document, two kinds of layout are still not covered. The first is the
absurd layouts of section 4. The second is a layout that exhausts TeX's memory where
pdfTeX's own layout does not. This second exception is a sentence of the trusted prose
(section 7), and nothing checks it. It is not exotic: a layout with many more lines uses
more memory. For a document that is not decided there is a third kind: a layout on which
the Coq model stops. The theorem says nothing about such a layout, and the last
condition of "decided" is there to exclude it.

**Example.** A plain TeX file whose body is one paragraph of 4,000 words.

| layout | lines | pages | result |
|---|---|---|---|
| pdfTeX's own line breaks | 286 | 6 | compiles |
| one word per line | 4,000 | 80 | compiles |

The layout changes the number of pages and nothing else. This is the behaviour the
statement describes. The two rows were measured with real pdfTeX. The second was obtained
by setting the line width to zero, which makes pdfTeX itself break after every word.
Two layouts do not show that a document is decided. That is a claim about all layouts.
And this file is plain TeX with no `\begin{document}`, so by the third condition above it
could never itself be on a decided list. It only shows the behaviour.

## 6. What it means for a document to be layout-dependent

The Coq and the long note call this a KILL of the document. I avoid that word here,
because a layout-dependent document does not by itself kill the test.

**Statement.** A document is *layout-dependent* if, at one layout decision, two options
lead to different results. pdfTeX's own choice counts as one of the options. "Different"
means a different verdict, or the same verdict with a different cause.

Two side conditions keep the statement honest.

- A method that is allowed to see everything must be able to decide the document. This
  excludes documents on which even a full run gives no result, for instance because the
  Coq model stops.
- The comparison does not count if, in the run where the two options part, the first
  error on either side is an overflow of one of the memories that pdfTeX's own search
  for line breaks fills (main memory, string memory, font memory and the like; the Coq
  names seven). The search uses memory that a dictated layout does not use, so such an
  overflow could differ between the two for a reason that has nothing to do with the
  layout. Any other "TeX capacity exceeded", for instance too many nested groups, counts
  like any other error.

**What this forces.** This is the second theorem. If a document is layout-dependent,
every fair method answers OUTSIDE on it. No cleverness in the method can avoid it.

In one sentence: *the answer depends on the layout, so a method that ignores the layout
cannot give it.*

**Example.** An `article` with a `framed` environment that holds 1,100 words.

| layout | height of the same text in a plain box | result |
|---|---|---|
| pdfTeX's own line breaks | 1,171 pt | compiles, 3 pages |
| a break at every allowed place | 21,415 pt (7.5 m) | `! Dimension too large.` |

TeX stops with "Dimension too large" when macro code reads a length of 16,384 pt
(5.76 m) or more as a length, for instance in an `\ifdim` comparison. A box can be
taller, and nothing fails until its size is used. The `framed` package
typesets its content into a box and then measures the box. With a break at every
allowed place the box has about 1,785 lines, and the measurement fails.

The statement asks for two options at *one* decision. That was measured too. The box
holds ten paragraphs. With the first six broken at every allowed place and the others
left alone, the document compiles. With the first seven, it fails. So the line breaks
of the seventh paragraph alone decide the verdict. As far as a measurement can show, the
document is layout-dependent.

Compare with the 4,000-word paragraph of section 5. There the lines go straight onto the
page and nothing measures their total height. Here a package measures it. That is the
whole difference.

**What this means for ordinary papers.** Under the statements as they stand, a paper with
a long box whose size some package reads is expected to get OUTSIDE from every method
that knows nothing about layout. This is measured on constructed examples and depends on
details, such as where the box starts on the page. Measured examples exist for `framed`
and for a breakable `tcolorbox` under both meanings of "permitted", and for `longtable`
under the wide meaning only. "Long" is measured as well: a `framed` box of 600 words compiled
under every layout tried, and one of 1,100 words did not. A method that can bound the
number of lines of a paragraph could do better. Whether such a bound is feasible is the
question of another of the three cheap tests, the one on line breaking.

**Layout-dependent documents and the test.** The test is killed if, in one of the five
situations, *every* document that produces a page can only be answered OUTSIDE
(section 3). As the Coq grades it, a document counts toward that only if it is
layout-dependent. This is narrower than the line of section 3: a document that every fair
method must refuse because the model stops on some layout is graded open, and leads to
gray, not to a kill. The `framed` example belongs to none of the five situations.

**Neither decided nor layout-dependent.** A document can be neither. I call it *open*.
The main case is a document on which some layout makes the Coq model stop. It cannot be
decided. It is layout-dependent only if two other layouts give different results.

## 7. What is proved, what is only stated, what is trusted

**The one thing to keep in mind.** Every theorem in this folder has the form: *for every
program and every method that meet a list of conditions, such-and-such holds.* All of
these implications are fully proved. Nobody has shown that pdfTeX meets the conditions.
The Coq model of pdfTeX is not loaded anywhere in this folder. That was the task.

**Proved in Coq.**

- The two theorems of sections 5 and 6.
- A method that meets the conditions is exact. Where it answers, its answer is the
  model's result under the three-run procedure.
- The two meanings of "permitted" are ordered. A document decided under the wide meaning
  is decided under the narrow one. A document that is layout-dependent under the narrow
  meaning is so under the wide one. This is proved from assumptions that Coq does not
  check for pdfTeX. First, every narrow option is also a wide option, and likewise for
  the decisions where the model stops. Second, the bookkeeping that both statements
  carry (a set of reachable states, and the relation of choice 4) meets its conditions
  under the other meaning too. For "decided" it must also lie inside the bookkeeping of
  the wide meaning.

No proof is left open, and no axiom is added. Coq reports that the theorems rest on
nothing beyond its own built-in machine numbers and arrays.

**Shown on toy programs only.** "Decided" and "layout-dependent" are each established for
toy programs of a few lines. This shows the two statements can be satisfied. It says
nothing about pdfTeX.

**Only stated.** That a fair method exists for pdfTeX. That any real document is decided
or layout-dependent. Neither is proved. The measurements below grade some constructed
documents as layout-dependent, and that grade assumes the trusted prose is right.

**Trusted, which means written in prose and checked by nothing.**

- *What a layout decision is in pdfTeX, and what its permitted options are.* In the Coq
  this is a name with no definition behind it. Its intended meaning is about 770 lines
  of comment that cite pdfTeX's source line by line. A later milestone has to turn that
  comment into definitions. This is the largest trusted piece. Choices 1, 2 and 5 are
  about it.
- *That the Coq model of pdfTeX agrees with real pdfLaTeX wherever the model gives a
  result.* This is an explicit hypothesis of the theorems that mention real pdfLaTeX.
- *The usual base:* Coq 8.18 and its standard library, the operating system, and the
  tools the checking script calls.

**Measured, not proved.** To see how real documents behave under other layouts, 83 small
files were constructed and compiled with real pdfTeX in 292 variants, on two TeX
installations, with the same results on both. A variant imitates another layout by
changing a parameter inside the material, for instance a line width of zero. The
variants that move a `\vsplit` cut patch the package's macro instead. A script then
grades each document.

| what the measurements show | documents |
|---|---|
| layout-dependent under both meanings of "permitted" | 22 |
| layout-dependent under the wide meaning; nothing concluded under the narrow one | 6 |
| nothing concluded | 36 |
| helper files, not graded | 19 |

The 22 need a caution. Only one of them, the `framed` example, was measured at a single
decision. The other 21 fail when all their paragraphs are changed at once. Calling them
layout-dependent assumes that every layout in between also terminates, and that was not
measured. The 6 were each measured at a single decision: with one word per line
everywhere, pdfTeX's own cut compiles and the later cut fails.

Of the 36, 29 compiled under every layout tried, 6 have a layout on which the Coq model
would stop, and 1 ran out of time. No document is graded "decided", because that is a
claim about every layout and no finite set of runs can show it. These constructed
documents are not the test documents of part 2. They were built during the reviews to
probe the limits of the statements.

## 8. The five choices in detail

All five recommendations below were accepted on 24 December 2026. The text is kept as it
was written, because it gives the reasons.

Choices 1 and 2 are two faces of one fact. Free layout permits layouts that real pdfTeX
never produces. Allowing them is a safe over-estimate. It can make a method answer
OUTSIDE too often. It can never make it give a wrong verdict. The price is the one seen
in section 6: a document with a lot of text inside a measured box gets OUTSIDE.

### Choice 1. Which layouts count as permitted?

*The question.* Section 4 gave the two meanings, wide and narrow. Every theorem is proved
for both. Which one should the test use?

*The difference in practice.*

- Line breaking: the narrow meaning still permits a great deal. With a line width of
  zero the optimiser itself breaks at every allowed place.
- Page breaks: the narrow meaning moves them only by changing the page height.
- `\vsplit`: no parameter moves the cut, so the narrow meaning permits only pdfTeX's own
  cut.

*Which is more demanding.* By the ordering of section 7, "decided" is harder to reach
under the wide meaning, and "layout-dependent" is harder to reach under the narrow one.

*Measured.* On 6 of the constructed documents the wide meaning gives layout-dependent
and nothing was concluded under the narrow one. All 6 are layout-dependent only through
a `\vsplit` that cuts later than pdfTeX's own, which the narrow meaning does not
permit. One is a `longtable` of 100 rows with wrapped cells.

*Recommendation: use both, each where it is the more demanding.*

- A document counts as decided only if it is so under the wide meaning.
- A document counts as layout-dependent only if it is so under the narrow meaning.
- A document on which the two disagree comes to you, with the measurements.

This rule is mine. The long note asks you to pick one meaning, fixed before any document
is graded, and gives no recommendation. My rule needs no new proof, and it cannot
contradict itself: a document decided under the wide meaning is never layout-dependent
under the narrow one. That is proved, from the first assumption named in section 7. Its
cost is that both conclusions are harder to reach, so more documents come to you. Today
that would be the 6 constructed documents above. For the test I expect few: its five
situations turn on page numbers and on the `.aux` file, and both meanings let page
breaks move. If you change this choice later, no proof has to be redone. But a change
made after seeing part 2's grades can turn a result, which is why the long note asks
that the meaning be fixed before any document is graded. Such a change would have to
be reported as one.

*A variant I do not recommend now.* The narrow meaning could use fewer parameters, for
instance the tolerances and penalties but not the line width. Whether the many-line
layouts would then stop being permitted is not known. Nobody has measured it: the
measurements here imitate other layouts by a line width of zero. And what the optimiser
can produce at a known line width is the question of the line-breaking test, not of
this one.

### Choice 2. Should layouts with impossibly large boxes be ignored?

*Two sizes.* 16,384 pt (5.76 m) is the largest length TeX accepts in most places
where macro code reads a length.
32,768 pt (11.5 m) is the largest size the Coq model can hold.

*What the statements do today.* A layout is ignored as absurd only if a single decision
itself produces a line, box or page of 32,768 pt or more. Everything else counts. That
has two consequences.

- *A box between 16,384 pt and 32,768 pt.* Real pdfTeX stops with "Dimension too large"
  if a package reads the box's size in one of the ways TeX tests. Most ways are tested,
  not all. The document is then layout-dependent. This is the
  `framed` example.
- *A box above 32,768 pt that is built from normal lines.* The Coq model stops. The
  document cannot be decided. It is open, unless two other layouts give different
  results; then it is layout-dependent. Example: 3,000 words in one `\vbox`.
  pdfTeX's own layout gives a box of 2,575 pt. With one word per line, real pdfTeX
  prints the height as -29,541 pt and ends without error.

*The question.* Should these layouts be ignored as well, by calling a layout absurd as
soon as any box or page it leads to passes 16,384 pt?

*What each answer changes.*

- *Yes.* The `framed` example, the `longtable` example and the 3,000-word box could be
  decided. But the definition of a fair method changes, because it changes what a
  method has to cover. The two theorems and their guards would have to be redone. My
  estimate is several days of work and one more review.
- *No, as today.* A document with enough text in a measured box is layout-dependent or
  open. Every method that knows nothing about layout answers OUTSIDE on it.
- *A middle answer.* Ignore only boxes above 32,768 pt. That would free the 3,000-word
  box and not the `framed` example. It needs the same rework.

*Recommendation: no change for this test.* The long note recommends the same, because
the present rule can exclude a document but never give a wrong verdict. I add two
reasons. The five situations of part 2 use small documents, and I expect none of their
layouts to come near 16,384 pt. And the real question behind this choice is how many
lines a paragraph can have, which belongs to the line-breaking test. I would reopen the
choice after that test.

### Choice 3. Is a different error message alone enough?

*The question.* Two permitted layouts both fail, with the same exit code and no PDF, but
the first error message is not the same. Is the document layout-dependent?

*Example (measured).* A document whose page footer raises an error on every page. One
paragraph is set once with `\looseness=0` and once with `\looseness=1`, which asks TeX
for one line more. Both runs fail in the same way. But TeX reports the error at line 17
of the source in one run and at line 15 in the other, because the page ended at a
different point of the source.

*What each answer changes.* If yes, such documents are layout-dependent, and each one is
reported as "by the cause only". If no, they are open. They are never decided, because
"decided" fixes the cause too. So the choice only moves them between layout-dependent
and open.

*Recommendation: yes.* The product promises the exact cause. A method that cannot fix the
cause cannot keep that promise, and the statement should say so. Both forms are in the
Coq, each with its theorem. You only select. This is also the long note's
recommendation.

### Choice 4. What to do with a leftover of an earlier design?

*The question.* The statements still carry a relation that says when two states of the
program "look the same apart from layout", and a rule that a fair method must not tell
such states apart. Neither of the two main theorems uses either any more. Twelve small
supporting lemmas still do, among them the ordering of the two meanings for "decided".
What should happen to them?

*Why they exist.* In the first versions, fairness was defined through them. Since
mid-November fairness is defined directly, by the third condition of section 4: at
every layout decision the answer covers every permitted option. The older rule stayed
in the text.

*Why they can go.* Dropping the rule does not let an unfair method in. The theorem of
section 5 is proved without it, so the answer of any method that still qualifies cannot
be changed by the layout. This was tried on throwaway copies: with the rule emptied,
both theorems still build.

*The three options.*

- *Keep and grade it.* Part 3 must then define the relation for real pdfTeX and argue
  the rule for every document, although no theorem needs it.
- *Remove it from the Coq now.* This is not a small edit. On the trial copies twelve
  supporting lemmas stopped compiling: six when the rule is emptied, six others when
  the relation is. One of them is the ordering of the two meanings for "decided", which
  would have to be proved again. The names involved also appear
  on about 800 lines of the pinned restatements and 300 lines of the guard examples. My
  estimate is several days, and it reopens files that have been stable for four weeks.
- *Leave it out of the grading, and edit later.* Part 3 ignores the rule. The Coq stays
  as it is. The edit is made only if this route survives the three cheap tests.

*Recommendation: the third option.* Its cost is that the Coq statement then asks for a
little more than the test grades, namely a rule that neither main theorem uses. This
note records
that difference. The long note recommends removing the rule and does not say when. The
timing is my recommendation.

### Choice 5. Accept that pdfTeX's own search leaves traces?

*The question.* When pdfTeX searches for line breaks itself, it leaves traces that the
same breaks, dictated, would not leave. There are four: the internal numbers given to
fonts and strings, what is written to the log, the names of font variants, and how full
the string memory is. A document that reads such a trace can come out differently in
the two cases. The statements then count it as layout-dependent, although the layout is
the same. Accept this as a written limit, or remove it?

*Examples (measured).* The `microtype` package lets TeX stretch fonts slightly, and the
search then loads font variants for lines it never chooses. A document that tests the
internal number of a font compiles in one case and stops in the other. A second
document turns on TeX's paragraph tracing and reads its own `.log` file back. In two
runs that print the same page, byte for byte, it reads 39,957 lines in one and 1,799 in
the other.

*What each answer changes.* Accepting means a few documents may be counted as
layout-dependent for a reason that is not the layout. There are two ways to remove the
limit. One is to redefine a dictated layout so that it leaves the same traces, which is
new design work on the trusted prose of section 7. The other is to declare such
documents outside the proven subset.

*Recommendation: accept.* The error is on the safe side: such a document gets OUTSIDE,
never a wrong verdict. Mostly it concerns documents that read TeX's internal numbers,
or that read their own log with a tracing switch on. Two other cases exist: a document that loads the same font twice while
fonts are being stretched, and a document whose string memory is almost full. The long
note recommends accepting for font numbers. It was not restated when the other three
traces were found, so for those the recommendation is mine.

### Other points the long note settled, which you may override

Four of them concern documents.

- "TeX capacity exceeded" in the run where the two options part does not count as a
  difference, for the capacities that fill up over a run, such as main memory
  (section 6). An overflow in a later run, or of another capacity, still counts.
- At an allowed break point where the page is already too full, the page must end, there
  or at an earlier point, under both meanings of "permitted". Where no break is allowed,
  a page can still grow without limit (the A0 poster of appendix A).
- If the Coq model stops on a layout that is not absurd, the document cannot be decided.
  It is open unless two other layouts give different results. If the layout is absurd,
  it is ignored (sections 4 and 5).
- A constructed document is graded from all its variants together. If no variant gives
  a different result, nothing is concluded.

Six others concern the checking script and its bookkeeping. They change the answer on
no document.

## 9. What comes next

1. **Your answers.** Given on 24 December 2026: all five recommendations accepted.
2. **Two small edits.** They are in the commit that adds this note. The note sits next to
   the folder. Two sentences of the long note that the last review found wrong are
   corrected, each marked with the date. No Coq file changed. The checking script is
   run once on that commit, and the push happens only if it ends with "ALL OK".
3. **One review of this note** against the Coq. Before you saw the note, a first check
   held about 210 of its statements against the sources, and 20 were corrected. One
   review of the corrected text followed your answer, by two independent readers. They
   held about 370 statements against the Coq and the measurements. They found no fault
   in a Coq statement. They found 8 wrong sentences and 17 that said a little more, or a
   little less, than their source. All are corrected in this text, and appendix D lists
   the ones that touch what you were told about a choice. There is no second round.
4. **Push part 1** to its branch. No pull request. Merging stays yours.
5. **Parts 2 and 3.** Done on 24 December, inside the limit of one week of agent work.
   The result is gray: see `ai0c-part2/REPORT.md`. The owner accepted it on 25 December
   and the work goes on. The rest of this note was written before the result was known.

What the test can still conclude: any of the three results of section 3. I have no
prediction to offer. Part 1 found that long measured boxes are layout-dependent, but
none of the five situations is about such boxes.

## Appendix A. What 25 review rounds found

In each round, agents wrote or repaired the files and independent reviewers looked for
faults. A fault was graded high, medium or low. The rule was to push only after a round
with no high or medium fault. No round met it.

| rounds | dates | where the serious faults were | an example |
|---|---|---|---|
| 1 to 13 | 7 to 15 Nov | **In the statements.** They did not mean what we intended. | Round 1: the main theorem was true of a method that answers READY on every document. Round 6: a condition was already false while LaTeX loads `\documentclass{article}`, so the statement applied to no ordinary document. |
| 14 to 17 | 16 to 24 Nov | **In the prose that describes a dictated layout**; in how the statements treat "capacity exceeded" (rounds 15 and 16, the last faults that changed the Coq); and in the limit that is now choice 2. | Round 14: four faults in the paragraph that says what pdfTeX does when it is told which breaks to take. |
| 18 to 21 | 24 to 26 Nov | **In the checking script**, assuming someone tampers with the machine. | A source file replaced by a link. A forged object in git's store. A rogue program placed where the shell finds it first. |
| 22 to 25 | 26 Nov to 12 Dec | **Mostly in sentences about which documents the size limit of choice 2 reaches.** Rounds 22 and 24 each found one more fault in the checking script. | Round 22: the text said the main page is never affected, which is false for an A0 poster. Round 23: a breakable `tcolorbox` and a `longtable` are affected. Round 25: one sentence generalised from one 100-row table to all such tables. |

Two facts stand out.

- **The Coq stopped changing.** The last fault that led to a change in a Coq definition
  was found in round 16, and that change was made on 17 November. The statements and
  their theorems last changed on 24 November: one supporting theorem was restated and a
  list of names was reordered. Guard examples were added until 26 November. Since then
  every commit has changed only comments, the long note or the checking script.
- **The folder kept growing.** Between rounds 18 and 25 the long note went from 8,598 to
  19,313 lines, and the checking script from 1,948 to 5,720 lines. Each fix added text,
  and each round gave the next review more text to fault.

The rounds up to about round 17 found faults in what the statements mean. Rounds 18 to
21 tested whether a script resists a hostile machine, which does not bear on the
question of the test. Rounds 22 to 24 did find facts about documents: the measured
documents come from rounds 23 to 25. (The examples of choices 3 and 5 are older, from
rounds 12, 15 and 16, and the 3,000-word box was first measured in round 17.) But they were
settling choice 2 one sentence at a time, when the choice should have come to you.

## Appendix B. How the statements are guarded against later mistakes

Three mechanisms, all run by one checking script.

- **Pinned restatements.** Every cited theorem is restated in a separate file, and the
  exact text of every definition it uses is fixed there. A silent edit makes the script
  fail.
- **Guard examples.** Small theorems on toy programs that become false if one condition
  of a statement is weakened.
- **Identity of the files.** The script checks that it compiled exactly the files of the
  commit it names.

When the script prints "ALL OK", these checks passed for that commit. It does not say
that the statements are the right ones.

Two counts measure how well the guards work.

- Over the rounds, 161 weakened copies of the statements were built by hand. The script
  refuses all 161: 160 at the pinned restatements, and one earlier, at a theorem that
  no longer holds. For 120 of them a second theorem is also shown to become false; for
  114 of these it is a guard example.
- Later, a mechanical rule listed 825 ways to weaken three conditions: the "model does
  not stop" condition of section 5, the capacity condition of section 6, and the test
  that recognises a capacity error message.

| of the 825 ways | how it is covered |
|---|---|
| 66 | caught by a guard example, confirmed by building the weakening |
| 21 | settled by argument |
| 462 | a guard example exists for the group, but it was not tried against this particular weakening |
| 276 | no guard example. Only the pinning protects against these. |

The long note asked you whether to build guard examples for 28 of the 276. I have
settled this as no. No answer on any document depends on it, and the definitions have
not changed since November.

## Appendix C. Where things are

The folder is `docs/v27/spike/ai/ai0c/` on the branch `spike/v27165-ai-0c-statements`.
This note lives next to the folder, as `docs/v27/spike/ai/AI-0c.md`. It cannot go
inside, because the checking script requires the folder to hold exactly its own list of
files.

| file | what it is |
|---|---|
| `AI0c.v` | the statements |
| `Proofs.v` | the theorems about them |
| `Toy.v`, `Split.v`, `Holes.v`, `Sentinels.v` | toy programs and guard examples |
| `LoopTable.v` | a generated table that tests the three-run procedure |
| `Check.v` | the pinned restatements |
| `build.sh` | the checking script |
| `NOTE.md` | the long note: 19,313 lines, every review table and every line citation |

The long note is the audit trail. It is a record, not a reference. Its history sections
quote earlier wordings that later rounds withdrew, and its section 6 still lists the
five choices as open.

| in this note | name in the Coq | place |
|---|---|---|
| the three-run procedure | `LoopRel` | `AI0c.v` line 547 |
| verdict | `Verdict` | `AI0c.v` line 531 |
| the two meanings of "permitted" | `Legality` | `AI0c.v` line 797 |
| the permitted options at a decision | the field `dout`, and the comment above it | `AI0c.v` lines 909 to 1682 |
| a decision where the model stops on a layout that is not absurd | the field `dstuck` | `AI0c.v` line 1800 |
| fair method | `Treatment` | `AI0c.v` line 4495 |
| decided | `ai0c_pass_stmt` | `AI0c.v` line 4535 |
| what "decided" buys | `pass_meaning` | `Proofs.v` line 4652 |
| two options with different results | `DecisionSplit` | `AI0c.v` line 4694 |
| layout-dependent, and its verdict-only form | `ai0c_kill_stmt`, `ai0c_kill_v_stmt` | `AI0c.v` lines 4713 and 4722 |
| what "layout-dependent" forces | `kill_of_decision_split` | `Proofs.v` line 4690 |
| the order of the two meanings | `pass_stmt_mono`, `kill_mono` | `Proofs.v` lines 5192 and 5167 |

## Appendix D. What the review of 24 December changed

You accepted the five recommendations on the text as it stood before this review. Seven
corrections touch what that text told you. None changes a recommendation, in my
judgement. If you see it differently, say so and the choice is open again.

1. *Choice 1, the way back.* The text said you can change this choice after part 2
   "without redoing anything". True for the proofs. But a change made after seeing the
   grades can turn a result, so it would have to be reported as a change.
2. *Choice 1, the six documents.* The text said the two meanings "disagree" on six
   constructed documents. Exactly: they are layout-dependent under the wide meaning, and
   nothing was concluded under the narrow one.
3. *Choice 4, the cost of removing the leftover now.* The text said no proof uses it and
   that six lemmas break without it. Exactly: neither main theorem uses it, and twelve
   small lemmas break. Removing it now is dearer than the text said, which speaks for the
   option you accepted.
4. *"TeX capacity exceeded".* The text said it never makes a document layout-dependent.
   Exactly: only an overflow of the memories that the line-break search fills is set
   aside, and only in the run where the two options part.
5. *"Decided" has one more condition.* The document must hold `\begin{document}` exactly
   once in its main file, and every run must get past it. A document that stops in its
   preamble can therefore not be decided.
6. *The kill line.* As the Coq grades it, only layout-dependent documents count toward a
   kill. The line fixed on 6 October is wider: it counts every document that can only be
   answered OUTSIDE. Where the two differ, the result is gray and comes to you.
7. *The ordering of the two meanings.* Its second assumption is not about the leftover
   rule. It is about the bookkeeping both statements carry (section 7).
