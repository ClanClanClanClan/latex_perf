# AI-0c, parts 2 and 3: the test documents and the answers given before compiling

**The result is in `REPORT.md`: gray.** Below is the text as it was committed before any
document was compiled, unchanged. Three things in it turned out to be wrong or incomplete:

- Real pdfTeX can end a page after an empty `\write` at small positive page heights too,
  not only at negative ones.
- The answer to `h2-label`, NOT READY in all three tables, is wrong by the statements' own
  definition: the document depends on the layout. The tables are left as they were.
- The "why" column of `answers-agreed.tsv` is mostly empty, by a slip in the script that
  merged the tables. The reasons are in `answers-first.tsv` and `answers-second.tsv`.

---

This folder holds the second and third parts of the test whose first part is described
in `../AI-0c.md`. Read that note first: it explains "decided", "layout-dependent",
"permitted" and the reference procedure.

The commit that adds this folder is the record that the answers existed before any
document was compiled. The results of the reference procedure are added by a later
commit, in `results/`, with a report.

## What is here

- `battery/`: 56 small LaTeX documents. Six existed before the test (`h1-multipass`,
  `h2-thepage`, `h2-thepage-body`, `h2-label`, `m2-catcode`, `m2-recut`; unchanged
  copies are in `witnesses6/`). Fifty were written for the test by `gen_battery.py`.
- `battery.tsv`: the list, with the situation each document belongs to and one line on
  what it probes.
- `answers-first.tsv` and `answers-second.tsv`: two sets of answers, written by two
  readers who did not see each other's work. Neither reader compiled anything. The
  second reader's doubts are in `answers-second-notes.md`.
- `answers-agreed.tsv`: the answers the test is graded on. A column says, for each
  document, whether both readers gave the answer or how a difference was settled.
- `standins/` and `standins.tsv`: nine extra documents. Each forces, in real pdfTeX, the
  other layout that a layout-dependent answer speaks of, and comes with a prediction.
  They are not part of the 56.
- `tools/`: the two small scripts that run the reference procedure and compare.

## The five situations

| | situation | documents | the simplest one |
|---|---|---|---|
| A | the `.aux` file settles after one, two or three runs | 9 | `a01-one-run` |
| B | the `.aux` file never settles | 8 | `b01-q1` |
| C | `\thepage`, the footer or the running head redefined in the body | 15 | `h2-thepage-body` |
| D | `\label`, `\ref`, `\pageref` with undefined commands behind `\protect` | 12 | `h2-label` |
| E | `\catcode` changes inside the argument of `\emph`, `\textbf`, `\label` | 12 | `m2-catcode` |

The simplest document of each situation was named when the documents were written,
before any answer. It is not changed afterwards.

## What an answer is

For each document, one of:

- READY: the reference procedure ends without error and writes a PDF, under every
  permitted layout.
- NOT READY: it fails, with the same exit code, the same PDF flag and the same first
  error under every permitted layout.
- OUTSIDE: the result depends on the layout. The answer names two permitted options at
  one layout decision that lead to different results, and says what real pdfLaTeX is
  expected to give with its own layout.

"Permitted" follows the owner's decision of 24 December 2026. READY and NOT READY must
hold under the wide meaning. OUTSIDE is claimed only where the two options are also
permitted under the narrow meaning. A document on which the two meanings disagree is
marked in the column "for the owner".

## What the answers are not

No program applied the method. Two readers read each document and LaTeX's own source,
and argued what every permitted layout does. This is what part 3 asks for. It shows
what a method that knows nothing about layout could answer. It does not show that such
a method can be built.

The first version of the designed method does not handle running heads, floats or
`multicol`. Where an answer is READY or NOT READY for a document with a running head,
the table says so: that version would answer OUTSIDE there.

## Where the two readers stood before compiling

They gave the same answer on 53 of the 56 documents: 25 READY, 22 NOT READY and 6
OUTSIDE. On three documents the first reader had answered READY or NOT READY and the
second OUTSIDE. In all three the second reader named a permitted layout that the first
had missed, so the agreed answer is OUTSIDE.

- `b08-page-oscillation-error`: a paragraph of two words may be broken between them, and
  a label can then land one page later.
- `b01-q1` and `c08-fails-on-page-two-one-line`: both rest on one fact. At the end of
  every document, `\clearpage` puts an empty `\write` and then an empty box on the page.
  By the statements' own definition the page may end between the two, and ending it
  there ships one more page that holds only a `\write`. In `c08` that page is page 2 and
  its footer fails. In `b01-q1` it is the only page of the confirming run, so the run
  writes a PDF where pdfTeX's own layout writes none.

The second fact matters for the result. `b01-q1` is the simplest document of situation B,
and it is the project's own example of an `.aux` file that never settles. Real pdfTeX
ends a page at that place only if the page height is negative. So the two meanings of
"permitted" agree there only by a value no real document has. This is brought to the
owner with the results; it is not settled here.

## How the answers are graded

Each document is compiled by the project's reference procedure, unchanged
(`scripts/tools/_oracle.py` of the main branch, on the pinned TeX Live image).

- A *contradiction* is a READY answer for a document that does not compile, a NOT READY
  answer for a document that compiles, or a NOT READY answer with the wrong exit code or
  PDF flag. OUTSIDE contradicts nothing.
- The first error message and the number of runs are compared too, and every difference
  is reported.
- For each OUTSIDE answer, the result expected from pdfLaTeX's own layout is compared
  with the reference, and the stand-in that forces the other layout is run.

The test passes if there is no contradiction and the simplest document of each
situation has an answer other than OUTSIDE. It is killed if, in one situation, every
document that produces a page can only be answered OUTSIDE. Anything else is gray and
goes to the owner.
