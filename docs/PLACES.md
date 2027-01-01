# Where a finding is: the option `--places`

The command-line program can print where in the text a finding is. It does so
only when asked, with the option `--places`, and only for the rules that were
checked for it. This page says what is printed, how to read it, and what it
does not tell.

A word first. A *finding* is one line of the program's output: a rule, a
severity, a count and a message. The *count* is how many items the rule saw.
A *place* is a range of bytes of the text that holds one of these items.

## The two forms

```
validators_cli --places FILE
validators_cli --places --advisory FILE
```

The first form is the plain run. The second is the advisory run, which adds the
style rules that the plain run leaves out. The order of the words is fixed:
`--places` first, then `--advisory`, then the file. Any other order is refused
as a wrong command line.

The rules that are still being tried out ("pilot" rules) are reached as before,
by setting a variable:

```
L0_VALIDATORS=pilot validators_cli --places FILE
```

The option exists in these two runs only. It does not exist for the other
options of the program, and the web service does not print places.

The help text of the program does not name the option. This is on purpose. The
help text is printed when the program cannot make sense of its command line,
and a new line in it would have changed what the program prints without the
option. This page is the description.

One wrong command line does not print the help text. `validators_cli --places`
with no file is read as a file named `--places`, and the program reports that
it cannot read that file.

## What is printed

Each form prints exactly what the same run prints without `--places`, on the
same two streams and with the same exit code. After a finding it adds one line
for each place of that finding.

One variable is not honoured. `L0_APPLY_FIXES=1` makes the plain run print the
text, with the corrections it applies, in place of the findings. With
`--places` the variable has no effect: the findings and their places are
printed for the text as it is.

A text of six lines (the fourth and the sixth hold a tab):

```
Hello  world ,  this is "quoted" text.
See page \ref{sec:intro} for details...
\begin{verbatim}
keep	this
\end{verbatim}
A tab	here.
```

What `validators_cli --places paper.tex` prints for it (the fields are
separated by a tab):

```
STRUCT-003	error	2	Tab characters found
  AT	100	101	paper.tex:4:5
  AT	126	127	paper.tex:6:6
VERB-002	info	1	Tab inside verbatim – discouraged
STRUCT-005	info	1	Document structure: 0 parse errors, 0 labels, 1 refs
REF-001	error	1	Undefined \ref / \eqref label after expansion
REF-006	info	1	Page reference uses \ref not \pageref
  AT	48	53	paper.tex:2:10
TYPO-001	error	2	ASCII straight quotes (" … ") must be curly quotes
  AT	24	25	paper.tex:1:25
  AT	31	32	paper.tex:1:32
TYPO-005	warning	1	Ellipsis typed as three periods ...; use \dots
TYPO-010	info	1	Space before punctuation , . ; : ? !
  AT	12	14	paper.tex:1:13
TYPO-016	info	1	Non‑breaking space ~ missing before \cite / \ref
  AT	47	48	paper.tex:2:9
TYPO-018	info	2	Multiple consecutive spaces in text
TYPO-037	info	1	Space before comma
  AT	12	14	paper.tex:1:13
```

## How to read a line with a place

Such a line starts with two spaces and the word `AT`. Then come three fields,
each after a tab:

1. The first byte of the place, counted from 0.
2. The byte after its last byte. So the place is the bytes from the first
   number up to, and not including, the second. The second number is always
   larger than the first.
3. The file, the line and the column of the first byte, with a colon between
   them.

About the third field:

- The file is the name as it was given on the command line. A path is printed
  as given too: for `sub/paper.tex` the field starts with `sub/paper.tex`, and
  the program makes no path absolute or shorter. The name comes last on the
  line, so a strange file name cannot shift the numbers before it.
- Lines and columns are counted from 1.
- The column is counted in bytes, not in characters. A letter with an accent
  is two bytes in UTF-8, so a column can be larger than the number of
  characters before it.
- A line ends at a line feed only. In a file with Windows line ends the
  carriage return is the last byte of its line. A carriage return alone does
  not end a line.

The places of one finding are printed in rising order, and a place that occurs
twice is printed once.

A finding line never starts with two spaces. So removing every line that starts
with two spaces, `AT` and a tab gives back the output of the run without the
option, byte for byte.

A place that did not lie inside the file would be printed with line 0 and
column 0. The program never hides a place it was given. No such line has been
seen, and the check described below fails if one appears.

## Which rules show a place

Only the rules on one list show a place. The list is the function
`places_shown` in `latex-parse/src/validators_common.ml`. The same names stand
in `latex-parse/live/places_expected.txt`, one per line, and a test fails if the
two differ.

A rule that is not on the list reports as before, without a place. In the
example above VERB-002, TYPO-005 and TYPO-018 are such rules.

How a rule came onto the list. A place is taken from something the rule already
computes: the byte range of a correction it offers, or of a suggestion. A
program, `latex-parse/live/places_census.ml`, then tried every such rule on
short hand-made texts (`latex-parse/live/places_inputs.txt`). Among them are
texts with two items, texts with two items on one line, texts with a dollar
sign in a comment or in verbatim text next to an item, and texts written to
show a fault that a review had found in one rule. A rule is on the list only
if all of this held on its texts:

- it showed a place;
- every place lay inside the text;
- no finding had more places than its count;
- replacing the bytes of any one place by spaces (or by the letter x) made the
  count of the rule drop by exactly one.

Every other rule shows no place. The head of the program explains the checks in
full.

## What a place does not tell

- **No place does not mean no problem.** A finding without a place is as valid
  as before.
- **A finding can have fewer places than its count.** The count is the full
  number of items. A place is shown only for an item for which the rule offers
  a correction or a suggestion with some width. A correction that only inserts
  text has no width and gives no place.
- **A place need not be the full extent of the problem.** It is the range the
  correction or the suggestion touches.
- **A suggestion made of several edits gives one place**, from the first byte
  it touches to the last. This is always one piece of the text, for example a
  command with its argument, or an environment. The piece can be long.
  MATH-025 suggests another name for an environment, so its place runs from
  the name after the opening command to the name after the closing command,
  however long the environment is. The line and column are those of the start.
- **Places can lie inside protected text.** In the example STRUCT-003 shows the
  tab inside the verbatim block (byte 100). The correction is withheld there,
  as in a comment, but the place is taken before that filter. This holds for
  the rules that offer corrections. A rule that offers suggestions shows a
  place only for the suggestions it still holds after its own filter;
  `--list-candidate-fixes` may list fewer.
- **In a file with Windows line ends SPC-002 marks the carriage return of each
  empty line.** The rule reports a line that holds only white space, and it
  counts the carriage return as white space. So its place is that one byte.
- **TYPO-002 leans on TYPO-003.** TYPO-002 reports two hyphens. In three
  hyphens it counts two pairs and has one correction for them. With `--places`
  this is never printed: TYPO-003 reports the three hyphens, and the program
  then drops the finding of TYPO-002, because the two rules are declared
  rivals. One text of the input file fails TYPO-002 on the day that stops.
  A run with `--layer l0` does not drop rival findings. It prints that count
  of two, as it did before this option existed, and it prints no places.
- **The checks were made on short hand-made texts**, not on real papers.
- **The list rests on tests, not on a proof.** A rule is on it because it held
  on every text that was tried. Whenever a text was found on which a rule
  failed, the rule was taken off, and the text was added to the input file.
  A text on which a listed rule fails may still exist.

## For an editor

An editor usually counts lines and columns in other units than bytes, and ends
a line at a carriage return too. The module
`latex-parse/live/text_position.mli` turns a byte number into a line and a
column in bytes, in characters or in UTF-16 units, under both ways of ending a
line. The command-line program does not use it. The program that made the
list checks, on every place it sees, that the two give the same line and
column.
