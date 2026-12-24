# Notes on the 56 answers (second reader)

Nothing was compiled. Every answer comes from reading `latex.ltx` and `article.cls`
(the 2026-11-01 copy) and from TeX's rules.

Counts: 25 READY, 22 NOT READY, 9 OUTSIDE.

## Where I was unsure

### b01-q1 and c08: both rest on one fact about the top of a page

The fact: TeX puts a glue at the top of each page, in front of the first box. Normally a
page cannot end there. It can when a `\write` or a mark comes before that box, because TeX
then sees "a glue after an item that is not thrown away". This is the known reason why a
`\write` in front of a box that is too tall gives an empty page.

`\clearpage` always builds exactly this: it adds an empty `\write`, then an empty box.
So in every document there is one more place where a page may end, and ending it there
ships an extra page that holds only that `\write`.

- For most documents the extra page is harmless, so I kept READY.
- c08: the extra page is page 2, and its footer fails. So I answered OUTSIDE.
- b01-q1: in the confirming run nothing is typeset, and this is the only place where a
  page could be shipped at all. So I answered OUTSIDE.

If this place is not counted as a place where a page may end, then c08 is READY (2 runs)
and b01-q1 is NOT READY with exit code 0, no PDF and no error (2 runs).

For b01-q1 I am also relying on what pdfTeX itself does in the confirming run: the label's
`\write` sits on a page without any box; `\clearpage` keeps the `\write` and throws its
empty box away; at the very end TeX forces the page out, but LaTeX only stores it. So no
page is shipped, the label is lost, and the run prints "No pages of output".

### b08: OUTSIDE only because a two-word line may be broken

With pdfTeX's own line breaks the label is on page 2 in every layout, and the confirming
run always stops (NOT READY, rc 1, "B8 witness: label on page 2." at l.8, 2 runs).
The label reaches page 3 only if "line one" or "line two" is broken between its two words,
which the rules permit and pdfTeX would never do. If line breaks like that are not meant
to count, the answer is NOT READY.

### d07: only the text of the printed `.aux` line differs

Every layout fails in the same place (line 2 of the `.aux`, same message). What changes is
the page number inside that line, which TeX prints under the message. The task says a
different context line is a different cause, so I answered OUTSIDE. If only the message
and the line number count, d07 is NOT READY, exactly like h2-label.

### c06, c13, d07: what real pdfLaTeX gives

The OUTSIDE answers do not depend on this, but the numbers I give do (l.17, l.40, page 3).
I worked them out by hand from the font's width table: each filler paragraph is four
lines, and a page holds 46 lines. So pages end inside paragraph 12, after paragraph 23 and
inside paragraph 35. If the reference machine breaks the paragraph differently, these
three numbers change.

### e03 and e04: the first undefined command is `\e`

`\label` does not run its argument, it expands it while preparing its `\write`. So the
`\catcode` change never happens, and the first undefined command met is the `\e` of
`` `\e ``, before `\relaxe` is reached. I checked that `latex.ltx` never defines `\e`.
Both documents fail the same way.

### h2-label: the deciding run fails at `\begin{document}`

Run 1 fails at `\end{document}`, when the `.aux` is read back (TeX shows
`<argument> a\zzz`). Runs 2 and 3 fail earlier, at `\begin{document}`, on the same `.aux`
line (TeX shows `<argument> r@a\zzz`), and never reopen the `.aux`. The cause I give is
the one of run 3.

### c10 and c13: the top context line

The failure is in the header of the page, not at `\markboth`. I expect TeX to show the
stored text as `<inserted text> \protect \zzz`, because of the way the current mark code
hands the text back. If the reference version's mark code differs, that line may start
with `<argument>` instead. Message and line number do not change.

### d03 and d04: `\ref` is defined differently in the two LaTeX versions

This copy defines `\ref` and `\pageref` with a starred form; the reference version
(2026-06-01) may still use the plain definition. Both build the name with
`\csname r@...\endcsname`, and `\protect` is not allowed there, so the first error is the
same.

### d05: what the `.aux` holds

When a page is shipped, `\protect` means "do not expand the next command", so the `.aux`
gets `\zzz` without `\protect`. The confirming run fails when `\ref` typesets it. If the
reference version wrote `\protect \zzz` instead, the failure would be the same.

### e08: the context line

`\textbf` looks at the token after its argument and puts it back, so I expect TeX to show
`<recently read> \relaxq` above the source line.

## Points that hold for several answers

- A run that stops on an error leaves no PDF: pdfTeX removes it after a fatal error.
- The two readings of `\vsplit` never changed an answer. In c10 and c12 the box that is
  split holds only the marks and the top glue, and both cuts read the same marks. c13 is
  OUTSIDE for another reason.
- Run counts follow the procedure literally: a02 and a08 take 4 runs (two failures, one
  success, one confirming run); b05, h1-multipass and a07 take 3.
