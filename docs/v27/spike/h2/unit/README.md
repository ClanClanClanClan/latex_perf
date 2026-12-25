# Direct tests of new C functions in the model

Most of the model is tested by giving the same input to real pdfTeX and to the model
(`../diff/`). Some functions cannot be tested well that way. pdfTeX's tree of PDF objects, for
example, only gets named entries once the PDF file is being written, and the model stops there.
For these, `run.sh` calls the original C function and the extracted Coq function with the same
arguments and compares the answers.

| what | the original | how it is called |
|---|---|---|
| the balanced tree of PDF objects (`avlputobj`, `avlfindobj`) | `avl.c`, `avlstuff.c`, unchanged | 11 trees with number and string keys. The whole shape of the tree is compared, not only the answers |
| `extxnoverd` (x·n/d, rounded) | its text in `utils.c` | 200,000 triples |
| `round` | `zround.c`, unchanged | 200,012 doubles, among them halves, their neighbours, infinities and the ends of the 32-bit range |

Files: `cases.py` writes the calls (fixed seed), `ref.c` is the C side, `model.ml` the Coq side.
`ptexlib.h`, `lib.h` and `w2c/config.h` stand in for pdfTeX's headers and hold only what these
functions need.

```sh
SRC=<pinned TeX Live source> OUT=<the pipeline's output directory> WORK=<new directory> zsh run.sh
```

**Result (2026-12-25): all 429,967 answers are the same.** Where the C function gives pdfTeX's
warning "number too big" (41,663 of the triples), the model is Stuck, as intended.

The test can fail: four errors planted in copies of the C code (the length comparison reversed;
one balance wrong after a double rotation; 0.499999 for 0.5; a wrong branch in `round`) changed
863, 3,567, 642 and 30 answers.

`gen_inputs.py` writes two inputs of the ordinary comparison: `bp-match-random` (400 random
patterns, 3,200 matches, `\pdfmatch`) and `bp-md5-lengths` (the MD5 of strings of every length
from 0 to 200). Its patterns are at most 22 characters long. Among longer ones, two (32 and 111
characters, with one repetition inside another) made the C library's matcher run for more than
five seconds, and pdfTeX was still busy after ten minutes when it was stopped. The model answers
such a match at once, so it says what pdfTeX prints if pdfTeX finishes.

With a star or a plus on something that can match nothing, the C library may never finish. The
pinned pdfTeX, asked `\pdfmatch{(,)?(A?|=|(a)*)*}{=}`, was still busy after 20 seconds, while with
`subcount 1` it answers at once. The model is Stuck on such patterns (`bp-match-empty`). It is also
Stuck on patterns over 1,000 characters (`bp-match-long`): 16,384 nested parentheses crash the
pinned pdfTeX, 8,192 do not.

`evalorder_test.py` is separate. It checks the translator's rules on the order of evaluation
(`../translate/evalorder.py`) on 13 tiny made-up programs. In 10 of them the order in which C
computes two operands can matter, and the rules must stop the model there.
