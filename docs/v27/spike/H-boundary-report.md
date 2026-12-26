# Foundation spike, boundary step: pdfTeX's C boundary for file input, fonts and C main

**Spike:** [ADR-015](../adr/ADR-015-static-proven-tier-on-translated-engine.md) (ledger OPEN-123).
**Why this step:** the re-audit of 2026-10-07 found that H.4, H.5's documents and H.6 are all
blocked on the C boundary. Every L_S0 document is `\documentclass{article}`, which needs file
input, TFM loading and the PDF back end, and all three were unmodelled. Code: `h2/coq/Kpse.v`,
`h2/coq/KTypes.v`, `h2/coq/Boundary.v`, `h2/translate/evalorder.py`, `h2/coq/driver.ml`,
`h2/diff/`.
**Owner standard:** every external is modelled from its C source, justified line by line, or it
is Stuck. Environment-dependent inputs (file contents, the kpathsea database, directory
listings) become explicit inputs of the run, part of its identity, as C-107 did for the clock.
Owner decision E14 holds: this step adds no realizer row (`Extract.v` gains only
`Extraction NoInline` directives for named constants, which choose how Coq prints a constant,
not what it means).

Evidence tags: **[M]** measured, **[R]** read from a source, **[I]** inferred.

## Checkpoints

<!-- gen:checkpoint-rows -->

| # | what | result |
|---|---|---|
| 1 | kpathsea file input: `\input`, `\openin`/`\read`, a missing file, `\openout` and its paranoia check | done: the `kp-*` inputs below (23 inputs; in each configuration 19 IDENTICAL, 4 STUCK), on the final build; one divergence found and fixed in H.2's `input_line` (C-160) |
| 2 | TFM loading: `\font`, `\showbox` of a typeset `\hbox` | done: the `tf-*` inputs below (5 inputs; in each configuration 4 IDENTICAL, 1 STUCK), on the final build; no external beyond checkpoint 1's was needed |
| 3 | the general C-main command line; `pdflatex.fmt` and a one-line `\documentclass{article}` run up to PDF output | done: C main modelled for the allow-listed argv (the `cm-*` inputs: 13 inputs; in each configuration 11 IDENTICAL, 2 STUCK, final build); the one-line article: see checkpoint 3 |
| 4 | the PDF back end: scope only | measured: 137 C functions (61,720 bytes of machine code) first run after PDF output starts on the one-line article; deflate, MD5, the 5.6 MB map file, Type 1 subsetting; no libpng, no xpdf |
| 5 | what common packages need before the first page | done: 23 more C functions; the `bp-*` inputs below (28 inputs; in each configuration 18 IDENTICAL, 10 STUCK, final build) |

<!-- /gen:checkpoint-rows -->

## Checkpoint 1: kpathsea file input

### The run's file system is an explicit input

`Values.io` gains the file-system snapshot (`KTypes.fsent`): a list of canonical absolute paths,
each with what `stat(2)`, `access(2)`, `opendir(3)`/`readdir(3)` and `fopen(3)` find there:

- `FsFile c`: a file kpathsea's `READABLE` accepts (readable.c: `access (R_OK) == 0 &&
  stat == 0 && !S_ISDIR`), with its bytes, or without them;
- `FsDir l`: a directory, with its complete listing (`readdir`'s names besides `.` and `..`),
  or without one;
- `FsAbsent`: `stat` fails.

A question the snapshot does not decide is **Stuck**. A path is decided by its own entry, or as
absent by an ancestor's (an ancestor that is absent or a file, or a listed directory without the
next component). The working directory (`cwd`, a canonical path) is also an input; the files the
run creates there are added to what `stat` and `readdir` see.

The snapshot is measured, never assumed: `h2/diff/snapshot.py` runs `test -d`, `test -e` and
GNU `find -maxdepth 1` in the pinned image and copies out the bytes it records (the
`@sha256:` lines of `h2/diff/base.spec`). It never starts a TeX engine. Each differential input
adds its working directory: `inputs/NAME.files/` holds the files, `diff.py prepare` lists them
and gives their bytes.

### kpathsea's configuration is an explicit input

`io_kfmt` gives, per format, what `kpse_init_format` computes: the search path after variable,
brace and default expansion, the suffix and alt-suffix lists, `suffix_search_only`, and whether
`kpse_make_tex` would run a program. These values come from texmf.cnf, the environment and the
program name. Like `kpse_var_value`'s values (`io_kpse`, H.2), they are measured, not modelled.
They were read under gdb on the reference build at `mainbody` (`hb/kpse-measure.out`). The values
`kpse_var_value` gives for `texmf_casefold_search` (1), `try_std_extension_first` (t) and
`log_openout` (t) were read the same way. `TEXMFLOG` and `TEXMFOUTPUT` are NULL.

### What is modelled (Kpse.v), from the C source of r78081 [R]

`find_file` follows `tex-file.c kpathsea_find_file_generic`:
- the name's `$` and `~` expansion (expand.c): Stuck when either occurs;
- `has_any_suffix` and `has_potential_suffix` against the suffix and alt-suffix lists;
- the targets in the order `try_std_extension_first` gives, with the fontmap's names for the
  tfm, gf, pk and ofm formats;
- the search without, then with, `must_exist`. The second search uses the names
  `suffix_search_only` allows;
- then `kpse_make_tex`. When the format's program is enabled and the name has only the bytes
  tex-make.c allows, it would run a script, which is Stuck. Otherwise it returns NULL.

`generic` follows `pathsearch.c kpathsea_path_search_list_generic`:
- absolute and explicitly relative names (`absolute_search`, with the case-folding fallback);
- then path element by element (path-elt.c, braces and both separators). `!!` forbids the disk.
  `normalize_path` collapses leading slashes;
- the ls-R database first (db.c `kpathsea_db_search_list`, with `match` and `elt_in_db`
  ported character by character, a hit checked on disk). The disk is searched when the database
  does not cover the element, or under `must_exist` when it found nothing;
- the disk search (`dir_list_search_list` over `element_dirs`), then the case-folded one when
  `texmf_casefold_search` is set;
- `str_list_uniqify`, and `log_search`, which is Stuck when `$TEXMFLOG` is set.

`search1` follows `pathsearch.c search` (the one-name search used for the fontmap and the alias
files). The ls-R database follows db.c `kpathsea_init_db`:
- the `ls-r`/`ls-R` files along the db path, found with no database;
- deduplication of names equal under strcasecmp;
- each file through `db_build` and line.c `read_line`: directory lines, `ignore_dir_p`, the
  `./` prefix rule, and `.`/`..` skipped;
- the alias files, which must be absent.

C builds the database in C main (cnf.c `kpathsea_cnf_get` calls `kpathsea_init_db`). The model
builds it on first use from the snapshot as it was before the run, which gives the same value.

The fontmap follows fontmap.c: `read_all_maps`, `map_file_parse` (the comment at the last `%` or
the first `@c`, `token`, `include`) and `kpathsea_fontmap_lookup` (the key, then the key without
its suffix, then `extend_filename`).

| C behaviour | model | why |
|---|---|---|
| absolute names, `./`, `../` | modelled; a `..` component is Stuck | the kernel resolves `..` after symbolic links, which the snapshot does not record |
| `$VAR`, `~` in a name | Stuck | the expansion reads variables and the password database |
| a `//` element on disk (`do_subdir`) | modelled when its directory does not exist; Stuck when it does | the result depends on readdir order and `st_nlink`; every `//` element of the TeX tree is `!!` (database only) |
| the case-folding fallback | modelled when at most one entry qualifies; Stuck when several do | the first entry in readdir order wins in C |
| `mktex*` | Stuck when kpathsea would run it | a program |
| alias databases, `$TEXMFLOG`, an ls-R with no usable entry, a fontmap warning | Stuck | not in the pinned tree, or a message on stderr during C main |
| the element-directory cache, `str_llist_float`, the dir-links table | not kept | no result depends on them: the directories do not change during a run, and every directory list the model forms has at most one element |
| `ENAMETOOLONG` truncation (readable.c) | Stuck | a component longer than 255 bytes, or a path of 4,096 bytes or more |
| `temp_str` freed twice (db.c, a name without `/` after one with `/`) | Stuck | undefined behaviour in C |

### The externals of file input (Boundary.v), each from its C source [R]

| external | C source | model |
|---|---|---|
| `kpseinnameok` | tex-file.c `kpathsea_name_ok`, `ok_reading` | returns true before reading `openin_any` (r78081: "As of 2026, if ACTION is ok_reading, we simply return true") |
| `kpsetexformat` | texmfmp.h | `kpse_tex_format` = 26 (types.h) |
| `aopenin` | texmfmp.h `open_in_or_pipe` | a `|` name with shell escape is Stuck (a pipe); otherwise `open_input` |
| `bopenin` | texmfmp.h | `open_input (&f, kpse_tfm_format, "rb")`; `tfmtemp = getc (f)` |
| `wopenin` | texmfmp.h | `open_input (&f, DUMP_FORMAT, "rb")` and `gzdopen`. The stream is the decompressed one the run gives (TB-7, as H.3). H.3's `kpsefind` table input is retired: the format file is now found by the modelled search |
| (`open_input`) | openclose.c | as C: NULL; free `fullnameoffile`; `must_exist` from `texinputtype`; `kpse_find_file`; `xstrdup`; the `./` rule; `xfopen` (the snapshot must hold the bytes); `nameoffile` and `namelength` re-made. No `-output-directory`, no recorder: the measured command line, else Stuck |
| `inputln` | texmfmp.c `input_line` | now for any stream, not only the terminal. It sets `last = first` at the end of the file: H.2's terminal-only model did not write `last` there, which the differential found (`kp-openin`, below) |
| `aclose`, `bclose` | texmfmp.h `close_file_or_pipe` | releases an input stream and its end-of-file indicator |
| `getc`, `feof`, `eof` | stdio; lib/eofeoln.c `eof` | the next byte or EOF (which sets the indicator); the indicator; `eof`'s peek, which sets the indicator at the end |
| `makefullnamestring` | texmfmp.c | `maketexstring (fullnameoffile)`; NULL gives `getnullstr ()` |
| `synctexstartinput` | synctex.c | the option is read once. The tag counter goes into `curinput.synctextagfield`. With `\synctex` = 0, `synctex_dot_open` returns NULL. Non-zero is Stuck (a .synctex file) |
| `kpseoutnameok` | tex-file.c `kpathsea_name_ok`, `ok_writing` | `openout_any` (default `p`): the dot-file check, `r`, the absolute-path check against `TEXMF_OUTPUT_DIRECTORY` and `TEXMFOUTPUT`, `../` and `/../`. A refusal writes C's message on stderr |
| `texmfyesno` | texmfmp.c `texmf_yesno` | `kpse_var_value` starts with `t`, `y` or `1` |
| `pdfassert` | pdftex.h `#define pdfassert assert` | NDEBUG is not defined (the binary calls `__assert_fail`): a false condition is Stuck (abort) |
| `promptfilenamehelpmsg`, `printcstring` | cpascal.h | the string literal; `printchar` on each byte |
| `synctexterminate` | synctex.c | removes `<log>.synctex(.gz)`: Stuck when the working directory has such an entry, otherwise nothing |
| `aopenout`, `wopenout` (changed) | openclose.c `open_output` | a file name in the working directory. An existing file is emptied, as `fopen` does (added at checkpoint 5). A file the run has already written, or one a stream may still be reading: Stuck |

### The evaluation order: one refinement (translate/evalorder.py) [R]

Modelling `makefullnamestring` turned `fullsourcefilenamestack[inopen] := makefullnamestring`
(`startinput`) into an unsequenced conflict. The callee `makestring` can call `overflow`,
whose effects include `inopen`. The analysis is path-insensitive. The source declares four
procedures `noreturn` (`jumpout`, `overflow`, `fatalerror`, `confusion`). evalorder.py now
verifies each: its body has no return, goto or label, and every branch ends in `uexit` or in a
call to one of the four. It then computes a second effect summary per procedure, for the paths
that return, in which those calls and `uexit` contribute nothing.

Rule (b) uses that summary. A part that writes nothing commutes with a part whose returning
paths write nothing it reads. If the other part returns, both orders reach the same state and
values. If it never returns, the part that wrote nothing left no trace either way. The rule only
removes conflicts:
- 25 conflicts before (H.3);
- 26 with the new externals;
- 19 after rule (b).

The ones removed are in `startinput`, `appendbead` (2; the H.2 report's own example of a false
conflict), `scanimage` and `doextension` (3, the `\openout` path).

**A condition both rules lacked (C-165, 2026-11-04).** PS evaluates the parts left to right. If a
part may end the run (it calls `uexit`, or a procedure or modelled external that may) and a later
part is not shown clean, then C may evaluate the later part first. There it may trap, loop, or do
something PS would be Stuck on, where PS reports the exit. Rules (a) and (b) let such pairs through.

`evalorder.py` now keeps any such pair as a conflict. A part is clean only if it is a constant, the
address of a global or a frame cell, a global scalar's value, or a comparison or negation of clean
non-real values. This adds 5 conflicts, in `dovf` (3), `vfdeffont` and `pdfshipout` (the manifest's
`exit-before-unclean` entries). The build was redone, and every model run of this report re-run on
it.

### Results

The `kp-*` inputs of the differential (`h2/diff/README.md` lists them). Each runs on both
sides with the same working directory: the binary in a container-local tmpfs (C-161), the model
with the snapshot. Results on the final build:

<!-- gen:kp-table -->

| input | arm64 | amd64 (qemu) | reason (the model's own) |
|---|---|---|---|
| `kp-abs` | IDENTICAL | IDENTICAL |  |
| `kp-abs-missing` | IDENTICAL | IDENTICAL |  |
| `kp-casefold` | IDENTICAL | IDENTICAL |  |
| `kp-dollar` | STUCK | STUCK | a file name with '$' (kpathsea variable expansion: not modelled) |
| `kp-dotdot` | STUCK | STUCK | a path with a '..' component (symbolic links: not modelled) |
| `kp-input` | IDENTICAL | IDENTICAL |  |
| `kp-input-bare` | IDENTICAL | IDENTICAL |  |
| `kp-input-crlf` | IDENTICAL | IDENTICAL |  |
| `kp-input-ext` | IDENTICAL | IDENTICAL |  |
| `kp-input-missing` | IDENTICAL | IDENTICAL |  |
| `kp-input-missing-eof` | IDENTICAL | IDENTICAL |  |
| `kp-input-nested` | IDENTICAL | IDENTICAL |  |
| `kp-input-sty-missing` | IDENTICAL | IDENTICAL |  |
| `kp-input-written` | STUCK | STUCK | reading a file this run wrote (not modelled) |
| `kp-openin` | IDENTICAL | IDENTICAL |  |
| `kp-openin-ext` | IDENTICAL | IDENTICAL |  |
| `kp-openin-missing` | IDENTICAL | IDENTICAL |  |
| `kp-openout` | IDENTICAL | IDENTICAL |  |
| `kp-openout-abs` | IDENTICAL | IDENTICAL |  |
| `kp-openout-dot` | IDENTICAL | IDENTICAL |  |
| `kp-rel` | IDENTICAL | IDENTICAL |  |
| `kp-tilde` | STUCK | STUCK | a file name with a leading '~' (tilde expansion: not modelled) |
| `kp-tree-openin` | IDENTICAL | IDENTICAL |  |

<!-- /gen:kp-table -->

Every class above and in the `tf-*` table below is the final build's, read from `h2/diff/results-arm64.tsv` and `results-amd64.tsv`; `verify_h2.py` checks each row against them. (C-162: an earlier version of these two tables gave classes measured on the intermediate build `5faee430…`, arm64 only, and for 8 of the 23 `kp-*` inputs that build's model run had timed out, so the class it gave had no run behind it; no amd64 model run existed.)

The Stuck rows are the dispositions above, reached by an input and reported by name:
- `$` and `~` expansion;
- a `..` component;
- reading a file this run wrote.

The two absolute-path refusals of `\openout` (`/tmp/x.txt`, `.hid`) are IDENTICAL, including
kpathsea's message on standard error. The first divergence the step found was in H.2's own model
of `input_line`, not in the new code (C-160).


## Checkpoint 2: TFM loading

TFM reading is Pascal (`read_font_info`). Its C boundary is checkpoint 1's: `bopenin` (with the
first `getc` into `tfmtemp`), `getc`, `eof`, `bclose`, the tfm format's search with the fontmap
(`texfonts.map`, read once at the first lookup) and `mktextfm` (Stuck when a font is missing).
No further external was needed.

The `tf-*` inputs:

<!-- gen:tf-table -->

| input | arm64 | amd64 (qemu) | reason (the model's own) |
|---|---|---|---|
| `tf-cmr10` | IDENTICAL | IDENTICAL |  |
| `tf-fonts` | IDENTICAL | IDENTICAL |  |
| `tf-local-tfm` | IDENTICAL | IDENTICAL |  |
| `tf-missing` | STUCK | STUCK | kpse_make_tex would run mktex* (a program: not modelled) |
| `tf-tfm-ext` | IDENTICAL | IDENTICAL |  |

<!-- /gen:tf-table -->

`tf-cmr10` and `tf-fonts` `\showbox` an `\hbox` with kerns, ligatures and glue from six Computer
Modern fonts at three sizes. Their logs, including every dimension printed, are byte-identical
to the binary's. `tf-local-tfm` puts `cmbx10`'s TFM in the working directory as `cmr10.tfm`;
the `.` path element finds it first, as in C. `tf-missing` is Stuck where kpathsea would run
`mktextfm`.


## Checkpoint 3: the general C-main command line, and a `\documentclass{article}` run

### C main is modelled for the oracle's allow-listed command lines

H.2 measured what TeX Live's C main writes before `mainbody` for one command line, `pdftex -ini`
(`CMain.v`, gdb at `mainbody`). That measurement stays. What depends on the command line is now a
Coq function of the run's argv (`Boundary.cmain_model`, applied in `Main.initial_state`), from
texmfmp.c `maininit`, `parse_options`, `get_input_file_name`, `parse_first_line` and
`init_shell_escape`:
- the options `getopt_long_only` accepts in the forms `-NAME`, `--NAME`, `-NAME=VALUE` and
  `--NAME=VALUE`. These are the oracle's allow-lists (`_oracle.py`: a graded run's
  `-interaction=MODE`, `-halt-on-error`, `-file-line-error`, `-draftmode`; run_engine's `-ini`,
  `-etex`, `-jobname=NAME`, `-progname=pdflatex`). Parsing stops at the first non-option (the
  `+` in the option string);
- the program name, from `-progname` or `basename (argv[0])`: `pdftex` or `pdflatex`;
- the main input file, `kpse_find_file (name, kpse_tex_format, false)`. This is checkpoint 1's
  search, run at C main on the snapshot;
- `parse_first_line`: the first line of that file must not start with `%&`;
- `dump_name`: argv[1] after `&` when no main input file was found, else the program name. It
  gives `TEXformatdefault` (" NAME.fmt") and `formatdefaultlength`;
- `file_line_error_style`, `parse_first_line` and `shell_escape` through `texmf_yesno` and
  `kpse_var_value`;
- `c_job_name`, which `getjobname` now reads;
- `topenin`, which copies the arguments after the options into `buffer`. It trims trailing
  space, CR and LF and maps through `xord`, and copies only once (`argc = 0`).

A command line outside this class is Stuck before anything observable happens. That covers
another option, an abbreviation, `--`, `-recorder`, `-translate-file`, another program name, a
`%&` first line, or a warning C main would write. The first statement of `mainbody` that is not
an assignment is `setupboundvariable`, the first external call, and `ext` reports it there.

**Evidence that the measured part does not depend on the command line within the class.** gdb
at `mainbody` on seven command lines (`hb/cmain-seven.txt`):
- `pdftex -ini`;
- `pdflatex -interaction=nonstopmode -halt-on-error doc.tex`;
- `pdflatex -interaction=batchmode -file-line-error -draftmode doc.tex`;
- `pdftex -ini -jobname=foo`;
- `pdftex -ini -etex`;
- `pdftex -ini &pdflatex doc.tex`;
- `pdftex -ini -progname=pdflatex`.

The only globals that differ from `pdftex -ini` are those `cmain_model` writes:
`TEXformatdefault`, `formatdefaultlength`, `haltonerrorp`, `iniversion`, `interactionoption`,
`filelineerrorstylep`, `pdfdraftmodeoption`, `pdfdraftmodevalue` and `etexp`. The C statics
`dump_name`, `c_job_name` and `user_progname`, kpathsea's program name and `optind` also differ.
kpathsea's values are the same for both program names. Its format table differs in two
formats, the fontmap and the tex paths (`hb/kpse-pdflatex.txt`). These are explicit inputs,
measured per program name.

The `cm-*` inputs run their own command line on both sides (`argv0`/`argv` lines in
`inputs/NAME.spec`; the binary side is `run_bin_argv.zsh`, quoted in `h2/diff/README.md`):

<!-- gen:cm-table -->

| input | arm64 | amd64 (qemu) | reason (the model's own) |
|---|---|---|---|
| `cm-graded` | IDENTICAL | IDENTICAL |  |
| `cm-graded-missing` | IDENTICAL | IDENTICAL |  |
| `cm-ini-amp` | IDENTICAL | IDENTICAL |  |
| `cm-ini-batch` | IDENTICAL | IDENTICAL |  |
| `cm-ini-draft` | IDENTICAL | IDENTICAL |  |
| `cm-ini-etex` | IDENTICAL | IDENTICAL |  |
| `cm-ini-file` | IDENTICAL | IDENTICAL |  |
| `cm-ini-fle` | IDENTICAL | IDENTICAL |  |
| `cm-ini-halt` | IDENTICAL | IDENTICAL |  |
| `cm-ini-jobname` | IDENTICAL | IDENTICAL |  |
| `cm-ini-progname` | IDENTICAL | IDENTICAL |  |
| `cm-percent-amp` | STUCK | STUCK | C main: a %& first line (parse_first_line) |
| `cm-recorder` | STUCK | STUCK | C main: a command-line option outside the modelled allow-list |

<!-- /gen:cm-table -->

Measured on the final build, in both configurations (`h2/diff/results-*.tsv`; `verify_h2.py` checks each row). On an intermediate build, `cm-ini-progname` was cut off by a 1,500 s time-out at a load average above 500. On the final build it is IDENTICAL.

`cm-graded` runs the graded command line `pdflatex -interaction=nonstopmode -halt-on-error
doc.tex`. The model finds `pdflatex.fmt` by the modelled search, loads it, reads `doc.tex` and
ends with rc 0 and the binary's bytes. `cm-ini-amp` (`pdftex -ini &pdflatex foo.tex`) does the
same. `cm-recorder` and `cm-percent-amp` are Stuck by design, with C main's reason, before
anything is printed.


### A one-line `\documentclass{article}` document, up to PDF output

The document is `hb/article/doc.tex`:
`\documentclass{article}\begin{document}Hello.\end{document}`. It runs with the graded
command line `pdflatex -interaction=nonstopmode -halt-on-error doc.tex` (`argv0 pdflatex`).

**The run's identity** (`hb/article/spec.base`):
- base.spec's kpathsea values;
- the format table measured for program name `pdflatex` (`hb/kpse-pdflatex.txt`);
- the TeX-tree snapshot;
- the working directory with `doc.tex`;
- `pdflatex.fmt` found by the modelled search, its decompressed stream given (TB-7, as H.3).

The rest of the snapshot was grown from the model's own questions by `h2/diff/snapgrow.py`. Each
time the model is Stuck on a path the snapshot does not decide, the tool measures that one path
in the image and runs again. It took three iterations, one per file the preamble reads:
`article.cls`, `size10.clo`, `l3backend-pdftex.def` (`hb/article/snapgrow-first.log`, on an
intermediate build; `hb/article/snapshot.grown`; `hb/article/snapgrow.log` is the final build's
single iteration). The binary's own `-recorder` list names the same three
(`hb/article/fls.txt`). Two earlier iterations, on an intermediate build, were Stuck on
`getfilesize` (LaTeX's `\pdffilesize` of the class), now modelled from texmfmp.c (below).

**Result [M].** The model, under `h3/tools/capped.sh` at 4,000 MB (finished rc 0 peak 2490MB in 2036s), loads the format and runs
the preamble and `\begin{document}`:
- it reads the three files and finds no `doc.aux` (`No file doc.aux.`);
- it opens `doc.aux` for writing and typesets the page;
- it reaches the first `\shipout`: `shipout > pdfshipout > checkpdfversion > ensurepdfopen`;
- there it opens `doc.pdf` (`bopenout`, added at checkpoint 5) and is then Stuck on
  **`kpseinitprog`**, which tells kpathsea the resolution for bitmap fonts.

Up to that point its terminal output (503 bytes), `doc.log` (1,849 bytes) and `doc.aux`
(8 bytes, `\relax`) are each an exact byte prefix of the binary's (749, 2,764 and 32 bytes;
`hb/article/`, both sides' `doc.aux` included; `verify_h2.py` checks the three prefixes). It used 1
clock reading, and its standard input was empty and fully read. Three later
re-runs gave the same bytes: 2026-11-03 and 2026-11-04 (`hb/article/model.rerun-*.txt`; these builds
stopped one step earlier, at `bopenout`), and 2026-12-25 on the final build (the files beside them).

**The externals hit next.** These are the PDF back end. They are listed from the binary's run of
the same command line (checkpoint 4, `hb/counts.json`), with the number of calls after the first
`pdfshipoutbegin`. They come after `kpseinitprog`:
`zround` 13, `avlputobj` 10, `isscalable` 9, `close_file_or_pipe` 5, `writestreamlength` 5, `writezip` 5, `synctexhlist` 4, `synctexhorizontalruleorglue` 4, `synctextsilh` 4, `synctextsilv` 4, `synctexvlist` 4, `initstarttime` 3, `input_line` 3, `open_input` 3, `synctexcurrent` 2, `synctexvoidhlist` 2, `checkimageb` 1, `checkimagec` 1, `checkimagei` 1, `colorstackskippagestart` 1, `colorstackused` 1, `dopdffont` 1, `flushjbig2page0objects` 1, `hasspacechar` 1, `kpse_in_name_ok` 1, `libpdffinish` 1, `makefullnamestring` 1, `open_in_or_pipe` 1, `pdfshipoutbegin` 1, `pdfshipoutend` 1, `printID` 1, `printcreationdate` 1, `printmoddate` 1, `synctexstartinput` 1, `synctexteehs` 1, `synctexterminate` 1, `uexit` 1, `writefontstuff` 1.

Of these, 25 are unmodelled and would each be Stuck: `isscalable`, `writestreamlength`, `writezip`, `synctexhlist`, `synctexhorizontalruleorglue`, `synctextsilh`, `synctextsilv`, `synctexvlist`, `synctexcurrent`, `synctexvoidhlist`, `checkimageb`, `checkimagec`, `checkimagei`, `colorstackskippagestart`, `dopdffont`, `flushjbig2page0objects`, `hasspacechar`, `libpdffinish`, `pdfshipoutbegin`, `pdfshipoutend`, `printID`, `printcreationdate`, `printmoddate`, `synctexteehs`, `writefontstuff`. The others are the file-input externals of checkpoint 1 and the `\\end{document}` re-reading of `doc.aux`. That re-read is Stuck too: it reads a file this run wrote, which the model does not hold yet.

Externals newly modelled at checkpoint 3, each from its C source:
- `getfilesize` (texmfmp.c: `find_input_file`, then `kpse_find_file (name, kpse_tex_format,
  true)` and `stat`'s `st_size` printed `%lu` onto the pool; `makecfilename` removes the double
  quotes);
- `removepdffile` (utils.c: nothing until the PDF file is opened, or in draft mode; otherwise
  Stuck);
- `synctexabort` (synctex.c: with no SyncTeX file, it only turns SyncTeX off, which
  `synctexstartinput` then respects).

These three bring the modelled externals to 61 of 188.


## Checkpoint 4: the PDF back end, scope only [M]

**What was measured.** The pinned reference build (`b23c26d6…`, the unstripped twin of the pinned
arm64 binary) ran under gdb as `pdflatex -interaction=nonstopmode -halt-on-error doc.tex`, in the
pinned image plus gdb. `doc.tex` is the one-line article
`\documentclass{article}\begin{document}Hello.\end{document}`. The run had a temporary
breakpoint on each of the binary's 4,168 text symbols (`nm -S`), which records every function that
runs, in the order it first runs (`hb/funcs2.py`, `hb/funcs2.json.gz`). A second run counted the
calls of each C function the translated program calls directly, before and after the first
`pdfshipoutbegin` (`hb/counts.py`, `hb/counts.json`). The run wrote a 1-page, 11,928-byte PDF.

522 distinct functions run: 210 translated (`pdftex0.c`, `pdftexini.c`) and 312 C. Of the C
functions, 137 first run after PDF output starts. Their sizes are below, as machine code of
those functions (from `nm -S`) and as the line count of their source file (r78081):

| source file | functions first run after PDF output starts | of which | machine code (bytes, those functions) | file lines |
|---|---|---|---|---|
| `-` | 1 | `epdf_check_mem` | 112 | - |
| `zlib/adler32.c` | 2 | `adler32`, `adler32_z` | 964 | 164 |
| `zlib/deflate.c` | 12 | `deflateInit_`, `deflateInit2_`, `deflateReset`, `deflateResetKeep`, `deflateStateCheck`, `deflate`, `flush_pending`, `deflate_slow`, `fill_window`, `read_buf`, `longest_match`, `deflateEnd` | 8,796 | 2185 |
| `zlib/trees.c` | 9 | `_tr_init`, `bi_flush`, `_tr_flush_block`, `build_tree`, `pqdownheap`, `scan_tree`, `compress_block`, `bi_windup`, `send_tree` | 6,068 | 1119 |
| `texk/kpathsea/xfseeko.c` | 1 | `xfseeko` | 92 | 26 |
| `lib/texmfmp.c` | 2 | `convertStringToHexString`, `gettexstring` | 272 | 4214 |
| `lib/uexit.c` | 1 | `uexit` | 12 | 20 |
| `lib/zround.c` | 1 | `zround` | 92 | 42 |
| `libmd5/md5.c` | 4 | `md5_init`, `md5_append`, `md5_finish`, `md5_process` | 3,148 | 381 |
| `pdftexdir/avl.c` | 5 | `avl_find`, `avl_t_init`, `avl_t_first`, `avl_t_next`, `avl_destroy` | 928 | 796 |
| `pdftexdir/avlstuff.c` | 3 | `comp_string_entry`, `comp_int_entry`, `avl_xfree` | 88 | 172 |
| `pdftexdir/epdf.c` | 1 | `epdf_free` | 4 | 111 |
| `pdftexdir/mapfile.c` | 16 | `isscalable`, `hasfmentry`, `fm_read_info`, `fm_scan_line`, `new_fm_entry`, `check_std_t1font`, `avl_do_entry`, `comp_fm_entry_tfm`, `comp_fm_entry_ps`, `hasspacechar`, `check_ff_exist`, `fm_free`, `destroy_fm_entry_tfm`, `delete_fm_entry`, `destroy_fm_entry_ps`, `destroy_ff_entry` | 6,048 | 957 |
| `pdftexdir/subfont.c` | 2 | `handle_subfont_fm`, `sfd_free` | 1,456 | 228 |
| `pdftexdir/tounicode.c` | 5 | `write_tounicode`, `set_glyph_unicode`, `utf16be_str`, `glyph_unicode_free`, `destroy_glyph_unicode_entry` | 2,876 | 556 |
| `pdftexdir/utils.c` | 19 | `pdfshipoutbegin`, `colorstackused`, `colstacks_first_init`, `colorstackskippagestart`, `tex_printf`, `xgetc`, `pdfshipoutend`, `xfwrite`, `writestreamlength`, `pdf_puts`, `pdf_printf`, `fb_putchar`, `fb_offset`, `make_subset_tag`, `fb_flush`, `printcreationdate`, `printmoddate`, `printID`, `libpdffinish` | 2,948 | 1558 |
| `pdftexdir/vfpacket.c` | 1 | `vf_free` | 212 | 107 |
| `pdftexdir/writeenc.c` | 2 | `write_fontencodings`, `enc_free` | 512 | 180 |
| `pdftexdir/writefont.c` | 14 | `dopdffont`, `lookup_fd_entry`, `create_fontdescriptor`, `new_fd_entry`, `register_fd_entry`, `create_charwidth_array`, `write_charwidth_array`, `mark_chars`, `writefontstuff`, `write_fontdescriptors`, `write_fontdescriptor`, `write_fontname`, `write_fontdictionaries`, `write_fontdictionary` | 6,416 | 722 |
| `pdftexdir/writeimg.c` | 4 | `checkimageb`, `checkimagec`, `checkimagei`, `img_free` | 68 | 549 |
| `pdftexdir/writejbig2.c` | 1 | `flushjbig2page0objects` | 96 | 834 |
| `pdftexdir/writet1.c` | 19 | `writet1`, `t1_open_fontfile`, `t1_subset_ascii_part`, `t1_getline`, `t1_getbyte`, `t1_scan_param`, `t1_putline`, `t1_scan_num`, `str_suffix`, `comp_t1_glyphs`, `t1_printf`, `t1_start_eexec`, `edecrypt`, `cs_store`, `t1_mark_glyphs`, `cs_mark`, `t1_flush_cs`, `t1_stop_eexec`, `t1_free` | 15,420 | 1727 |
| `pdftexdir/writettf.c` | 1 | `ttf_free` | 28 | 1463 |
| `pdftexdir/writezip.c` | 2 | `writezip`, `zip_free` | 884 | 95 |
| `synctexdir/synctex.c` | 9 | `synctexvlist`, `synctexhlist`, `synctexvoidhlist`, `synctextsilh`, `synctextsilv`, `synctexcurrent`, `synctexhorizontalruleorglue`, `synctexteehs`, `synctexterminate` | 4,180 | 2177 |
| **total** | **137** | | **61,720** | |

Not reached by the minimal article (no image, no included PDF, no TrueType, OpenType or PK font,
no `\pdfmapfile`):
- `writejpg.c` (404 lines);
- `writepng.c` (677 lines), with libpng (38,279 lines of C);
- `pdftoepdf.cc` (1,078 lines), with xpdf (120,528 lines of C++);
- most of `writettf.c` (1,463), `writet3.c` (429) and `pkin.c` (425);
- `writejbig2.c` (834), of which only `flushjbig2page0objects` runs.

**What the minimal article needs,** by function:
- the page and object stream writer: utils.c `pdf_puts`, `pdf_printf`, `fb_*`, `writestreamlength`,
  `printID` (an MD5 of the time and file name: libmd5), `printcreationdate`, `printmoddate`;
- stream compression: writezip.c, calling zlib's deflate (`deflate.c`, `trees.c`, `adler32.c`), at
  pdfTeX's default `\pdfcompresslevel` 9;
- the map file: mapfile.c `fm_read_info` reads and parses all of
  `texmf-var/fonts/map/pdftex/updmap/pdftex.map` (5,609,353 bytes, 46,659 lines) into AVL trees
  (avl.c) at the first shipout. Then `hasfmentry` and `isscalable` look up each font;
- Type 1 embedding: writet1.c reads `cmr10.pfb` (35,752 bytes), decrypts eexec and charstrings
  (`edecrypt`, `cs_store`), marks and subsets the used glyphs (`t1_mark_glyphs`, `cs_mark`,
  `t1_flush_cs`) and writes the subset with a tag (`make_subset_tag`: the MD5 of the glyph
  list);
- font dictionaries and descriptors: writefont.c, writeenc.c, tounicode.c;
- synctex.c's node hooks, which return early with SyncTeX off (9 functions, all no-ops on this
  class).

Per the externals the translated program calls, after the first `pdfshipoutbegin`:
- one call each: `pdfshipoutbegin`, `pdfshipoutend`, `dopdffont`, `writefontstuff`, `printID`,
  `printcreationdate`, `printmoddate`, `libpdffinish`, the three `checkimage*`, `colorstackused`,
  `colorstackskippagestart`, `flushjbig2page0objects`, `hasspacechar`;
- `isscalable` (9), `avlputobj` (10), `writezip` (5), `writestreamlength` (5), `zround` (13).

The sizes say where the work is. deflate is about 3,300 lines of zlib, of which the model needs
only the compressing half; with `\pdfcompresslevel=0`, writezip would not run. The Type 1 path is
about 1,700 lines of writet1.c. The map-file parser is about 950 lines, with a 5.6 MB input that
has the same scale problem the ls-R database had. The output layer is about 1,500 lines of
utils.c. libpng and xpdf, 158,000 lines, are not on the minimal article's path at all.

## Checkpoint 5: what common packages need before the first page

**Why.** Test A (`hb/packages/README.md` names its ten commands) looks at what pdfTeX reads while it
runs a command such as `\emph{x}` at the start of an article. For that the model must get through
the preamble of a typical article and through the commands. The one-line article of checkpoint 3
loads no package, so it did not show which C functions packages need.

**Which functions [M].** Real pdfTeX was run under a debugger on 197 hand-written articles
(`hb/packages/`). 24 of the functions the model lacked are called before the first page. The 23
functions below were added: all that the ordinary cases use. Not added, so the model still stops:
- `writezip` and `writestreamlength`: the packages `cmap`, `embedall` and `hyperxmp` and the class
  `acmart` write streams of data into the PDF before the first page;
- the image functions, which `beamer` calls in the preamble;
- `getfilemoddate`, which one more package (`embedall`) needs.

| C functions | C source | what the model does |
|---|---|---|
| `avlputobj`, `avlfindobj` | avlstuff.c, avl.c | pdfTeX's balanced trees of PDF objects, node by node, with C's rotations |
| `colorstackused`, `newcolorstack` | utils.c | how many colour stacks there are. What a stack holds is only read when a page is written, where the model stops |
| `escapestring`, `escapename`, `escapehex`, `unescapehex` | utils.c | as C, with its limit on the string pool |
| `getmd5sum` | texmfmp.c, libmd5 | MD5 of a string or of a file of the snapshot (`CLib.v`) |
| `matchstrings` (`\pdfmatch`) | utils.c, the C library | yes or no, for patterns made of characters, `[...]`, `( )`, `\|`, `*`, `+`, `?`, `^` first and `$` last. Any other pattern, `icase`, or text that is not printable ASCII: Stuck. So are a `*` or `+` on something that can match nothing (C can take forever on these), a pattern over 1,000 characters and a text over 100,000 (C crashes on very deep ones). `CLib.v` proves that the matcher decides exactly the language the pattern describes |
| `deftounicode` | tounicode.c | checks the entry as C does. A value C would warn about: Stuck. The table is only read when the PDF is written |
| `extxnoverd`, `round`, `fabs` | utils.c, zround.c, math.h | C's floating-point steps |
| `getlpcode`, `getrpcode`, `getefcode`, `getknbscode`, `getstbscode`, `getshbscode`, `getknbccode`, `getknaccode` | pdftex.h | the per-character codes that `microtype` sets |
| `bopenout` | openclose.c | opens the PDF file, as `wopenout` opens a text file |

These bring the modelled externals to 84 of 188.

**Order of evaluation.** C does not say which operand of `+` is computed first. Where that could
matter the model stops. Two such places were on `microtype`'s path. `evalorder.py` now looks at a
place like this a second time, more closely: it follows a constant argument into the called
procedure, and skips code that cannot be reached. It then accepts the place only if one of these
holds:
- nothing that one side writes is read or written by the other;
- both sides write a variable, but always the same constant;
- both sides write a variable that the statement does not read. The model then marks the variable as
  undefined, and stops if it is read before it is written again;
- one of the above holds as long as the MLTeX extension is off. The model then tests this when it
  gets there, and stops if the extension is on.

This settles 10 of the 22 remaining places (`unsequenced_settled` in `h2/evidence/manifest.json`):
in `charstretch`, `charshrink`, `totalpw`, `trybreak` (4) and `settagcode` (3). The other 12 still
stop the model; they concern virtual fonts, math accents and formula set-up, images and the page
output.

**Two older gaps closed.** The articles used for test A keep their files from an earlier run, as
real folders do. This showed two gaps.
- A file that already exists can now be opened for writing. Before, the model stopped.
- A file name that contains a zero byte is now cut there, as C does. Before, the model gave a wrong
  answer: it looked for the whole name.

**Checks.**
- An independent reader compared the new code with the C source, line by line. That found the zero
  byte in a file name, the patterns on which C runs forever, the crash on very deep patterns, and
  two gaps in the order rules above that no pdfTeX procedure falls into. All are fixed, and each has
  an input below or a test.
- New inputs of the comparison (`bp-*`):

<!-- gen:bp-table -->

| input | arm64 | amd64 (qemu) | reason (the model's own) |
|---|---|---|---|
| `bp-color` | STUCK | STUCK | kpseinitprog |
| `bp-copy-dest` | IDENTICAL | IDENTICAL |  |
| `bp-copy-use` | STUCK | STUCK | read of an uninitialised value |
| `bp-copy-whatsits` | IDENTICAL | IDENTICAL |  |
| `bp-dvi-mode` | IDENTICAL | IDENTICAL |  |
| `bp-empty-name` | IDENTICAL | IDENTICAL |  |
| `bp-escape` | IDENTICAL | IDENTICAL |  |
| `bp-expand` | IDENTICAL | IDENTICAL |  |
| `bp-fontcodes` | IDENTICAL | IDENTICAL |  |
| `bp-match` | IDENTICAL | IDENTICAL |  |
| `bp-match-class` | STUCK | STUCK | matchstrings: a pattern outside the modelled class |
| `bp-match-empty` | STUCK | STUCK | matchstrings: a pattern outside the modelled class |
| `bp-match-icase` | STUCK | STUCK | matchstrings: icase, or a subcount over 1000 (not modelled) |
| `bp-match-last` | STUCK | STUCK | getmatch |
| `bp-match-long` | STUCK | STUCK | matchstrings: a long string or a byte that is not printable ASCII (not modelled) |
| `bp-match-random` | IDENTICAL | IDENTICAL |  |
| `bp-md5` | IDENTICAL | IDENTICAL |  |
| `bp-md5-lengths` | IDENTICAL | IDENTICAL |  |
| `bp-nul-name` | IDENTICAL | IDENTICAL |  |
| `bp-objects` | IDENTICAL | IDENTICAL |  |
| `bp-overwrite` | IDENTICAL | IDENTICAL |  |
| `bp-overwrite-open` | STUCK | STUCK | aopenout: a name outside the working directory, or a file already written or still open (not modelled) |
| `bp-protrude` | IDENTICAL | IDENTICAL |  |
| `bp-round` | IDENTICAL | IDENTICAL |  |
| `bp-spacing` | IDENTICAL | IDENTICAL |  |
| `bp-tounicode` | IDENTICAL | IDENTICAL |  |
| `bp-tounicode-range` | STUCK | STUCK | deftounicode: pdftex_warn on a bad name or value (not modelled) |
| `bp-tounicode-warn` | STUCK | STUCK | deftounicode: pdftex_warn on a bad name or value (not modelled) |

<!-- /gen:bp-table -->

- `hb/packages/whole-articles.tsv`: eight hand-written articles with common packages (hyperref, tikz,
  microtype and others) run through the model. Each gets through its preamble and the ten commands
  and stops when the first page is to be written. Every byte written up to there is real pdfTeX's.
- One more article, with `hyperref` and a bibliography, used to stop earlier. See "Unset memory" below.
- `h2/unit/evalorder_test.py`: the order rules on 13 tiny programs, 10 of which must stop.
- `h2/unit/`: the trees, `extxnoverd` and `round` against the original C code on 430,000 calls.

## Unset memory, and a limit on the number of blocks (2026-12-26)

**Unset memory.** The model stops when the program uses a value that was never set, because real
pdfTeX would then use whatever the memory happens to hold. It also stopped when such a cell was only
copied. That was too strict: `hyperref`'s link targets have fields that stay empty until the page is
written, and TeX copies them whenever it copies a box.

Copying is safe in C. The assignment `mem[a] = mem[b]` copies a whole union, and a union never has
an invalid value, even if nothing was ever stored in it (C11, 6.2.6.1, paragraph 6). So the model now
makes the copy, and marks every byte of it as unset. Using one of these bytes still stops the model.
The new rule only covers memory that comes from `malloc`. For a procedure's own variables C gives no
such promise (6.3.2.1, paragraph 2), and the model still stops.

The change is one case in `read_loc` (`h2/coq/Interp.v`). The lemma `read_loc_change`
(`h2/coq/B2Equiv.v`) says that every other read gives the same result as before.

**A limit on the number of blocks.** The model numbers each piece of memory the program asks for. The
procedures' own variables have numbers too, from 524,288 up. Nothing stopped the first kind of number
from growing into the second. A run that asked for memory more than about 520,000 times would then
have overwritten its own variables, and could have given a wrong answer without any warning. The
model now stops when the numbers run out (lemma `alloc_cells_below`, and the two allocation cases of
`h2/coq/Interp.v`). No input of the comparison stops there, and the articles that were checked use
about 1,000 numbers. So no earlier result was wrong for this reason.

**New inputs.** `bp-copy-dest` copies boxes with every kind of link target, `bp-copy-whatsits` with
every other invisible item that a box can hold. `bp-copy-use` prints a value that was never set: real
pdfTeX prints garbage there, and the model must stop.

## Fidelity, memory and timing at the final build [M]

The final build is `ps.exe` `a2cfa406…` (`h2/evidence/build/provenance.json`), built on 2026-12-26 for
the change to unset memory. Before that it was `0cc858df…` (2026-12-25, checkpoint 5), `6c8ae7d9…`
(2026-11-04) and `735450994e4b…`. Everything below was re-run on it.
<!-- gen:fidelity-differential -->

- **Differential** (generated from `h2/diff/results-*.tsv` by `h2/diff/gen_report.py`): every row run by `ps.exe` `a2cfa406cfe536d3`; the binary side re-run for every row on 2026-11-04, 2026-12-25, 2026-12-26 with a container-local working directory (C-161, C-166), engine sha256 prefix `cee621bf5fc41d15` (arm64) and `1c5ff71156ee990c` (amd64), each row's stdin, environment, command line and working directory recorded by sha256 and checked against today's `prepare` by `verify_h2.py`. Totals: arm64: 247 inputs, 202 identical, 44 Stuck, 1 without a result, 0 divergent; amd64: 247 inputs, 202 identical, 44 Stuck, 1 without a result, 0 divergent.
  Against the B2 build's 178 rows (`h2/diff/history/results-*-B2.tsv`): arm64: 16 STUCK -> IDENTICAL (`box2`, `chr3`, `font1`, `g1`, `g10`, `g14`, `g4`, `g5`, `g8`, `inp1`, `inter3`, `lead1`, `lost1`, `pdf1`, `read2`, `shw2`); no IDENTICAL row changed in any binary or result column; amd64: 16 STUCK -> IDENTICAL (`box2`, `chr3`, `font1`, `g1`, `g10`, `g14`, `g4`, `g5`, `g8`, `inp1`, `inter3`, `lead1`, `lost1`, `pdf1`, `read2`, `shw2`); no IDENTICAL row changed in any binary or result column.
  Without a result: arm64 `romn`; amd64 `romn`.
  Before each Stuck point, the model's output against the binary's (`diff.py compare`, column `stuck_prefix`): arm64: 44 STUCK rows, 29 a plain byte prefix, 12 vacuous (the model wrote nothing before it was Stuck: `clk-2038`, `cm-percent-amp`, `cm-recorder`, `env-fsd-empty`, `env-fsd-unset`, `env-fsd01`, `env-sde-bad`, `env-sde-huge`, `env-sde-neg`, `env-sde-unset`, `kpse-huge`, `kpse-neg`), 3 explained (`dump1`: file texput.fmt: a prefix of the binary's decompressed stream; `t205`: stdout: the binary's (cut by signal 11) is a prefix of the model's; `t208`: stdout: the binary's (cut by signal 11) is a prefix of the model's), 0 not a prefix; amd64: 44 STUCK rows, 29 a plain byte prefix, 12 vacuous (the model wrote nothing before it was Stuck: `clk-2038`, `cm-percent-amp`, `cm-recorder`, `env-fsd-empty`, `env-fsd-unset`, `env-fsd01`, `env-sde-bad`, `env-sde-huge`, `env-sde-neg`, `env-sde-unset`, `kpse-huge`, `kpse-neg`), 3 explained (`dump1`: file texput.fmt: a prefix of the binary's decompressed stream; `t205`: stdout: the binary's (cut by signal 11) is a prefix of the model's; `t208`: stdout: the binary's (cut by signal 11) is a prefix of the model's), 0 not a prefix.

<!-- /gen:fidelity-differential -->
- **INITEX evidence** (`h2/evidence/inirun/`): re-run in both configurations on the final build. The spec gains `argv0 pdftex`, `cwd /w` and an empty working-directory listing. The model's terminal output, standard error and `texput.log` are byte-identical to the binary's (and to H.5's run); only the driver's `TIME:` line changed (the cap and peak in `run.json`).
- **Round trip** (`&pdflatex \dump`, `hb/roundtrip.txt`): the model finds `pdflatex.fmt` by the
  modelled kpathsea search. H.3's `kpsefind` table is retired. Its stdout, `texput.log` and
  dumped format stream (`55629ae0…`, 11,621,681 bytes) are byte-identical to the binary's
  (the cap and peak in `hb/roundtrip.txt`).
- **Memory**: the standing retention check (`h5/tools/retention_probe.sh`, `hb/retention/`)
  PASSES on the final build. (C-163: its static half does not see let-bound closures or partial
  applications, so this PASS does not by itself show that nothing is retained; the dynamic half's
  probes below are measured.)
  - static half: 1,807 closures at 627 realizer sites (2026-11-04: 788) and 90 lambdas passed as
    arguments (2026-11-04: 78), 0 failing. The new ones are CLib.v's and Boundary.v's. First
    builds failed it, here and at checkpoint 3. Each cause was removed at the source, never allowed:
    - Kpse.v moved its types to `KTypes.v`, so it depends on no state;
    - `find_file`'s local fontmap closure became `fm_names`;
    - the pattern parser's local test for a repetition sign became `quantified` (`CLib.v`);
  - dynamic half: every probe under the limit (`hb/retention/probes.txt`, `retention_probe.log`:
    the counts and the peak under the 4,000 MB cap). The 50-name meaning-dump prefix's spec gains the boundary's inputs
    (`hb/retention/p50.spec`).
- **Model runs**: every model run of this step ran under `h3/tools/capped.sh` or `diff.py`'s
  per-run cap, at 4,000 MB.
- **Binary timing**: none is reported here (C-145). Every binary run of the committed rows used a
  container-local working directory: the 178 earlier rows were re-run so on 2026-11-04 (C-166; before,
  they came from runs on a case-insensitive macOS bind mount).

## Trusted-base changes

None beyond modelling:
- TB-3 (the translator): the evaluation-order refinement above, which only removes conflicts and
  verifies its own premise;
- TB-5 (the C boundary): the externals above;
- TB-8 (the environment class): it widens from "an empty working directory" to "the snapshot
  the run's identity gives". The snapshot is measured by a committed tool in the pinned image,
  and every question it does not decide is Stuck. The format table `io_kfmt` is measured like
  `io_kpse`.

- TB-5 (C main): H.2's gdb measurement for `pdftex -ini` stays. What depends on the command line
  is now modelled (`cmain_model`), and seven measured command lines show that this is all of
  it, within the class. The program name (`argv0`) becomes an explicit input: kpathsea reads it,
  and `kpse_out_name_ok` prints it.

There is no new realizer and no new primitive. `Extract.v` gains only `Extraction NoInline`
directives for named byte constants.
