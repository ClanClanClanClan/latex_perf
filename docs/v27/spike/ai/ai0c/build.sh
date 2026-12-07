#!/bin/zsh -f
# Build AI-0c part 1 with the spike's pinned Coq (8.18.0, opam switch l0-testing) against
# (Run it as ./build.sh or zsh -f ./build.sh. What ALL OK certifies, and under which threat model: the version 20,
# version 21, version 22 and version 23 blocks (their fix parts included: version 22's and version 23's fix parts, the design
# checks of their parts 1 and 2) at the end of this header, with version 24's RULE 2 and RULE 3 paragraphs, which stand in
# those blocks and beside the code they describe (version 24's part 2 and fix part changed no code: their two paragraphs
# follow version 23's fix part's paragraph below), and version 25's RULE 1 paragraph (one filter, in the build's own zsh, for
# every line of stage 2; the log checked byte by byte; the verdict printed only on exit 0: at stage 2's start, after the
# re-execution), with its token check's printing rule (K35) and its section 1 items beside the code they change (K30's lookup
# of csdp, K33's timers, root directory and access groups, the derivation's (b3) above psnap), and its FIX PART paragraph after
# its part 2's (the design check of parts 1 and 2: K37, every directory on a pinned file's path, with the derivation's (a2) above
# psnap; the modifiers Q and x and the flag b refused, K35; three print sites made faithful, FIDELITY); the earlier versions'
# blocks are their history.)
# h2/coq's Syntax.v, Values.v and Interp.v, then audit it. No generated program (Prog*.v)
# is needed: the statements take the program as a parameter.
#   AI0c.v       the statements and the named protocol tests
#   Proofs.v     §10's theorems proved from the Obligations; the loop agreement; treatments
#   Holes.v      the scoping's holes, stated, in LaTeX's measured order
#   Toy.v        every Obligation, DesignRequirement and the Treatment hold together (version
#                14's: no decision call, so CallsCovered and DecAfterBody at calls hold)
#   Split.v      the KILL fires where what the observer equivalence forgets decides (since
#                version 14, part 2a, as version 13 records: AI0c.v §10d's *13 statements; since
#                part 2b also under version 14's statements, its call being its return)
#   Sentinels.v  the member conditions and the upper bounds refute what they were added
#                to refute: review 7's Stuck-twin PASS, a PASS whose second pass misses
#                the body start, Kill68's no-layout KILL (version 9); a PASS with a
#                non-trivial halting twin, a Stuck twin on the second pass only (version 10);
#                a KILL through a page builder split that BodySplit cannot give (version 11);
#                on lo0's shape no KILL where version 11's class gives one, a KILL through
#                the second pass's files, cq0's shape (version 12); on review 12's Rc.v
#                shape a treatment with two alternatives deciding it (version 13, part 1);
#                under pdfTeX_L (version 13, part 2b): C, D, F-I ported, D's pass meaning
#                sentinel (reloc_meaning), no weakening of adm_obs_upper flipping a verdict
#                (F), review 12's EscapeK.v and cp0/cp1 shape, a KILL under version 13 and
#                a PASS that pass_meaning refutes under version 12's fold points (J), and a
#                decision before the body start, a KILL that DecAfterBody keeps (K); A, B
#                and E on version 12's statements (AI0c.v §10b's *12 names). Each weakening's
#                catcher is measured (NOTE.md §7, from ~/.cache/lp-ai0c/v13/plants/summary.txt)
#                (version 13); since version 14, part 2a, every version 13 section as version
#                13 records (*13 statements, each toy's decision returns its own calls); since
#                part 2b the sentinels of version 14's classes on a toy family with distinct
#                calls and returns: L (a halting span, both directions; the forced fold at a
#                call), M (a cause-only split), H (d) (RG.v, RG2.v; the pass meaning sentinel),
#                A ported (a Stuck return; the split conjunct), K ported (a call before the body),
#                and B, C, F under version 14's statements
#   LoopTable.v  the loop on all 340 pass sequences, expected values from _oracle.py
#   Check.v      every cited theorem bound to its full statement, by its fully qualified name;
#                every definition the statements reach by a definitional equation, and every
#                inductive and record they reach by its eliminator's binding (version 10)
#   Check.heads  the sorted list of Check.v's heads, which stage 3 compares exactly
#   Check.defs   the sorted list of the names Check.v's equations and eliminator bindings pin
#                (version 9; eliminators since version 10)
#   h2.sha256    the sha256 of h2/coq's three files, pinned before they are compiled (stage 0);
#                since version 15 they are copied into a fresh directory, hashed and compiled
#                there, and that directory alone is PS (review 14, R14T-1)
#   twin/        gscan.py, which generates G, the evidence of what the decision spans assign
#                (AI0c.v §3, §10b), from pdftex.web with a recall check; its output G.txt;
#                precision_check.py, a second, independent check of every entry; and
#                pdftex.web.sha256, which pins the input; stage 0 re-runs both where a pdftex.web
#                with that sha256 is found (version 12); G.roots, the manifest of the scan's ROOTS,
#                STOP and INPUT, compared with G.txt's header in every copy (version 13);
#                errs.txt, the error sites of the spans' closures that precision_check.py
#                writes, compared with G.roots in every copy and byte for byte where pdftex.web
#                is found, and errs_ch.txt, the change files' sites, by hand (version 14);
#                tests.txt, the choosing tests AI0c.v's dout dictates, each with its pdftex.web
#                line, its header and count checked in every copy and each text byte for byte
#                where pdftex.web is found (version 15); caps.txt, every overflow site of
#                pdftex.web, in or out of AI0c.v's CapErr with why, the bytes of CapErr's
#                lists and (version 16, part 2) the two printing sites its form rests on,
#                checked against AI0c.v in every copy and against pdftex.web, byte for byte and
#                for completeness, where it is found (version 16); since version 17 (review 16,
#                R16T-1) against AI0c.v's VALUES, by eq_refl Examples generated from it (CapsV.v,
#                stage 3b), and AI0c.v's cap_ definitions' form on its comment-blanked text; since
#                version 18 (review 17, R17C-2) also CapErr's BODY, by an Example per cap_ line that
#                its message line is CapErr, proved by one fixed tactic (CapsV.v, stage 3b)
#   options.allow the option commands the libraries may hold, exactly those in use (version 14)
# Generated in a temporary directory (version 9): Stand.v, each Check.v statement elaborated
# alone and then bound (stage 3), and Reach.v, the Ltac2 search that computes what the
# statements reach (stage 4a); since version 17 also Rc.v (no rc file is read, the header's
# environment) and CapsV.v (CapErr's bytes as Coq values, stage 3b). The log opens with the sha256 of every source file read here.
# Since version 11 the log also prints coqc's and coqchk's -where (the opam switch's, with the
# environment that redirects Coq's library unset) and, at stage 4b, one sha256 over the
# standard library's files that the statements' Coq names come from.
# Every stage fails closed: a parser that sees output it does not expect fails.
# Version 18 (review 17, R17T-1 MEDIUM): ALL OK certifies only THIS RUN'S COMPILE OF THE COMMITTED
# SOURCES. Version 17 compiled each file in this directory and checked only coqc's exit status, so a
# `Cd "twin".` at the end of Proofs.v sent its Proofs.vo elsewhere and every later stage loaded the
# Proofs.vo already here, a stale one in a worktree or a committed one in a fresh archive (review 17's
# plants D and D3: a Proofs.v holding none of Check.v's Proofs_ theorems ended ALL OK). Now:
#   - the build's Coq sources (FILES and Check.v) are copied into a FRESH directory under $tmpd that
#     holds nothing else, each byte for byte the file whose sha256 the log prints; they are compiled
#     there, and every later stage (Loc.v, Stand.v, Alias.v, CapsV.v, Reach.v, PSLib.v, LibAll.v,
#     Scheme.v, coqchk and the audit) loads AI0c from it alone (-Q <fresh> AI0c) from a working
#     directory under $tmpd: coqc and coqchk 8.18 also put their working directory on the load path,
#     under the empty prefix [M: ~/.cache/lp-ai0c/v18/build/cwdlp/]. No coqc or coqchk runs in this
#     directory or names it, so no .vo, .vos, .vok or .glob here is on any load path, and stage 4a's
#     Locate Library must name the fresh directory's file for every AI0c library (the fresh PS
#     directory's for every PS one);
#   - after each compile <fresh>/<f>.vo must exist and be newer than the build's start (the file
#     $tmpd/start, written first), and its sha256 is printed (a compile is byte-deterministic across
#     directories); after the last, the fresh directory must hold exactly the sources and their compiled
#     forms (<f>.vo, .vos, .vok, .glob, .<f>.aux) and the PS directory its eighteen, so a command
#     that wrote a file into either fails there;
#   - stage 1 belts, comments included, every command of 8.18 that changes coqc's working directory or
#     load path or writes a file: Cd; Redirect; the Extraction family, which needs `Require Extraction`
#     (Extraction, Recursive Extraction, Separate Extraction, Extraction Library, Recursive Extraction
#     Library, Extraction TestCompile, which also runs ocamlfind, Extract Constant, Extract Inductive
#     ...: the words Extraction and Extract); Print [Sorted] Universes "<file>", which writes the graph
#     to any path (the word Universes); and the words LoadPath and ML: 8.18 parses no Add LoadPath, Add
#     Rec LoadPath, Remove LoadPath, Add ML Path or Add Rec ML Path, each an unknown option table there
#     that coqc refuses and the option scan would too [M: ~/.cache/lp-ai0c/v18/build/vern/, with Write
#     State, Restore State and Drop, syntax errors in 8.18; Declare ML Module and Load are belted already];
#   - where git's checkout here is docs/v27/spike/ai/ai0c, the tracked files of this directory must be
#     exactly SRCLIST's and DOCLIST's (NOTE.md, which no stage reads): a tracked file the build does not
#     list (a committed Proofs.vo) and a listed file git does not track both fail; elsewhere the
#     directory itself must hold exactly those files (version 19: since version 19 the commit's own tree
#     is compared, below, and a git archive need NOT hold exactly the committed files: review 18's
#     R18T-1, export-subst);
#   - at the end the build has written no file into this directory, and every source, and every fresh
#     copy, still has the sha256 the log printed.
# Version 18 (review 17, R17C-3): a TOKEN CHECK, before the rc test, reads build.sh and
# mutants/mutants.sh as zsh lexes them and refuses any coqc call whose first argument is not -q, any
# coqchk call not of the three forms used (coqchk 8.18 has no -q: `coqchk -q` is "Fatal Error: Unknown
# option -q" [M: ~/.cache/lp-ai0c/v18/build/probe/]), any other use of a Coq executable in code, and any
# in a here-document (no file generated here runs Coq); it prints the counts and floors them.
# Version 19 (review 18; brief §0-§2): ALL OK CERTIFIES A MANIFEST: the list of (path, git mode, git blob id,
# sha256) of every file the build reads from the repository (SRCLIST, DOCLIST and h2/coq's three files),
# computed here from the very bytes compiled, with no git and no filter, printed in full, with one sha256
# over it, its DIGEST. Version 18 said ALL OK certified "the committed sources", and it could not: a source
# that is a symbolic link was hashed, copied and compiled through the link (review 18, R18T-2 = R18C-1 =
# B R18D-1 MEDIUM); a .gitattributes outside this directory had git archive rewrite a source (export-subst:
# review 18, R18T-1 MEDIUM, a committed Proofs.v of the 11 bytes `$Format:%B$` built ALL OK from an archive
# holding the genuine file); and in a checkout the build compiled the working tree, not HEAD (B R18D-2 =
# R18C-3 LOW). Now:
#   - no listed path, no directory on one from the build root down, neither of $H2's two directories nor
#     its three files, and nothing anywhere under this directory or under $H2 is a symbolic link (a hard
#     link needs no check: it is the file itself, whose bytes the manifest hashes and compares with the
#     commit's blob, and which the end hashes again);
#   - where git's checkout here is docs/v27/spike/ai/ai0c (the worktree, a clone), every manifest entry
#     must be HEAD's tree entry (mode 100644 or 100755, the same blob id) and every path HEAD's tree holds
#     under this directory a manifest entry, so ALL OK certifies HEAD, not the working tree (version 20: HEAD's tree
#     as perl's walk reads it; version 19 compared git's listing, which a forged object in the store rewrote,
#     review 19's R19T-1), whatever an
#     ident, eol, text, filter or working-tree-encoding attribute, or an unstaged or staged edit, made of
#     the checkout; HEAD's full id is printed; and (a belt) git check-attr -a prints no attribute for any
#     file the build reads, in the working tree's view or in HEAD's;
#   - where none is (a copy), with AI0C_GIT_DIR (a repository, an absolute path) and AI0C_REV (a commit's
#     full 40-hex id) set, the same comparison with that commit's tree there, which also answers
#     h2.sha256's and the oracle excerpt's provenance (both commits are then read from AI0C_GIT_DIR); with
#     neither set, the last line names the manifest's digest and the one command that ties it to a commit
#     (version 20: the reader's protocol's digest mode, which walks the commit's objects in perl).
#     A build.sh that a transformed copy rewrote certifies nothing about itself: the reader makes the copy
#     from the commit's blobs, or checks it against them, BEFORE running it (NOTE.md §5, the reader's
#     protocol);
#   - (brief §2; B R18D-3 = R18C-4 LOW) every check that reads source text (stage 1's belts, decl.pl with
#     belt0, the option scan, errcite and the cap_ form check; the token check already ran first) runs over
#     the sources, and the belts, decl.pl's blanking, belt0 and the option scan also over h2/coq's three
#     files, BEFORE stage 0's first coqc, so that a file-writing command in any of them is refused before it
#     can run (version 18 compiled first: an absolute-path Print Universes wrote its file, then the belt
#     refused it); (R18P-3 LOW) the h2 loops' FAIL lines reach the log.
# Version 19, part 2 (review 18, C R18D-2, C R18D-3 = R18C-7, R18K-1 LOW; brief §3.2, §3.3): stage 3b's
# CapsV.v ties CapErr's body to twin/caps.txt's names IN BOTH DIRECTIONS and on every axis CapErr reads:
# each capm Example states that the cap_ line's message line, its prefix, cap_text, the name and "=", is
# CapErr FOLLOWED BY ANY BYTES and with ANY show_context lines and ANY line (version 18 stated "=1]." with
# an empty context and no line, so a CapErr narrowed on the tail, the context or the line passed them),
# and each of the 26 out lines gets a capn Example that its message line, with "=1].", is NOT CapErr,
# under any context and line, by one tactic that names no capacity (a CapErr widened by an out name
# failed none of version 18's Examples).
# Version 19, part 3 (the design checks of parts 1 and 2): (B R19D-1 MEDIUM) THE TREE'S OWN CODE IS BUILD CODE.
# gen_loop_table.py (which runs oracle_excerpt.py's body), twin/gscan.py, twin/precision_check.py and
# mutants/mutants.sh run inside the build as build.sh does, with its rights: the manifest names their bytes, and
# a reader who trusts a commit's build.sh trusts these as well; while one runs it can do anything build.sh can,
# so no check after it vouches for what it did. Version 19's parts 1 and 2 ran gen_loop_table.py, and so the
# excerpt's code, BEFORE the excerpt's provenance check (the excerpt was compared with OREV's text after it had
# run): a committed excerpt that rewrote itself to OREV's text, appended a file-writing command to the fresh
# copy of Proofs.v and left a daemon that restored both after the compile built ALL OK, in a checkout and in a
# copy built by the reader's protocol, with its file written (the check's xswap). Now: where git sees OREV the
# excerpt is compared with OREV's text BEFORE anything runs it (a committed excerpt that is not OREV's fails
# before its first line runs; gen_loop_table.py --extract, build code, reads OREV's text and does not run the
# excerpt), and where git does not see OREV the excerpt runs unchecked, as build code, and the last line says
# so; each tree program runs in a process group of its own, and the build fails if a member of the group outlives
# it (a belt: a process that leaves its group is build code's own doing); once every tree program before stage 1
# has run, every source and every fresh copy must still have its printed sha256 and the manifest, computed again,
# must be unchanged, so stage 1's belts, which read the sources here, read the bytes stage 0 compiles; and each
# fresh copy is hashed again immediately before and after its compile and must be its manifest entry's bytes.
# (B R19D-2 LOW) the token check reads each word as zsh joins and expands it: a pattern or brace word in command
# position that could name a Coq executable, and a quoted word whose joined value holds a command line naming one,
# are refused (the header of the check, below). (C R19D-1 MEDIUM) each capm Example is quantified over the PREFIX
# and the NEW-LINE CHARACTER too, and one capr Example states the room form CapErr on every axis: version 19's
# part 2 fixed the prefix at "! " and nl at None, so a CapErr narrowed to context-free errors under any other
# prefix (file_line_error_style's "<file>:<line>: ") failed no statement. (C R19D-4 LOW) capn ties each out name
# at the tail "=1]." under the prefix "! " only: a CapErr widened by an out name for other tails is refused only
# by proof shapes and Check.v's CapErr_eq pin (the conservative direction: CapErr enters only through NoCapOut).
# Version 20 (review 19: R19T-1 MEDIUM, R19T-2, R19T-3, R19C-1 LOW; brief §0-§3). Versions 17, 18 and 19 each met a
# new case of one class, the bytes compiled are not the named commit's (a trailing Cd and a stale .vo; a symbolic
# link; export-subst in a parent .gitattributes; a forged sub-tree in the object store, review 19's R19T-1: git
# checks the hash of a commit and of its root tree when it reads them, not of the sub-trees `git ls-tree -r` and
# `git cat-file blob <rev>:<path>` walk through, so a store whose object for ai0c's tree held another tree's bytes
# built ALL OK under the genuine 431c597e with a Proofs.v that is not its blob, in a copy made by the reader's
# protocol). Version 20 closes the class under a CLOSED THREAT MODEL, which NOTE.md §5 states too:
#   CERTIFIED OBJECT: the content of the commit C whose full id the log prints (HEAD in a checkout, AI0C_REV in a
#     copy): the bytes of its blobs under docs/v27/spike/ai/ai0c and of docs/v27/spike/h2/coq's Syntax.v, Values.v
#     and Interp.v, as this run compiled and checked them. A reader reads C's NOTE.md, Check.v and build.sh; a
#     malicious C is certified as what it is: its build code (build.sh, mutants/mutants.sh, the tree's Python
#     programs and what they run) runs with build.sh's rights, and the co-located pins are LIMIT lines.
#   ADVERSARY MAY CONTROL: every file of the copy or the checkout (bytes, mode, symbolic and hard links, extra
#     files); the index and the working tree against HEAD; git attributes; git config (system, global, repository,
#     worktree, included, environment); replace refs, grafts, alternates and every byte of the object store; every
#     environment variable (HOME, XDG_*, ZDOTDIR, COQ*, OCAML*, GIT_*, PERL*, PYTHON*, DYLD_*, TMPDIR, FPATH, CDPATH,
#     PATH beyond the programs the log prints, and any other: version 21, a PATH with an element that is not an
#     absolute path is refused); rc files; the current directory, and every directory a relative lookup element
#     would name from it (version 21: none is read).
#   TRUSTED, NOT CHECKED (the log prints each with its absolute path and its version or sha256): the OS and its file
#     system (version 22: its /sbin/sha256, which hashes every pinned file, and zsh/stat's zstat, which stats them), with
#     no process but the build's own and its programs' writing, while it runs, to the build's files, the copy, or any
#     directory a lookup path names (version 21: PATH's, fpath's, module_path's, perl's @INC, python3's sys.path, git's
#     exec-path, findlib.conf's path and destdir, the -Q directories, the per-user temporary directory; version 22: the
#     build's own temporary directory, where zsh's here-document files (TMPPREFIX) and its children's TMPDIR now are: the
#     lookup inventory below); /bin/zsh, started with
#     -f, and /etc/zshenv, which zsh reads before any line here (what it did is outside every check below: `zsh
#     build.sh`, which reads the startup files, is outside the model, and the startup refusals below are belts);
#     /usr/bin/env; perl and its Digest::SHA; python3; git; every other program of the PINNED WORD LIST (version 22, rule 1:
#     PINW, every literal command word of build.sh and mutants/mutants.sh that no builtin, reserved word or function names,
#     and rm, which their EXIT traps run; the token check's command words are compared with it: version 24, rule 2, BY FILE,
#     each script's words with the list that script's own hash line pins, K32; versions 22 and 23 compared the union of both
#     scripts' words, and mutants.sh ran head outside its own nine names). Version 22 (rule 1;
#     review 21, R21T-1 MEDIUM): each of these programs, and /bin/zsh, /usr/bin/env and /sbin/sha256, is resolved, stat-ed,
#     hashed and printed BEFORE THE FIRST PROGRAM THAT IS NOT A ZSH BUILTIN RUNS (the pin lines: the name, the PATH answer,
#     the resolved file, its device, inode, link count, mode, size and sha256, a script's interpreter likewise), runs ONLY
#     by that printed file (zsh's command table pinned; the absolute path given to walk.pl for git and to treerun for
#     python3; mutants.sh pins its names from build.sh's table), and is resolved, stat-ed and hashed again at the tool lines
#     and at the end, with every PATH directory listed again. So THE PROGRAM PRINTED IS THE PROGRAM RUN in this sense, which
#     the code makes true (version 24: on fd886443 it was not true of mutants.sh's head, which no line of that file pinned and
#     the empty PATH could not find: command not found, fail-closed; K32): every command word of build.sh and mutants.sh ran the file a pin line prints, unless that file
#     changed or went before a re-check, which then fails (version 22 said: "zsh runs the next PATH match for a hashed file
#     that is gone, and the re-check refuses it"; version 23, review 22's verification, VCSDP-1 LOW: zsh runs the next PATH
#     match whenever the EXEC of the hashed file FAILS, the file gone or its exec refused, as any Seatbelt sandbox refuses a
#     setuid file's, and a ps placed later on PATH ran unprinted while every re-check passed; so, rule 2, PATH is one empty
#     directory after the pin lines, and a failed exec finds no other program and fails [M: ~/.cache/lp-ai0c/v23/build/exp/
#     fallback/results.txt]; a sandboxed run changes the run, a census's included); a program the build runs is the build's own process, and what it does while it runs is
#     refused only where it changes a pinned file, a PATH directory, a source, a fresh copy or the manifest (review 21's
#     selfdel: its daemon's write into coqc's open Proofs.v is refused because the planted perl, printed with its own
#     sha256, unlinked itself, a change the next re-check refuses); a CHILD program's own lookups by name (coqc's psatz
#     running csdpcert, then csdp through /bin/sh) are not this claim's: they are the lookup inventory's, measured by the
#     census (L19); version 23 (rule 2): every child inherits PATH, one empty directory, so a child's lookup by name finds
#     nothing (L19; git's own children get git's exec-path, the installation's, in front: K28). Version 21's sentence, "the program printed is the program run because every PATH element is
#     absolute", was false across time (R21T-1: the lookup that ran perl was not the lookup that printed it). Nothing
#     compares the printed sha256s: the printed programs ARE the reader's installation, and the reader compares the pin,
#     trusted and tool lines with it (version 24, review 23's R23T-2: EACH LINE'S NAME AND PATH WITH ITS sha256, not the sha256
#     alone: a wrapper named perl is printed with its own path and sha256, and a line whose sha256 is some other program's,
#     cmp's line holding /usr/bin/true's, is not that program; the wrapper is a LIMIT, K31's row; VERSION 25, RULE 1, review
#     24's R24T-1 MEDIUM: those lines are printed VERBATIM, by print -r --, and through a filter that is the build's own zsh,
#     not the pinned perl: version 24 printed them with echo, which decoded a backslash-n backslash-c in a PATH directory's
#     name, and the installation's perl record stood in a wrapper's place, K35, K36). perl's and python3's reports of the file they run from (version 20, fix part: the
#     design check's R20D-5) are BELTS, printed "(its own report)": a program that answers the check itself passes it
#     (review 21's R21T-3, machowrap), and the defence against it is the printed path and sha256; a script's interpreter,
#     its #! line, is printed with it (each program a Mach-O executable or a #! script whose interpreter is one: version 21,
#     fix part, the design check's R21D-6; VERSION 24, RULE 2, review 23's R23VT-1: "a Mach-O executable" was, in versions 21
#     to 23, a test of the file's first FOUR BYTES, and a text file beginning cf fa ed fe passed it and was run by /bin/sh;
#     the header is now parsed, a thin file's filetype MH_EXECUTE, a universal file's slices each, and the pin line prints
#     what was read: K31); version 22, fix part (the design check of part 1, B R22D-1 MEDIUM: Apple's
#     /usr/bin/git, printed with the OS's path and sha256, ran the git xcrun's cache in the per-user temporary directory
#     names, so the printed program was not the program run): NO PINNED PROGRAM IS A LAUNCHER OF THE KINDS K26 DETECTS, a #!
#     script, a Mach-O file naming xcrun's library or (version 23) a Python framework stub, so the printed file is the program
#     that runs, not a chooser of one (version 23, fix part, the design check of part 1, B R23D-5 LOW: K26 detects a launcher by
#     those three markers only; a Mach-O launcher holding none, a shim that dispatches on its own name and picks its program
#     from files of the current directory as mise's and rustup's do, is not refused; no pinned name on this machine is one [M:
#     ~/.cache/lp-ai0c/v23/fix/exp/pinscan.tsv], and the pin lines' paths and sha256s, which the reader compares with their
#     installation, are the defence); EACH TRUSTED PROGRAM'S
#     INSTALLATION (version 21, fix part: the design check's R21D-2): the library directories its search paths name
#     (perl's @INC, python3 -I -S's sys.path, git's exec-path, findlib.conf's path and destdir) and the modules, helper
#     programs, plugins and shared libraries it loads from them and through the dynamic loader (the log prints the
#     search paths, each element absolute, not those files: perl's strict, warnings, Fcntl, Time::HiRes, Config, and since
#     version 24 POSIX (the trusted line's report of the signal mask), and their
#     .bundle files, python3's startup modules, git's helpers, Homebrew's libgmp under coqc, libpcre2 and libintl under
#     git), and each program's files located from the directory it is run from (version 22: every program runs by its
#     resolved file's path, so a symbolic link from another directory locates nothing there; coqc's and coqchk's directory
#     must be the switch's bin/, by device and inode; python3's prefix, the directory above its bin/, must be the prefix its
#     own bytes hold, so a hard link or a copy in another directory is refused, review 21's R21T-2; no pyvenv.cfg beside
#     python3 or in its parent; perl is not relocatable; coqc's coq_environment.txt is refused: the design check's
#     R21D-1); the opam switch's coqc and coqchk and Coq's standard
#     library (stage 4b prints one sha256 over the library files the statements reach, which nothing compares: a
#     LIMIT); SHA-1's second-preimage resistance (git's object ids: an object with another content and the same id
#     would pass the tie), and, where C's own author is the adversary, its collision resistance beyond the attacks
#     git's SHA1_DC detects (a belt, below); SHA-256's (the manifest's sha256 lines and its digest); VERSION 24, RULE 2
#     (review 23's verification, R23VT-3): OF THE PROCESS STATE A CALLER HANDS DOWN BESIDES THE ENVIRONMENT (the list above the
#     pin stage: K33), the controlling terminal, the session and the process group (a program that opens /dev/tty reads and
#     writes outside the log; a signal sent to the group reaches every program), and descriptors 1 and 2, where the log goes;
#     the file-creation mask, standard input, the descriptors above 2 and the working directory are SET, and the resource
#     limits, the signals ignored and blocked and the nice value are PRINTED, not checked; VERSION 25 (review 24's R24T-5):
#     the interval timers and the root directory are TRUSTED, not checked, and the access groups PRINTED (K33); VERSION 25,
#     FIX PART (the design check, B R25D-1 MEDIUM): a directory ABOVE a pinned program's resolved file is named by no lookup
#     path, and a process may rename or write to it while the build runs; what that can change, the program a printed path
#     runs, is CHECKED (K37: every directory on each pinned file's path, from /), and what stays TRUSTED is a volume mounted
#     or unmounted, while the build runs, over a directory on such a path or above a PATH element (a mount changes what a
#     path names and moves no change time), and, of each trusted program's installation, the directories its search paths
#     name AND EVERY DIRECTORY ABOVE THEM: no process renames, replaces or mounts over one of them while the build runs. An
#     attack that needs one of these capabilities is a question of this model, not a fault of the build.
# What each check defeats (check: the adversary's capability it defeats [rows: ~/.cache/lp-ai0c/v21/build/plants/ for
# version 21's, ~/.cache/lp-ai0c/v20/build/plants/ for version 20's, earlier versions' as NOTE.md §7 cites them]).
# Version 21 (review 20, R20T-3 = R20C-3 LOW: version 20's table had no row for the listing check, which is what refused
# D and D3, cited D and D3 under two checks they never reach, and had no row for the mode checks): each row has an id
# [Knn], and a checker lists every FAIL site of this file's code and maps it to one id; the table must name exactly the ids
# the sites map to, each with at least one site, except the settings with no FAIL site of their own. Version 22 (review
# 21, R21C-1 and R21T-6 LOW: version 21's header cited part 1's checker, which a catch-all made unable to find a mismapped
# site, and the table's text named neither the Mach-O check nor PDFTEX_WEB's two, which the fix part's checker mapped to
# K03 by message alone): the checker run is ~/.cache/lp-ai0c/v22/build/failsites22.py (version 21's fix part's
# ~/.cache/lp-ai0c/v21/fix/build/failsitesfix.py, extended), over build.sh, mutants/mutants.sh and the token check's
# refusals (its BAD messages, K07's); each check it maps a site by is a (row, phrase, message) triple, and the row's TEXT
# must hold the check's phrase, so a site is mapped to a row that names it, or the checker prints a difference; settings
# with no FAIL site of their own: K16 and K25 (its output, 0 differences: ~/.cache/lp-ai0c/v22/build/failsites22.txt); version
# 22, fix part: ~/.cache/lp-ai0c/v22/fix/build/failsites22fix.py, part 1's with the checks of K26 and of the token check's
# new refusals (its output, 0 differences: ~/.cache/lp-ai0c/v22/fix/build/failsites22fix.txt); version 23: ~/.cache/lp-ai0c/v23/
# build/failsites23.py, the fix part's with rules 1-3's checks (K27-K30, K19's and K26's new refusals, K07's READS-BY-NAME ones;
# its output, 0 differences: ~/.cache/lp-ai0c/v23/build/failsites23.txt); version 24: ~/.cache/lp-ai0c/v24/build/table/
# failsites24.py (its output, 0 differences: ~/.cache/lp-ai0c/v24/build/table/failsites24.txt); version 25: ~/.cache/lp-ai0c/
# v25/build/table/failsites25.py, version 24's with rule 1's and section 1's checks (K27's restated, K30's lookup, K35's and
# K36's sites; its output, 0 differences: ~/.cache/lp-ai0c/v25/build/table/failsites25.txt); version 25, fix part: ~/.cache/lp-ai0c/
# v25/fix/table/failsites25fix.py, part 1's with K37's sites, K35's new refusals and K28's statfs report (its output, 0 differences:
# ~/.cache/lp-ai0c/v25/fix/table/failsites25fix.txt):
#   [K01] env -i (the build re-executes itself with PATH, AI0C_GIT_DIR, AI0C_REV and PDFTEX_WEB alone, version 21: no
#     TMPDIR; zsh sets HOME from the password database): every environment variable, a program-steering one of any name
#     included (PERL5OPT, PERL5LIB and PERLIO, read by every perl here, the walk's included; DYLD_INSERT_LIBRARIES; GIT_*;
#     COQ*, OCAML*) [cfgco and cfggiven: PERL5OPT=-MPlant, PERL5LIB, GIT_TRACE, the sinks empty; envperl19: version
#     19's build ran the planted module in its perl calls; version 21's relenv: PERL5LIB, PERLLIB, PERL5OPT, PYTHONPATH,
#     PYTHONSTARTUP, FPATH, CDPATH, MODULE_PATH, COQPATH, OCAMLPATH, OCAMLFIND_CONF, GIT_EXEC_PATH and TMPDIR, each a
#     RELATIVE path naming a planted directory, dropped, every sink empty];
#   [K02] zsh -f (the first line): rc files ($ZDOTDIR/.zshenv, ~/.zshenv) [cfggiven: ./build.sh under a ZDOTDIR whose
#     .zshenv writes a sentinel, the sentinel empty; ~/.cache/lp-ai0c/v20/fix/zd/ fflag: the same, the .zshenv
#     also disabling exec]; the rcs refusal, the function and alias refusal and (version 20, fix part, R20D-4) the
#     disabled-table refusal: BELTS against a zsh that read its startup files (outside the model: a startup file that
#     ran can switch each off) [zdot-zsh: `zsh build.sh` refused at the first line; zd/ rcs refused at the rcs check,
#     disable (`unsetopt rcs; disable exec`) refused at the disabled-table check, unset (`unsetopt rcs`) PASSED: the
#     LIMIT];
#   [K03] (version 21, brief §0.1; review 20, R20T-1 MEDIUM) every lookup path's elements absolute (the lookup
#     inventory below): PATH, fpath and module_path before any program PATH finds runs (module_path before zsh loads its
#     first module) and PATH again after the switch's bin/ is prepended, perl's @INC, python3 -I's sys.path, git's
#     exec-path, findlib.conf's path and destdir (and no findlib.conf.d), mktemp -d's directory, a tool's #! interpreter
#     (an absolute path, printed with the tool): a directory that depends on the current directory [relpath: review
#     20's plant, its relative element naming nothing from the build directory and its perl from $tmpd/blank: refused at
#     the PATH check, its sink EMPTY; on 5d2723b5 ALL OK with a Proofs.vo compiled from bytes that are not the
#     commit's blob; relempty (an empty element: "::", a leading and a trailing ":"), reldot ("."): refused, their
#     sinks empty; on 5d2723b5 ALL OK, the caller's directory's perl run; the other lookups have no channel past env -i
#     and zsh: relenv (K01)]; version 22 (review 21, R21T-6 LOW: two checks version 21's fix part mapped here without
#     this row naming them): every program printed a Mach-O executable or a #! script whose interpreter, named by an
#     absolute path, is one [rdcat: the design check's no-#! cat; the pin lines check each pinned file so before any runs],
#     and PDFTEX_WEB an absolute path [webrel] whose file there is a regular file, not a link [weblink]; version 22, fix part:
#     a pinned program must be a Mach-O executable, a #! script being a launcher (K26); version 24 (rule 2; review 23's
#     R23VT-1): "a Mach-O executable" was here a test of the file's first four bytes, which a text file beginning with a magic
#     passed; the test is now the header's parse, row K31, where its FAIL site is mapped;
#   [K04] HOME the password database's, an absolute path (a belt: env -i passes no HOME and zsh sets it from that
#     database) [version 21, fix part: homeenv, build.sh run with --env-clean under an environment whose HOME is
#     another directory (zsh keeps a HOME it is given), refused here];
#   [K05] (version 23, review 22's R22C-3, R22VT-2 LOW: the text below, which said a pyvenv.cfg beside PATH's python3 link is
#     refused, is version 21's: since version 22 every python3 runs by its resolved file, so pyvenv and pylink are ACCEPTED and
#     HARMLESS, a copy or a hard link elsewhere is refused by K24 [pyvenvcopy, pyvenvpar, pyhard, pycopy], and since version 23
#     no child can find python3 by name (rule 2, L19); the discriminating row is review 22's pyvenvhome, a pyvenv.cfg whose home
#     names an attacker's standard library with the os.py landmark, which a PATH search of python3 honours even under -I -S
#     [M: ~/.cache/lp-ai0c/review22/verify/text/exp/pyargv0] and which every python3 here, run by its resolved file, ignores:
#     ~/.cache/lp-ai0c/review22/verify/text/plants/pyvenvhome/; version 21's pyvenv row's .pth sink, which -S never runs, told
#     nothing) (version 20, fix part: the design check's R20D-5) PATH finds perl, python3 and git, and perl's $^X and
#     python3's sys.executable are the file PATH finds (the same device and inode): a PATH wrapper that runs the real
#     perl or python3, which the programs' own reports named while PATH ran the wrapper [~/.cache/lp-ai0c/v20/fix/pathx/:
#     a wrapper perl and a wrapper python3 refused, a symbolic link to perl accepted]; version 21, fix part (the design
#     check of part 1's R21D-1 MEDIUM): a link is accepted only where the program locates no file from the path it is
#     invoked by (L18): python3 invoked from its resolved file's directory, no pyvenv.cfg there or in its parent, its
#     prefixes and sys.path its installation's; perl not relocatable: a python3 that a PATH link in a directory holding
#     pyvenv.cfg made a virtual environment [pyvenv: the design check's plant, on 796b2f8f ALL OK with 14 .pth programs
#     run, refused before any python3 runs, its sink empty; pylink: a link to python3.13 from another directory,
#     refused]; version 22 (rule 1; review 21, R21T-3 LOW): these are belts, read from the program's own report and
#     printed "(its own report)": a program that answers the check itself passes it [machowrap22: the wrapper printed by
#     its pin line with its own path and sha256, its trusted line reporting /opt/local/bin/perl5.34; the reader likewise],
#     the defence being the pinned path and sha256; a planted program that unlinks itself on its first call is refused
#     here at its second, which runs another perl [selfdel22: review 21's selfdel verbatim, printed with its own sha256];
#   [K06] (version 20, fix part: the design check's R20D-6) PATH's coqc and coqchk the switch's bin/ (whence -p), each
#     version 8.18.0 with -where the switch's lib/coq; no coq_environment.txt beside either, COQCORELIB the switch's
#     lib/coq-core, COQ_NATIVE_COMPILER_DEFAULT no: a Coq that PATH or its own files redirect [envtxt; the bin and
#     -where checks: no row of their own, [R]];
#   [K07] the token check: a build.sh or mutants.sh edit that runs coqc without -q (self-consistency of the build's own
#     code, not a defence against a malicious C; version 21: every name test ignores case, a Coq executable's name
#     spelled through a backslash or an inner quote is refused anywhere in code, a trap's string must be the EXIT
#     traps' `rm -rf $tmpd` or `rm -rf $tmp`) [qb1-qb3, qhole, version 21's qcase (review 20's plant: a build.sh line
#     `COQC Rc.v` under a HOME whose .coqrc writes a file: refused at the token check, the rc file not read); the probe
#     sets, every earlier one (496 probes): ~/.cache/lp-ai0c/v21/build/qc/probes.summary.txt]; version 21, fix part (the
#     design check's R21D-3, R21D-4, R21D-5): the name tests ignore ASCII case, and a non-ASCII byte in code or in a
#     literal command word is refused (APFS folds U+212A KELVIN SIGN to k); a quoted string holding a substitution's
#     text ($(, ${, $[, a backtick, or their escaped forms in double quotes), which zsh runs where it evaluates the
#     string later (arithmetic, a subscript, a pattern), ${~...} and $~..., let, command -p, a relative command word
#     holding / outside build.sh's top level and a second top-level cd in build.sh are refused [qarith21: the design
#     check's row, a build.sh line `x='y[$(... co${:-qc} Rc.v ...)]' ... (( z = x ))` under a HOME whose .coqrc writes
#     a file, on 796b2f8f ALL OK EXCEPT with the rc file read: refused here, the rc file not read; kelvin, cmdp; the
#     probe sets, 526 probes with the design check's 15 and this part's 15: ~/.cache/lp-ai0c/v21/fix/build/qc/
#     probes.summary.txt, no HOLE]; version 22 (rule 3; review 21, R21C-2 LOW): the check is closed relative to a
#     derived list of transformations (zsh 5.9's manual pages; the table below): the features that create a character
#     their input does not hold are refused (printf, print -f, -P, -b, -e, -s, -S, -v and -z, echo -e, print without -r
#     and echo where their output becomes a value, and the parameter flags #, %, g, p, q, V, ~ and _), every literal $
#     written here must be an external program's argument, in [[ ]], in a here-document body or an EXIT trap's fixed
#     string, no zsh parameter whose value can hold a $ or a backtick is read (WORDCHARS, the functions table's values,
#     $_ and the rest of the derived list), no expansion assigns, PATH and path are named only as a value but for
#     build.sh's one PATH assignment before the pinning (rule 1), and no here-document, here-string or =( ) comes before
#     TMPPREFIX (rule 2) [m20, m22, m23, m25: review 21's HOLEs, refused; qprintf22: refused at the token check, the rc
#     file not read; the probe sets, 544 probes (version 21's 526, review 21's 16, this part's p01 join and p02
#     concatenation), no HOLE, and the derivation's 37 probes, 17 of them HOLEs on 67f8bdf6's check, all refused here:
#     ~/.cache/lp-ai0c/v22/build/qc/run/]; version 22, fix part (the design check of part 1, B R22D-2 LOW: brace character
#     ranges, builtins that print shell state and assignments through a name the check does not read each ran a coqc
#     without -q past part 1's check): every builtin zshbuiltins(1) lists is refused but the derived allow-list, each in
#     the builtins' forms (set -u alone; whence -p and -w alone; typeset, local, export, unset, read and zstat with
#     literal names and no listing form), a brace character range is refused, a for, foreach or select variable must be
#     a literal identifier, and a name no assignment may target (every zsh/parameter table, zsh/mapfile's mapfile, every
#     parameter zsh uses, PATH and path among them) is named in code only as a value but in fixed forms, one of them
#     build.sh's typeset -r PATH path after the line pinning zsh's command table [qbrace22, qcmdtab22: the design check's
#     brace row and this part's command-table row, refused at the token check, the rc file not read; on 0424fd23 the
#     design check's qbrace read the rc file while its log's rc line claimed -q on every coqc call (it ended FAIL at the
#     end, a PATH directory having changed during its run), and qcmdtab0424, qcmdtab22's line on 0424fd23, ended ALL OK
#     EXCEPT with the rc file read; the probe sets, 641 probes (every earlier one, the
#     design check's 4 and 24, this part's 32): no HOLE but t06, the class the check does not see (below), where
#     0424fd23's check has 24: ~/.cache/lp-ai0c/v22/fix/build/qc/all.fix.out, all.head641.out]; version 23 (rule 3; review 22,
#     R22C-1, R22V-1, R22V-2 LOW: (P), a bare _ in arithmetic and ${a:^WORDCHARS} each read a refused parameter by name, and a
#     coqc without -q ran past version 22's check: qwordchars and qunder, reproduced on 324534c2, ALL OK EXCEPT with the rc file
#     read, ~/.cache/lp-ai0c/v23/build/plants/): the READS-BY-NAME class, derived (the table below): the parameter flag P is
#     refused; an arithmetic operand's bare identifiers ((( )), $(( )), for (( )), a subscript that is no associative array's,
#     ${x:o:l}, the l, r and I flags' and the n and b subscript flags' expressions, the F modifier's, [[ ]]'s -eq -ne -lt -gt -le
#     -ge and -t, exit, return, shift, break, continue and repeat) must be names the file assigns, outside the refused parameters
#     (%SPECIAL, _, the text tables) and %PROT; an associative array's key may not name a refused one (a belt); :^ :^^ :* :| take
#     a literal name the file assigns, outside them; ~name may not name one, and ~$... is build.sh's ~$USERNAME alone; no
#     assignment to a parameter zsh sets (SECONDS, RANDOM, ... are integers, whose value zsh evaluates), nor a {name}> descriptor naming
#     one; a glob qualifier's subscript is refused; and `unset _` at each
#     file's top level before its first external program, since a value composed here can name _ and arithmetic then reads $_,
#     an external program's last argument (u=_, then grep's literal $, then (( z = u )): k01b; the brief's arithmetic rule alone
#     leaves 6 such HOLEs, ~/.cache/lp-ai0c/v23/build/qc/all.nounset.out) [qwordchars, qunder: refused at the token check, the
#     sinks empty; the probe sets, 731 probes (every earlier one, 641, review 22's closure's c01-c10 and its verification's
#     d01-h05, version 23's 38): no HOLE, where 324534c2's check has 42: ~/.cache/lp-ai0c/v23/build/qc/all.p2.out, all.head.out];
#     and the fixed forms rules 1 and 2 add: PATH=/private/var/empty after build.sh's PATH assignment and before its hash line,
#     and bps=("${pipestatus[@]}") after the escape filter's pipeline (pipestatus, integers); version 23, fix part (the design
#     check of part 1, B R23D-1, B R23D-2 LOW: the flag D and the modifier q write $'\n' for a new-line, so a value composed here
#     held a $, its row qmodq ALL OK EXCEPT with the rc file read while the rc line claimed -q on every coqc call,
#     ~/.cache/lp-ai0c/v23/dcheck/build/runs/qmodq/; and [[ -v ]] and a builtin's subscripted name argument read a parameter by
#     name, unseen): the flag D and the modifier q (in ${...}, on an unbraced parameter, in a glob qualifier) refused, derived by
#     RUNNING every flag and modifier on every byte (the table's VERSION 23, FIX PART block); [[ -v w ]] only on a literal name
#     the file assigns, outside %RBN, with no subscript; a name argument's subscript refused (none is used), and shift's name
#     argument [qmodq: refused at the token check; the probe sets, 757 probes (version 23's 731, the design check's r01-r14,
#     this part's r15-r26): no HOLE, where 019849d8's check has 18: ~/.cache/lp-ai0c/v23/fix/qc/all.fix.out, all.head.out];
#     version 24 (rule 2): two refusals more, umask and ulimit in three fixed forms alone (`umask 022`, `$(umask)` and
#     `$(ulimit -a)`: any other form would set a mask or a limit from a value; K33) and the list a file's hash line pins,
#     which must be readable from the file's text (K32); a function of this file must be that function wherever its name
#     runs (defined once, at a line's start, outside every other function's body, and before every literal use of its name
#     in the file's text: K32; a definition inside a compound command is read as unconditional, a LIMIT: as zsh parses
#     the files, 14 of build.sh's were inside the escape filter's brace group (version 24), and since version 25 all 30 are
#     inside the brace group that holds stage 2 (the filter's left side), whose lines run in order, and none is inside an
#     if, a loop, a case or another function [M: ~/.cache/lp-ai0c/v25/build/derive/fnnest.txt]); the token check also prints, per file, its command words, its functions,
#     its EXIT trap and that list (the V, G, T and H lines), which build.sh compares by file (K32) [the 757 probes and this
#     part's, re-run on this check: no HOLE, ~/.cache/lp-ai0c/v24/build/qc/all.v24.out; the pairs of files:
#     ~/.cache/lp-ai0c/v24/build/qc/pairs/run.out];
#   [K08] (version 21, brief §0.2; review 20, R20C-1 LOW) every literal command word judged by the file a path search
#     finds for it, by device and inode and by sha256, against the switch's Coq executables: a Coq executable run under
#     another name (case folding, a hard or symbolic link, a copy) [qcaseL2: qcase with the token check's case-folded
#     test removed, refused here; qlink: a PATH directory whose mycc is a symbolic link to the switch's coqc and a
#     build.sh line `mycc -q Rc.v`, refused here]; version 21, fix part (R21D-4, R21D-5): the case folding APFS applies
#     beyond ASCII (U+212A to k) is seen here too, by file; a literal command word that is no builtin, reserved word or
#     function the scripts define (the token check's F lines) and has no file a path search finds is refused, and so is
#     one whose path names no file (both were skipped silently) [nofile]; version 24 (rule 2; review 23, R23C-2's
#     verification): "a path search finds" is version 21's wording: since version 23's rule 2 PATH is one empty directory,
#     and the file judged is the one zsh's pinned table runs for the word (whence -p answers from the table); the words
#     judged are each file's own (no builtin, reserved word or function OF THAT FILE: K32), mutants.sh's running the file its
#     own table holds, build.sh's pin for that name; a word that names no file zsh's pinned table runs is refused;
#   [K09] -q, the empty XDG directories and the rc test: Coq's rc files [rcq]; version 24 (review 23, R23C-4 LOW): the rc
#     line says "no coqc call written in the scripts lacks -q", what the token check read; A LIMIT, with its row: a coqc
#     call that run-time DATA builds (a program's output evaluated in arithmetic) is written in no script, passes the token
#     check and reads the rc file [q_underval: review 22's qunder plant, its second line alone: ALL OK EXCEPT, the rc file
#     read, ~/.cache/lp-ai0c/v24/build/rows/q_underval/];
#   [K10] (version 21, R20T-3: a row the table lacked) the mode checks: AI0C_GIT_DIR or AI0C_REV set in a checkout,
#     AI0C_GIT_DIR not a directory's absolute path, AI0C_REV not a full 40-hex id, AI0C_GIT_DIR holding no such commit,
#     a checkout with no HEAD commit: a copy or a checkout tied to a commit other than the one the log names [modeco,
#     modedir, modehex, modenone];
#   [K11] THE TIE (perl's walk, below): the object store, replace refs, grafts, alternates, a promisor's objects and
#     every git read path: every object from the named commit down to each file the build reads is re-hashed in
#     perl and the walk is perl's [gforge, gforgeco, gforgedeep, gforgeh2, gforgeorev, gforgeblobh2, gforgecommit,
#     gforgeroot; readerforge for the reader's protocol; gforgeblob, a forged blob the build reads from disk, is
#     refused by the manifest]; and (version 20, fix part: the design check's R20D-1 MEDIUM, R20D-2 LOW) a tree entry
#     name holding a control character, which walk.txt (the digest's text) and the walk's T lines would read as two
#     records [gnlname: the check's commit C, whose ai0c tree names "NOTE.md\n100644 blob <id>\t<path>/Proofs.v",
#     refused by the reader's digest mode (version 20, part 1's reader printed the digest of a copy whose Proofs.v is
#     no blob of C) and by the tie in given mode; gnlh2: the check's C2, a T line for h2/coq forged by such a name,
#     refused by the tie; ~/.cache/lp-ai0c/v20/fix/rows/]; h2/coq's tree is read at its exact path (treeat); git
#     hash-object over the same bytes, SHA1_DC where git is built with it: a known SHA-1 collision attack's blocks (a
#     belt); git ls-tree -r -z equal to perl's walk (a belt);
#   [K12] no symbolic link: a link among the files read or the directories that hold them [sym, gsym, symdir, symh2];
#   [K13] (version 21, R20T-3 = R20C-3: a row the table lacked) the listing check: in a checkout the files HEAD's tree
#     holds in this directory, in a copy the files this directory holds, exactly SRCLIST's and DOCLIST's, each source
#     present: an extra, stale or committed file, or a listed one missing [D (review 17's: a copy holding version 17's
#     compiled files) and D3 (a committed Proofs.vo): "here, not listed by the build (SRCLIST or DOCLIST): Proofs.vo";
#     gD3, aExtraFile, gTrackedUnlisted];
#   [K14] the manifest compared with the walk: the copy's or checkout's bytes and modes, a file missing or extra, the
#     index and the working tree, an attribute that rewrites bytes (export-subst, ident, eol, text, filter,
#     working-tree-encoding) [version 19's gsub, gsubcomment, gident, geol, gdirty, gstaged, wrongrev, ghard, gD];
#   [K15] git check-attr -a (a belt): an attribute on a file the build reads, named [gattr, gident];
#   [K16] git's configuration, a setting with no FAIL site of its own (GIT_CONFIG_NOSYSTEM=1, GIT_CONFIG_GLOBAL=/dev/null,
#     -c core.fsmonitor=false on every git command, GIT_NO_LAZY_FETCH=1, GIT_PAGER=cat, and no git command that applies
#     a filter, a textconv or a diff): a repository config that makes a git command run a program or change its output
#     [gcfgfsmon, gcfgtextconv, gcfgfilter and gcfgquote: core.fsmonitor, a textconv and a filter driver (each a sink
#     program) and core.quotePath=false, in the builds cfgco (a checkout) and cfggiven (AI0C_GIT_DIR), ALL OK, the sinks
#     empty; gcfglazy: a promisor remote's upload-pack, refused, its sink empty; and the design check of part 1's build
#     C, on 373f8319, whose git commands and git environment this commit keeps (~/.cache/lp-ai0c/v20/dcheck/build/
#     build-C.typescript: checkout mode under a pty, the repository's config setting every hook and hook.<n>.command,
#     pager.<cmd> and core.pager, core.fsmonitor through include and includeIf, credential, ssh, askpass, gpg, editor
#     and diff.external programs, alternateRefsCommand, upload-pack hooks, a promisor remote's upload-pack, trace2
#     targets and aliases, with a replace ref to a forged ai0c tree, grafts, shallow, info/attributes and
#     core.attributesFile and a hostile environment: ALL OK on the genuine blobs, every sink empty)]; after the tie no
#     config can make the build accept bytes that are not C's: it can only make a git command fail, or run a program,
#     which these exclude for every git command run here;
#   [K17] the fresh directories, cpok, bytesok and the end re-hash: a file changed after it was hashed (bytesok, cpok)
#     [version 19's xswap], a compile whose output went elsewhere or a file a compile wrote into a fresh directory (each
#     .vo present and newer than the build's start, each fresh directory exactly the sources and their compiled forms),
#     a file the build left here (the end) [the source belts (K19) refuse every Cd, Redirect and Extraction plant first,
#     and D's and D3's stale or committed Proofs.vo are refused by the listing check (K13); version 20 cited D and D3
#     here; version 21, fix part (the design check's R21D-7): cdup, review 17's Cd plant on a copy whose build.sh has
#     the Cd belt removed (`Cd "..".` at the end of Proofs.v), refused here, its Proofs.vo written to the fresh
#     directory's parent; the other checks of this row: R, no row of their own; version 22 (rule 2): a psatz compile's
#     .csdp.cache and trace files [M: ~/.cache/lp-ai0c/v22/build/exp/tmpdir/w/]];
#   [K18] treerun's process groups: a tree program's daemon [xdaemon];
#   [K19] the source belts before stage 0: a file-writing or load-path command in a source [puabs, cdabs, h2puabs]; version 23
#     (review 22, R22T-1, R22C-2 LOW): also micromega's ML tactics xsos_*, wsos_*, xpsatz* and wpsatz* and Ltac2's Ltac1.ref
#     (xsos: reproduced on 324534c2, ALL OK with an adversary's csdp run and never printed, ~/.cache/lp-ai0c/v23/build/plants/
#     xsos/build324.out; on this tree refused at the pin stage, csdp on PATH (K30), and with no csdp at this belt, xsosnoadv), A
#     BELT ONLY: a list of names cannot close the class, since Ltac2 builds a tactic's name from strings (review 22's
#     verification, micro t7); the class is closed by rule 2 (K28, K30);
#     version 22 (rule 2; review 21, R21T-5 LOW): micromega's psatz, which runs csdpcert and csdp, a program PATH finds,
#     from TMPDIR [R: no source uses it; exp/tmpdir];
#   [K20] the provenance checks (h2.sha256 the pin of the PS copies, h2.sha256 against H2REV's blobs, H2REV's h2/coq tree,
#     the oracle excerpt against OREV's blob before anything runs it): a copy of h2/coq or of the oracle that is not the
#     named commits' [xswap, noh2];
#   [K21] stage 4a's Print Libraries and Locate Library, and stage 4b's Lib.v (version 21, fix part: its checks, l.3184-3205
#     in version 21, were mapped to K22 by failsites.py's catch-all, the design check's R21D-7): every library loaded
#     with the statements' is AI0c's, PS's or Coq's, every AI0c library the fresh directory's file and every PS one the
#     fresh PS directory's, every reached library a .vo under the standard library: a library loaded from another
#     directory [R: no row reaches it, kept so; version 20 cited D and D3 here, which the listing check (K13) refuses
#     first; a row needs a build.sh whose own stages load another directory, which every earlier check refuses];
#   [K22] the statement checks (stages 0-4, the mutants, LoopTable.v, twin/'s files, errcite, CapErr's bytes): what ALL
#     OK says about C's sources (they compile, every cited theorem bound and pinned, the statements reach no unpinned
#     name, the audit's assumptions Coq's primitives), not a capability of the adversary's list [NOTE.md §7's rows];
#   [K23] (version 22, rule 1; review 21, R21T-1 MEDIUM) print before run, run what was printed, refuse any change by the
#     end: every name of the pinned word list resolved by a fresh search of PATH and by whence -p, which must agree, its
#     file stat-ed by zstat (zsh/stat loaded) and hashed by /sbin/sha256 and printed before any program runs; zsh's
#     command table pinned; the token check's command words the pinned word list; mutants.sh's nine names build.sh's
#     pinned files; and the re-check at the tool lines and at the end, every name, pinned file and PATH directory as at
#     the start: a planted program that runs before it is printed (version 21's first perl), that deletes or replaces
#     itself, or a file added to a PATH directory [selfdelw5: a Mach-O perl answering the self-report belt and unlinking
#     itself on its fifth call, printed with its own sha256, refused at the tool lines; selfrep: a #! perl replacing
#     itself with the installation's bytes, printed with its own sha256, refused at the tool lines; prepre22: a planted
#     perl's first call after the pin lines, where on 67f8bdf6 (prepre67) it ran before the log held a line; selfdel67:
#     review 21's selfdel on 67f8bdf6, ALL OK with a forged Proofs.vo]; version 22, fix part: zsh/mapfile loaded (the
#     launcher test, K26), and PATH and path read-only after the pinning, so no assignment changes them later whatever
#     builds its name (K07 refuses each first); version 23 (rule 2): the fresh search and the listing are the START'S PATH's
#     (opath), PATH itself being one empty directory after the pin lines (K28); mutants.sh takes its nine files from build.sh's
#     table (absolute, printable, executable) and requires that empty PATH, with no search of its own; version 24: "the token
#     check's command words the pinned word list" was the UNION of both scripts' words, and "mutants.sh's nine names" were not
#     all its words (head): the comparison is by file now, row K32; the PATH directories' part of the re-check, and which
#     fields it compares, is row K34 (rule 3), the names' and the pinned files' parts staying here;
#   [K24] (version 22, rule 1; review 21, R21T-2 LOW) the installation's directory, where a program locates files from
#     the directory it is run from: coqc's and coqchk's file in the switch's bin/ (by device and inode), python3's
#     prefix, the directory above its bin/, a NUL-terminated string its own bytes hold, and no pyvenv.cfg there: a hard
#     link or a copy of an installation's program in another directory [pyhard (review 21's, remade with this part's
#     sink), pycopy: refused before any python3 runs, their sinks empty; pyhard67: on 67f8bdf6 ALL OK, the planted
#     encodings/__init__.py run 8 times];
#   [K25] (version 22, rule 2; review 21, R21T-4, R21T-5 LOW) the temporary files, a setting with no FAIL site of its own:
#     TMPPREFIX the build's own directory's zsh, set before the first here-document (the token check refuses one before
#     it: K07), and TMPDIR the build's own tmp/, exported to its children: zsh's here-document files under /tmp/zsh, and
#     OCaml's and csdpcert's temporary files under /tmp [the census row's listings of /tmp and the per-user temporary
#     directory before and after; exp/tmpdir]; version 22, fix part: TMPPREFIX read-only after its assignment;
#   [K26] (version 22, fix part; the design check of part 1, B R22D-1 MEDIUM) no pinned program is a LAUNCHER, a program
#     that runs another it locates from data no line prints: a #! script (it runs its interpreter, and a version manager's
#     shim chooses its program from files of the current directory and its parents), and a Mach-O executable whose bytes
#     name /usr/lib/libxcselect.dylib, xcrun's library (Apple's developer-tool shims, /usr/bin/git, /usr/bin/python3 and
#     /usr/bin/make among one file's 78 names, run the program the per-user temporary directory's xcrun_db names), read by
#     zsh itself (zsh/mapfile) and refused before any program runs [xshim22: git pinned as /usr/bin/git through a PATH
#     directory in front, refused at the pin stage, before any pin line prints or any program runs; on 0424fd23 the design check's xshim2 ended ALL
#     OK EXCEPT with that git pinned and run, and its probe showed the shim exec the program a crafted xcrun_db names;
#     the reader likewise (~/.cache/lp-ai0c/v22/fix/build/rows/xshimreader/)]; version 23 (review 22, R22T-4 LOW: K26 passed a
#     Python framework stub, a Mach-O launcher of the Python.app it names, refused only by K24's prefix test, its pin line saying
#     "no launcher"): such a stub, a Mach-O file whose bytes hold both __PYVENV_LAUNCHER__ and Python.app/Contents/MacOS/Python
#     (python.org's and Homebrew's bin/python3; conda's python3.13 holds the first alone [M: ~/.cache/lp-ai0c/v23/build/
#     STATE.txt]), is a launcher too, refused before its pin line prints; version 23, fix part (the design check of part 1, B
#     R23D-5 LOW): K26 refuses #! scripts, Mach-O files naming xcrun's library and Python framework stubs, by those markers, not
#     every launcher: a Mach-O shim holding none (mise- or rustup-style) passes it; none is pinned here [M: ~/.cache/lp-ai0c/v23/
#     fix/exp/pinscan.tsv, every PATH file of a pinned name: the markers only in /usr/bin/git, /usr/bin/python3 and the framework
#     stubs]; the TRUSTED paragraph says so; version 24 (rule 2: a pin line says only what was tested): the pin lines said "no
#     launcher", which these three marks do not show (review 23's R23T-2: a Mach-O wrapper holding none is pinned); they now
#     say "no #! line, no xcrun library and no Python framework stub among its bytes", and the wrapper is K31's LIMIT row;
#   [K27] (version 23, rule 1; review 22, R22T-3 LOW: a PATH element holding ESC[63D printed a planted perl's pin, trusted and
#     tool lines so that a terminal showed /opt/local/bin/perl: ctl, reproduced on 324534c2, ALL OK, ~/.cache/lp-ai0c/v23/build/
#     plants/ctl/build324.out) every value printed before the escape filter printable ASCII: every PATH, fpath, module_path and
#     cdpath element, AI0C_GIT_DIR, AI0C_REV, PDFTEX_WEB, HOME, PWD, USERNAME, the password database's home (~$USERNAME: version
#     23, fix part, B R23D-5 LOW: cdpath and that home were checked and not listed) and this file's path refused before the first line is
#     printed if it holds a byte outside 0x20-0x7e, and every pinned program's resolved file (a link's target) before its pin
#     line [ctl, escal (the verifier's 120-column redraw, both elements and each alone): refused at the control byte, before
#     any line, the sinks empty]; version 25 (rule 1): no line is printed before the filter any more, and the check stays, a
#     belt, and what keeps a value's new-line from making a second line of the log; THE ESCAPE FILTER (versions 23 and 24;
#     K36's row since version 25): every line after the pin lines passed through the pinned perl, which writes a control byte, 0x7f, a malformed UTF-8 byte, a C1, bidirectional
#     or separator character and the backslash of a "\x" as \xHH [M: ~/.cache/lp-ai0c/v23/build/exp/filter/]; the print sites
#     derived from this file, mutants/mutants.sh, the helpers and the reader, each before the filter on checked values or after
#     it: ~/.cache/lp-ai0c/v23/build/prints/ (0 raw sites); version 23, fix part (the design check of part 1, B R23D-4 LOW: the
#     filter passed a new-line and U+200B raw, and git rev-parse --show-toplevel, the checkout's physical path, was printed inside
#     three lines, so a checkout reached through a link to a directory named with a new-line and U+200B ended ALL OK with three
#     injected lines, its row toplevel, ~/.cache/lp-ai0c/v23/dcheck/build/runs/toplevel.out): the filter writes every byte outside
#     printable ASCII but the new-line as \xHH, the log printable ASCII and new-lines [M: ~/.cache/lp-ai0c/v23/fix/exp/filter/];
#     show-toplevel's answer goes through pname; the trusted line's perl, python3 and git reports are refused unless one line of
#     printable ASCII; and the derived list also classes every command substitution a printed line embeds (HEX, NUMBER, a FAIL
#     line's, a TRUSTED report, one perl escapes, a committed file's), 0 unclassified, and sees indented print sites, which part
#     1's pattern missed (~/.cache/lp-ai0c/v23/fix/prints/: 428 sites, 0 raw; on 019849d8 7 unclassified);
#   [K28] (version 23, rule 2; review 22's verification, VCSDP-1 LOW) PATH ONE EMPTY DIRECTORY after the pin lines,
#     /private/var/empty (a directory of root's, not a link, no entry, not writable by this user, checked then and at every
#     re-check), inherited by every child (git puts its exec-path, the installation's libexec/git-core, in front of it for its
#     own children [M: ~/.cache/lp-ai0c/v23/fix/exp/gitchildpath.txt], TRUSTED, and the census sees no git child run here: version
#     23, fix part, B R23D-5 LOW): a failed exec of a pinned file finds no other program, and a child's lookup by name
#     finds nothing [psfb: review 22's sandboxed build with a late ps, reproduced on 324534c2 (ALL OK, the late ps run once);
#     here ps is not run, the late ps never runs; the fallback measured in ~/.cache/lp-ai0c/v23/build/exp/fallback/; mutants.sh
#     runs by build.sh's pins under it]; a program the trusted line runs must print its line (a failed exec is a refusal): uname
#     and df (version 25, fix part: python3's statfs report in df's place, B R25D-4), and since the fix part (B R23D-5 LOW:
#     version 23's part 1 checked those two alone) perl's, python3's and git's reports too, each non-empty and printable ASCII;
#   [K29] (version 23, rule 2; VCSDP-1) no pinned program setuid or setgid (mode 04000 or 02000): a sandbox denies such a file's
#     exec (forbidden-exec-sugid) [psfbs: a setuid copy of uname first on PATH and an adversary's uname after it, sandboxed: on
#     324534c2 the pinned uname's exec was denied and zsh ran the adversary's, never printed; here refused at the pin stage];
#   [K30] (version 23, rule 2; review 22, R22T-1, R22C-2 LOW) no entry named csdp, compared without case, in any directory of
#     the start's PATH, at the start, at the tool lines and at the end: micromega's csdpcert runs csdp wherever a search of PATH
#     finds one (a belt under K28: no child sees the start's PATH) [xsos: refused at the pin stage, its csdp never run];
#     version 24 (rule 3): and between those instants, by the directory's own change time, which an entry added and removed
#     moves (K34) [r3's csdp: a csdp added and removed between the start and the tool lines, refused]; version 25 (section
#     1.2; review 24, R24T-3 LOW: a listing misses a csdp in a directory that may be searched and not read, mode 0311, and one
#     named with U+017F, which APFS folds to s and zsh's :l does not; on f78e62c3 both passed, ALL OK, ~/.cache/lp-ai0c/v25/
#     build/logs/F1combo.out): and none found by a lookup of the name csdp in each directory, the file system folding case
#     and normalization as it does for coqc's own search [csdp0311, csdplongs: each refused at the pin stage, nothing run,
#     ~/.cache/lp-ai0c/v25/build/rows/csdp0311/, rows/csdplongs/ (their plants: rows/csdp/)];
#   [K31] (version 24, rule 2; review 23's verification, R23VT-1 LOW) THE HEADER PARSE: every pinned program's header parses as a
#     Mach-O executable, read by zsh and /sbin/sha256 before any pinned program runs (a thin 64-bit file's magic and its
#     filetype MH_EXECUTE; a universal file's slice count, each slice inside the file, each slice's thin magic and filetype),
#     and the pin line prints what was read: a file the kernel refuses with ENOEXEC, which zsh and perl's exec then run with
#     /bin/sh, a program no line prints [vt1: review 23's text file beginning cf fa ed fe, as uname in front on PATH; on
#     fd886443 pinned as "a Mach-O executable (cffaedfe), no launcher" and run by /bin/sh, ~/.cache/lp-ai0c/v24/build/repro/
#     vt1/; here refused at the pin stage, before any pin line prints, nothing having run it: ~/.cache/lp-ai0c/v24/build/rows/vt1/;
#     the crafted files of ~/.cache/lp-ai0c/v24/build/exp/macho/, each refused, or parsed and never run by /bin/sh: exp/pm/];
#     A LIMIT, KEPT (review 23, R23T-2): a Mach-O WRAPPER, a real executable that holds none of K26's marks and execs
#     another program, parses, is pinned and is printed with ITS OWN path and sha256, which the reader compares, name and
#     path with the sha256, with their installation [machowrap: review 23's wrapper as perl in front on PATH, none mode: ALL
#     OK EXCEPT the manifest's commit, the wrapper's own path and sha256 in perl's pin and tool lines, the wrapper run 492
#     times, ~/.cache/lp-ai0c/v24/build/rows/machowrap/];
#   [K32] (version 24, rule 2; review 23, R23C-2 = R23T-1 LOW; the evidence's O1) EACH FILE'S OWN LIST: the token check prints,
#     per file, its command words, its functions, its EXIT trap and the list its own hash line pins, read from its text, and
#     build.sh requires each file's command words in the list its own hash line pins (no builtin, no reserved word, no
#     function of that file; rm with the EXIT trap), build.sh's list PINW, the token check's table of external programs PINW,
#     mutants.sh's list a part of PINW with no name it does not run, every PINW name run by build.sh or pinned by mutants.sh,
#     and the path words the pinned ones: a program one script runs and its own table does not pin, which under PATH's one
#     empty directory is "command not found" [o1: fd886443's mutants.sh, which ran head outside its nine names (run as
#     build.sh runs it: 9 "command not found: head", ~/.cache/lp-ai0c/v24/build/repro/o1/mutants.fd88.out), under this
#     build.sh: refused at the token check, naming head, ~/.cache/lp-ai0c/v24/build/rows/o1_oldmutants.out; pairs of the two
#     files with one edit each, run through build.sh's own comparison lines: a word run and not listed, a name listed and
#     not run, a name outside PINW, PINW without a name mutants.sh lists, a function of the OTHER file, a list no text
#     gives, a function defined after its use, twice, indented or inside another body: each refused (and mutants.sh's list
#     moved into one literal parameter, by an older rule, its quoted coqc: conservative); a listed and pinned head and an
#     unused function: passed; 21 pairs, ~/.cache/lp-ai0c/v24/build/qc/pairs/run.out]; a
#     file whose hash line's list cannot be read from its text is refused by the token check (the list this file's hash
#     line pins), and so is a function that is not that function wherever its name runs (K07);
#   [K33] (version 24, rule 2; review 23's verification, R23VT-3 LOW) THE INHERITED PROCESS STATE (the list above the pin
#     stage): the file-creation mask set to 022, standard input /dev/null and every descriptor above 2 closed, before any
#     file is made, in build.sh, mutants.sh and the reader (settings with no FAIL site of their own); the caller's mask and
#     the resource limits printed (zsh's umask and ulimit -a, refused if empty or not printable; the token check allows
#     umask and ulimit in three fixed forms alone); perl's report of the process state (the descriptors a program here has,
#     the signals ignored and blocked, the nice value) printed, one printable line, and a descriptor open besides 0, 1 and 2
#     refused: a caller's mask that makes the build's own files unreadable, a descriptor left open, limits and ignored
#     signals that no line named [umask0277: on fd886443 a refusal at mkdir, no line naming the mask, ~/.cache/lp-ai0c/v24/
#     build/repro/vt3/; here the whole build runs with the mask set and the caller's 0277 printed, ALL OK EXCEPT the
#     manifest's commit (none mode): ~/.cache/lp-ai0c/v24/build/rows/umask0277/; nofile: a caller's limit of 20 open files,
#     printed, the whole build running (ALL OK EXCEPT, none mode); with 10, zsh cannot open build.sh and no line runs:
#     ~/.cache/lp-ai0c/v24/build/rows/nofile/]; version 25 (section 1.4; review 24, R24T-5 LOW): the interval timers and the
#     root directory, TRUSTED and not checked, and the access groups, in perl's report, join the inventory (the list above the
#     pin stage): a caller's timer kills the top-level zsh, the log's only writer, so the log ends with no verdict line, and
#     no line follows the build's exit [timer1, timer60: on f78e62c3 a 30 s timer gave its caller 142 after 155 lines and the
#     orphaned group wrote on to ALL OK, ~/.cache/lp-ai0c/v25/build/logs/F4alarm30.out; here ~/.cache/lp-ai0c/v25/build/rows/
#     timer60/, rows/timer1/];
#   [K34] (version 24, rule 3; review 23, R23C-3 LOW) THE PATH LISTING'S COMPARED FIELDS, derived above psnap (which resolution
#     or executed file each protects): each PATH element's device, inode, change time and link text; each entry's name,
#     type and link text; the whole lstat of each entry bearing a pinned name and of each link on a pinned name's chain
#     (the pinned files' own records and sha256s are K23's): an entry added, removed, renamed, replaced or re-pointed, an
#     entry bearing a pinned name put later on PATH, a csdp added and removed between two listings (the directory's change
#     time), a pinned file swapped and restored (K23's record) [~/.cache/lp-ai0c/v24/build/rows/r3/: add, remove, rename,
#     repoint, latename, csdp and swap, each refused at the tool lines; c3: the change time of an unrelated file and the
#     times of an unrelated directory entry moved during the build, ALL OK (~/.cache/lp-ai0c/v24/build/rows/c3/), where
#     fd886443 failed (~/.cache/lp-ai0c/v24/build/repro/c3/build.fd88.out)]; NOT compared, since no resolution and no
#     executed file depends on it: another entry's device, inode, mode, link count, size and times; version 25 (section
#     1.3; review 24, R24T-4 LOW): a link entry whose target lies outside PATH changes the answer while no listed field
#     moves (the derivation's (b3)): K23's fresh search at the tool lines and at the end refuses it, and between them no
#     name is resolved by the start's PATH (K28) [link: the target made after the pin lines, refused at the tool lines,
#     ~/.cache/lp-ai0c/v25/build/rows/link/build.out];
#   [K35] (version 25, rule 1; review 24, R24T-1 MEDIUM) EVERY LINE WRITTEN BY A PRIMITIVE THAT WRITES ITS ARGUMENTS
#     VERBATIM: the token check refuses, per file, an echo, a print without -r, with an option other than r, n and l or with
#     no -- before its arguments, and every printf (rule 3, since version 22), and the parameter flag Q (read without -r is
#     refused among the builtins' forms, K07), and (version 25, fix part, the design check's B R25D-2) the modifiers Q and x
#     and the flag b, in ${...}, on an unbraced parameter and in a glob qualifier (the modifier Q decodes a value's $'...'
#     escapes as the flag Q does; x and b add quoting or backslashes; the decoding-site list's row Z4 runs every flag and
#     modifier on the escape forms): echo, print without -r, Q and read without -r decode backslash escapes or
#     quoting inside a value (a PATH directory named with a literal backslash-n backslash-c cut a wrapper
#     perl's pin, trusted and tool lines before its path and sha256 and printed the installation's perl record in their
#     place, ALL OK on f78e62c3: ~/.cache/lp-ai0c/v25/build/logs/F1combo.out) [qcF: this token check on f78e62c3's
#     build.sh and mutants.sh refuses 413 sites, among them build.sh l.1586 and l.1587, the pin lines' two echo commands,
#     ~/.cache/lp-ai0c/v25/build/rows/qcF/qcF.out; echo: the judge's plant, the wrapper perl in a PATH directory named
#     with backslash-n backslash-c, a LIMIT as machowrap is: ALL OK EXCEPT the manifest's commit (none mode), the wrapper's
#     own path and sha256 in its pin and tool lines and its path in the trusted line, ~/.cache/lp-ai0c/v25/build/rows/echo/
#     build.out]; the decoding-site list (every place a value could be
#     decoded before the filter sees it, each closed or naming its rendering, 0 open): ~/.cache/lp-ai0c/v25/build/decode/
#     decode.txt; the derived print sites, each with its primitive (0 raw, 0 decoding): ~/.cache/lp-ai0c/v25/build/prints/
#     prints.txt;
#   [K36] (version 25, rule 1; review 24, R24T-1 MEDIUM, R24VT-1 and R24T-5 LOW) THE FILTER AND THE LOG'S BYTE CHECK (the
#     derivation at stage 2's start): every line of stage 2, line 1 (the env line) included, passes one filter run by the
#     top-level zsh, which renders every byte outside printable ASCII but the new-line, and the backslash of a "\x", as
#     \xHH, checks each rendered line before print -r writes it (the filter met bytes or lines it could not render), holds
#     the last line, and prints the verdict only when the build exits 0 (the filter exited; the build's group exited and its
#     last line is not its verdict); an earlier line that reads ALL OK is printed as not the build's verdict; FIDELITY:
#     the filter's inverse gives back a printed value's bytes [fid: a PATH element holding every printable ASCII byte but
#     the colon and every escape form echo, print and printf decode, ALL OK EXCEPT the manifest's commit (none mode), each
#     line printing it decoding to its bytes,
#     ~/.cache/lp-ai0c/v25/build/rows/fid/; esc: review 24's verifier's element named with a literal backslash-e[31m, no
#     byte outside printable ASCII in the log, ALL OK EXCEPT the manifest's commit (none mode), ~/.cache/lp-ai0c/v25/build/
#     rows/esc/; vt1: R24VT-1's PATH element
#     rel\nALL OK\c, refused at the element check with the element printed as it is and no line reading ALL OK, rc 1,
#     ~/.cache/lp-ai0c/v25/build/rows/vt1/; timer: K33's rows];
#   [K37] (version 25, fix part; the design check of parts 1 and 2, B R25D-1 MEDIUM) EVERY DIRECTORY ON A PINNED FILE'S PATH
#     (the derivation's (a2), above psnap): every directory on the path of each pinned file (PINX and each pinned name's
#     resolved file), from / down, its device, inode and change time, recorded by pdrec at the pin stage before the file is
#     hashed, and compared by pdchk at the tool lines and at the end: a directory on such a path renamed or replaced since
#     the start, as its device or inode, or its change time and its parent's both moved, show (a rename moves both) [b2: the
#     design check's plant, a link perl -> X/tgt/perl, X outside PATH, X/tgt swapped with X/evil after the tool lines and
#     swapped back: on 5dd957be ALL OK with the swapped-in program run 29 times, ~/.cache/lp-ai0c/v25/dcheck/build/logs/
#     b2.out; on the fix part's tree refused at the end, ~/.cache/lp-ai0c/v25/fix/rows/b2/; noise: a file made and removed in a
#     directory on a pinned file's path whose parent does not change, ALL OK EXCEPT the manifest's commit (none mode),
#     ~/.cache/lp-ai0c/v25/fix/rows/noise/]; NOT COMPARED: a directory's change time where its parent's did not move (the
#     home directory's, where other programs make files);
# THE TIE (brief §1; review 19, R19T-1 MEDIUM). For REV (HEAD or AI0C_REV), H2REV and OREV, walk.pl (below) reads
# every object on the path with `git cat-file <type> <id>`, its raw bytes, and re-hashes it: the SHA-1 of "<type>
# <length>\0" and the bytes must be its id; it parses the commit's tree line and every tree's entries from those bytes
# itself (git's binary tree format, its modes, names and order), walking from the commit's root tree to all of
# docs/v27/spike/ai/ai0c and to h2/coq's three files (REV), to those three files (H2REV) and to
# scripts/tools/_oracle.py (OREV), reading and re-hashing the blobs it hands to the build (H2REV's three,
# OREV's one). So git is a byte source only: no git read path, no object in the store and no config is trusted. The
# manifest (the bytes read here, hashed here) is compared with perl's walk, never with git's listing; git ls-tree
# -r -z must print exactly perl's walk (a belt); the log prints the number of objects verified per commit.
# Version 20 (brief §3.1; review 19, R19T-2 LOW): NO STARTUP FILE, NO FUNCTION, NO ALIAS. Version 19's first line was
# `#!/bin/zsh`, so zsh ran $ZDOTDIR/.zshenv (~/.zshenv) before this file's first line, a channel no check here sees
# once it ran (it could define a function coqc that drops -q). The first line now starts zsh with -f (./build.sh;
# or run zsh -f ./build.sh), which reads /etc/zshenv alone (TRUSTED); a zsh that read its startup files (`zsh
# build.sh`, `source build.sh`) is refused here where it left the option rcs set, and so is any function or alias but
# zsh's two defaults (run-help=man, which-command=whence) and any global or suffix alias (under -f only /etc/zshenv
# could define one; zsh/parameter, which holds those tables, loads when they are read, under -f too [M]). Version 20,
# fix part (the design check's R20D-4): these are BELTS, not the defence: a startup file that ran can unset rcs,
# disable a builtin or a reserved word (`disable exec` made `exec` run PATH's program of that name) or undo any check
# here before this line [M: ~/.cache/lp-ai0c/v20/dcheck/build/zd/]; only the -f of the first line keeps startup
# files from running, and `zsh build.sh` is outside the threat model (TRUSTED: /bin/zsh started with -f). They also
# refuse a disabled builtin, reserved word, alias, function or pattern character (zsh/parameter's dis_ tables) [M:
# ~/.cache/lp-ai0c/v20/fix/zd/].
# Version 21 (brief §0.1, §0.2, §1; review 20: R20T-1 MEDIUM, R20T-2, R20T-3, R20T-4, R20C-1, R20C-3, R20C-4 LOW).
# Versions 17-20 each met a new case of a class; review 20's MEDIUM is a NAME LOOKUP whose result depends on the current
# directory (a relative PATH element: R20T-1). Version 21 closes the class: EVERY NAME THE BUILD LOOKS UP RESOLVES TO THE
# FILE THE LOG PRINTS, THE SAME FROM EVERY DIRECTORY (version 21, fix part, the design check's R21D-2: that holds for a
# command word; a module, a helper, a plugin or a shared library is looked up along a SEARCH PATH whose absolute
# elements the log prints, the files loaded from it being the installation's, TRUSTED: L8, L9, L11, L17). THE LOOKUP
# INVENTORY, every lookup by name that build.sh,
# mutants/mutants.sh, gen_loop_table.py, the perl and python helpers here and the reader's protocol make (lookup: who
# looks up; its path elements, as the log prints them; how it is closed [rows, ~/.cache/lp-ai0c/v21/build/plants/];
# the same table: ~/.cache/lp-ai0c/v21/build/lookups.txt; version 22, with L19-L21 and its fix part's L22:
# ~/.cache/lp-ai0c/v22/build/lookups.txt):
#   L1 a command word (zsh's search, its hash table and whence -p; perl's exec, system and open '-|', which walk.pl's git
#     and treerun's programs use; the programs git itself runs): build.sh, mutants.sh, walk.pl, treerun, the reader;
#     PATH (the env line; the reader's first line): every element absolute, an empty element, "." or a relative one
#     refused before any program PATH finds runs (build.sh: after the env -i re-exec, which runs /usr/bin/env and
#     /bin/zsh by their absolute paths, and again after the switch's bin/ is prepended; mutants.sh: at its start, a
#     belt; the reader: before anything else); assigning PATH empties zsh's hash table [M] [relpath, relempty, reldot,
#     readerpath]; version 21, fix part (R21D-5): `command -p`, which searches zsh's default path, not PATH, is refused
#     by the token check, and a literal command word that is no builtin, reserved word or function the scripts define
#     must have a file a path search finds [cmdp, nofile]; version 22 (rule 1): every name of the pinned word list resolved
#     (a fresh search of PATH and whence -p, which must agree), stat-ed, hashed and printed before the first program runs,
#     zsh's command table pinned to those files after the last PATH assignment (any later one refused), perl's exec given
#     absolute paths (walk.pl's git, treerun's python3), mutants.sh's names pinned from build.sh's table, and every name
#     resolved again at the tool lines and at the end [selfdelw5, selfrep, prepre22; a child's own lookups: L19]; version 22,
#     fix part (B R22D-2): PATH and path read-only after the pinning (typeset -r: every assignment form tried, whatever builds
#     its name, refused at run time [M: ~/.cache/lp-ai0c/v22/fix/exp/arith/]), and no name of zsh's command table or of PATH
#     assigned but by the fixed lines (the token check: qcmdtab22; t01-t04, x01, x02);
#   L2 python3's subprocesses: none (the tree's Python programs and the -c helpers spawn no program [R]; version 22: the
#     census, L19, logged none);
#   L3 git's helper programs: git; git --exec-path (printed): absolute, refused otherwise; GIT_EXEC_PATH dropped (env -i;
#     unset -m 'GIT_*') [relenv];
#   L4 zsh's . and source, along PATH for a name without /: none (the token check refuses both words) [R];
#   L5 autoload, along fpath: none (the token check refuses autoload; no function is defined before the first line);
#     fpath printed, its elements absolute, refused otherwise (FPATH, which zsh reads [M], is dropped by env -i) [relenv];
#   L6 a zsh module (zsh/parameter, which loads when its tables are read; zmodload is refused): module_path (printed):
#     absolute, refused otherwise before the first module loads (zsh ignores MODULE_PATH in the environment [M]) [relenv];
#   L7 cd's search, along cdpath: build.sh, mutants.sh, the reader: emptied (its value printed first), and every cd names
#     an absolute directory ($tmpd/..., $PSD, $AID, ${0:a:h}, mutants.sh's $tmp/...) [relenv: CDPATH];
#   L8 perl's use, require and do, along @INC (strict, warnings, Digest::SHA, Fcntl, Time::HiRes, Config): every perl;
#     @INC, the search path the log prints: absolute and no code reference, refused otherwise, checked before the first
#     module loads (the module files loaded from it are the installation's, TRUSTED, not printed; version 21, fix part);
#     perl not relocatable ($Config{userelocatableinc} unset, checked); PERL5LIB, PERLLIB and PERL5OPT dropped (env -i)
#     [relenv];
#   L9 python3's import, along sys.path: every python3 -I -S (gen_loop_table.py, twin/gscan.py, twin/precision_check.py,
#     the -c helpers); sys.path, the search path the log prints: absolute, refused otherwise, and (version 21, fix part)
#     every element under the installation's prefix, sys.prefix, sys.base_prefix, sys.exec_prefix and sys.base_exec_prefix
#     the resolved file's installation (gen_loop_table.py checks it too, and that it runs under -I -S); -I: no script
#     directory, no working directory, no user site, no PYTHON* variable; -S (version 21, fix part, R21D-2): no site, so
#     no .pth file of the installation's site-packages runs (distutils-precedence.pth did) [relenv; pyvenv];
#   L10 coqc's and coqchk's load path: -Q $PSD PS and -Q $AID AI0c at every stage, mutants.sh's -Q $PSD PS -Q $PWD AI0c
#     (version 20 passed stage 0's PS compile -Q . PS and mutants.sh -Q . AI0c), all absolute; the working directory,
#     which coqc and coqchk add under the empty prefix, and micromega's cache files in it (.lia.cache), always a
#     directory the build made under $tmpd and cd'd to by its absolute path (coqc's --version, -where and -config,
#     which load nothing, run in the build directory); COQPATH, COQLIB and COQCORELIB unset and dropped, no
#     coq_environment.txt; the standard library coqc -where's (printed) [relenv: COQPATH; envtxt];
#   L11 findlib, coqc's plugin loading: OCAMLPATH and OCAMLFIND_CONF unset and dropped; findlib.conf (printed with its
#     sha256), its path and destdir elements, the search path the log prints, absolute, refused otherwise, no
#     findlib.conf.d (the plugins loaded from it are the installation's, TRUSTED) [relenv: OCAMLPATH, OCAMLFIND_CONF];
#   L12 mktemp -d's directory: build.sh, mutants.sh, the reader: macOS's per-user temporary directory (confstr
#     _CS_DARWIN_USER_TEMP_DIR), not TMPDIR [M]; build.sh prints it (the tmp line), each requires it absolute, a
#     directory and not a link; TMPDIR is no longer kept [relenv: TMPDIR]; version 22 (rule 2): a TMPDIR of the build's
#     own, $tmpd/tmp, is exported to its children after the environment check (L21);
#   L13 a script's interpreter (the kernel's lookup of its #! line): every tool the tool lines print; a script's #! line
#     and its interpreter (an absolute path, refused otherwise) printed with it (mutants/mutants.sh's #!/bin/zsh -f); the
#     reader refuses a script among its programs [readerpath]; version 21, fix part (the design check's R21D-6): a file
#     with neither a Mach-O header nor a #! line is run by zsh and perl with /bin/sh (ENOEXEC), so every trusted and tool
#     program must be a Mach-O executable or a #! script whose interpreter is one (tchk; version 21's #! test ran inside
#     a command substitution, where its exit left the build running), and the reader's programs Mach-O executables
#     [rdcat: the design check's no-#! cat]; version 22, fix part (B R22D-1): no pinned program is a #! script (K26, L22);
#   L14 a command word holding a /, and every file the build and the tree's programs open by a relative name: the
#     working directory, which is the build directory for every top-level command (cd ${0:a:h} is the only top-level cd:
#     version 21, fix part, the token check counts it) and a directory under $tmpd inside each ( cd ... ); version 21,
#     fix part (R21D-5): a command word holding a / outside build.sh's top level must be an absolute path [relsub];
#   L15 git's repository: the build directory's (checkout mode, rev-parse run from it) or --git-dir=AI0C_GIT_DIR (an
#     absolute path, refused otherwise); GIT_DIR, GIT_WORK_TREE and every other GIT_* dropped [the mode rows, K10];
#   L16 (version 21, fix part: the design check's R21D-8) pdftex.web: PDFTEX_WEB, kept by env -i, an absolute path
#     (refused otherwise, before any program PATH finds runs), or the default $HOME/.cache/lp-spike-h1/...; the path is
#     printed, and a file there must be a regular file, not a link (its bytes pinned by twin/pdftex.web.sha256) [webrel];
#   L17 (version 21, fix part: R21D-2) the dynamic loader's lookup of each trusted binary's shared libraries: absolute
#     install names (otool -L [M: ~/.cache/lp-ai0c/v21/fix/build/exp/dyld.txt]); DYLD_* dropped by env -i; the
#     libraries are the installation's, TRUSTED, not printed [R];
#   L18 (version 23, R22C-3: the sentence "python3 must be invoked from its resolved file's directory, with no pyvenv.cfg
#     there or in its parent, refused before any python3 runs" is version 21's; since version 22 every python3 runs by its
#     resolved file, a PATH link and a pyvenv.cfg beside it locate nothing, and only the pyvenv.cfg beside or above the
#     RESOLVED file is refused; review 22's pyvenvhome is the row) (version 21, fix part: R21D-1) the files a program locates from the path it is INVOKED BY, not from the file it
#     resolves to: python3's pyvenv.cfg beside it or in its parent (a virtual environment: its home moves the standard
#     library, its site-packages' .pth files run as code): python3 must be invoked from its resolved file's directory,
#     with no pyvenv.cfg there or in its parent, refused before any python3 runs; coqc's and coqchk's
#     coq_environment.txt (K06); perl (not relocatable, checked) and git (exec-path compiled in [M:
#     ~/.cache/lp-ai0c/v21/fix/build/exp/gitlink.txt]: Homebrew's git; Apple's /usr/bin/git is a launcher, L22) locate
#     nothing so [pyvenv, pylink]; version 22 (rule 1): every
#     program runs by its resolved file's path, so a link from another directory locates nothing there, and a hard link or
#     a copy is refused by the installation's directory (K24) [pyhard, pycopy];
#   L19 (version 23, rule 2; review 22, R22T-2, R22VT-1 LOW: the text below claimed more than the census measures) a CHILD's
#     lookup by name: every child inherits PATH, ONE EMPTY DIRECTORY (K28; git's children: git's exec-path, the installation's,
#     in front), so it finds nothing: coqc's micromega's test for
#     csdp, a python3 or a /bin/sh word looked up by a child all fail. What each census measures: the shim census (below) sees
#     the execs along PATH of names that exist on PATH (none now reaches a child); a lookup of a name found nowhere is seen only
#     by a census of the SANDBOX kind, review 22's verification's verify/csdp/cen/, adopted as a row: the build under
#     sandbox-exec with a profile reporting every exec, every existence test and read under /private/var/empty and under a
#     directory in front of PATH, and every write outside the build's temporary directories [~/.cache/lp-ai0c/v23/build/census/:
#     census23.zsh, its lookups.tsv; version 23, fix part (the design check of part 1, B R23D-5 LOW): that run's build.sh was a
#     pre-commit one (sha256 313cc5a1), neither dc86f4a0's nor the code-final commit's; the census of the code-final commit's own
#     blobs: ~/.cache/lp-ai0c/v23/fix/census/censusX/ (result.txt; the fix part's STATE.txt); version 24, whose rules 2 and 3
#     changed this file: the same census, run on version 24's code-final commit's blobs after that commit, writes
#     ~/.cache/lp-ai0c/v24/fix/census/censusX/result.txt, and the NOTE says what it found]; a sandbox changes the run (a setuid exec is denied: K29). The pinned names are left out of
#     the shim census because rule 1 runs them by their printed files; a child's PATH lookup of one would reach PATH's own
#     answer (pinp: for python3, a link that locates pyvenv.cfg, R22VT-1), which K28 now takes from every child.
#   L19, version 22's text (version 22, rule 2; review 21, R21T-5 LOW) a CHILD program's own lookup of a name along PATH (perl's exec, git's
#     helpers, coqc's plugins and provers, a /bin/sh script's command words), found by CENSUS, not by reading: the census
#     row, a full build whose PATH has in front a directory of logging shims, one per name found in any other PATH directory
#     (3054 of the 3079 found: the 25 pinned names excluded, since rule 1 runs those by their printed files and a child's
#     lookup of one finds the pinned file along the same PATH, which the re-checks refuse to see changed) and csdp, each a
#     /bin/sh script logging its name, parent and arguments before it runs the next PATH match
#     [~/.cache/lp-ai0c/v22/build/census/mkshims.zsh, census.zsh; the build: ~/.cache/lp-ai0c/v22/build/plants/runs/
#     census22/, ALL OK EXCEPT the manifest's commit (none mode), its log census.log]: 0 CALLS, so no child program of the
#     build looks a name up along PATH. A name in the switch's bin/, which build.sh puts first, finds the switch's file for
#     every child (the switch is TRUSTED; a census of it would need a plant there, which the brief forbids). coqc's
#     micromega psatz runs the switch's csdpcert, which runs csdp through /bin/sh from TMPDIR [M: the micro-census
#     ~/.cache/lp-ai0c/v22/build/census/psatz/, coqc -q on a 4-line file using psatz under the same shims: 2 calls of csdp,
#     its parent sh]: no source uses psatz, the sources are belted against it (K19) and its cache files refused (K17);
#     version 22, fix part: the census of the code-final commit X's tree, ~/.cache/lp-ai0c/v22/fix/build/runs/censusX/ (its
#     count in census.log and the fix part's STATE.txt), and of the fix part's first tree, census22fix/ beside it (0 calls);
#   L20 (version 22, rule 2; review 21, R21T-4 LOW) zsh's here-document and here-string files: TMPPREFIX, $tmpd/zsh, set
#     before the first here-document (the token check refuses a here-document, a here-string or =( ) before it; under
#     env -i zsh's own default is /tmp/zsh [M: ~/.cache/lp-ai0c/v22/build/exp/zshhash/t2.zsh]); mutants.sh's under its own
#     mktemp -d directory (it writes none), the reader's under its own;
#   L21 (version 22, rule 2) the children's temporary files: TMPDIR, $tmpd/tmp, exported after the environment check
#     (OCaml's Filename.temp_file: csdpcert's sos*.dat-s and param.csdp, and the directory csdp runs in, move there [M:
#     ~/.cache/lp-ai0c/v22/build/exp/tmpdir/]); mktemp -d ignores it [M: same]; python3's tempfile and perl's File::Temp
#     are not used [R]. A belt: the census row listed this user's entries of /private/tmp and the per-user temporary
#     directory before and after its build (census22/tmp.before.txt, tmp.after.txt, tmp.newer.txt): none of the build's
#     (no zsh*, sos*, camlo*, ocaml* or param.csdp entry; its own directory removed by its EXIT trap), the rest the OS's
#     daemons', other applications', and a concurrent build's own directory;
#   L22 (version 22, fix part; the design check of part 1, B R22D-1 MEDIUM) a LAUNCHER's lookup of the program it runs, made
#     through data no line prints and no census sees (it is no lookup along PATH): Apple's developer-tool shims (/usr/bin/git,
#     /usr/bin/python3, /usr/bin/make: one file of 78 names, linking /usr/lib/libxcselect.dylib) run the program that xcrun's
#     cache, the per-user temporary directory's xcrun_db, names (or DEVELOPER_DIR, dropped by env -i, or
#     /var/db/xcode_select_link) [M: `env -i xcrun_verbose=1 /usr/bin/git --version` resolves through that xcrun_db to
#     /Library/Developer/CommandLineTools/usr/bin/git; the design check: a crafted xcrun_db made the shim exec a sink]; a
#     version manager's shim, a #! script, reads files of the current directory and its parents: REFUSED, every pinned file
#     a Mach-O executable whose bytes, read by zsh (zsh/mapfile), name no libxcselect (K26) [xshim22; the reader's
#     ~/.cache/lp-ai0c/v22/fix/build/rows/xshimreader/]. Of the pinned names, only git and python3 have such a shim on this
#     machine (/usr/bin/git, /usr/bin/python3; every file of /bin, /sbin, /usr/bin and /usr/sbin that links libxcselect: 107
#     [M: ~/.cache/lp-ai0c/v22/fix/STATE.txt]); python3's was refused already, by accident (its bytes hold no prefix: K24);
#     version 23 (R22T-4): a Python framework stub, refused (K26).
# THE COMMAND-WORD RULE (version 21, brief §0.2; review 20, R20C-1 LOW): the token check reads names, and a name is not a
# file (on APFS, which ignores case, COQC runs coqc; a link or a copy gives coqc another name), so every literal command
# word is also judged by the file it runs: a path search for it (whence -p, under the absolute PATH) must not find one of
# the switch's Coq executables (by device and inode, or by sha256), unless the word is coqc or coqchk itself, whose calls
# the token check reads; its case-folded name test is a second belt [K07, K08].
# Version 21, fix part (the design check of part 1, R21D-1 MEDIUM, R21D-2 to R21D-8 LOW; their dispositions
# ~/.cache/lp-ai0c/v21/fix/dcheck_dispositions.txt). The design check met the next case of the lookup class: a program
# that reads files relative to the path it is INVOKED BY, not to the file it resolves to (python3's pyvenv.cfg: a PATH link
# to the installation's python3.13 in a directory holding pyvenv.cfg passed K05, every python3 -I ran its .pth programs,
# and the build ended ALL OK with the genuine digest, R21D-1). Now: L18 (python3 invoked from its resolved file's
# directory, no pyvenv.cfg there or in its parent, before any python3 runs; its prefixes and sys.path its installation's;
# every python3 runs with -I -S; perl not relocatable); the TRUSTED installations named with their search paths (L8, L9,
# L11, L17: R21D-2); the token check's refusals above (R21D-3, R21D-4, R21D-5); every command word a builtin, a
# function or a file (R21D-5); every printed program a Mach-O executable or a #! script whose interpreter is one, refused
# outside a command substitution (R21D-6); PDFTEX_WEB an absolute path, its file printed (L16: R21D-8); and the check
# table's rows reached by rows (K04 homeenv, K17 cdup) or [R] (K21), ~/.cache/lp-ai0c/v21/fix/build/failsitesfix.py naming
# every FAIL site's row explicitly, with no catch-all (R21D-7).
# Version 22 (brief §0, §1; review 21: R21T-1 MEDIUM, R21T-2 to R21T-6, R21C-1, R21C-2 LOW; their reproducers and this part's
# rows: ~/.cache/lp-ai0c/v22/build/plants/, STATE.txt). Versions 17-21 each met a new trust MEDIUM: git objects (20), lookups
# relative to the current directory (21), and now a lookup that changes BETWEEN the run and the print (review 21's R21T-1:
# version 21's first PATH program, perl at its l.551, ran before any line printed a program, and a planted perl that
# unlinked itself on that call left every later lookup the installation's perl, ALL OK with a forged Proofs.vo; reproduced on
# 67f8bdf6 in ~/.cache/lp-ai0c/v22/build/plants/selfdel67/). Version 22 closes the class "what the log prints is not what
# ran", in time as well as in space, and the two neighbouring classes review 21 found by hand:
#   RULE 1, PRINT BEFORE RUN, RUN WHAT WAS PRINTED, REFUSE ANY CHANGE BY THE END: the threat model's TRUSTED paragraph
#     (restated), the pinning block after the environment check, the check table's K23 (the pin lines and the re-checks) and
#     K24 (the installation's directory); HOME is checked by zsh's own tilde expansion, not perl;
#   RULE 2, EVERY LOOKUP AND EVERY TEMPORARY FILE A RUN PROGRAM MAKES IS FOUND BY CENSUS: the census row (below, L19), zsh's
#     here-document files under TMPPREFIX inside the build's own directory, set before the first here-document (the token
#     check refuses one before it), the children's TMPDIR inside it too (OCaml's temporary files: csdpcert's work files move
#     there [M: ~/.cache/lp-ai0c/v22/build/exp/tmpdir/]), psatz belted (K19) and its cache files refused (K17), and the
#     temporary-file inventory (L20, L21) with the census row's listings as a belt;
#   RULE 3, THE TOKEN CHECK CLOSED RELATIVE TO A DERIVED LIST OF TRANSFORMATIONS: the table below, the check's version 22
#     block, K07.
# Version 22, fix part (the design checks of parts 1 and 2: B R22D-1 MEDIUM, B R22D-2 LOW, C R22D-1 to R22D-4 LOW; their
# dispositions, rows and probes: ~/.cache/lp-ai0c/v22/fix/dcheck_dispositions.txt, STATE.txt). The design check of part 1 met
# RULE 1's next case, a program the log prints that is not the program that runs although its path and sha256 are the OS's: a
# LAUNCHER (Apple's /usr/bin/git, an xcrun shim, runs the git that the per-user temporary directory's xcrun_db names: B
# R22D-1, ALL OK EXCEPT on 0424fd23 with it pinned). Now no pinned program is a launcher (K26, L22, the TRUSTED paragraph;
# the reader likewise: ~/.cache/lp-ai0c/v22/fix/build/reader.zsh). And RULE 3's derivation had three gaps (B R22D-2: brace
# character ranges; this part found builtins that print shell state and assignments through a name the check does not
# read, 24 HOLEs on 0424fd23's check): the transformation table's version 22, fix part block, K07; PATH, path and TMPPREFIX
# read-only after their fixed assignments (K23, K25, L1). The design check of part 2 (C R22D-1 to R22D-4, all wording) is
# answered in Sentinels.v's header and ~/.cache/lp-ai0c/v22/fix/coq/derive/derive.py.
# Version 23 (brief §0, §1; review 22 and its verification: R22T-1 to R22T-5, R22C-1 to R22C-4, VCSDP-1, R22V-1, R22V-2, R22VT-1,
# R22VT-2 LOW; their reproducers on 324534c2 and this version's rows and measurements: ~/.cache/lp-ai0c/v23/build/, STATE.txt).
# Review 22 found no wrong verdict; its code findings fall into three classes, each closed as a class:
#   RULE 1, NO ADVERSARY-CONTROLLED BYTE REACHES THE LOG RAW (R22T-3; as the fix part makes it exact: NO BYTE OUTSIDE PRINTABLE
#     ASCII BUT THE NEW-LINE, and no new-line inside a value the build prints in one of its own lines): every value a line before
#     the escape filter prints, every PATH, fpath, module_path and cdpath element, AI0C_GIT_DIR, AI0C_REV, PDFTEX_WEB, HOME, PWD,
#     USERNAME, the password database's home, this file's path and every
#     pinned program's resolved file, is refused before the first line is printed if it holds a byte outside printable ASCII (K27;
#     no FAIL line before the check prints a value); every line after the pin lines, the build's, its programs' and git's stderr,
#     passes through the ESCAPE FILTER, the pinned perl writing every display-changing byte as \xHH (K27, below at the pin lines);
#     the print sites of this file, mutants/mutants.sh, the helpers and the reader are DERIVED and each is before the filter on
#     checked values or after it, 0 raw (~/.cache/lp-ai0c/v23/build/prints/); the reader likewise;
#   RULE 2, NO PROGRAM RUNS BY A PATH SEARCH, NOT EVEN AFTER A FAILED EXEC, AND NO CHILD FINDS A PROGRAM BY NAME (VCSDP-1, R22T-1,
#     R22C-2, R22T-2, R22VT-1): option (A) of the brief, measured against (B) [~/.cache/lp-ai0c/v23/build/exp/fallback/, micro/;
#     STATE.txt]: (B), every pinned program an absolute command word, closes the fallback (zsh searches no PATH for a word holding
#     a /) but not a child's lookup (coqc run by its absolute path still ran a csdp on PATH for micromega's t1 and t7) and would
#     change every command word of both scripts; (A), PATH ONE EMPTY DIRECTORY after the pin lines (K28), closes both (the
#     fallback finds nothing; coqc's test finds no csdp; a child's python3, sh or helper lookup finds nothing) with a full build,
#     mutants.sh (now taking build.sh's pins with no search of its own) and both censuses working [M: the sandbox existence census
#     ~/.cache/lp-ai0c/v23/build/census/census23a/lookups.tsv: no child looks a name up]: (A) is taken. ps is no longer run, no
#     pinned program may be setuid or setgid (K29), no entry named csdp on the start's PATH (K30), micromega's tactic belt
#     widened, a belt (K19), and a Python framework stub is a launcher (K26);
#   RULE 3, THE TOKEN CHECK REFUSES EVERY FEATURE THAT READS A PARAMETER NAMED IN ITS OPERAND (R22C-1, R22V-1, R22V-2): the
#     READS-BY-NAME class, derived from zsh 5.9's manual pages and measured, in the transformation table's VERSION 23 block
#     (below), K07; and `unset _` at each script's top (a value composed here can name _);
#   and R22C-4 (git's stderr at the checkout's rev-parse, now 2>/dev/null) and R22C-3, R22VT-1, R22VT-2 (K05, L18, L19 restated;
#     review 22's pyvenvhome the discriminating row; under (A) no child can find python3 by name).
#   PART 2 (brief §0 rule 4, §2; review 22, R22P-1 MEDIUM, R22V-P1, R22K-1, R22K-3 LOW; ~/.cache/lp-ai0c/v23/coq/, STATE.txt):
#     the dout and dstuck LIMIT lines below, restated from the SUM SITES of pdftex.web (~/.cache/lp-ai0c/v23/coq/sumsites.tsv:
#     each site where a legal layout's sizes are summed into an int32 or a dimension is scanned from one, with what bounds it
#     under a legal layout and the step of h2/coq that makes R Stuck there, computed on toy states in
#     ~/.cache/lp-ai0c/v23/coq/toy/SumSites.v); no code changes.
#   FIX PART (the design checks of parts 1 and 2: B R23D-1 to B R23D-5, C R23D-1 MEDIUM, C R23D-2 to C R23D-5 LOW; each
#     verified, fixed with its row or probe, and recorded in ~/.cache/lp-ai0c/v23/fix/dcheck_dispositions.txt; scratch and
#     STATE.txt: ~/.cache/lp-ai0c/v23/fix/): rule 1 made exact (the escape filter writes every byte outside printable ASCII
#     but the new-line as \xHH; git rev-parse --show-toplevel through pname; the trusted line's perl, python3 and git reports
#     refused unless one line of printable ASCII; the derived print list also sees indented sites and classes every embedded
#     command substitution, K27); rule 3 completed (the flag D and the modifier q CREATE, derived by running every flag and
#     modifier on every byte; [[ -v ]], a subscripted name argument and shift's name argument READ BY NAME, measured: the
#     transformation table's VERSION 23, FIX PART block, K07); the wording of K26, K27, K28, L19 and the TRUSTED paragraph
#     (B R23D-5); the dout and dstuck LIMIT lines restated (C R23D-1, C R23D-4, C R23D-5: (version 23, withdrawn) the boxes code reads are KILL from
#     2^30 sp, floats, [c] tabulars and a box shipped at its natural size among them; the sum sites regenerated with S19
#     corrected and S20-S22 added, ~/.cache/lp-ai0c/v23/coq/sumsites.tsv); the census of the code-final commit's blobs
#     (L19: ~/.cache/lp-ai0c/v23/fix/census/censusX/).
#   VERSION 24, PART 2 (brief section 0 rules 1 and 4, section 2; review 23, R23VP-1, R23P-1, R23P-2 MEDIUM; R23K-1 to R23K-5,
#     R23VK-1, R23VK-2, R23VP-2, R23VP-3, R23P-3, R23P-4 LOW; ~/.cache/lp-ai0c/v24/coq/, STATE.txt): no code changes: the dout
#     and dstuck LIMIT lines below and comments in AI0c.v and Sentinels.v. The dstuck line holds ENGINE STATEMENTS
#     (pdftex.web's lines and R's step: ~/.cache/lp-ai0c/v24/coq/sumsites.tsv, 32 rows whose lines are DERIVED from pdftex.web
#     by sumderive/derive.py and classify.py; the counts are the fix part's, below) and points to MEASURED INSTANCES
#     (~/.cache/lp-ai0c/v24/coq/instances.tsv: rows of a fixed battery on this installation, not a classification). Every
#     sentence of versions 17 to 23 that classed a named environment, by a grade or as a box that no code reads, is withdrawn;
#     rows fr_1100_hs, tcd_1300_s470_hs and lt_100x12_late are among those that refuted one, what reads a box or a page being
#     macro code. The owner's item (6) is restated as an open question, its reaches a lower bound. The sentences holding a
#     reach or a reads claim are listed and classed by ~/.cache/lp-ai0c/v24/coq/claims/claims.py (claims.tsv). Rule 4:
#     Sentinels.v's tables regenerated (~/.cache/lp-ai0c/v24/coq/gen/tables24.py); the pass-index and J8a cells credited by
#     probes (~/.cache/lp-ai0c/v24/coq/probes/Cells24.v) or marked NO SENTINEL (the other cells: the fix part, below).
#   VERSION 24, FIX PART (version 24's design check of parts 1 and 2: R24D-1 MEDIUM, R24D-2 to R24D-8 LOW;
#     ~/.cache/lp-ai0c/v24/fix/dcheck_dispositions.txt, STATE.txt): no code changes: the dstuck LIMIT line below and comments
#     here, in AI0c.v and in Sentinels.v. R24D-1: part 2's own text still said a result of a SHAPE (of a breakable tcolorbox
#     that opens with text), and rows refuted it (rows cw3_s480_hs and cw3_s480_rs: rc 1; rows cw3_s440_hs and cw3_s440_rs,
#     the same text 40pt higher on the page: rc 0). THE KIND OF SENTENCE IS REMOVED: a result is said of ROWS named by id,
#     AI0c.v's instance sentences are written from the table by ~/.cache/lp-ai0c/v24/coq/instances/mk_text.py, and
#     ~/.cache/lp-ai0c/v24/coq/claims/claims.py checks every committed clause that names a row against the row's rc, grade,
#     sizes and read site, and fails otherwise. R24D-2: the derivation had missed three procedures (a WEB code removed with no
#     space left had joined two tokens; one body is a single macro use); it now parses them, leaves a space for every code it
#     removes, tests itself (every listed procedure entered, no token outside a body; a copy with the defect put back fails)
#     and derives which integer storage carries a size: 600 procedures and functions, 571 of them entered; 2565 entries
#     classed on 2257 lines of pdftex.web, 873 in the 32 rows (on 752 lines), 1692 not a size, 0 unclassified
#     (~/.cache/lp-ai0c/v24/coq/sumderive/counts.json). R24D-3: the dstuck line lists the tests the derived table has for a
#     band value, \multiply's among them, says that scan_glue's and scan_int's reads make none, and no longer says that there
#     is no other. R24D-4 to R24D-7: the battery has 234 rows (~/.cache/lp-ai0c/v24/coq/instances.tsv): an rs row
#     (\rightskip=\hsize alone) beside each hs row, a stand-in being a document and not the dictated run; more texts in a
#     breakable tcolorbox, at several start positions on the page; the plain TeX files of dstuck's comment as rows; 16
#     one-statement probes of the engine's tests. R24D-8: the design check's three probes, compiled
#     (~/.cache/lp-ai0c/v24/coq/probes/V1Probe.v, M1Probe.v, B22Probe.v), credit 10 cells; the 462 cells that kept version
#     23's credit with no measurement carry none (~/.cache/lp-ai0c/v24/coq/cells_credit.tsv: PLANT 58, NO SENTINEL 284, NO
#     SENTINEL (unmeasured) 462, JUDGMENT 21, of 825).
#   VERSION 25, PART 2 (brief section 0 rule 2 and section 2; review 24, R24P-1 = R24C-2 MEDIUM; R24C-3 = R24P-4, R24C-4,
#     R24C-5, R24C-6, R24VC-1, R24K-1, R24K-2, R24K-3, R24VK-1, R24VK-2, R24VK-3, R24P-2, R24P-3, R24VP-1 LOW;
#     ~/.cache/lp-ai0c/v25/coq/, STATE.txt): no code changes: the dstuck LIMIT line below, comments here and above that
#     line, in AI0c.v and in Sentinels.v. A GRADE AT A LEGALITY IS A DOCUMENT'S: ~/.cache/lp-ai0c/v25/coq/grades/grade_docs.py
#     computes it from all the document's rows, per installation (grades.tsv; its rule, with AI0c.v's definitions cited, in
#     its header and in AI0c.v section 8 (4)); the battery's table holds measured cells only, no grade
#     (~/.cache/lp-ai0c/v25/coq/instances/: 277 rows, and the pinned oracle's cells of version 24's 234 rows); every
#     sentence that states a grade, here, in AI0c.v, Sentinels.v, sumsites.tsv and the NOTE's sections 5 to 7, is checked
#     against grades.tsv by ~/.cache/lp-ai0c/v25/coq/claims/claims.py. Version 24's line said rows lt_100x22_hs and
#     lt_100x22_rs were GRAY at both legalities (version 24, withdrawn): document lt_100x22 is a KILL at LegalAll.
#     The read site of rows pg_figend_hs and pg_mpend_hs names both installations' lines; the \advance clause names the sum
#     it stores; the version 23 history clauses here and above the line are marked withdrawn on their lines.
#   VERSION 25, FIX PART (the design check of parts 1 and 2: B R25D-1 MEDIUM, B R25D-2 to B R25D-5 LOW, and C R25D-1 MEDIUM,
#     C R25D-2 to C R25D-8 LOW; ~/.cache/lp-ai0c/v25/fix/, STATE.txt and dcheck_dispositions.txt). B R25D-1: a directory ABOVE a
#     pinned program's resolved file, outside every lookup path, swapped by one rename (renamex_np, RENAME_SWAP) after the tool
#     lines and swapped back, ran another program under the printed path while that file's record, its sha256 and every listed
#     field kept their values: ALL OK, the swapped-in perl run 29 times, the tie among those runs
#     (~/.cache/lp-ai0c/v25/dcheck/build/logs/b2.out). Derivation (a) said what runs depends on the file and nothing else: it
#     depends on every directory on the file's path too, which the kernel resolves again at each exec. K37 (pdrec, pdchk) now
#     records every directory on each pinned file's path, from / down, at the pin stage and compares it at the tool lines and at
#     the end: the same device and inode, and no directory whose change time moved together with its parent's (a rename moves
#     both, and utimes sets neither back [M: ~/.cache/lp-ai0c/v25/fix/exp/renamectime/results.txt]); the derivation's (a2) says
#     why that pair and not each directory's own change time (the home directory's moves whenever another program makes a file
#     there), and the TRUSTED paragraph names what stays trusted (a mount over such a directory; an installation's library
#     directories and those above them). B R25D-2: the modifiers Q (it decodes a value's $'...' escapes, as the flag Q does)
#     and x (it adds quoting) and the flag b (it adds backslashes) are refused by the token check, in ${...}, on an unbraced
#     parameter and in a glob qualifier (K35). B R25D-4: three print sites printed something other than a value's bytes: git
#     rev-parse --show-toplevel read by a command substitution, which drops every trailing new-line (now gtop, a sentinel
#     after it); the build directory's file system named by awk's blank-split fields of df's line (now statfs(2)'s own
#     fields, read by python3's ctypes, and df is no longer run or pinned); a link's text that perl rendered without its
#     backslash (now the backslash too, and the line names the rendering): FIDELITY's paragraph. The reader's paste values
#     hold no colon and no equals sign (B R25D-3: zsh's EQUALS expansion after a colon in an assignment rewrote g:=perl).
#     C R25D-7 (c): the dstuck LIMIT line's question says "its band halt". Comments elsewhere: the C lens's findings are in
#     AI0c.v, Sentinels.v and the scripts under ~/.cache/lp-ai0c/v25/coq/ (claims.py, grade_docs.py, mk_text25.py).
# THE TRANSFORMATION TABLE (rule 3; review 21, R21C-2 LOW: printf's escapes and the (#) flag built a coqc call without -q
# from strings written here, past the check, review 21's m20, m22, m23, m25 and its row qprintf, ALL OK EXCEPT with the rc
# file read). DERIVED by ~/.cache/lp-ai0c/v22/build/derive/derive_qc.py from zsh 5.9's own manual pages on this machine
# (zshexpn(1)'s parameter expansion forms, flags and modifiers, zshparam(1)'s subscript flags and parameters, zshbuiltins(1)'s
# print options, echo's escapes and printf, zshmisc(1)'s arithmetic evaluation and prompt escapes, zshmodules(1)'s
# zsh/parameter tables): 375 items, each classified and its action given, in ~/.cache/lp-ai0c/v22/build/derive/out/
# derive.tsv; the script fails on an item it does not classify and on a set of the check that is not the table's. A
# feature CREATES (its output can hold a character its input does not), COMPOSES (its output holds only its input's
# characters, digits or fixed words), EVALUATES (it reads text as code, an arithmetic expression, a pattern or a name) or
# brings DATA (the file system, the environment, a program's output). Code in a value zsh evaluates later (arithmetic, a
# subscript, a name read by (P)) runs only through a substitution, a $ or a backtick in that value; so the check refuses
# every way text written here becomes a value holding one, and COMPOSING IS NOT ONE OF THEM ONLY BECAUSE NOTHING COMPOSED
# HOLDS A $: version 21's check let a join of 'a[$', '(c' and 'oqc x.v ...)]' and a concatenation of three such strings run
# coqc without -q (this part's p01 and p02, HOLEs on 67f8bdf6: ~/.cache/lp-ai0c/v22/build/qc/mine22/):
#   REFUSED (a probe each where one exists: ~/.cache/lp-ai0c/v22/build/qc/derive_probes/, 37 probes, 17 of them HOLEs on
#     67f8bdf6's check, every one refused here: qc/run/derive_probes.v22.out):
#     CREATE: the parameter flags # (a character from a code), % (prompt escapes), g and p (print's escapes in the value or
#       in a flag's argument), q (quoting; $'...' among its forms), V (a visible form: \M-$ for the byte 0xa4), ~ (a
#       flag's argument read as a pattern) and _ (reserved); printf and printf -v; print -f, -P, -b, -e, -s, -S, -v and -z;
#       echo -e; print without -r and echo where their output becomes a value (a command or process substitution, a
#       pipeline, the body of a function a substitution runs): their escapes make \x24 a $; $'...' and arithmetic's #
#       (since version 19);
#     EVALUATE: the flag e, ${~...} and $~ (GLOB_SUBST), the glob qualifiers e and +, eval, source, ., sched, let, alias,
#       functions, autoload, enable, disable, emulate, setopt, unsetopt and command -p (versions 20 and 21), hash, rehash,
#       unhash and zmodload but rule 1's two fixed forms, a trap's string but the EXIT traps' fixed ones, and every
#       expansion that assigns (${name=...}, ${name:=...}, ${name::=...});
#     A $ FROM TEXT WRITTEN HERE: every literal $ (in single quotes, escaped, or one that begins no expansion) but in an
#       external program's arguments (a pinned name or an absolute path: what it prints is run-time data), in [[ ]] (an
#       operand or a pattern, never a value), in a here-document body (a file cat writes, which only external programs read)
#       or in an EXIT trap's fixed string; every zsh parameter zshparam(1) lists but HOME, PWD, USERNAME, ZSH_VERSION, PATH,
#       path, fpath, module_path, cdpath, REPLY, TMPPREFIX and the positional and special ones (122 refused: WORDCHARS holds $
#       and ( [M], PS1-PS4, histchars, IFS, ...), $_ (the last argument of the last command: a literal $ an external
#       program was given), and the values of zsh/parameter's text tables (functions, aliases, history, jobtexts and their
#       kin: a script's own text), read with (k) alone or in [[ ]];
#   (VERSION 23, rule 3: the three lines of this list review 22 found false are corrected in the VERSION 23 block below: (P)
#     is refused, an arithmetic operand's bare identifiers are READ BY NAME, and :^ :^^ :* :| read the array their operand
#     names; the ALLOWED paragraph that follows is version 22's text, kept as its history)
#   ALLOWED, each with why: every COMPOSE feature (the forms ${x-w}, ${x#p}, ${x/p/r}, ${x:|a} and their kin, the flags
#     @ A a c C f F i k L n o O Q t u U v w W z 0 j s Z m S * B E M N R, the modifiers h t r e l u s & f F w W Q, brace
#     expansion, concatenation): its output holds only its input's characters, and no value built from text written here
#     holds a $ or a backtick; the flags b and D and the modifiers q and x, which add backslashes or ~ only (no escape
#     processor is allowed to turn a backslash sequence into another character in a value); every EVALUATE feature that
#     reads a value as arithmetic or as a name (arithmetic, integer, float, typeset -i, ${x:o:l}, the widths of l, r and I,
#     the subscript flags n and b, (P)): code runs there only through a $ or a backtick, which no such value holds; DATA (the
#     file system's and PATH's paths: :a :A :P :c, ~user, =cmd, filename generation; read, getopts; an external program's
#     output), the class the check does not see.
#   VERSION 22, FIX PART (the design check of part 1, B R22D-2 LOW; ~/.cache/lp-ai0c/v22/fix/dcheck_dispositions.txt). Part 1
#     classified BRACE EXPANSION as one COMPOSE item, read zshbuiltins(1) for print, echo and printf alone and listed the other
#     builtins by hand, and named no assignment target, and each gap ran a coqc without -q past its check [M: on 0424fd23's
#     check 24 of 641 probes HOLE, ~/.cache/lp-ai0c/v22/fix/build/qc/all.head641.out]: the design check's brace CHARACTER
#     RANGES ({#..%} holds a $, {Z..b} a backtick: b01-b03; its row qbrace read the rc file, its rc line claiming -q on
#     every coqc call); builtins
#     that PRINT SHELL STATE (which, whence -f and -c, type -f, where: a function's body; set, typeset -p and -m, local -p:
#     WORDCHARS's value; a $ in each: this part's w01-w10); and ASSIGNMENTS THROUGH A NAME THE CHECK DOES NOT READ (set -A
#     $t, typeset -g "${m[1]}[cat]"=..., read "commands[cat]": zsh's command table set to a Coq executable run as cat, t01-
#     t04, and in a full build on 0424fd23 its row qcmdtab0424, ALL OK EXCEPT with the rc file read; set -A $p and typeset
#     -g $x=... on PATH, x01, x02 and the design check's p16, p21-p23). Now DERIVED as well, by
#     ~/.cache/lp-ai0c/v22/fix/build/derive/derive_qc.py (616 items, 409 refused, 207 allowed, 0 unclassified; qcheck's sets
#     equal to its table: ~/.cache/lp-ai0c/v22/fix/build/derive/derive.out.txt, out/derive.tsv): every form of zshexpn(1)'s
#     BRACE EXPANSION (lists and integer ranges COMPOSE, allowed; {c1..c2} and BRACE_CCL CREATE, refused); EVERY BUILTIN of
#     zshbuiltins(1)'s SHELL BUILTIN COMMANDS and zsh/stat's zstat (111), refused but the 21 the scripts use (: break cd
#     continue echo exit export hash local print read return set shift trap typeset unset wait whence zmodload zstat; version
#     24, rule 2: 23, with umask and ulimit, each in fixed forms alone: `umask 022`, `$(umask)` and `$(ulimit -a)`, K33), each
#     in its forms (set -u alone; whence -p and -w; typeset, local, export, unset, read and zstat with literal names and no
#     listing form; hash and zmodload's fixed lines; the EXIT traps); and THE ASSIGNMENT TARGETS (123: every zsh/parameter
#     table, zsh/mapfile's mapfile, whose assignment writes a file, and every parameter of zshparam(1)'s PARAMETERS USED BY
#     THE SHELL but REPLY, the scripts' functions' return value), named in code only as a value but in fixed forms (build.sh's export of PATH and typeset -r PATH path,
#     cdpath=(), TMPPREFIX's one assignment and typeset -r TMPPREFIX, IFS= before read, LC_ALL=C before a pinned program),
#     and every name a builtin or a for assigns a literal identifier. And one item is ALLOWED, DISCLOSED: arithmetic's
#     ASSIGNMENT THROUGH A VALUE (x='commands[cat]=5'; (( x )) assigns the parameter its text names [M]): it assigns a NUMBER
#     only, which holds no $ and makes no command word; PATH, path and TMPPREFIX are read-only after their fixed assignments
#     (typeset -r: an assignment refused at run time [M: ~/.cache/lp-ai0c/v22/fix/exp/arith/: every form tried for PATH and
#     path, an arithmetic one and a here-document after it for TMPPREFIX]); a number in zsh's
#     command table names a file of the working directory, so the command runs a file the script made or one a checkout's
#     directory holds beside the listed files (this part's t06: the class below). On the 641 probes the check misses t06
#     alone [M: ~/.cache/lp-ai0c/v22/fix/build/qc/all.fix.out].
# WHAT THE TOKEN CHECK STILL DOES NOT SEE (version 22's list; version 21's, at the check, is its history): a value from
# RUN-TIME DATA that zsh evaluates (a file's bytes or name, an external program's output, the environment), EVEN WHERE THAT
# DATA REPRODUCES TEXT WRITTEN HERE: an external program may be given a literal $ (allowed above) and print it, or make a file
# of that name (`perl -e 'print "a[\x24(co"'`, `mkdir 'a[$(...)]'` and then ${PWD:t}); a string another program runs as code
# or assembles from its arguments (a pipe into zsh, xargs, find -exec, perl's exec); and a file the script itself makes
# while it runs, or one a checkout's directory holds beside the listed files, that a command runs (a link to coqc made after
# the tool lines; rule 1's re-checks refuse one in a PATH directory; version 22, fix part: one that zsh's command table names
# through an arithmetic assignment of a number, t06). It guards build.sh's own edits, the certified commit's code (the threat
# model).
#   VERSION 23 (rule 3; review 22, R22C-1, R22V-1, R22V-2 LOW). Three lines above were false: version 22 ALLOWED (P) and every
#   arithmetic operand because "code runs there only through a $ or a backtick, which no such value holds", and COMPOSED ${x:^a}:
#   but these features READ A PARAMETER BY NAME, so a refused parameter's value reached a value through them although no
#   expansion of it was written: n=WORDCHARS; v=${(P)n} (c01, the row qwordchars), (( z = _ )) and its kin in every arithmetic
#   operand (f01-g11, the row qunder), ${a:^WORDCHARS} (h01-h03); each ran a coqc without -q past version 22's check, and
#   qwordchars and qunder ended ALL OK EXCEPT with the rc file read, reproduced on 324534c2 [M: ~/.cache/lp-ai0c/v23/build/
#   plants/]. THE READS-BY-NAME CLASS, DERIVED by ~/.cache/lp-ai0c/v23/build/derive/derive_rbn.py from zsh 5.9's zshexpn(1),
#   zshparam(1), zshbuiltins(1) and zshmisc(1) (126 candidates, every line that says a feature evaluates an arithmetic
#   expression or reads a parameter by name and every item whose term names an expression operand, each classified by one of 36
#   rows; and MEASURED, every conditional operator and every allowed builtin's first argument run under zsh -f on a name whose
#   value runs code in a subscript: out/derive_rbn.tsv, out/measured.tsv; the script checks qcheck's sets are the table's):
#     ARITH (52 candidates): every bare identifier of an arithmetic operand is a parameter read by name, its value evaluated
#       in turn: (( )), $(( )), for (( )), an array's subscript (an associative array's is a key), ${x:offset:length}, the flags
#       l, r and I, the subscript flags n and b, the modifier F, a glob qualifier's subscript; ARITH-ARG (6): the numeric
#       argument of break, continue, exit, return and shift (measured: the allowed builtins whose argument is arithmetic) and
#       repeat's word; ARITH-COND (1, and measured): [[ ]]'s -eq -ne -lt -gt -le -ge and -t (-t's operand is arithmetic though
#       the manual does not say so [M]); RULE (c'): an arithmetic identifier must be a name this file assigns (a command-position
#       assignment, a builtin's name argument, a for or select variable, an arithmetic assignment, a {name}> descriptor),
#       outside the refused parameters (%SPECIAL's identifiers, _, the text tables: %RBN) and %PROT; a refused one is refused in
#       an associative array's key too (a belt); a glob qualifier's subscript is refused (not used);
#     NAME-VALUE (12): (P) and the rules applying it: REFUSED everywhere (build.sh's one use, the env -i re-exec, names each
#       variable literally now; mutants.sh's and the reader's likewise);
#     NAME (4) and the zip and set operators: $name and ${name} (rule (c), as in version 22); :^ :^^ :* :| take a literal name
#       the file assigns, outside %RBN;
#     NAME-TILDE (1): ~name reads the scalar parameter name when its value begins with / (zshexpn(1), Static named directories;
#       [M: x=/abc; ~x is /abc]): a %RBN name refused, and ~$... is build.sh's ~$USERNAME (the HOME check) alone;
#     NAME-ASSIGN (4): a for or select variable (rule (f)) and {name}> (a descriptor's number assigned to name): a %RBN or %PROT
#       name refused; and an assignment to a parameter zsh sets (SECONDS, RANDOM, LINENO, ...: an integer one evaluates the value
#       as arithmetic) refused;
#     REFUSED (32) elsewhere already (let, typeset -i, printf -v, getopts, the flag e, the glob qualifier +, prompt escapes), NONE
#       (14) reads no parameter.
#   And one closure the derivation's rule alone does not give: a VALUE composed here can NAME a refused parameter, and arithmetic
#   reads it: u=_ before an external program's call whose last argument holds a literal $, then (( z = u )) (k01b; the brief's
#   rule leaves k01b, k08b, k09b, k13b, k41, k42 HOLEs [M: ~/.cache/lp-ai0c/v23/build/qc/all.nounset.out]); so each script runs
#   `unset _` at its top level before its first external program (the token check requires it), after which zsh never sets $_
#   [M: ~/.cache/lp-ai0c/v23/build/exp/zsh/t3.zsh]; no other refused parameter's value holds a $ that text written here put there
#   (%SPECIAL's are zsh's own; a function's arguments hold no literal $, rule (b)). On 731 probes (every earlier set, 641,
#   review 22's c01-c10 and d01-h05, this version's 38) the check misses none; 324534c2's check misses 42 [M: ~/.cache/lp-ai0c/
#   v23/build/qc/all.p2.out, all.head.out].
#   VERSION 23, FIX PART (the design check of part 1, B R23D-1, B R23D-2 LOW; ~/.cache/lp-ai0c/v23/fix/dcheck_dispositions.txt).
#   Two more lines were false. The ALLOWED paragraph's "the flags b and D and the modifiers q and x, which add backslashes or ~
#   only": D and q write a new-line, a tab or any control byte as $'\n' (x$'\n'y), so a value composed from text written here
#   held a $ and ran a coqc without -q past the check (the design check's r01-r06; its row qmodq, r01's form after the rc line,
#   ALL OK EXCEPT with the rc file read). That table was derived by READING the manual; this one by RUNNING:
#   ~/.cache/lp-ai0c/v23/fix/derive/derive_create.py runs every flag and modifier of zshexpn(1) (50 flags, 20 modifiers, each in
#   fixed forms, an argument or a pattern operator where it takes one) on 262 inputs (every byte but $ and the backtick, three UTF-8
#   characters, backslash escapes of $, the codes 36 and 96), in the C and the UTF-8 locales, and a feature CREATES if its output
#   holds a $ or a backtick: the flags # D V g q and the modifier q (out/create.tsv); D is now refused with # % g p q V ~ _ (and
#   P, e), and the modifier q in ${...}, on an unbraced parameter (in code and in double quotes, where zsh applies it too) and in
#   a glob qualifier; the script fails unless qcheck refuses every creating one (PASS). And READS-BY-NAME missed two features:
#   [[ -v w ]], which reads the parameter w's value names and evaluates its subscript as arithmetic, and a builtin's SUBSCRIPTED
#   name argument (unset, typeset, export, read and zstat -A evaluate it): rows N9 and N10 of ~/.cache/lp-ai0c/v23/fix/derive/
#   derive_rbn.py, measured on a subscripted operand ('a[x]' and $w, where version 23's part 1 measured `[[ -v x ]]`, which reads
#   no value): -v the one [[ ]] operator, export print read set typeset unset zstat the builtins (out/measured.tsv; 138
#   candidates, 40 rows, PASS); so [[ -v ]] takes a literal name this file assigns, outside %RBN, with no subscript, a name
#   argument's subscript is refused (none is used), and so is shift's name argument (shift [n] name shifts the array its name
#   names). On 757 probes (version 23's 731, the design check's r01-r14, this part's r15-r26) the check misses none; 019849d8's
#   check misses 18 [M: ~/.cache/lp-ai0c/v23/fix/qc/all.fix.out, all.head.out].
# WHAT THE TOKEN CHECK STILL DOES NOT SEE (version 23's list): RUN-TIME DATA that zsh evaluates, as version 22's list says (a
# file's bytes or name, an external program's output, the environment), and a parameter READ BY NAME whose NAME is such data (a
# value from data that names a parameter, evaluated as arithmetic: d01-d09's class; they are refused here only because they run
# an external program before any `unset _`); the arithmetic assignment of a number through a value (t06, refused here for the
# same reason only); a string another program runs as code; a file the script itself makes that a command runs. The log's rc
# line says so.
[[ -o rcs ]] && { print -r -- "FAIL: zsh read its startup files (ZDOTDIR's .zshenv, ~/.zshenv) before build.sh's first line: run it as ./build.sh or zsh -f ./build.sh"; exit 1; }
# version 23 (rule 3, READS-BY-NAME; review 22's verification, R22V-1 LOW): zsh sets $_ to the last argument of the last command, an
# external program's literal $ among them, and arithmetic reads _ by name wherever a value names it (u=_; (( z = u ))): unset, _
# loses its special meaning and stays unset [M: ~/.cache/lp-ai0c/v23/build/exp/zsh/t3.zsh], before the first program runs
unset _
# version 21 (brief §0.1): zsh loads a module (zsh/parameter, on the next line) from module_path, which zsh never takes
# from the environment [M: ~/.cache/lp-ai0c/v21/build/STATE.txt]; its elements must be absolute (the lookup inventory)
# version 23 (rule 1): no FAIL line before the printable-ASCII check below prints a value it has not checked (an element is
# named by its index)
k=0; for e in "${module_path[@]}"; do (( ++k )); [[ $e == /* ]] || { print -r -- "FAIL: module_path's element $k is not an absolute path: zsh would load its modules from a directory that depends on the current directory"; exit 1; }; done
(( ${+functions} && ${+aliases} && ${+galiases} && ${+saliases} )) \
  || { print -r -- "FAIL: zsh/parameter's tables of functions and aliases are not available"; exit 1; }
[[ ${(j: :)${(ok)aliases}} == "run-help which-command" && ${aliases[run-help]} == man && ${aliases[which-command]} == whence && -z ${(k)functions}${(k)galiases}${(k)saliases} ]] \
  || { print -r -- "FAIL: a function or alias is defined before build.sh's first line (${#${(k)functions}} functions, ${#${(k)aliases}} aliases, zsh's two being run-help=man and which-command=whence, ${#${(k)galiases}} global and ${#${(k)saliases}} suffix aliases; version 23, rule 1: their names, which a startup file wrote, are not printed)"; exit 1; }
(( ${+dis_builtins} && ${+dis_reswords} && ${+dis_aliases} && ${+dis_galiases} && ${+dis_saliases} && ${+dis_functions} && ${+dis_patchars} )) \
  || { print -r -- "FAIL: zsh/parameter's tables of disabled builtins, reserved words, aliases, functions and pattern characters are not available"; exit 1; }
[[ -z ${(k)dis_builtins}${(k)dis_reswords}${(k)dis_aliases}${(k)dis_galiases}${(k)dis_saliases}${(k)dis_functions}${(j::)dis_patchars} ]] \
  || { print -r -- "FAIL: a builtin, reserved word, alias, function or pattern character is disabled before build.sh's first line (${#${(k)dis_builtins}} builtins, ${#${(k)dis_reswords}} reserved words, ${#dis_patchars} pattern characters; version 23, rule 1: not printed by name)"; exit 1; }
# Version 20 (brief §0.2): THE ENVIRONMENT IS A CLOSED LIST. Every program here reads variables of its own (perl
# PERL5OPT, PERL5LIB and PERLIO, which would run planted code in every perl here, the tie's included; the dynamic
# loader DYLD_INSERT_LIBRARIES; git GIT_*; coqc COQ* and OCAML*; and more), so the build re-executes itself once,
# as `/usr/bin/env -i /bin/zsh -f build.sh --env-clean <NAME=VALUE for PATH, AI0C_GIT_DIR, AI0C_REV and
# PDFTEX_WEB, those set>`, exports each NAME=VALUE argument (no other is taken), and then requires its environment
# to hold those and what zsh sets itself (HOME, from the password database, LOGNAME, OLDPWD, PWD, SHLVL) alone, HOME
# the password database's. PATH stays the caller's (the log prints every program it finds; version 21: every element
# absolute). Version 20 kept TMPDIR too and said it held the build's temporary directory "(printed)": it did not
# (macOS's mktemp -d ignores TMPDIR, review 20's R20T-4), and no line printed that directory; version 21 keeps no
# TMPDIR (no program here was shown to need one: python3's tempfile, perl's File::Temp and OCaml's temporary files,
# which would read it, are not used) and prints the directory mktemp -d made (below). Version 20, fix part (the design
# check's R20D-3): the NAME=VALUE words were env's
# arguments before /bin/zsh, where env takes the first word without "=" as its command, so the token check, which
# cannot see a variable's value, read `$ea` as env's command word; they are zsh's arguments now.
ekeep=("PATH" AI0C_GIT_DIR AI0C_REV PDFTEX_WEB)
# version 23 (rule 3; review 22, R22C-1 LOW): no (P) here (it reads the parameter its operand's VALUE names, which the token
# check now refuses everywhere): each kept variable is named literally
if [[ ${1:-} != --env-clean ]]; then
  ea=()
  [[ ${parameters[PATH]:-} == *export* ]] && ea+=("PATH=$PATH")
  [[ ${parameters[AI0C_GIT_DIR]:-} == *export* ]] && ea+=("AI0C_GIT_DIR=$AI0C_GIT_DIR")
  [[ ${parameters[AI0C_REV]:-} == *export* ]] && ea+=("AI0C_REV=$AI0C_REV")
  [[ ${parameters[PDFTEX_WEB]:-} == *export* ]] && ea+=("PDFTEX_WEB=$PDFTEX_WEB")
  exec /usr/bin/env -i /bin/zsh -f ${0:a} --env-clean $ea
  print -r -- "FAIL: build.sh could not re-execute itself under /usr/bin/env -i"; exit 1
fi
# VERSION 25, RULE 1 (brief sections 0.1 and 1.1; review 24: R24T-1 MEDIUM, R24VT-1 and R24T-5 LOW): ONE FILTER, IN THE BUILD'S
# OWN ZSH, FOR EVERY LINE OF STAGE 2, AND THE LOG CHECKED BYTE BY BYTE. Version 24 printed the env, lookup and pin lines before
# its filter, and printed with echo, which DECODES backslash escapes inside a value it prints: a PATH directory named with a
# literal backslash-n backslash-c (printable ASCII, which K27 passed) cut the pin, trusted and tool lines of a wrapper perl run
# from it before its own path and sha256, and the installation's perl record stood in that place, ALL OK (review 24's
# ~/.cache/lp-ai0c/review24/calibrate/logs/echo.out; reproduced on f78e62c3: ~/.cache/lp-ai0c/v25/build/logs/F1combo.out);
# a literal \e[31m in a PATH element reached line 1 as an ESC byte (review 24's verify/trust/logs/hide2.out), and a FAIL
# line ended a failing log with an "ALL OK" line (R24VT-1: ~/.cache/lp-ai0c/v25/build/logs/F2vt1.out). Now:
#   - EVERY LINE IS PRINTED BY A PRIMITIVE THAT WRITES ITS ARGUMENTS VERBATIM, print -r -- (no echo, no print without -r,
#     no printf in this file or in mutants/mutants.sh; the token check refuses each, K35), and the helpers print a value
#     only as a value, never as a format (the decoding-site list: ~/.cache/lp-ai0c/v25/build/decode/decode.txt);
#   - EVERYTHING BELOW, TO THIS FILE'S LAST LINES, IS THE LEFT SIDE OF ONE PIPELINE whose right side is THE FILTER, a brace
#     group that the top-level zsh runs in itself (zsh runs a pipeline's last element in the current shell [M:
#     ~/.cache/lp-ai0c/v25/build/exp/zf/t1.zsh]). The filter reads each line and writes the backslash of every "\x" and
#     every byte outside printable ASCII (0x20-0x7e) but the new-line as \xHH, one per byte, version 23's rendering, a
#     byte's value read as its sha256 by /sbin/sha256 in the table BYTE (the token check allows zsh no byte-to-number
#     operation: pmacho's comment, below); then it CHECKS the rendered line (a byte outside printable ASCII left in it, or a
#     byte the table did not name: the line is not printed, a fixed text stands in its place, and it is counted); then it
#     prints it with print -r, one line late: it holds the last line. The filter is the top-level zsh, TRUSTED, not the
#     pinned perl: a wrapper perl (K31's LIMIT, printed with its own path and sha256) ran version 23's filter itself, and a
#     filter that the pin lines pass through must not be a program those lines pin [I];
#   - WHERE THE CHECK SEES EVERY BYTE (the derivation). From the pipeline's start the caller's descriptor 1, the log, is
#     written by the top-level zsh alone: the group's descriptors 1 and 2 are the pipe (2>&1), every program runs inside the
#     group, and the group closes every descriptor above 2 before any program runs (K33); the top-level zsh writes the
#     filter's lines and, after the pipeline, the held line and fixed text. So the check, made on each line before print -r
#     writes it, sees every byte the log receives from the build after its startup checks. Before the pipeline there are only
#     the startup checks' refusals (the lines above, stage 1's and stage 2's: fixed text and integers, each printed by print
#     -r -- and followed by exit 1; the derived print list: ~/.cache/lp-ai0c/v25/build/prints/prints.txt) and the top-level
#     zsh's own diagnostics on the caller's descriptor 2 (none is expected: every command it runs is a builtin on values it
#     set; a LIMIT). So THE LOG IS PRINTABLE ASCII AND NEW-LINES is now a checked property of every line after the startup
#     checks, line 1 (the env line) included, not a property by construction;
#   - FIDELITY. The rendering is injective: every "\x" in the log begins an escape \xHH, so the filter's inverse (each \xHH
#     back to its byte) applied to a printed value gives back the value's bytes, for every value that holds no new-line (a
#     new-line ends a line: lkctl refuses one in the values it checks, and pname writes a fixed text for a name holding one)
#     [M: the fidelity row, a PATH element holding every printable ASCII byte but the colon and every escape form echo, print
#     and printf decode: ~/.cache/lp-ai0c/v25/build/rows/fid/]. VERSION 25, FIX PART (the design check of parts 1 and 2, B
#     R25D-4 LOW): FIDELITY holds of a value as the build READ it, so three sites that printed something else were changed:
#     git rev-parse --show-toplevel's answer read by a command substitution, which drops every trailing new-line (gtop
#     reads it with a sentinel: a name ending in a new-line reaches pname whole); the build directory's file system named by
#     awk's blank-split fields of df's line (statfs(2)'s own fields now, by python3's ctypes); a link's text and a tree's
#     name that perl renders as \xHH before the filter (needed where a value may hold a new-line): the backslash too is
#     written \x5c there now, and the line names the rendering, so the inverse applied twice gives the bytes (the
#     decoding-site list's rows P4 and Y3 list every helper rendering: ~/.cache/lp-ai0c/v25/build/decode/decode.txt);
#   - THE VERDICT. The group prints ALL OK (or ALL OK EXCEPT ...) as its last line, as before; the filter holds it, and the
#     top-level zsh prints it only if the group exited 0, the filter exited 0 and rendered every line, and the held line is
#     that verdict; otherwise it prints the held line (a verdict line as "not the build's verdict: ...") and a FAIL line, and
#     exits with the group's status, or 1. An earlier line that reads ALL OK (a program's output, a line written after the
#     verdict) is printed as "not the build's verdict (a line before its last): ...". So NO LINE OF THE LOG READS ALL OK, OR
#     BEGINS "ALL OK EXCEPT ", UNLESS THE BUILD EXITS 0 (R24VT-1);
#   - NO LINE FOLLOWS THE BUILD'S EXIT. The top-level zsh writes its last line before it exits, and it is the log's only
#     writer: if it is killed (an inherited interval timer: K33, TRUSTED), the log ends there, and the group, still running,
#     writes into a pipe no process reads, which raises SIGPIPE in the writer (the group's zsh, or a program it runs, dies)
#     and writes nothing to the log; its temporary directory stays (the EXIT trap does not run on a signal's death) [M:
#     ~/.cache/lp-ai0c/v25/build/rows/timer60/: the group gone 14 s after its caller's 142, no line added; rows/timer1/]
#     (version 24 ran the filter
#     as a program the group's pipeline started: an orphaned group's filter wrote ALL OK after the caller had its status,
#     R24T-5).
# The tables the filter reads, BYTE and HEX, are defined here, above the group; pmacho's comment, below, says how BYTE was made
typeset -A BYTE
BYTE=(
      6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d 0 4bf5122f344554c53bde2ebb8cd2b7e3d1600ad631c385a5d7cce23c7785459a 1 dbc1b4c900ffe48d575b5da5c638040125f65db0fe3e24494b76ea986457d986 2 084fed08b978af4d7d196a7446a86b58009e636b611db16211b65a9aadff29c5 3
      e52d9c508c502347344d8c07ad91cbd6068afc75ff6292f062a09ca381c89e71 4 e77b9a9ae9e30b0dbdb6f510a264ef9de781501d7b6b92ae89eb059c5ab743db 5 67586e98fad27da0b9968bc039a1ef34c939b9b8e523a8bef89d478608c5ecf6 6 ca358758f6d27e6cf45272937977a748fd88391db679ceda7dc7bf1f005ee879 7
      beead77994cf573341ec17b58bbf7eb34d2711c993c1d976b128b3188dc1829a 8 2b4c342f5433ebe591a1da77e013d1b72475562d48578dca8b84bac6651c3cb9 9 01ba4719c80b6fe911b091a7c05124b64eeece964e09c058ef8f9805daca546b 10 e7cf46a078fed4fafd0b5e3aff144802b853f8ae459a4f0c14add3314b7cc3a6 11
      ef6cbd2161eaea7943ce8693b9824d23d1793ffb1c0fca05b600d3899b44c977 12 9d1e0e2d9459d06523ad13e28a4093c2316baafe7aec5b25f30eba2e113599c4 13 4d7b3ef7300acf70c892d8327db8272f54434adbc61a4e130a563cb59a0d0f47 14 dc0e9c3658a1a3ed1ec94274d8b19925c93e1abb7ddba294923ad9bde30f8cb8 15
      c555eab45d08845ae9f10d452a99bfcb06f74a50b988fe7e48dd323789b88ee3 16 4a64a107f0cb32536e5bce6c98c393db21cca7f4ea187ba8c4dca8b51d4ea80a 17 f299791cddd3d6664f6670842812ef6053eb6501bd6282a476bbbf3ee91e750c 18 ab897fbdedfa502b2d839b6a56100887dccdc507555c282e59589e06300a62e2 19
      83891d7fe85c33e52c8b4e5814c92fb6a3b9467299200538a6babaa8b452d879 20 2f0fd1e89b8de1d57292742ec380ea47066e307ad645f5bc3adad8a06ff58608 21 7cb7c4547cf2653590d7a9ace60cc623d25148adfbc88a89aeb0ef88da7839ba 22 8f11b05da785e43e713d03774c6bd3405d99cd3024af334ffd68db663aa37034 23
      452ba1ddef80246c48be7690193c76c1d61185906be9401014fe14f1be64b74f 24 68aa2e2ee5dff96e3355e6c7ee373e3d6a4e17f75f9518d843709c0c9bc3e3d4 25 58f7b0780592032e4d8602a3e8690fb2c701b2e1dd546e703445aabd6469734d 26 77adfc95029e73b173f60e556f915b0cd8850848111358b1c370fb7c154e61fd 27
      bd4fc42a21f1f860a1030e6eba23d53ecab71bd19297ab6c074381d4ecee0018 28 1f18d650d205d71d934c3646ff5fac1c096ba52eba4cf758b865364f4167d3cd 29 9652595f37edd08c51dfa26567e6cd76e6fa2709c3e578478ca398d316837a7a 30 ffe679bb831c95b67dc17819c63c5090d221aac6f4c7bf530f594ab43d21fa1e 31
      36a9e7f1c95b82ffb99743e0c5c4ce95d83c9a430aac59f84ef3cbfab6145068 32 bb7208bc9b5d7c04f1236a82a0093a5e33f40423d5ba8d4266f7092c3ba43b62 33 8a331fdde7032f33a71e1b2e257d80166e348e00fcb17914f48bdb57a1c63007 34 334359b90efed75da5f0ada1d5e6b256f4a6bd0aee7eb39c0f90182a021ffc8b 35
      09fc96082d34c2dfc1295d92073b5ea1dc8ef8da95f14dfded011ffb96d3e54b 36 bbf3f11cb5b43e700273a78d12de55e4a7eab741ed2abf13787a4d2dc832b8ec 37 951dcee3a7a4f3aac67ec76a2ce4469cc76df650f134bf2572bf60a65c982338 38 265fda17a34611b1533d8a281ff680dc5791b0ce0a11c25b35e11c8e75685509 39
      32ebb1abcc1c601ceb9c4e3c4faba0caa5b85bb98c4f1e6612c40faa528a91c9 40 ba5ec51d07a4ac0e951608704431d59a02b21a4e951acc10505a8dc407c501ee 41 684888c0ebb17f374298b65ee2807526c066094c701bcc7ebbe1c1095f494fc1 42 a318c24216defe206feeb73ef5be00033fa9c4a74d0b967f6532a26ca5906d3b 43
      d03502c43d74a30b936740a9517dc4ea2b2ad7168caa0a774cefe793ce0b33e7 44 3973e022e93220f9212c18d0d0c543ae7c309e46640da93a4a0314de999f5112 45 cdb4ee2aea69cc6a83331bbe96dc2caa9a299d21329efb0336fc02a82e1839a8 46 8a5edab282632443219e051e4ade2d1d5bbc671c781051bf1437897cbdfea0f1 47
      5feceb66ffc86f38d952786c6d696c79c2dbc239dd4e91b46729d73a27fb57e9 48 6b86b273ff34fce19d6b804eff5a3f5747ada4eaa22f1d49c01e52ddb7875b4b 49 d4735e3a265e16eee03f59718b9b5d03019c07d8b6c51f90da3a666eec13ab35 50 4e07408562bedb8b60ce05c1decfe3ad16b72230967de01f640b7e4729b49fce 51
      4b227777d4dd1fc61c6f884f48641d02b4d121d3fd328cb08b5531fcacdabf8a 52 ef2d127de37b942baad06145e54b0c619a1f22327b2ebbcfbec78f5564afe39d 53 e7f6c011776e8db7cd330b54174fd76f7d0216b612387a5ffcfb81e6f0919683 54 7902699be42c8a8e46fbbb4501726517e86b22c56a189f7625a6da49081b2451 55
      2c624232cdd221771294dfbb310aca000a0df6ac8b66b696d90ef06fdefb64a3 56 19581e27de7ced00ff1ce50b2047e7a567c76b1cbaebabe5ef03f7c3017bb5b7 57 e7ac0786668e0ff0f02b62bd04f45ff636fd82db63b1104601c975dc005f3a67 58 41b805ea7ac014e23556e98bb374702a08344268f92489a02f0880849394a1e4 59
      dabd3aff769f07eb2965401eb029974ebba3407afd02b26ddb564ea5f8efae72 60 380918b946a526640a40df5dced6516794f3d97bbd9e6bb553d037c4439f31c3 61 62b67e1f685b7fef51102005dddd27774be3fee38c42965c53aab035d0b6b221 62 8a8de823d5ed3e12746a62ef169bcf372be0ca44f0a1236abc35df05d96928e1 63
      c3641f8544d7c02f3580b07c0f9887f0c6a27ff5ab1d4a3e29caf197cfc299ae 64 559aead08264d5795d3909718cdd05abd49572e84fe55590eef31a88a08fdffd 65 df7e70e5021544f4834bbee64a9e3789febc4be81470df629cad6ddb03320a5c 66 6b23c0d5f35d1b11f9b683f0b0a617355deb11277d91ae091d399c655b87940d 67
      3f39d5c348e5b79d06e842c114e6cc571583bbf44e4b0ebfda1a01ec05745d43 68 a9f51566bd6705f7ea6ad54bb9deb449f795582d6529a0e22207b8981233ec58 69 f67ab10ad4e4c53121b6a5fe4da9c10ddee905b978d3788d2723d7bfacbe28a9 70 333e0a1e27815d0ceee55c473fe3dc93d56c63e3bee2b3b4aee8eed6d70191a3 71
      44bd7ae60f478fae1061e11a7739f4b94d1daf917982d33b6fc8a01a63f89c21 72 a83dd0ccbffe39d071cc317ddf6e97f5c6b1c87af91919271f9fa140b0508c6c 73 6da43b944e494e885e69af021f93c6d9331c78aa228084711429160a5bbd15b5 74 86be9a55762d316a3026c2836d044f5fc76e34da10e1b45feee5f18be7edb177 75
      72dfcfb0c470ac255cde83fb8fe38de8a128188e03ea5ba5b2a93adbea1062fa 76 08f271887ce94707da822d5263bae19d5519cb3614e0daedc4c7ce5dab7473f1 77 8ce86a6ae65d3692e7305e2c58ac62eebd97d3d943e093f577da25c36988246b 78 c4694f2e93d5c4e7d51f9c5deb75e6cc8be5e1114178c6a45b6fc2c566a0aa8c 79
      5c62e091b8c0565f1bafad0dad5934276143ae2ccef7a5381e8ada5b1a8d26d2 80 4ae81572f06e1b88fd5ced7a1a000945432e83e1551e6f721ee9c00b8cc33260 81 8c2574892063f995fdf756bce07f46c1a5193e54cd52837ed91e32008ccf41ac 82 8de0b3c47f112c59745f717a626932264c422a7563954872e237b223af4ad643 83
      e632b7095b0bf32c260fa4c539e9fd7b852d0de454e9be26f24d0d6f91d069d3 84 a25513c7e0f6eaa80a3337ee18081b9e2ed09e00af8531c8f7bb2542764027e7 85 de5a6f78116eca62d7fc5ce159d23ae6b889b365a1739ad2cf36f925a140d0cc 86 fcb5f40df9be6bae66c1d77a6c15968866a9e6cbd7314ca432b019d17392f6f4 87
      4b68ab3847feda7d6c62c1fbcbeebfa35eab7351ed5e78f4ddadea5df64b8015 88 18f5384d58bcb1bba0bcd9e6a6781d1a6ac2cc280c330ecbab6cb7931b721552 89 bbeebd879e1dff6918546dc0c179fdde505f2a21591c9a9c96e36b054ec5af83 90 245843abef9e72e7efac30138a994bf6301e7e1d7d7042a33d42e863d2638811 91
      a9253dc8529dd214e5f22397888e78d3390daa47593e26f68c18f97fd7a3876b 92 cfae0d4248f7142f7b17f826cd7a519280e312577690e957830d23dcf35a3fff 93 74cd9ef9c7e15f57bdad73c511462ca65cb674c46c49639c60f1b44650fa1dcb 94 d2e2adf7177b7a8afddbc12d1634cf23ea1a71020f6a1308070a16400fb68fde 95
      8d33f520a3c4cef80d2453aef81b612bfe1cb44c8b2025630ad38662763f13d3 96 ca978112ca1bbdcafac231b39a23dc4da786eff8147c4e72b9807785afee48bb 97 3e23e8160039594a33894f6564e1b1348bbd7a0088d42c4acb73eeaed59c009d 98 2e7d2c03a9507ae265ecf5b5356885a53393a2029d241394997265a1a25aefc6 99
      18ac3e7343f016890c510e93f935261169d9e3f565436429830faf0934f4f8e4 100 3f79bb7b435b05321651daefd374cdc681dc06faa65e374e38337b88ca046dea 101 252f10c83610ebca1a059c0bae8255eba2f95be4d1d7bcfa89d7248a82d9f111 102 cd0aa9856147b6c5b4ff2b7dfee5da20aa38253099ef1b4a64aced233c9afe29 103
      aaa9402664f1a41f40ebbc52c9993eb66aeb366602958fdfaa283b71e64db123 104 de7d1b721a1e0632b7cf04edf5032c8ecffa9f9a08492152b926f1a5a7e765d7 105 189f40034be7a199f1fa9891668ee3ab6049f82d38c68be70f596eab2e1857b7 106 8254c329a92850f6d539dd376f4816ee2764517da5e0235514af433164480d7a 107
      acac86c0e609ca906f632b0e2dacccb2b77d22b0621f20ebece1a4835b93f6f0 108 62c66a7a5dd70c3146618063c344e531e6d4b59e379808443ce962b3abd63c5a 109 1b16b1df538ba12dc3f97edbb85caa7050d46c148134290feba80f8236c83db9 110 65c74c15a686187bb6bbf9958f494fc6b80068034a659a9ad44991b08c58f2d2 111
      148de9c5a7a44d19e56cd9ae1a554bf67847afb0c58f6e12fa29ac7ddfca9940 112 8e35c2cd3bf6641bdb0e2050b76932cbb2e6034a0ddacc1d9bea82a6ba57f7cf 113 454349e422f05297191ead13e21d3db520e5abef52055e4964b82fb213f593a1 114 043a718774c572bd8a25adbeb1bfcd5c0256ae11cecf9f9c3f925d0e52beaf89 115
      e3b98a4da31a127d4bde6e43033f66ba274cab0eb7eb1c70ec41402bf6273dd8 116 0bfe935e70c321c7ca3afc75ce0d0ca2f98b5422e008bb31c00c6d7f1f1c0ad6 117 4c94485e0c21ae6c41ce1dfe7b6bfaceea5ab68e40a2476f50208e526f506080 118 50e721e49c013f00c62cf59f2163542a9d8df02464efeb615d31051b0fddc326 119
      2d711642b726b04401627ca9fbac32f5c8530fb1903cc4db02258717921a4881 120 a1fce4363854ff888cff4b8e7875d600c2682390412a8cf79b37d0b11148b0fa 121 594e519ae499312b29433b7dd8a97ff068defcba9755b6d5d00e84c524d67b06 122 021fb596db81e6d02bf3d2586ee3981fe519f275c0ac9ca76bbcf2ebb4097d96 123
      cbe5cfdf7c2118a9c3d78ef1d684f3afa089201352886449a06a6511cfef74a7 124 d10b36aa74a59bcf4a88185837f658afaf3646eff2bb16c3928d0e9335e945d2 125 7ace431cb61584cb9b8dc7ec08cf38ac0a2d649660be86d349fb43108b542fa4 126 620bfdaa346b088fb49998d92f19a7eaf6bfc2fb0aee015753966da1028cb731 127
      76be8b528d0075f7aae98d6fa57a6d3c83ae480a8469e668d7b0af968995ac71 128 591b7cc95037822dec5a4d593a2e2e8b19c07ddd2570e5699003d17f14c440a6 129 a5ab782c805e8bfbe34cb65742a0471cf5a53a97f0a1160ab6cccbb64c9131ce 130 5ee0dd4d4840229fab4a86438efbcaf1b9571af94f5ace5acc94de19e98ea9ab 131
      aaa8e61e7faf37dd77cc5f907b38146741994b27d5b1978679af68b43f55e7c5 132 c00e7f889cfc9216ec818bf2e1682fc6af0d89939c91776669478caf27c9727c 133 3cbdaf66b3dd2b174788a2f17f938b52dda93a2a97440cead19332cbfacba7c8 134 4bfa260a661d68110a7a0a45264d2d43af9727de925cc2e09fb687b3651efe9d 135
      4f362f9093bb8e7012f466224ff1237c0746d8c8f660b16699f5036ccba9c64a 136 e9b0c031f0493d3fd6b0b668260c79e7efe734bfd4b4115f9d82bc3be609c294 137 2d3193691934124461809fb9bc7e671215099fc7d961bfbe31943d40d477c890 138 3ebe1b59762a1c8020c1efe3747dd07f0e30617ed60b4e6a5bee16b6ea421dd0 139
      9defb0a9e163278be0e05aa01b312ec78cfa3726869503385e76e3a4b7950648 140 075198bfe61765d35f990debe90959d438a943ceeb9d39440e7db5455d449086 141 949f94d858ef6ad1333164d796a0d777fd82f9155ece7d6fad68c0b992f0e7af 142 5e37305c587caf07e99a08e1efd0749fd3bbbb855752e4d568ac2dbfc2025464 143
      9e076ceaf246b6003d9c2680a2b4cf0bffd069805902b0b5edeebf49039fe4bd 144 7da59d0dfbe21f43e842e8afb43e12a6445bbac07c2fc26984c71d0de3f99c9c 145 956062137518b270d730d4753000896de17c100a42f9e24f5acee2faa75d5fdd 146 d16bd22f7196c0a70f4b12aa0b290c4c4acecd5d6ba350ecc8447fbdf4c3819b 147
      67c872d4912c71f15d2d6134ddf1d33d46f4bab2b56fe787522e7e4c9b58657d 148 5bad0d1132ac152cf657be8918ae163578448d56d40def9a590fe3dcab0c339b 149 84873854dba02cf6a765a6277a311301b2656a7f770851828fe792ecef9092e3 150 2a0ab732b4e9d85ef7dc25303b64ab527c25a4d77815ebb579f396ec6caccad3 151
      79bec7ff3e69d1b470eb8684f2005a867a7980222474cbc1afd26a9a4f206d4a 152 fd9528b920d6d3956e9e16114523e1889c751e8c1e040182116d4c906b43f558 153 0605d1534eb8995fe8fc7dcf1fac025ea5e26fc26d6b1fc2c79aa0f04159ef41 154 8d36bbb3d6fbf24f38ba020d9ceeef5d4562f5f26629f66b076ff395c438695e 155
      6e3faf1e27d45fca70234ae8f6f0a734622cff8a6ea824b7f60d3ffafa2a4654 156 9d277175737fb50041e75f641acf94d10df9b9721db8fffe874ab57f8ffb062e 157 35af2d15ebde4d67b29569ec19749e813c76f02286afc5a2a9871c2bfbdaab32 158 1f184f101c67d585ba00d24cfde36863f747fbab9e84af7760ec771e9b36ca51 159
      c19a797fa1fd590cd2e5b42d1cf5f246e29b91684e2f87404b81dc345c7a56a0 160 8a8950f7623663222542c9469c73be3c4c81bbdf019e2c577590a61f2ce9a157 161 0a43b22d89fa2499be5c7704c9bf273260b0ca9588e4cd1897cd80f9c96cd97a 162 6d90fbacc073ee0b4c43f3a3291cecda33764f6d66d14224ad60f471f2c8334b 163
      88aa3e3b1f22c616b1817981215e7d1e75fa32b22233ebb8477f64600a5ace1f 164 6922e93e3827642ce4b883c756b31abf80036649d3614bf5fcb3adda43b8ea32 165 fe1dcd3abfcd6b1655a026e60a05d03a7f71e4b6070f36e6c7e9c4b6f3d3bf1b 166 2dbf9365a0b09d85bbd6176d8b2332aa5ae97bef652712473bc69165e74b22ed 167
      74e1ade320c66075468e17cfab33f41e8e0eaca45edb6dd7b086c49a358d2a69 168 9e8e8c37a53bac77a653d590b783b2508e8ed2fed040a278bf4f4703bbd5d82d 169 bceef655b5a034911f1c3718ce056531b45ef03b4c7b1f15629e867294011a7d 170 087d80f7f182dd44f184aa86ca34488853ebcc04f0c60d5294919a466b463831 171
      ee6bb86b44339392bae631c8f61dd8f009243c635adab33c0b20923a2794bf22 172 22adaf058a2cb668b15cb4c1f30e7cc720bbe38c146544169db35fbf630389c4 173 19753a9b7681b36104c1f79dfc8a6a1eccc088b8c7d2903a446d81694d2fb3a9 174 5a6e7a4754af8e7f47fc9493040d853e7b01e39d537cb1dd353c93b7ae58eb3d 175
      f4f97c88c409dcf3789b5b518da3f7d266c488066e97a606e38a150779880735 176 149488d869cbef080602a371ab0d39d97af103fb726aaeb02ccd36c06f494e5d 177 9be3799f24592e94e1f7991e5f312648a509ce2fb1edbafa50a66b65c916539a 178 65f15821061635e6807f06701bf0a12d8e89dcff88df5968bd0822c9dbb52f1c 179
      27952171c7fcdf0ddc765ab4f4e1c537cb29e5e533d57b3456257ee785c81711 180 892f60b39450a0e770f00a836761c8e964fd74671ae2cc51cff36cde4f914c12 181 ca41841c5c98e34f4a3ae83d9220940395301a9616f69d6672b04ea322f28eb0 182 4d6a8e90039fc9782a1bbbd3cced923633e38eb83cf857d2e795e9ea13ef7d4d 183
      d3bb0d59e354ea843e790801303a46e880219996c6850ddd4c85a83e08c41d92 184 04d6c0c946716aac894fc1653383543a91faab601302cf011607c82f06304651 185 281c93990bac2c69cf372c9a3b66c406c86cca826d6407b68e644da22eef8186 186 cbecda1c7d37d4c0aa5466243bb4a0018c31bf06d74fa7338290dd3068db4fed 187
      26e5bfe4b0686167e3e4e0aac40cbae03515171d375f91ea563c9c044e9c5cc7 188 68325720aabd7c82f30f554b313d0570c95accbb7dc4b5aae11204c08ffe732b 189 478508483cbb05defd7dcdac355dadf06282a6f2e14342cccba99e840202f943 190 b12dc850a3b0a3b79fc2255e175241ce20489fe45df93ff35c42c6c348df4fbf 191
      e4ff5e7d7a7f08e9800a3e25cb774533cb20040df30b6ba10f956f9acd0eb3f7 192 d1bbd73bb09190bfb883056771e22e997541ed20079793bf33975fe1654581c3 193 c557e71380112b980eaf1145fa80621130dfbdfa1e375d87ae0018b7c60ac16b 194 ae3f4619b0413d70d3004b9131c3752153074e45725be13b9a148978895e359e 195
      d1211001882d2ce16a8553e449b6c8b7f71e61836efc2e416143808f20e721e7 196 5a0ec31daa84fa27666da56af259b9351086bba0b9ab4aa6007e3e6fb1866b47 197 49994461d6b46390f014c8c5275a8591ef8764760afe2739cee23f6fbe285778 198 3340883aad3038dd993b3c94d2d32c3b20e07859969aca411f7f93ab8847c746 199
      7c5bd2d144fdde498406edcb9fe60ce65b0dfa5f2dd7a7617f505e3d46d68bdb 200 4fb733bedb74fec8d65bedf056b935189a289e928b3302bec38a281814de523a 201 13598656f10fa962b75f6c4587a61a067c14c1ef7dc9ca3703da76bae4c1beb1 202 383e5d7d58caa41ce723cf16af471b38f6ee9065c032d07fa6bef1678cb72f1d 203
      1dd8312636f6a0bf3d21fa2855e63072507453e93a5ced4301b364e91c9d87d6 204 9a7b7b3a5d50781b4f4768cd7ce223168f6b449b78ad6ac594db5788c3b805d1 205 c337ded6f56c07205fb7b391654d7d463c9e0c726869523ae6024c9bec878878 206 7a4a4b50f5121ed5310ece45a7eeb7af5545af63ee2ae52add4f37788f075b1d 207
      d4b0c0a4a8cc6c257aed34d16d39dd3c2d3539ed67fd4badd40aef16c1591715 208 b5c9a5f48292e3fbc1b4b3cd495d76cf68697ad02baf09c1740d37250f776599 209 85f97e04d754c81dac21f0ce857adc81170d08c6cfef7cf90edbbabf39d9671a 210 28969cdfa74a12c82f3bad960b0b000aca2ac329deea5c2328ebc6f2ba9802c1 211
      528a84ce6b18eb7d0e54be01379122a76dfdca14c97f02e0424aabf0220d9f51 212 cdce9374e0fecee1655cbc7207b0ed392201941f084c4b5672e917a99c7b2b26 213 0a2c6ea0370d1d49c411a6e2396695fcd4eab03d96e9e7a8a3ec1ec312d9ab38 214 414a21e525a759e3ffeb22556be6348a92d5a13e40b61a0805f36f18c2909513 215
      af193a8cdcd0e3fb39e71147e59efa5cad40763d2611f5beff34a274f514362f 216 19152ddfba193b5b09fcb80d1bba5248f36027c06e81670db5a7146fb654d4ec 217 5d5c7d20a3aab9c158f23304df4bec3bd9d56c517db3caeaa519d4d05624d7a0 218 b7d25296e7bc6a6bf66da09b1c5ed273d99e3a9fc6d43e46ccb8b358fa13d4e9 219
      fb95aa98d6e6c5827a57ec17b978d647fcc01d98c357b7e64989af57339e9ac3 220 2795044ce0f83f718bc79c5f2add1e52521978df91ce9b7f82c9097191d33602 221 7941cb07924fdc7b710e11d98d82850e89566e1c3cb980517ffe4b430f86dfd5 222 2ea970ff63aec5d7a014ca6447ec743d3ba37450b85ebdcbb582b089b0194fa2 223
      7d8c5da7fd418379048e430b33dc8ffcda739e44326b8a5d647dc0ad81ed2157 224 f031efa58744e97a34555ca98621d4e8a52ceb5f20b891d5c44ccae0daaaa644 225 30a5bfa58e128af9e5a4955725d8ad26d4d574a537b58b7dc6d357acad578572 226 457e4854863e7efaa03266ad781822ecce69df31a511786118c10771a87e69f2 227
      5e1effe9b7bab73dce628ccd9f0cbbb16c1e6efc6c4f311e59992a467bc119fd 228 ab61ba11a38b007ff98baa3ab20e2a584e15269fd428db3c857e2a2d568b5725 229 0a3aaee7ccfb1a64f6d7bcd46657c27cb1f4569ae9e7c03445bd6c6fd013109b 230 d0752b60adb148ca0b3b4d2591874e2dabd346373e731c27463d65b449cc234c 231
      e6f207509afa3908da116ce61a7576954248d9fe64a3c652b493cca57ce36e2e 232 de2e331d891ae267a7009cb45b4e8830f170e0c937288ea2731a1941c7a53b0d 233 3ad4e44a4306fb62b2df0ab7069c67b9a0f8c8eff9f1cba8e7f851199df720c9 234 f8d20e598df20877e4d826246fc31ffb4615cbc059aec9ec8e5b28951d844a3f 235
      45f83d17e10b34fca01eb8f4454dac34a777d9404a464e732cf4abf2c0da94c4 236 f3df1f9c358ae8eceb8fce7c00614288d113ad55315f4ebb909774a7daadfc84 237 94455e3ed9f716bea425ef99b51fae47128769a1a0cd04244221e4e14631ab83 238 4d4d75d742863ab9656f3d5f76dff8589c3922e95a24ea6812157ffe4aaa3b6b 239
      fde502858306c235a3121e42326b53228b7ef4690eeed92a2b2eafe73c03a3ef 240 d4f09e5c5af99a24c7e304ca7997d26cb00901697de08a49be0d46ab5839b614 241 966c7c47125c74575a9a1153b799faf55be33a04e3d9f98760a3eeac377103df 242 782e02029374527bd2a5fe7b9545df6c2911078e337a62573970b178d93db481 243
      2017ff3461395672aa0aa4f64894fd2f95a4b120e2690e8951656d79adc2eed2 244 27abdeddfe8503496adeb623466caa47da5f63abd2bc6fa19f6cfcb73ecfed70 245 b0b2988b6bbe724bacda5e9e524736de0bc7dae41c46b4213c50e1d35d4e5f13 246 50868f20258bbc9cce0da2719e8654c108733dd2f663b8737c574ec0ead93eb3 247
      e596a8e5c49dd20a79bd0c1a7dd190a674507d1129785746fcc1c5e64cd8416c 248 d52022534fa2dba3bb8a45809c425f42a5dd8786ef8d206fcff19c1fd66725b4 249 aa7225e7d5b0a2552bbb58880b3ec00c286995b801a7aeb69281e76a8b4908de 250 04b8d34e20e604cadb04b9db8f6778c35f45a2d2a3335ea517dafe8c9cd9b06e 251
      98722e2ebed8ed3d3652e11e4181f0dccc1ce7d192d8f1db370af8ec4a4e174a 252 3e151409ace91cb3394fecd59e92b5dc42c0aad29993a1858f2f70a0866a539b 253 aa687b58b0e73e2e383f8c500d75b591e188efe0168b3ffbcd3771caaa6dd4c7 254 a8100ae6aa1940d0b663bb31cd466142ebbdbd5187131b92d93818987832eb89 255)
MHX=26b25d457597a7b0463f9620f666dd10aa2c4373a505967c7c8d70922a2d6ece
HEX=(0 1 2 3 4 5 6 7 8 9 a b c d e f)
{
shift
ka=0
for a in "$@"; do
  (( ++ka )); k=${a%%=*}
  [[ $a == *=* ]] && (( ${ekeep[(Ie)$k]} )) \
    || { print -r -- "FAIL: build.sh --env-clean takes NAME=VALUE arguments for ${ekeep[*]} alone, and its argument $ka is not one (version 23: not printed): run build.sh without --env-clean"; exit 1; }
  export "$a"
done
eown=(HOME LOGNAME OLDPWD PWD SHLVL)
enow=(${(k)parameters[(R)*export*]}); ebad=(${enow:|ekeep}); ebad=(${ebad:|eown})
ebn="${(o)ebad[*]}"; [[ $ebn == *[^A-Za-z0-9_\ ]* ]] && ebn="their names not printed: version 23, rule 1"
(( ${#ebad} == 0 )) || { print -r -- "FAIL: the environment holds ${#ebad} variables besides ${ekeep[*]} and zsh's own ($ebn): run build.sh without --env-clean"; exit 1; }
# VERSION 24, RULE 2 (brief section 0.2; review 23's verification, R23VT-3 LOW): THE INHERITED PROCESS STATE. env -i closes the
# environment and nothing else: a process also inherits, across fork and execve (execve(2); zshbuiltins(1): umask, ulimit, exec,
# trap), its file-creation mask, its resource limits, its working directory, its open file descriptors, its signal mask and
# the signals it ignores, its nice value, its controlling terminal, session and process group. On fd886443 the caller's mask,
# limits, nice value, an open descriptor 7 and the working directory all reached the second pass (~/.cache/lp-ai0c/v24/build/
# repro/vt3/out.txt), and a build under umask 0277 stopped at mkdir $tmpd/tmp, "Permission denied", with no line naming the
# mask (repro/vt3/umask0277.fd88.out). Each item, and why it is handled so:
#   - the file-creation mask: SET to 022 here, in mutants.sh and in the reader, before any file is made (a mask that removes
#     the owner's bits makes the build's own files unreadable to it, the failure above; one that adds group or world write
#     makes them writable by others); the caller's mask is read first and printed in the trusted line;
#   - standard input: SET to /dev/null (no command here reads the caller's; a program that read it would read the caller's
#     bytes); descriptors 1 and 2 are the caller's, where the log goes; EVERY DESCRIPTOR ABOVE 2 IS CLOSED here (zsh lists
#     /dev/fd and closes each but its own, which it holds close-on-exec), and after the pin lines a child perl must see
#     descriptors 0, 1 and 2 alone, else a refusal;
#   - the resource limits: PRINTED (zsh's ulimit -a, in the trusted line), not set: no number here would be right on another
#     machine, and a limit lower than the build needs fails a program, which fails the build [I]; measured: with 20 open files
#     the whole build runs, the limit printed; with 10, zsh cannot open build.sh and no line runs
#     [~/.cache/lp-ai0c/v24/build/rows/nofile/];
#   - the signals ignored and the signals blocked: PRINTED, as a child perl run like any command here reports them (the
#     trusted line; perl itself ignores FPE [M]); zsh hands an ignored signal on to a command and resets each inside a command
#     substitution [M: ~/.cache/lp-ai0c/v24/build/repro/vt3/signals.txt]; not set: zsh cannot restore a signal ignored at its
#     start for the programs it runs, and a build run under nohup (HUP ignored) is an ordinary run;
#   - the nice value: PRINTED (the same report); it changes speed alone;
#   - the working directory: SET, cd ${0:a:h} below, build.sh's one top-level cd (K03 and L14: every lookup path absolute, and
#     no relative lookup element);
#   - the controlling terminal, the session and the process group: TRUSTED, NOT CHECKED (the threat model above): a program
#     that opens /dev/tty reads and writes outside the log, and a signal sent to the group reaches every program; nothing here
#     sets or prints them;
#   - VERSION 25 (section 1.4; review 24, R24T-5 LOW: macOS execve(2) lists among the inherited attributes the interval
#     timers, the root directory and the access groups, which version 24's list did not name), each:
#     - the INTERVAL TIMERS (ITIMER_REAL, ITIMER_VIRTUAL, ITIMER_PROF): TRUSTED, NOT CHECKED. A timer survives execve, so the
#       caller's reaches the re-executed zsh; zsh has no builtin that reads or clears one, a child does not inherit it (fork
#       clears the timers), and no pinned perl runs in the re-execution's chain (/usr/bin/env -i execs /bin/zsh) whose
#       setitimer could clear it, so none is cleared. One that fires kills the top-level zsh (SIGALRM, SIGVTALRM or SIGPROF:
#       its caller sees 142, 154 or 155), which is the log's only writer (the filter's derivation, at stage 2's start): the
#       log ends there with no verdict line, and the group, orphaned, writes into a pipe no process reads [M: on f78e62c3 a
#       timer of 30 s gave its caller 142 after 155 lines and the orphaned group went on to 227 lines and ALL OK,
#       ~/.cache/lp-ai0c/v25/build/logs/F4alarm30.out; here ~/.cache/lp-ai0c/v25/build/rows/timer60/, rows/timer1/];
#     - the ROOT DIRECTORY (chroot): TRUSTED, NOT CHECKED (only the superuser sets it; every path here would name a file under
#       it);
#     - the ACCESS GROUPS (the real and effective group ids and the supplementary groups): PRINTED, in perl's report (the
#       trusted line), not set (they decide which files the build may read and write, as the mask does which it makes).
um0=$(umask)
umask 022
exec < /dev/null
nfd=(); for e in /dev/fd/*(N); do fd=${e:t}; [[ $fd == <3-> ]] && { exec {fd}>&- } 2>/dev/null && nfd+=($fd); done
liml=(); for l in ${(f)"$(ulimit -a)"}; do x=(${=l}); liml+=("${x[*]}"); done
lim="${(j:; :)liml}"
[[ -n $um0 && $um0 != *[^0-7]* && -n $lim && $lim != *[^\ -~]* ]] \
  || { print -r -- "FAIL: zsh's umask or ulimit -a printed nothing, or a byte this build does not expect (an octal number; printable ASCII): the trusted line prints the caller's file-creation mask and the resource limits (version 24, rule 2)"; exit 1; }
# VERSION 23, RULE 1 (brief §0.1; review 22, R22T-3 LOW: a PATH element holding ESC[63D printed the planted perl's pin, trusted and
# tool lines so that a terminal showed /opt/local/bin/perl, ALL OK; reproduced on 324534c2 in ~/.cache/lp-ai0c/v23/build/plants/ctl/):
# NO ADVERSARY-CONTROLLED BYTE REACHES THE LOG RAW (version 25, rule 1: since every line of stage 2 now passes the filter, the
# derivation at stage 2's start, this check is a belt, and what keeps a value's new-line from making a second line of the
# log). Before the first line is printed, every value a line before the escape filter (version 23's) printed, or that names a
# file those lines print, must be PRINTABLE ASCII (0x20-0x7e): every PATH, fpath and module_path
# element, AI0C_GIT_DIR, AI0C_REV, PDFTEX_WEB, HOME, PWD, USERNAME and this file's path (the build directory). A byte below 0x20
# or 0x7f moves a terminal's cursor or erases (ESC, CR, BS) and a new-line makes a second line; the brief's rule is those bytes, and
# this check is wider, every byte outside 0x20-0x7e, since a non-ASCII one can reorder what a terminal shows (U+202E RIGHT-TO-LEFT
# OVERRIDE, which zsh's [[:print:]] does not hold [M: ~/.cache/lp-ai0c/v23/build/exp/zsh/t1.zsh, t2.zsh]). The env -i list's other
# values, LOGNAME, OLDPWD and SHLVL, are zsh's own (env -i passed none), never printed (the env line prints their names) and never
# read (the token check refuses them, rule 3). A refusal names the value and its element's index, never its bytes. Every line after
# the escape filter starts passes through it (below), so a file's name or a program's output printed later is escaped there
lkctl() {  # $1 = what is checked, then its values: each must be printable ASCII
  local w=$1 e k=0; shift
  for e in "$@"; do
    (( ++k ))
    [[ $e == *[^\ -~]* ]] && { print -r -- "FAIL: $w (value $k of $#) holds a byte that is not printable ASCII (a byte below 0x20, 0x7f, or a non-ASCII byte: a terminal moves its cursor, erases, starts a line or reorders text there): refused before the first line is printed, which would print it (version 23, rule 1)"; exit 1; }
  done
}
pname() {  # $1 = a name from a listing (a copy's file, a PATH directory's entry): REPLY = the name, or a fixed text if it holds a byte
  # outside printable ASCII (the escape filter writes a new-line raw, which would make a second line of one name: version 23, rule 1)
  if [[ $1 == *[^\ -~]* ]]; then REPLY="(a name holding a byte outside printable ASCII, not printed: version 23, rule 1)"; else REPLY=$1; fi
}
lkctl "PATH" "${path[@]}"; lkctl "fpath" "${fpath[@]}"; lkctl "module_path" "${module_path[@]}"; lkctl "cdpath" "${cdpath[@]}"
lkctl "AI0C_GIT_DIR" "${AI0C_GIT_DIR:-}"; lkctl "AI0C_REV" "${AI0C_REV:-}"; lkctl "PDFTEX_WEB" "${PDFTEX_WEB:-}"
lkctl "HOME" "$HOME"; lkctl "PWD" "$PWD"; lkctl "USERNAME" "$USERNAME"; lkctl "build.sh's path" "${0:a}"; hpw=~$USERNAME; lkctl "the password database's home" "$hpw"
# Version 21 (brief §0.1; review 20, R20T-1 MEDIUM): EVERY LOOKUP PATH ABSOLUTE, checked here, before any program PATH
# finds has run (so far only /usr/bin/env and /bin/zsh, by their absolute paths). zsh (each command word, whence -p, its
# hash table), perl's exec and system, python3 and git's helpers search PATH's elements in order, and an empty
# element, "." or any element not beginning with / names a directory that depends on the current directory: version
# 20 printed each program as whence -p found it from the build directory and then ran perl and grep from
# $tmpd/blank, $tmpd/blankh2, $PSD, $tmpd/prim and mutants.sh's directories, where review 20's relative element
# named its own perl (R20T-1: a Proofs.vo compiled from bytes that are not the commit's blob, ALL OK, every trusted
# and tool line naming the real programs). So PATH, fpath and module_path must hold absolute elements alone
# (fpath's are read by autoload alone, which the token check refuses, and no function is defined: a belt), and cdpath
# is emptied (every cd here names an absolute directory). Assigning PATH, as the prepend below does, empties zsh's
# command hash table [M: ~/.cache/lp-ai0c/v21/build/STATE.txt], and no command word was looked up before it.
lkabs() {  # $1 = the lookup's name, then its elements: every one must begin with /
  local w=$1 e; shift
  for e in "$@"; do
    [[ $e == /* ]] || { print -r -- "FAIL: $w holds the element '$e', not an absolute path (an empty element and . are the current directory, and any other relative element names a directory that depends on it): every element of a lookup path must begin with /"; exit 1; }
  done
}
lkabs "PATH" "${path[@]}"; lkabs "fpath" "${fpath[@]}"; lkabs "module_path" "${module_path[@]}"
cdp0=("${cdpath[@]}"); cdpath=()
# version 21, fix part (the design check's R21D-8 LOW): PDFTEX_WEB, the one variable env -i keeps that names a file, is a
# lookup too (L16): set, it must be an absolute path (the file's path and kind are printed where stage 0 reads it)
[[ -z ${PDFTEX_WEB:-} || $PDFTEX_WEB == /* ]] \
  || { print -r -- "FAIL: PDFTEX_WEB is '$PDFTEX_WEB', not an absolute path (a relative path names a file that depends on the current directory)"; exit 1; }
# Version 22 (brief §0 rule 1; review 21, R21T-1 MEDIUM): HOME is checked by zsh itself. ~USERNAME, zsh's tilde expansion
# of the name zsh sets from the real user id, asks the password database (getpwnam) for that user's home; version 21 asked
# perl here (`hpw=$(perl ...)`), the first PATH program the build ran, before any program was printed and before the
# switch's bin/ was prepended (review 21's selfdel: a planted perl that unlinked itself on that first call)
[[ -n $hpw && $HOME == $hpw && $HOME == /* ]] || { print -r -- "FAIL: HOME is $HOME, not the password database's home $hpw (zsh's tilde expansion of USERNAME; an absolute path)"; exit 1; }
set -u
cd ${0:a:h}
here=$PWD
export PATH=$HOME/.opam/l0-testing/bin:$PATH
lkabs "PATH" "${path[@]}"
# version 23 (rule 2): the start's PATH, which the pin lines below search (pfind) and list (psnap), and which every re-check
# searches again; PATH itself becomes one empty directory right after the pin lines (below)
opath=("${path[@]}")
# Since version 11 (review 10, R10T-2): the definitions of Coq's standard library that the
# statements reach are part of what they mean (stage 4a stops at them), so coqc and coqchk
# must load the opam switch's library and no other. COQLIB, COQCORELIB and COQPATH (which
# redirect it or add to its load path) and OCAMLPATH and OCAMLFIND_CONF (which steer where
# the plugins come from) are unset; the XDG data directories, which coqc also adds to its
# load path, are an empty directory; `coqc -where` and `coqchk -where` must be the switch's
# lib/coq and are printed; stage 4b prints one sha256 over the library's files.
# Version 17 (review 16, R16T-3): and coqc reads NO RC FILE. coqc 8.18 runs, before every file it
# compiles, the first readable of $XDG_CONFIG_HOME/coq/coqrc.8.18.0, $XDG_CONFIG_HOME/coq/coqrc
# (XDG_CONFIG_HOME defaulting to $HOME/.config), $HOME/.coqrc.8.18.0 and $HOME/.coqrc, unless -q
# is given [M: ~/.cache/lp-ai0c/v17/p6/rc/results.txt, each of the five read without -q and none
# with it; review 16's ~/.cache/lp-ai0c/review16/trust/rc/], and commands from it reach every
# compile unseen by stage 1's belts and the option scan. So every coqc call here, in
# mutants/mutants.sh and in every file generated here passes -q, and XDG_CONFIG_HOME is the same
# empty directory as the XDG data directories (HOME cannot be: PATH is under it). A file compiled
# first, before stage 0, Tests an option an rc could set (Printing Width) and must print Coq's
# default, else the build fails; coqchk has no rc (it runs no vernacular, and takes no -q). The
# environment items, then: COQLIB,
# COQCORELIB, COQPATH, OCAMLPATH and OCAMLFIND_CONF unset; XDG_DATA_HOME, XDG_DATA_DIRS and
# XDG_CONFIG_HOME the empty directory; PATH's coqc and coqchk the switch's; no rc file (-q); and
# (version 18, review 17, R17T-2) no coq_environment.txt beside coqc or coqchk, as PATH finds them and
# with symlinks resolved, and COQCORELIB, as coqc -config reports it, the switch's lib/coq-core.
unset COQLIB COQCORELIB COQPATH OCAMLPATH OCAMLFIND_CONF
# Version 19 (brief §1): git, where the build asks it, is asked about this tree and the commits it names only:
# the variables that send git to another repository, index or object store, or that substitute objects
# (refs/replace), were unset, and GIT_NO_REPLACE_OBJECTS set (and, version 19 said, those that substitute config;
# GIT_CONFIG_GLOBAL, GIT_CONFIG_SYSTEM and GIT_CONFIG_NOSYSTEM were not: review 19's R19T-3). Version 20: env -i
# (above) leaves no GIT_* variable; the unset below is a belt.
unset -m 'GIT_*'
# Version 20 (brief §3.2; review 19, R19T-3 LOW: version 19's header said every variable that substitutes git's config
# was unset, and GIT_CONFIG_GLOBAL, GIT_CONFIG_SYSTEM and GIT_CONFIG_NOSYSTEM were not). Under env -i no GIT_*
# variable reaches git but these: no system or global config (GIT_CONFIG_NOSYSTEM=1, GIT_CONFIG_GLOBAL=/dev/null), no
# replace ref (GIT_NO_REPLACE_OBJECTS=1), no fetch of a missing object from a promisor remote, which runs programs
# (GIT_NO_LAZY_FETCH=1: git 2.55 honours it for cat-file -e and cat-file blob, refusing; without it cat-file ran the
# remote's upload-pack program [M: ~/.cache/lp-ai0c/v20/build/s/exp/lazytest.zsh]), no pager (GIT_PAGER=cat). The
# REPOSITORY's config (and what it includes) is still read, by every git command; each runs as gq, with -c
# core.fsmonitor=false, the one key that made a command run here run a program [M: s/exp/cfgtest.zsh: check-attr
# -a in both views, ls-files, diff, diff-tree and status ran core.fsmonitor's program; with -c core.fsmonitor=false
# none did]. The git commands build.sh runs, and what config can do to each:
#   rev-parse --show-prefix, --verify <rev>^{commit}, --show-toplevel: core.worktree, core.bare, safe.directory,
#     extensions.*, include.*: change which mode the build takes or which repository it names, or refuse; no
#     program [M]; the commit id it answers is the one the tie then verifies;
#   cat-file -e <rev>^{commit}, cat-file <type> <id> (the tie): alternates, grafts, a promisor remote (refused:
#     GIT_NO_LAZY_FETCH=1); no filter, no textconv (neither is asked for); every byte re-hashed in perl;
#   hash-object --no-filters --literally -t <type> <file> (the tie's belt): no filter, no repository needed;
#   ls-tree -r -z --full-tree (a belt): as cat-file; core.quotePath does not apply under -z; compared with the walk;
#   check-attr -a, with and without --source (a belt): core.attributesFile, attr.tree and info/attributes add or
#     hide attributes (the manifest refuses the bytes they rewrite); core.fsmonitor (-c core.fsmonitor=false) [M];
#   version --build-options, --version: nothing.
# Version 19 also ran git ls-files, git diff and git diff-tree (each ran core.fsmonitor's program; git diff also
# a tracked h2/coq file's filter.<driver>.clean [M: cfgtest.zsh]) and, in gen_loop_table.py, git show (no textconv
# by default [M]): version 20 runs none of them. After the tie no config can make the build accept bytes that are
# not the named commit's: it can make a git command fail (a refusal) or run a program, which the rows gcfgfsmon,
# gcfgtextconv, gcfgfilter and gcfglazy measure for every git command run here, each sink empty.
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_NO_REPLACE_OBJECTS=1 GIT_NO_LAZY_FETCH=1 GIT_PAGER=cat
gq() { git -c core.fsmonitor=false "$@" }
# version 25, fix part (the design check of parts 1 and 2, B R25D-4 LOW): a command substitution drops EVERY trailing new-line, so
# version 24's pname "$(gq rev-parse --show-toplevel)" tested a name that was not git's answer where the checkout's top-level
# directory's name ends in a new-line [M: ~/.cache/lp-ai0c/v25/dcheck/build/micro/]: gtop reads git's answer with one byte after it,
# removes that byte and the one new-line git ends its line with, and gives pname the name, a new-line in it kept (pname then
# writes its fixed text); nl is one new-line, made by joining two empty words with (F)
gtop() {  # REPLY = git rev-parse --show-toplevel's answer as pname prints it (the checkout's top-level directory)
  local t nl e2=("" "")
  nl=${(F)e2}
  t=$(gq rev-parse --show-toplevel 2>&1; print -rn -- .)
  t=${t%.}
  [[ ${t[-1]} == "$nl" ]] && t=${t[1,-2]}
  pname "$t"
}
sha256() {  # $1 = a file, or - for stdin
  perl -MDigest::SHA -e 'my $d = Digest::SHA->new(256);
    if ($ARGV[0] eq "-") { binmode STDIN; $d->addfile(*STDIN) } else { $d->addfile($ARGV[0], "b") }
    print $d->hexdigest, "\n"' -- "$1"
}
# Version 20 (brief §2): the TRUSTED items, each printed with its absolute path and its version (the threat model,
# above); the tool line below the token check names every other program PATH finds for a command word here
print -r -- "env: the build runs under /usr/bin/env -i with exactly ${(j: :)${(@o)enow}}: PATH=$PATH; HOME=$HOME, the password database's"
zml=(); for k in ${(ok)modules}; do [[ ${modules[$k]} == loaded ]] && zml+=($k); done   # sorted by name
print -r -- "lookup: PATH's ${#path} elements are absolute paths (the env line; version 21: an empty, \".\" or relative element is refused before any PATH program runs); fpath (${fpath[*]}) and module_path (${module_path[*]}) absolute, zsh's loaded modules ${zml[*]}; cdpath emptied (it was (${cdp0[*]}))"
# VERSION 22, RULE 1 (brief §0.1, §1.1; review 21: R21T-1 MEDIUM, R21T-2, R21T-3 LOW): PRINT BEFORE RUN, RUN WHAT WAS
# PRINTED, REFUSE ANY CHANGE BY THE END. Version 21 printed each program from a lookup made AFTER the build had run it: its
# first PATH program ran before any line was printed, so a planted perl in an absolute PATH directory that unlinked itself on
# that first call left every later lookup the installation's perl, and its daemon made coqc compile a Proofs.v that is not the
# commit's blob, ALL OK, every trusted and tool line byte-equal to the genuine build's (review 21's selfdel; reproduced on
# 67f8bdf6 in ~/.cache/lp-ai0c/v22/build/plants/selfdel67/: build-selfdel67.out, sink/). Now:
#   - BEFORE THE FIRST PROGRAM THAT IS NOT A ZSH BUILTIN RUNS (only /usr/bin/env and /bin/zsh have run, by their absolute
#     paths, for the re-exec), every program the build runs by name is resolved: the pinned word list PINW, every literal
#     command word of build.sh and mutants/mutants.sh that is no builtin, reserved word or function, and rm, which the EXIT
#     traps run (the token check's command words are compared with it after it runs: equal, or FAIL). Each name is resolved by
#     zsh's own search (whence -p, a builtin) and by a fresh search of PATH's elements in order (the first regular, executable
#     file of that name, the test zsh's own search makes), which must agree; the file it resolves to (every symbolic link
#     resolved) is stat-ed by zsh/stat's zstat (loaded from module_path, checked absolute above) and hashed by ONE FIXED
#     PROGRAM OF THE OS, /sbin/sha256, run by its absolute path (a Mach-O file of the sealed system volume, one of /sbin/md5's
#     five names; /usr/bin/shasum is a perl script under /usr/bin/perl [M: ~/.cache/lp-ai0c/v22/build/STATE.txt]); its kind
#     (a Mach-O magic, or a #! line and its interpreter) is read by zsh's read -k and named by /sbin/sha256 over those four
#     bytes (version 24, rule 2: the HEADER is then parsed, not the magic alone: pmacho, below, and K31); and each is printed (a pin line: the name, the PATH answer, the resolved file, its device, inode, link count,
#     mode, size and sha256, a script's interpreter likewise) before any of them runs;
#   - each program then runs ONLY by its resolved file's absolute path: zsh's command table is pinned by one fixed line
#     (hash -- name=file ...) after the last PATH assignment, and the token check refuses any later PATH or path assignment,
#     rehash, unhash, another hash, an assignment to zsh's commands table, command -p, and env, nice, nohup and every other
#     program that would search PATH for a name build.sh gives it (assigning PATH empties the table, and zsh runs the next PATH
#     match for a hashed file that is gone [M: ~/.cache/lp-ai0c/v22/build/exp/zshhash/t1.zsh]; version 23: and whenever the
#     exec of a hashed file fails, not only when it is gone, VCSDP-1 [M: ~/.cache/lp-ai0c/v23/build/exp/fallback/results.txt]:
#     so PATH becomes one empty directory right after the pin lines, rule 2, below); the programs another program
#     runs by name from build.sh's arguments (walk.pl's git, treerun's python3) are given that absolute path, and
#     mutants/mutants.sh pins its own nine names from this table (version 22 added "it checks that its fresh PATH search finds
#     each": not since version 23, whose rule 2 gives it PATH's one empty directory, where it searches nothing; each name must be
#     in the table with an absolute, printable-ASCII path to a regular executable file; version 24, rule 2: the token check compares
#     that file's command words with that file's own nine, review 23's R23C-2 = R23T-1); a program
#     run by its resolved real path locates its installation's files from it (the symbolic-link case closed: python3 run as
#     .../bin/python3.13 computes its prefix from that path);
#   - AT THE TOOL LINES AND AT THE END (pinchk): every name is resolved again (a fresh search, whence -p, zsh's table), every
#     pinned file stat-ed and hashed again (device, inode, mode, link count, owner, group, size, modification and change times,
#     sha256), and every PATH directory listed again by zsh (each element's own lstat; each entry's name, lstat and a link's
#     target: version 24, rule 3: each element's device, inode, change time and link text, each entry's name, type and link
#     text, and the whole lstat only of an entry bearing a pinned name and of a link on a pinned name's chain; the derivation
#     is above psnap, K34): any difference from the start fails. A planted program that deletes or replaces itself is printed with ITS
#     sha256 at the start and refused at the next re-check (a self-report belt, below, may refuse it first);
#   - the hard-link case (R21T-2: a hard link to the installation's python3.13 in another directory, invoked from there, ran
#     that directory's lib/python3.13/encodings/__init__.py 8 times and ended ALL OK on 67f8bdf6, the trusted line printing the
#     installation's sha256: ~/.cache/lp-ai0c/v22/build/plants/pyhard/c67/). The brief's first rule, refuse a resolved file
#     with link count above 1 outside the sealed system volume, is not passed by the installation's own programs on this
#     machine: the switch's coqc and conda's python3.13 have link count 2, each from a hard link an earlier review left in its
#     scratch (review 21's closure rows/qc/bins/hard/mycc and trust/pyhard/adv/bin/python3, found by find -inum [M]), so it
#     refuses the installation while any hard link to it exists anywhere; and a COPY in another directory does what the hard
#     link did, with link count 1. A program locates files from the DIRECTORY it is run from, so the rule is the brief's second
#     one, where a program locates files from that directory: the directory must be its installation's, coqc's and coqchk's
#     the switch's bin/ (K06, compared by device and inode), python3's the bin/ under the prefix its own bytes hold (conda
#     compiles the installation's prefix into python3.13 as a NUL-terminated string [M]; a hard link or a copy run from
#     another directory computes another prefix, refused before any python3 runs); perl locates nothing from it (not
#     relocatable, checked), git neither (its exec-path is compiled in [M: ~/.cache/lp-ai0c/v21/fix/build/exp/gitlink.txt]:
#     Homebrew's git; version 22, fix part: Apple's /usr/bin/git is a launcher, refused, K26),
#     and the OS's programs of the sealed system volume cannot be hard-linked from another volume (ln /usr/bin/awk into this
#     user's home: Operation not permitted [M]). Every pin line prints the link count.
zmodload -F zsh/stat b:zstat || { print -r -- "FAIL: zsh could not load zsh/stat's zstat from module_path (${module_path[*]})"; exit 1; }
zmodload -F zsh/mapfile p:mapfile || { print -r -- "FAIL: zsh could not load zsh/mapfile's mapfile from module_path (${module_path[*]})"; exit 1; }
# version 23 (rule 2; review 22's verification, VCSDP-1 LOW): ps is no longer run (it was the one setuid pinned file, whose exec any
# Seatbelt sandbox denies, and zsh then ran a later PATH match: ~/.cache/lp-ai0c/review22/verify/csdp/psfb/, reproduced on 324534c2
# in ~/.cache/lp-ai0c/v23/build/plants/psfb/), so it is not pinned; the trusted line names /bin/zsh, which the re-exec runs by its
# absolute path
PINW=(awk cat cmp "coqc" "coqchk" cp cut diff getconf git grep head mkdir mktemp paste perl pgrep python3 rm sed sort tail uname)
PINX=(/bin/zsh /usr/bin/env /sbin/sha256)
# the sha256 of each Mach-O magic's four bytes (thin 32- and 64-bit, either byte order, universal and fat64), so that zsh names
# a file's magic by /sbin/sha256 alone (the token check refuses every way to make a byte from a code: rule 3); version 24: the
# header is then parsed (pmacho, below), and cffaedfe and cafebabe alone are read further
typeset -A MAGIC
MAGIC=(65ab12a8ff3263fbc257e5ddf0aa563c64573d0bab1f1115b9b107834cfa6971 cafebabe 1a2f4936f2730a44afd56f379e648af486eac39fd608bace671844c675f14644 cafebabf
       1c67b14f68145a0e93cb09fdf8c79365f0e33b28ce0c1a58f19b6ac99659a399 cefaedfe d2238b6d7c34ad608a5f6caddf95928d741307fea41f0336302e390109311d72 cffaedfe
       3684d4581255ca55e94c2cb89affc7d0dc914b7462c1f496780d7f2214877709 feedface 67a524103ffac2fcb99209bc8e3b7c3ee4ad27980975e322967bfc01eb2e6d1f feedfacf)
psha() {  # $1 = a file: REPLY = its sha256, by /sbin/sha256 (the OS's, by its absolute path); 1 if it cannot
  REPLY=$(/sbin/sha256 -q $1 2>/dev/null) && [[ ${#REPLY} == 64 && $REPLY != *[^0-9a-f]* ]]
}
pstat() {  # $1 = a path: REPLY = "<device> <inode> <mode> <links> <uid> <gid> <size> <mtime> <ctime>" (zstat, a link followed)
  local -A s
  zstat -o -H s $1 2>/dev/null || return 1
  REPLY="${s[device]} ${s[inode]} ${s[mode]} ${s[nlink]} ${s[uid]} ${s[gid]} ${s[size]} ${s[mtime]} ${s[ctime]}"
}
# VERSION 24, RULE 2 (brief section 0.2; review 23's verification, R23VT-1 LOW): A PIN LINE SAYS ONLY WHAT WAS TESTED. Version 23
# read a file's first four bytes (pmagic) and its pin line then said "a Mach-O executable": a text file whose first line is the
# bytes cf fa ed fe, placed as uname in front on PATH, was pinned so and RUN BY /bin/sh, a program no line prints (reproduced on
# fd886443: ~/.cache/lp-ai0c/v24/build/repro/vt1/build.fd88.partial.out). The kernel refuses with ENOEXEC, and zsh and perl's exec
# (libc's execvp) then run with /bin/sh, a file whose bytes are no Mach-O header of filetype MH_EXECUTE (and no universal header,
# and no #! line): four magic bytes and then text, with a NUL among its first bytes too (zsh then refuses, perl's exec does not),
# a whole header of another filetype (MH_DYLIB), the fat64 magic cafebabf and then text; a thin little-endian header, 64- or
# 32-bit, of filetype MH_EXECUTE, whatever follows it, is never run by /bin/sh (run, killed, or refused with another error), nor
# is any file beginning cafebabe [M, Darwin 25.6.0 arm64: ~/.cache/lp-ai0c/v24/build/exp/macho/results.txt, results2.txt]. So zsh
# PARSES THE HEADER, by its builtins and /sbin/sha256 alone, before any pinned program runs, and refuses what does not parse:
#   - a thin file: bytes 1-4 the little-endian 64-bit magic cf fa ed fe, bytes 13-16 the filetype MH_EXECUTE (02 00 00 00);
#   - a universal file: bytes 1-4 ca fe ba be, bytes 5-8 its slice count n (big-endian), at least 1, its n 20-byte slice records
#     inside the file; each slice's offset and size (big-endian, bytes 9-12 and 13-16 of its record) naming at least 32 bytes
#     that lie in the file after the records; each slice beginning with a thin header as above (magic and filetype);
#   - every other file is refused: a 32-bit thin file (ce fa ed fe), a big-endian one, a fat64 one (ca fe ba bf: none is pinned
#     on this machine [M: the pin lines]), four magic bytes followed by anything else, and a file of fewer than 32 bytes.
# The pin line prints what was read ("thin (cffaedfe), filetype MH_EXECUTE"; "universal (cafebabe), n slices, each a thin
# Mach-O header (cffaedfe) of filetype MH_EXECUTE"), not more: the load commands, the code signature and the CPU type are not
# read (a file that parses and that the kernel refuses for another reason fails its command, PATH being one empty directory).
# zsh has no byte-to-number operation the token check allows (it refuses # in arithmetic and every way to make a byte from a
# code: rule 3), so a byte's value is read as the sha256 of that one byte, by /sbin/sha256, looked up in the table BYTE, the
# 256 one-byte strings' sha256s (written by ~/.cache/lp-ai0c/v24/build/derive/bytetable.py, whose check mode compares this
# file's table with them), and MHX is the sha256 of MH_EXECUTE's four bytes
# (the table BYTE and MHX are defined above the group, where the filter, run by the top-level zsh, reads BYTE too:
# version 25, rule 1)
pbyte() {  # $1 = one byte: REPLY = its value (0-255), by /sbin/sha256 and the BYTE table; 1 if it cannot
  local hs
  hs=$(print -rn -- $1 | /sbin/sha256 -q 2>/dev/null)
  REPLY=${BYTE[$hs]:-}
  [[ -n $REPLY ]]
}
pbe32() {  # $1 = four bytes: REPLY = the big-endian 32-bit number they are; 1 if it cannot
  local s=$1 ba bb bc bd
  [[ ${#s} == 4 ]] || return 1
  pbyte ${s[1]} || return 1; ba=$REPLY
  pbyte ${s[2]} || return 1; bb=$REPLY
  pbyte ${s[3]} || return 1; bc=$REPLY
  pbyte ${s[4]} || return 1; bd=$REPLY
  (( REPLY = ba * 16777216 + bb * 65536 + bc * 256 + bd, 1 ))
}
pmacho() {  # $1 = a file, $2 = its size: 0 and REPLY = what its header parses as, a Mach-O executable; 1 and REPLY = why it is none
  local f=$1 sz=$2 hb= hs k m n i o off len
  (( sz >= 32 )) || { REPLY="it holds $sz bytes, fewer than a Mach-O header's 32"; return 1; }
  IFS= read -r -k 16 -u 0 hb < $f 2>/dev/null   # -u 0: read -k reads the terminal otherwise [M]; env -i leaves the C locale
  [[ ${#hb} == 16 ]] || { REPLY="zsh could not read its first 16 bytes"; return 1; }
  hs=$(print -rn -- ${hb[1,4]} | /sbin/sha256 -q 2>/dev/null); k=${MAGIC[$hs]:-}
  if [[ $k == cffaedfe ]]; then
    hs=$(print -rn -- ${hb[13,16]} | /sbin/sha256 -q 2>/dev/null)
    [[ $hs == $MHX ]] || { REPLY="its first four bytes are a thin 64-bit Mach-O magic (cffaedfe) and the filetype at its bytes 13-16 is not MH_EXECUTE (02 00 00 00)"; return 1; }
    REPLY="thin (cffaedfe), filetype MH_EXECUTE"; return 0
  fi
  if [[ $k == cafebabe ]]; then
    m=${mapfile[$f]}
    [[ ${#m} == $sz ]] || { REPLY="zsh read ${#m} of its $sz bytes"; return 1; }
    pbe32 ${m[5,8]} || { REPLY="its slice count could not be read"; return 1; }; n=$REPLY
    (( n >= 1 && 8 + 20 * n <= sz )) || { REPLY="its first four bytes are a universal magic (cafebabe) and its header names $n slices, none or more than its $sz bytes hold"; return 1; }
    i=0
    while (( i < n )); do
      (( o = 8 + 20 * i, i += 1 ))
      pbe32 ${m[o + 9, o + 12]} || { REPLY="slice $i's offset could not be read"; return 1; }; off=$REPLY
      pbe32 ${m[o + 13, o + 16]} || { REPLY="slice $i's size could not be read"; return 1; }; len=$REPLY
      (( off >= 8 + 20 * n && len >= 32 && off + len <= sz )) || { REPLY="a universal file (cafebabe) whose slice $i of $n (offset $off, size $len) does not lie in its $sz bytes after the header"; return 1; }
      hs=$(print -rn -- ${m[off + 1, off + 4]} | /sbin/sha256 -q 2>/dev/null)
      [[ ${MAGIC[$hs]:-} == cffaedfe ]] || { REPLY="a universal file (cafebabe) whose slice $i of $n does not begin with a thin 64-bit Mach-O magic (cffaedfe)"; return 1; }
      hs=$(print -rn -- ${m[off + 13, off + 16]} | /sbin/sha256 -q 2>/dev/null)
      [[ $hs == $MHX ]] || { REPLY="a universal file (cafebabe) whose slice $i of $n has a filetype that is not MH_EXECUTE"; return 1; }
    done
    REPLY="universal (cafebabe), $n slices, each a thin Mach-O header (cffaedfe) of filetype MH_EXECUTE"; return 0
  fi
  if [[ ${hb[1,2]} == '#!' ]]; then REPLY="a #! script"; return 2; fi
  REPLY="its first four bytes are ${k:-no Mach-O magic} (a thin 64-bit file, cffaedfe, or a universal one, cafebabe, is read; a 32-bit, a big-endian or a fat64 file is not)"; return 1
}
pfind() {  # $1 = a name: REPLY = the file a fresh search of the start's PATH's elements in order finds (the first regular, executable file of that name); 1 if none
  local d; REPLY=
  for d in $opath; do [[ -f $d/$1 && -x $d/$1 ]] && { REPLY=$d/$1; return 0; }; done
  return 1
}
# VERSION 25, FIX PART (K37; the derivation's (a2), above psnap; the design check's B R25D-1 MEDIUM): every directory on each pinned
# file's path, from / down, recorded before the file is hashed (pinone; /sbin/sha256's own path first, before it hashes anything): pdl
# lists them, pd0 holds each one's device and inode, pt0 its change time; pdchk compares them at the tool lines and at the end
pdl=()
typeset -A pd0 pt0 pdn pdt
pdrec() {  # $1 = a pinned file's absolute path: each directory on it, from / to the file's directory, joins pdl with its device, inode and change time; 1 if one cannot be read, is no directory or is a link
  local d c
  local -A s
  for c in / ${(s:/:)${1:h}}; do
    if [[ $c == / ]]; then d=/; elif [[ $d == / ]]; then d=/$c; else d=$d/$c; fi
    (( ${pdl[(Ie)$d]} )) && continue
    zstat -L -H s $d 2>/dev/null && [[ -d $d && -z ${s[link]:-} ]] || return 1
    pdl+=($d); pd0[$d]="${s[device]} ${s[inode]}"; pt0[$d]=${s[ctime]}
  done
}
pdchk() {  # $1 = when: every directory pdrec recorded stat-ed again; refused where its device or inode differs, or where its change time and its parent's both moved (a rename moves both: the derivation's (a2))
  local d p w=()
  local -A s
  for d in $pdl; do
    if zstat -L -H s $d 2>/dev/null && [[ -d $d && -z ${s[link]:-} ]]; then pdn[$d]="${s[device]} ${s[inode]}"; pdt[$d]=${s[ctime]}
    else pdn[$d]=gone; pdt[$d]=gone; fi
  done
  for d in $pdl; do
    p=${d:h}
    if [[ ${pdn[$d]} != ${pd0[$d]} ]]; then w+=($d)
    elif [[ $d != / && ${pdt[$d]} != ${pt0[$d]} && ${pdt[$p]} != ${pt0[$p]} ]]; then w+=($d); fi
  done
  (( ${#w} == 0 )) && return 0
  for d in $w; do pname $d; print -r -- "now:   $REPLY: device and inode ${pdn[$d]}, change time ${pdt[$d]}, its parent's ${pdt[${d:h}]} (at the start ${pd0[$d]}, ${pt0[$d]} and ${pt0[${d:h}]})"; done | head -4
  print -r -- "FAIL: $1: a directory on a pinned file's path was replaced, or renamed and renamed back, since the start (its device or inode differs, or its change time and its parent's both moved: a rename moves both; the lines above; version 25, fix part, K37)"; exit 1
}
typeset -A pinp pinr pinst pinsh pinkd   # per name: the PATH answer and its resolved file; per file: its zstat record, sha256 and kind
pinf=()   # every file pinned: PINX and the resolved files of PINW
# version 22, fix part (the design check of part 1, B R22D-1 MEDIUM): A PINNED PROGRAM IS NO LAUNCHER, refused here, before any
# program runs: a #! script (it runs its interpreter, and a version manager's shim chooses the program it runs from files of
# the current directory and its parents), and a Mach-O executable whose bytes name /usr/lib/libxcselect.dylib, xcrun's library:
# the OS's developer-tool shims (/usr/bin/git, /usr/bin/python3, /usr/bin/make: one file of 78 names) run the program that the
# per-user temporary directory's xcrun_db names, a file no line here prints [M: ~/.cache/lp-ai0c/v22/fix/STATE.txt; the
# design check's ~/.cache/lp-ai0c/v22/dcheck/build/rows/xshim2/: ALL OK EXCEPT on 0424fd23 with git=/usr/bin/git]. zsh reads
# the file's bytes itself (zsh/mapfile, loaded above from module_path)
pinone() {  # $1 = a file's absolute path, links resolved: its record, sha256 and kind, or FAIL
  local f=$1 k m
  lkctl "a pinned program's resolved file (a link's target)" "$f"   # version 23, rule 1: before its pin line prints it
  [[ $f == /* && -f $f ]] || { print -r -- "FAIL: $f is not a file's absolute path"; exit 1; }
  (( ${pinf[(Ie)$f]} )) && return 0
  pstat $f || { print -r -- "FAIL: zstat could not read $f"; exit 1; }; pinst[$f]=$REPLY
  pdrec $f || { print -r -- "FAIL: a directory on the path of $f cannot be read, is no directory or is a symbolic link: its binding cannot be recorded (version 25, fix part, K37)"; exit 1; }
  psha $f || { print -r -- "FAIL: /sbin/sha256 could not hash $f"; exit 1; }; pinsh[$f]=$REPLY
  pmacho $f ${${(s: :)pinst[$f]}[7]}; m=$?; k=$REPLY
  (( m == 2 )) && { print -r -- "FAIL: $f is a #! script, a launcher: it runs its interpreter and runs programs by name from its own text (a version manager's shim chooses its program from files of the current directory and its parents), which no pin line prints; every pinned program must be a Mach-O executable"; exit 1; }
  (( m == 0 )) || { print -r -- "FAIL: $f does not parse as a Mach-O executable ($k): zsh and perl run with /bin/sh, a program no line here prints, a file the kernel refuses with ENOEXEC, one that holds neither a Mach-O header of filetype MH_EXECUTE nor a #! line, four magic bytes and then text among them (version 24, rule 2)"; exit 1; }
  [[ ${mapfile[$f]} == *"/usr/lib/libxcselect.dylib"* ]] && { print -r -- "FAIL: $f is a launcher: its bytes name /usr/lib/libxcselect.dylib, xcrun's library, so it runs the program xcrun's cache (the per-user temporary directory's xcrun_db) or its developer directory names, which no pin line prints (Apple's /usr/bin/git and /usr/bin/python3 are such shims): put an installation's own program first on PATH"; exit 1; }
  # version 23 (review 22, R22T-4 LOW): a Python framework stub is a launcher too, a Mach-O file that runs the Python.app it names
  # (its bytes hold __PYVENV_LAUNCHER__ and Python.app/Contents/MacOS/Python: the python.org and Homebrew framework builds' bin/
  # python3; conda's python3.13 holds the first only, and is the interpreter itself [M: ~/.cache/lp-ai0c/v23/build/STATE.txt])
  [[ ${mapfile[$f]} == *__PYVENV_LAUNCHER__* && ${mapfile[$f]} == *Python.app/Contents/MacOS/Python* ]] && { print -r -- "FAIL: $f is a launcher: a Python framework stub (its bytes name __PYVENV_LAUNCHER__ and Python.app/Contents/MacOS/Python), which runs the interpreter inside Python.app, a file no pin line prints: put the interpreter itself first on PATH"; exit 1; }
  # version 23 (rule 2; VCSDP-1): no pinned file is setuid or setgid (mode 04000 or 02000): a Seatbelt sandbox denies the exec of
  # such a file (forbidden-exec-sugid), and a failed exec must find no other program (PATH is one empty directory after the pin lines)
  m=${${(s: :)pinst[$f]}[3]}
  [[ ${m[-4]} == [2-7] ]] && { print -r -- "FAIL: $f is setuid or setgid (mode $m): a sandbox around the build denies its exec, and no pinned program may be one whose exec the OS refuses by default"; exit 1; }
  pinkd[$f]="its header parsed as a Mach-O executable: $k; no #! line, no xcrun library and no Python framework stub among its bytes (K26's three launcher marks)"
  pinf+=($f)
}
# version 25, fix part (K37): /sbin/sha256's own path recorded first, before it hashes anything
pdrec /sbin/sha256 || { print -r -- "FAIL: a directory on the path of /sbin/sha256 cannot be read, is no directory or is a symbolic link: its binding cannot be recorded (version 25, fix part, K37)"; exit 1; }
for x in $PINX; do pinone $x; done
for w in $PINW; do
  pfind $w || { print -r -- "FAIL: PATH finds no $w (a fresh search of its elements)"; exit 1; }
  pinp[$w]=$REPLY
  [[ $(whence -p -- $w) == ${pinp[$w]} ]] || { print -r -- "FAIL: zsh's search (whence -p) finds $(whence -p -- $w) for $w, a fresh search of PATH ${pinp[$w]}"; exit 1; }
  pinr[$w]=${pinp[$w]:A}
  pinone ${pinr[$w]}
done
# the installation's directory, where a program locates files from the directory it is run from (the header): coqc's and
# coqchk's the switch's bin/, by device and inode; python3's the bin/ under the prefix its own bytes hold (checked below, by
# the pinned perl, before any python3 runs)
pstat $HOME/.opam/l0-testing/bin || { print -r -- "FAIL: the switch's bin/ cannot be read"; exit 1; }
x=(${=REPLY}); swd="${x[1]} ${x[2]}"
for w in "coqc" "coqchk"; do
  [[ ${pinp[$w]} == $HOME/.opam/l0-testing/bin/$w ]] || { print -r -- "FAIL: PATH's $w is ${pinp[$w]}, not the opam switch's $HOME/.opam/l0-testing/bin/$w"; exit 1; }
  pstat ${pinr[$w]:h} && x=(${=REPLY}) && [[ "${x[1]} ${x[2]}" == $swd ]] \
    || { print -r -- "FAIL: $w's file ${pinr[$w]} is not in the switch's bin/ (by device and inode): coqc and coqchk locate their library and coq_environment.txt from the directory they are run from"; exit 1; }
done
pinline() {  # $1 = a pinned file: its record, as the pin lines print it
  local s=(${=pinst[$1]})
  REPLY="device ${s[1]}, inode ${s[2]}, links ${s[4]}, mode ${s[3]}, size ${s[7]}, sha256 ${pinsh[$1]}; ${pinkd[$1]}"
}
for x in $PINX; do pinline $x; print -r -- "pin: $x, run by its absolute path ($REPLY)"; done
for w in $PINW; do pinline ${pinr[$w]}; print -r -- "pin: $w ${pinp[$w]} -> ${pinr[$w]} ($REPLY)"; done
# VERSION 23, RULE 2 (brief §0.2, option (A); review 22's verification, VCSDP-1 LOW, and R22T-1, R22C-2, R22T-2, R22VT-1 LOW): NO
# PROGRAM RUNS BY A PATH SEARCH, NOT EVEN AFTER A FAILED EXEC, AND NO CHILD FINDS A PROGRAM BY NAME. zsh runs the next PATH match
# when the exec of a hashed file FAILS, not only when the file is gone (under a Seatbelt sandbox the exec of the setuid /bin/ps is
# denied, and a ps placed later on PATH ran unprinted, ALL OK: ~/.cache/lp-ai0c/v23/build/plants/psfb/build324.out; and a child's
# lookup by name, coqc's micromega's test for csdp, found an adversary's csdp along PATH: plants/xsos/build324.out). So, right after
# the pin lines, PATH becomes ONE EMPTY DIRECTORY, /private/var/empty, the OS's (root's, mode 0755, no entry: the build checks it
# here and at every re-check; the brief's directory in $tmpd would need mktemp and mkdir to run first, by a PATH search), zsh's
# command table is pinned after it (assigning PATH empties the table [M]), and every child inherits it: a failed exec of a pinned
# file finds no other program and the command fails [M: ~/.cache/lp-ai0c/v23/build/exp/fallback/results.txt, option A], and a
# child's lookup by name finds nothing (coqc's micromega spawns no csdpcert [M: exp/micro/results.txt]; the sandbox census:
# ~/.cache/lp-ai0c/v23/build/census/). The start's PATH stays the pin lines' (opath): the re-checks search and list it again
pev() {  # REPLY = /private/var/empty's lstat record, or 1 if it is not one empty directory of root's that this user cannot write
  local -A s; local e
  zstat -o -L -H s /private/var/empty 2>/dev/null || return 1
  e=(/private/var/empty/*(DN))
  [[ -d /private/var/empty && ! -L /private/var/empty && ! -w /private/var/empty && ${s[uid]} == 0 && ${#e} == 0 ]] || return 1
  REPLY="device ${s[device]}, inode ${s[inode]}, mode ${s[mode]}, owner ${s[uid]}, modified ${s[mtime]}, changed ${s[ctime]}, no entry"
}
pev || { print -r -- "FAIL: /private/var/empty is not one empty directory of root's that this user cannot write (a directory, not a link, owner 0, no entry): PATH cannot become an empty directory (version 23, rule 2)"; exit 1; }
pev0=$REPLY
PATH=/private/var/empty
pinh=(); for w in $PINW; do pinh+=("$w=${pinr[$w]}"); done
hash -- "${pinh[@]}"
# version 22, fix part (B R22D-2): PATH and path read-only from here, so no later assignment changes them, whatever builds its
# name (set -A $p, typeset -g ${x[1]}=, an arithmetic value 'PATH=0': each refused at run time [M: ~/.cache/lp-ai0c/v22/fix/
# exp/arith/]); the token check refuses each first
typeset -r PATH path
GITX=${pinr[git]} PYX=${pinr[python3]}
# the start's listing of every PATH directory, by zsh (globbing and zstat -L): each element's own lstat (and its resolved
# directory's, where the element holds a link), each entry's name, lstat and a link's target, or "absent" (version 24, rule 3:
# the fields compared are derived below, and an entry's whole lstat is kept only where it bears a pinned name); version 23 (rule 2;
# review 22, R22T-1 LOW): and the entries named csdp, compared without case (APFS ignores case, coqc's test does not): micromega
# runs csdpcert, and csdpcert csdp, only where a search of PATH finds csdp (coq_micromega.ml l.2207), refused here, at the tool
# lines and at the end (a belt: no child sees the start's PATH, rule 2)
# VERSION 24, RULE 3 (brief section 0.3; review 23, R23C-3 LOW; the evidence's two MACHINE WRONG rows): A CHECK FAILS ONLY ON A
# CHANGE THAT WHAT IT PROTECTS DEPENDS ON. The listing above this version held every entry's whole lstat, times included. On
# this machine a PATH directory lies under Dropbox, and after a wake the change time of its .gitignore moved, or the
# modification and change times of its .git directory, nothing else [R: the four failing logs' now: and start: lines,
# ~/.cache/lp-ai0c/v23/evidence/summary/wrong/pathchange.txt]; each move failed a build whose every stage had passed (reproduced
# on fd886443 with a private PATH directory: ~/.cache/lp-ai0c/v24/build/repro/c3/build.fd88.out). A refusal of a tree that is
# right is a wrong answer too. THE DERIVATION: what the re-check protects, and the fields each part needs.
#   (a) THE FILES RUN. Every program runs by its resolved file's absolute path (zsh's table, GITX, PYX, mutants.sh's table), so
#       what runs depends on that file and on nothing a PATH directory lists: its zstat record (device, inode, mode, link
#       count, owner, group, size, modification and change times) and its sha256, compared by pinchk's loop over the pinned
#       files, not by the listing. A file written in place and restored, or renamed away and back, between two hashes has a
#       later change time, which utimes cannot set back [M: ~/.cache/lp-ai0c/v24/build/exp/r3/results.txt]. AND ON EVERY
#       DIRECTORY ON THAT PATH (version 25, fix part: versions 24 and 25 said "on that file" alone, the design check's B
#       R25D-1 MEDIUM), which the kernel resolves again at each exec: (a2).
#   (a2) VERSION 25, FIX PART (the design check of parts 1 and 2, B R25D-1 MEDIUM): A DIRECTORY ON A PINNED FILE'S PATH. A
#       link perl -> X/tgt/perl in a PATH directory, X named by no lookup path, and X/tgt swapped with X/evil by one rename
#       after the tool lines and swapped back: the printed path X/tgt/perl ran X/evil/perl's program 29 times, the tie among
#       them, while X/tgt/perl's whole record, its sha256 and every listed field kept their values, ALL OK
#       (~/.cache/lp-ai0c/v25/dcheck/build/logs/b2.out). What runs from the path depends on the binding of each directory on
#       it in its parent. A rename moves the change time of the directory renamed (its mtime stays) and of the directory it
#       leaves or enters (both its times); a swap by renamex_np's RENAME_SWAP moves the swapped directories' change times and
#       their parent's; utimes sets no change time [M: ~/.cache/lp-ai0c/v25/fix/exp/renamectime/results.txt]. A directory
#       can leave its name only by a rename (it is not empty: it holds the path's next directory or the file, so neither
#       rmdir nor a rename over it applies, and a directory has no second hard link here). So a directory on the path
#       renamed or swapped away and back between two instants has, at the second, a later change time, AND SO HAS ITS
#       PARENT. K37 compares exactly that: pdrec records, at the pin stage and before the file is hashed, every directory
#       on each pinned file's path from / down (its device, inode and change time), and pdchk, at the tool lines and at the
#       end, refuses a directory whose device or inode differs, or whose change time moved TOGETHER WITH ITS PARENT'S. Each
#       one's own change time alone is NOT COMPARED: it moves whenever an entry is made in the directory (the home
#       directory, which is on coqc's and python3's paths here, gains files from other programs), and refusing that would
#       refuse builds that are right (rule 3); the parent's alone neither: a sibling's change. LIMITS: zstat's resolution is
#       the second ((d)'s limit: a rename made in the same second as the directory's last change before the record is not
#       seen); a volume mounted over a directory on the path changes what the path names and moves no change time (TRUSTED:
#       the OS's file system; the TRUSTED paragraph).
#   (b) THE PIN LINES' ANSWERS. A pin line says "name, PATH's answer -> the resolved file", and the lines after each re-check
#       say every name still resolves so: the first PATH directory holding a regular executable file of that name, then the
#       links from it to the file. That depends on (b1) THE ENTRY OF THAT NAME IN EACH PATH DIRECTORY, looked up by the file
#       system itself (a name that differs in case on a case-folding volume is the same entry): its whole lstat and a link's
#       text, the L lines (a chmod that makes an earlier one executable, or the answer not; a file put under a pinned name
#       and taken away again: its change time); and on (b2) EVERY SYMBOLIC LINK MET IN RESOLVING THE ANSWER, component by
#       component as the kernel does, to the resolved file: its whole lstat and its text, the C lines (the walk must end at
#       the file the pin line prints). pinchk also runs the search again (pfind, :A, whence -p, zsh's table).
#       (b3) VERSION 25 (section 1.3; review 24, R24T-4 LOW): A LINK ENTRY WHOSE TARGET LIES OUTSIDE PATH. An earlier PATH
#       directory's entry perl -> a file in a directory no lookup path names, absent at the start: pfind passes it (no regular
#       executable file there), and when the target appears, the fresh search's answer becomes that entry, while every listed
#       field keeps its value (the entry's lstat and link text are the L line's, unchanged; the target's directory is listed
#       nowhere) [M: on f78e62c3's own pfind, pchain and psnap, the listing's sha256 the same before, with and after the target,
#       ~/.cache/lp-ai0c/v25/build/rows/F/r24t4/result.txt]. What protects the pin line's answer there is not the listing: it is
#       pinchk's FRESH SEARCH (pfind, then :A, compared with the start's answer and resolved file) at the tool lines and at the
#       end; between those instants nothing resolves a name by the start's PATH (PATH is one empty directory, K28, and opath is
#       read by pfind and psnap alone), so no program runs from the new answer [M: the target made between the pin lines and
#       the tool lines, refused at the tool lines: ~/.cache/lp-ai0c/v25/build/rows/link/build.out].
#   (c) WHICH NAMES A PATH DIRECTORY HOLDS. No entry named csdp, without case, and (version 25) none found by a lookup of that
#       name (K30's belt; a lookup is the file system's own answer, which no listing field holds); and, where the directory of a
#       pinned program's resolved file is itself a PATH directory (the switch's bin/ and python3's bin/ are, on this
#       machine), the files that program would locate beside itself and that were absent at the start (coq_environment.txt:
#       K06; pyvenv.cfg: K24). These depend on every entry's NAME, compared with its TYPE and a link's TEXT, the E lines (an
#       entry added, removed, renamed, replaced by one of another type, a link re-pointed).
#   (d) BETWEEN TWO LISTINGS. (b) and (c) are read at three instants; that no entry was added and removed, or renamed and
#       renamed back, in between depends on THE DIRECTORY'S OWN CHANGE TIME: adding, removing, renaming, replacing or
#       re-pointing an entry moves it; a write into an entry, an entry's own times or mode, and a change inside a
#       sub-directory do not; utimes cannot set it back [M: exp/r3/results.txt] (to the second, zstat's resolution: a change
#       made in the same second as the directory's last change before a listing is not seen). So each PATH element's own
#       device, inode, change time and link text, and its resolved directory's where the element holds a link (the D and
#       R lines).
#   NOT COMPARED, since nothing above depends on it: the device, inode, permission bits, link count, size and times of an
#   entry that bears no pinned name and lies on no pinned name's chain (the Dropbox event; the row c3 ends ALL OK,
#   ~/.cache/lp-ai0c/v24/build/rows/c3/), and a PATH directory's own mode and modification time (its change time moves whenever
#   they do). Such an entry's BYTES were never compared (the listing held its size and times): where it is a file of an
#   installation (the switch's bin/ holds the OCaml tools and csdpcert beside coqc), it is that installation's, TRUSTED like
#   the files under its lib/, which no listing ever held; no program here runs one by name (PATH is one empty directory). A
#   directory ABOVE a resolved file is K37's ((a2); version 24 and part 1 of version 25 said here that the TRUSTED paragraph
#   covered it, which it did not: the design check's B R25D-1 MEDIUM). A directory ABOVE a PATH element is listed neither now
#   nor before: what depends on it is the answer of a search of the start's PATH, made afresh at the tool lines and at the end
#   (pinchk's pfind), and between those instants nothing resolves a name by the start's PATH (K28); where a PATH element is
#   also the directory of a resolved file (the switch's bin/, python3's bin/), the directories above it are on that file's
#   path, K37's.
pchain() {  # $1 = an absolute path: REPLY = one line per symbolic link met in resolving it, component by component as the kernel
  # does ("C <the link> <its lstat> <its text>"), pres = the path it resolves to; 1 if a component cannot be read or 40 links are passed
  local todo cur= c nx k=0 t out=()
  local -A s
  todo=(${(s:/:)1})
  while (( ${#todo} )); do
    c=${todo[1]}; todo=("${(@)todo[2,-1]}")
    [[ $c == . ]] && continue
    if [[ $c == .. ]]; then cur=${cur%/*}; continue; fi
    nx=$cur/$c
    zstat -L -H s $nx 2>/dev/null || return 1
    t=${s[link]:-}
    if [[ -n $t ]]; then
      (( k += 1 )); (( k <= 40 )) || return 1
      out+=("C $nx ${s[device]} ${s[inode]} ${s[mode]} ${s[nlink]} ${s[uid]} ${s[gid]} ${s[size]} ${s[mtime]} ${s[ctime]} $t")
      [[ $t == /* ]] && cur=
      todo=(${(s:/:)t} "${(@)todo}")
    else cur=$nx; fi
  done
  pres=${cur:-/}; REPLY=${(F)out}
}
psnap() {  # REPLY = the listing, one line per element (D, R), per entry (E), per entry of a pinned name (L) and per link on a pinned name's chain (C); pcsdp = every csdp found (version 25: by a lookup of that name in each directory, and by a listed name compared without ASCII case)
  local d e w m t l=() c=()
  local -A s
  pcsdp=()
  for d in ${(u)opath}; do
    if [[ -d $d ]]; then
      zstat -L -H s $d 2>/dev/null || { REPLY=; return 1; }
      l+=("D $d ${s[device]} ${s[inode]} ${s[ctime]} ${s[link]:-}")
      [[ ${d:A} == $d ]] || { zstat -H s $d 2>/dev/null && l+=("R $d ${s[device]} ${s[inode]} ${s[ctime]}"); }
      for e in $d/*(DN); do
        zstat -L -H s $e 2>/dev/null || { l+=("E $d ${e:t} unreadable"); continue; }
        m=${s[mode]}; (( t = m / 4096 ))
        l+=("E $d ${e:t} $t ${s[link]:-}")
        [[ ${e:t:l} == csdp ]] && pcsdp+=($e)
      done
      # version 25 (section 1.2; review 24, R24T-3 LOW): a listing misses a csdp that a search finds: a directory this user may
      # search and not read (mode 0311) lists no entry to the glob above, and APFS's lookup folds a name zsh's :l does not
      # (U+017F, the long s, to s: an entry "c<U+017F>dp" is found by a lookup of csdp [M: ~/.cache/lp-ai0c/review24/trust/r3/;
      # ~/.cache/lp-ai0c/v25/build/rows/csdp/]). So csdp is also LOOKED UP in each directory by its name, as coqc's micromega
      # searches for it: the file system answers, folding case and Unicode normalization as it folds them for any program
      [[ -e $d/csdp || -L $d/csdp ]] && pcsdp+=($d/csdp)
      for w in $PINW; do
        zstat -L -H s $d/$w 2>/dev/null && l+=("L $d $w ${s[device]} ${s[inode]} ${s[mode]} ${s[nlink]} ${s[uid]} ${s[gid]} ${s[size]} ${s[mtime]} ${s[ctime]} ${s[link]:-}")
      done
    else l+=("D $d absent"); fi
  done
  for w in $PINW; do
    pchain ${pinp[$w]} && [[ $pres == ${pinr[$w]} ]] || { REPLY=; return 1; }
    [[ -n $REPLY ]] && c+=(${(f)REPLY})
  done
  l+=(${(u)c})
  REPLY=${(F)l}
}
psnap || { print -r -- "FAIL: a PATH directory could not be listed, or the links from a pinned name's PATH answer do not lead to the file its pin line prints"; exit 1; }
(( ${#pcsdp} == 0 )) || { print -r -- "FAIL: the start's PATH holds an entry named csdp (${#pcsdp} found, by a lookup of the name csdp in each directory, which the file system answers folding case and normalization as it does for coqc's own search, and by a listed name compared without ASCII case; version 25): coqc's micromega runs csdpcert, and csdpcert csdp, wherever a search of PATH finds one, a program no line prints (review 22, R22T-1; version 23, rule 2)"; exit 1; }
snap0=$REPLY; snapl=(${(f)snap0})
snaps=$(print -rn -- $snap0 | /sbin/sha256 -q)
print -r -- "pin: every PATH directory listed by zsh (${#${(@M)snapl:#D *}} elements, ${#${(@M)snapl:#D * absent}} of them absent, each its device, inode, change time and link text; ${#${(@M)snapl:#E *}} entries, each its name, type and a link's text; ${#${(@M)snapl:#L *}} entries bearing a pinned name and ${#${(@M)snapl:#C *}} links on the pinned names' chains, each its whole lstat: version 24, rule 3): sha256 $snaps over the listing, compared at the tool lines and at the end; no csdp, by a lookup of that name in each directory (the file system folding case and normalization as for coqc's own search: a directory that may be searched and not listed included) and by a listed name compared without ASCII case (version 25); zsh's command table pinned: hash -- ${#pinh} names, each its resolved file (above)"
print -r -- "pin: every directory on a pinned file's path, from / down (${#pdl} directories, on the paths of ${#pinf} pinned files), each its device, inode and change time (version 25, fix part, K37): compared at the tool lines and at the end, where a directory must have its start's device and inode and must not have its change time moved together with its parent's (a rename moves both)"
print -r -- "pin: PATH is now one empty directory, /private/var/empty ($pev0), for this build and every program it runs: a command runs only by the file zsh's table pins (a failed exec finds no other), and a child's lookup by name finds nothing (version 23, rule 2)"
# VERSION 23, RULE 1: THE ESCAPE FILTER. Version 23 printed every line from here to the end through the pinned perl, which wrote
# every byte outside printable ASCII (0x20-0x7e) but the new-line, and the backslash of a "\x", as \xHH; the env, lookup and pin
# lines above it were printed before it, with echo (review 24, R24T-1 MEDIUM: echo decoded the escapes a printed value held).
# Version 25 (rule 1) prints every line of stage 2 through ONE filter, with the same rendering, run by the top-level zsh itself:
# its derivation is at the group's start, above (the line after the re-execution); the group holds the whole of stage 2
pinchk() {  # $1 = when: every name resolved again, every pinned file stat-ed and hashed again, every PATH directory listed again
  local w f d
  # version 23 (rule 2): PATH is still the one empty directory, which still has its start's record and no entry
  [[ $PATH == /private/var/empty ]] && pev && [[ $REPLY == $pev0 ]] \
    || { print -r -- "FAIL: $1: PATH is no longer the one empty directory /private/var/empty with its start's record ($pev0): a name could be found along it"; exit 1; }
  for w in $PINW; do
    pfind $w && [[ $REPLY == ${pinp[$w]} && ${REPLY:A} == ${pinr[$w]} ]] \
      || { print -r -- "FAIL: $1: a fresh search of the start's PATH now finds ${REPLY:-no file} for $w, not ${pinp[$w]} (${pinr[$w]}), the file printed at the start"; exit 1; }
    [[ $(whence -p -- $w) == ${pinr[$w]} && ${commands[$w]:-} == ${pinr[$w]} ]] \
      || { print -r -- "FAIL: $1: zsh's table now runs $(whence -p -- $w) for $w, not ${pinr[$w]}, the file pinned at the start"; exit 1; }
  done
  for f in $pinf; do
    pstat $f && [[ $REPLY == ${pinst[$f]} ]] || { print -r -- "FAIL: $1: the pinned file $f changed or is gone (zstat ${REPLY:-none}; at the start ${pinst[$f]})"; exit 1; }
    psha $f && [[ $REPLY == ${pinsh[$f]} ]] || { print -r -- "FAIL: $1: the pinned file $f's sha256 is ${REPLY:-none}, not ${pinsh[$f]}, printed at the start"; exit 1; }
  done
  pdchk $1
  psnap && [[ $REPLY == $snap0 ]] || {
    d=(${(f)REPLY}); for f in ${d:|snapl}; do pname $f; print -r -- "now:   $REPLY"; done | head -4; for f in ${snapl:|d}; do pname $f; print -r -- "start: $REPLY"; done | head -4
    print -r -- "FAIL: $1: a PATH directory changed since the start (an entry added, removed, renamed, replaced or re-pointed, the directory itself, an entry bearing a pinned name, or a link on a pinned name's chain: the lines above; version 24, rule 3: an entry's own times, size or mode, where it bears no pinned name, are not compared)"; exit 1; }
  (( ${#pcsdp} == 0 )) || { print -r -- "FAIL: $1: the start's PATH holds an entry named csdp (by a lookup of that name or a listed name compared without ASCII case; versions 23 and 25)"; exit 1; }
}
# Version 21, fix part (the design check's R21D-1 MEDIUM) and version 22 (rule 1): python3 READS FILES RELATIVE TO THE PATH IT
# IS RUN BY. It is run by its resolved file's path (above), so a symbolic link from another directory locates nothing there;
# a hard link or a copy in another directory is refused here, before any python3 runs, because the prefix it would compute
# from the directory it is run from (the directory above its bin/) is not the one its own bytes hold; and no pyvenv.cfg may
# be in that directory or its parent (a virtual environment: its home moves the standard library and its site-packages' .pth
# files run as code [M: ~/.cache/lp-ai0c/v21/dcheck/build/: the design check's pyvenv plant]). Every python3 runs with -I -S:
# no site, so no .pth file of the installation's site-packages runs either (R21D-2). perl is not relocatable
# ($Config{userelocatableinc} unset, checked below), git's exec-path is compiled in (Homebrew's git; a launcher is refused at
# the pin lines: K26), and coqc's coq_environment.txt is refused beside it (K06)
pyp=${PYX:h:h}
perl -e 'open my $h, "<:raw", $ARGV[0] or exit 2; local $/; my $b = <$h>; close $h; exit(index($b, "\0" . $ARGV[1] . "\0") >= 0 ? 0 : 1)' -- $PYX $pyp \
  || { print -r -- "FAIL: python3, run as $PYX, would take $pyp as its prefix (the directory above its bin/), which its own bytes do not hold as the prefix its installation compiled in: a hard link or a copy of an installation's python3 in another directory (review 21's pyhard), refused before any python3 runs"; exit 1; }
for f in ${PYX:h}/pyvenv.cfg ${pyp}/pyvenv.cfg; do
  [[ -e $f || -L $f ]] && { print -r -- "FAIL: $f exists: python3 ($PYX) would run as a virtual environment (its home moves the standard library; its site-packages' .pth files run as code)"; exit 1; }
done
# Version 20, fix part (R20D-5) and version 22 (review 21, R21T-3 LOW): perl's and python3's OWN REPORTS of the file they run
# from must be the pinned file (the same device and inode): a BELT against a wrapper that execs the real program, which
# reports the real one's path. A program that answers the check itself passes it (review 21's machowrap, a Mach-O perl that
# returned 0 for any program holding stat of its own path); the defence against it is the pinned path and sha256 printed
# above, which the reader compares with their installation (the threat model), and the line below prints the report as
# "(its own report)"
perl -e 'my @a = stat $^X; my @b = stat $ARGV[0]; exit((@a && @b && $a[0] == $b[0] && $a[1] == $b[1]) ? 0 : 1)' -- ${pinr[perl]} \
  || { print -r -- "FAIL: perl's own report of the file it runs from, $(perl -e 'print $^X'), is not the pinned file ${pinr[perl]} (a belt: a wrapper that runs another perl)"; exit 1; }
python3 -I -S -c 'import os, sys; a = os.stat(sys.executable); b = os.stat(sys.argv[1]); sys.exit(0 if (a.st_dev, a.st_ino) == (b.st_dev, b.st_ino) else 1)' $PYX \
  || { print -r -- "FAIL: python3's own report of the file it runs from, $(python3 -I -S -c 'import sys; print(sys.executable)'), is not the pinned file $PYX (a belt: a wrapper that runs another python3)"; exit 1; }
python3 -I -S -c 'import os, sys; r = os.path.realpath; p = r(sys.argv[1]); sys.exit(0 if all(r(x) == p for x in (sys.prefix, sys.base_prefix, sys.exec_prefix, sys.base_exec_prefix)) and all(r(e) == p or r(e).startswith(p + "/") for e in sys.path) else 1)' $pyp \
  || { print -r -- "FAIL: python3's prefixes or sys.path are not its installation's, $pyp ($(python3 -I -S -c 'import sys; print(sys.prefix, sys.base_prefix, sys.path)'))"; exit 1; }
# version 21 (brief §0.1): perl's @INC (use and require: strict, warnings, Digest::SHA, Fcntl, Time::HiRes, Config, before
# the first of them loads), python3 -I -S's sys.path (import; -I: no script directory, no working directory, no user site,
# no PYTHON* variable; -S: no site) and git's exec-path (the directory of its helper programs) are lookup paths: each
# element must be an absolute path (in @INC, no code reference either), and each is printed (PERL5LIB, PERLLIB, PERL5OPT,
# PYTHONPATH and GIT_EXEC_PATH never reach them: env -i). They are SEARCH PATHS: the log prints them, not the module
# files loaded from them (the installation's, TRUSTED: the design check's R21D-2)
pinc=$(perl -e 'my @b = grep { ref $_ || !m{\A/} } @INC; print join(" ", map { ref $_ ? "(a code reference)" : "$_" } @INC); exit(@b ? 1 : 0)') \
  || { print -r -- "FAIL: perl's @INC holds an element that is not an absolute path ($pinc): every element of a lookup path must begin with /"; exit 1; }
perl -MConfig -e 'exit($Config{userelocatableinc} ? 1 : 0)' \
  || { print -r -- "FAIL: perl is built relocatable (userelocatableinc): its @INC depends on the path it is invoked by"; exit 1; }
ysp=$(python3 -I -S -c 'import sys; print(" ".join(sys.path)); sys.exit(1 if [p for p in sys.path if not p.startswith("/")] else 0)') \
  || { print -r -- "FAIL: python3 -I -S's sys.path holds an element that is not an absolute path ($ysp): every element of a lookup path must begin with /"; exit 1; }
gxp=$(gq --exec-path) && lkabs "git's exec-path" "$gxp" || { print -r -- "FAIL: git --exec-path"; exit 1; }
# version 23 (rule 2; VCSDP-1): ps is not run (above), and a program the trusted line runs must print its line: under (A) a failed exec
# finds no other program, so an empty answer is a refusal, not a "?" (a sandbox that denies uname's exec: the row psfbx)
osn=$(uname -srm 2>/dev/null) && [[ -n $osn ]] || { print -r -- "FAIL: uname -srm printed nothing (its exec failed, or it did): the trusted line names the OS"; exit 1; }
# version 25, fix part (the design check of parts 1 and 2, B R25D-4 LOW): version 24 named the file system by awk's first and sixth
# blank-separated fields of df -P's line, which cut a mount point at its first blank and shift where a file system's name holds
# one [M: ~/.cache/lp-ai0c/v25/dcheck/build/micro/]; now statfs(2)'s own f_mntfromname, f_mntonname and f_fstypename, read by the
# pinned python3 through ctypes (the struct is sys/mount.h's __DARWIN_STRUCT_STATFS64, the layout of statfs on arm64 and of
# statfs$INODE64 on x86_64 [R: the SDK's sys/mount.h l.105-123]), each a C string, and a report that is empty or holds a byte
# outside printable ASCII refused as the other trusted reports are; df is no longer run or pinned
fsn=$(python3 -I -S -c 'import ctypes, sys
class S(ctypes.Structure):
    _fields_ = [("bsize", ctypes.c_uint32), ("iosize", ctypes.c_int32), ("blocks", ctypes.c_uint64), ("bfree", ctypes.c_uint64), ("bavail", ctypes.c_uint64), ("files", ctypes.c_uint64), ("ffree", ctypes.c_uint64), ("fsid", ctypes.c_int32 * 2), ("owner", ctypes.c_uint32), ("type", ctypes.c_uint32), ("flags", ctypes.c_uint32), ("fssubtype", ctypes.c_uint32), ("fstypename", ctypes.c_char * 16), ("mntonname", ctypes.c_char * 1024), ("mntfromname", ctypes.c_char * 1024), ("flags_ext", ctypes.c_uint32), ("reserved", ctypes.c_uint32 * 7)]
lib = ctypes.CDLL(None, use_errno=True)
try: f = lib["statfs$INODE64"]
except AttributeError: f = lib["statfs"]
s = S()
if f(b".", ctypes.byref(s)) != 0: sys.exit(2)
sys.stdout.buffer.write(s.mntfromname + b" on " + s.mntonname + b" (" + s.fstypename + b")")' 2>/dev/null) && [[ -n $fsn && $fsn != *[^\ -~]* ]] || { print -r -- "FAIL: python3's statfs(2) report of the build directory's file system is empty or holds a byte outside printable ASCII (its exec failed, or the call did, or it printed more than one line): not printed (version 25, fix part)"; exit 1; }
if [[ -e /etc/zshenv || -L /etc/zshenv ]]; then psha /etc/zshenv; ze="sha256 $REPLY"; else ze=absent; fi
print -r -- "trusted: zsh $ZSH_VERSION, /bin/zsh (pinned above; the re-exec runs it by its absolute path), started with -f, zsh's loaded modules ${(j: :)${(@ok)modules[(R)loaded]}}; /etc/zshenv $ze; /usr/bin/env (pinned above); the OS $osn, whose /sbin/sha256 (pinned above) hashes every pinned file, the build directory's file system $fsn"
# version 23, fix part (the design check of part 1, B R23D-5 LOW: K28 said every program the trusted line runs must print its
# line, which the code checked for uname and df alone): perl's, python3's and git's reports too must be non-empty and printable
# ASCII (one line: a new-line in a report would make a second line of the log), else a refusal that prints none of it
tpl=$(perl -MDigest::SHA -e 'printf "%vd, the file it runs from %s (its own report), Digest::SHA %s (%s)", $^V, $^X, $Digest::SHA::VERSION, $INC{"Digest/SHA.pm"}' 2>/dev/null) && [[ -n $tpl && $tpl != *[^\ -~]* ]] || { print -r -- "FAIL: perl's report for the trusted line is empty or holds a byte outside printable ASCII (its exec failed, or it printed more than one line): not printed"; exit 1; }
tpy=$(python3 -I -S -c 'import sys; print(sys.version.split()[0] + ", the file it runs from " + sys.executable + " (its own report), its prefix " + sys.prefix)' 2>/dev/null) && [[ -n $tpy && $tpy != *[^\ -~]* ]] || { print -r -- "FAIL: python3's report for the trusted line is empty or holds a byte outside printable ASCII (its exec failed, or it printed more than one line): not printed"; exit 1; }
tgv=$(gq --version 2>/dev/null) && [[ -n $tgv && $tgv != *[^\ -~]* ]] || { print -r -- "FAIL: git --version printed nothing, or a byte outside printable ASCII (its exec failed, or it printed more than one line): not printed"; exit 1; }
print -r -- "trusted: perl ${pinr[perl]} (pinned above), $tpl, not relocatable"
print -r -- "trusted: python3 $PYX (pinned above), $tpy, the prefix its own bytes hold, no pyvenv.cfg"
gbo=(${(M)${(f)"$(gq version --build-options 2>&1)"}:#SHA-1: *})
print -r -- "trusted: git $GITX (pinned above), $tgv, ${gbo[1]:-no SHA-1 line in git version --build-options}"
[[ ${gbo[1]:-} == "SHA-1: SHA1_DC" ]] \
  || print -r -- "git: LIMIT: git's SHA-1 is not SHA1_DC (${gbo[1]:-none}), so the tie's git hash-object belt detects no collision attack; SHA-1 is TRUSTED (the threat model)"
print -r -- "lookup: perl's @INC ($pinc), python3 -I -S's sys.path ($ysp) and git's exec-path ($gxp): every element an absolute path (search paths: the modules loaded from them are the installation's, TRUSTED)"
# version 24 (rule 2; R23VT-3): what a program this build runs inherits besides the environment (the list above the pin stage):
# the pinned perl, run as a pipeline's first command like any command here (a command substitution would reset the ignored
# signals [M]), reports the descriptors it has open, the signals it finds ignored and blocked, its nice value and (version 25)
# its access groups (POSIX, of perl's installation, for the signal mask and the groups); a descriptor besides 0, 1 and 2 is refused: every one above 2 was closed above
inh=
perl -e 'use POSIX (); my $o = POSIX::SigSet->new; POSIX::sigprocmask(POSIX::SIG_BLOCK(), POSIX::SigSet->new, $o) or exit 3;
  my @b = grep { $o->ismember($_) } 1 .. 31; my @i = sort grep { defined $SIG{$_} && $SIG{$_} eq "IGNORE" } keys %SIG;
  opendir my $d, "/dev/fd" or exit 4; my $me = fileno($d) // -1; my @f = sort { $a <=> $b } grep { /\A[0-9]+\z/ && $_ != $me } readdir $d; closedir $d;
  print "descriptors @f; signals ignored: ", (@i ? "@i" : "none"), "; signals blocked: ", (@b ? "@b" : "none"), "; nice value ", getpriority(0, 0), "; access groups: gid ", POSIX::getgid(), ", effective gid ", POSIX::getegid(), ", supplementary ", join(" ", POSIX::getgroups()), "\n"' 2>/dev/null | IFS= read -r inh
[[ -n $inh && $inh != *[^\ -~]* ]] || { print -r -- "FAIL: perl's report of the process state a program here inherits is empty or holds a byte outside printable ASCII (its exec failed, or it printed more than one line): not printed"; exit 1; }
[[ $inh == "descriptors 0 1 2; "* ]] || { print -r -- "FAIL: a program this build runs has a descriptor open besides 0, 1 and 2 (perl's report: ${inh%%;*}): a descriptor the caller left open reached it, which the closing above was to prevent (version 24, rule 2)"; exit 1; }
print -r -- "trusted: the process state a caller hands down besides the environment (version 24, rule 2): the file-creation mask SET to 022 (the caller's was $um0); standard input SET to /dev/null and every descriptor above 2 closed (${#nfd} closed here), a program run here having $inh (perl's own report; perl ignores FPE itself); the resource limits, as zsh's ulimit -a prints them, not set: $lim; the working directory SET to the build directory; the controlling terminal, the session and the process group: TRUSTED, not checked; the interval timers (real, virtual, profiling) and the root directory: TRUSTED, not checked (version 25: zsh can neither read nor clear a timer, and one that fires ends the log with no verdict); the access groups: in perl's report above"
H2=../../h2/coq
FILES=(AI0c Proofs Holes Toy Split Sentinels LoopTable)
AUD=($FILES Check)   # the libraries coqchk and the audit cover: Check.v's bindings included
tmpd=$(mktemp -d) || exit 1
trap 'rm -rf $tmpd' EXIT
# version 21 (review 20, R20T-4 LOW): the build's temporary directory is mktemp -d's: on macOS a new directory in the
# per-user temporary directory, confstr(_CS_DARWIN_USER_TEMP_DIR), not TMPDIR (`env -i TMPDIR=<dir> mktemp -d` made it
# there [M: ~/.cache/lp-ai0c/v21/build/STATE.txt; again in version 22: ~/.cache/lp-ai0c/v22/build/STATE.txt]); version 20's
# header said TMPDIR held it "(printed)", and nothing printed it. It must be an absolute path to a directory of this user's
# that is not a link, and it is printed (so this line differs from run to run)
[[ $tmpd == /* && -d $tmpd && ! -L $tmpd && -O $tmpd ]] \
  || { print -r -- "FAIL: mktemp -d's directory $tmpd is not an absolute path to a directory of this user's (not a link)"; exit 1; }
# version 22 (brief §0 rule 2; review 21, R21T-4, R21T-5 LOW): THE TEMPORARY FILES. zsh writes each here-document (and
# here-string) to a file named by TMPPREFIX and reads it back; under env -i TMPPREFIX is /tmp/zsh [M: review 21's
# exp/tmpprefix; ~/.cache/lp-ai0c/v22/build/exp/zshhash/t2.zsh: a missing TMPPREFIX directory makes a here-document fail],
# so it is set inside the build's own directory before the first here-document (the token check refuses a here-document, a
# here-string or =( ) before this line). Children get TMPDIR, inside it too: OCaml's temporary files (Filename.temp_file),
# among them micromega's psatz's csdpcert's sos*.dat-s and param.csdp and the directory it runs csdp in, move there [M:
# ~/.cache/lp-ai0c/v22/build/exp/tmpdir/] (mktemp -d ignores TMPDIR [M: same]). The environment env -i keeps is unchanged;
# TMPDIR is the build's own, set here after the environment check.
TMPPREFIX=$tmpd/zsh
typeset -r TMPPREFIX
mkdir $tmpd/tmp || exit 1
export TMPDIR=$tmpd/tmp
print -r -- "tmp: the build's temporary directory is $tmpd (mktemp -d's, in the per-user temporary directory $(getconf DARWIN_USER_TEMP_DIR 2>/dev/null)); zsh's here-document files are its zsh* (TMPPREFIX), its children's TMPDIR its tmp/"
for w in $PINW; do print -r -- "$w ${pinr[$w]}"; done > $tmpd/pins.txt
# version 18 (R17T-1): the build's start, which every compiled .vo must postdate
: > $tmpd/start || exit 1
mkdir $tmpd/xdg || exit 1
export XDG_DATA_HOME=$tmpd/xdg XDG_DATA_DIRS=$tmpd/xdg XDG_CONFIG_HOME=$tmpd/xdg
# version 18 (review 17, R17C-3): every call is written out, so that the token check below reads each
# invocation literally (version 17 ran `$tool --version` and `$tool -where` for both tools)
whereok() {  # $1 = the tool, $2 = the first line of its --version, $3 = its -where, $4 = that call's rc
  print -r -- $2
  [[ $2 == *"version 8.18.0"* ]] || { print -r -- "FAIL: $1 8.18.0 required"; exit 1; }
  (( $4 == 0 )) || { cat $tmpd/where.err; print -r -- "FAIL: $1 -where"; exit 1; }
  [[ $3 == $HOME/.opam/l0-testing/lib/coq ]] \
    || { print -r -- "FAIL: $1 -where is $3, not the opam switch's $HOME/.opam/l0-testing/lib/coq"; exit 1; }
  [[ -s $tmpd/where.err ]] && { head -5 $tmpd/where.err; print -r -- "FAIL: $1 -where printed to stderr"; exit 1; }
  print -r -- "$1 -where $3"
}
ver=$(coqc -q --version | head -1); cw=$(coqc -q -where 2>$tmpd/where.err); whereok "coqc" "$ver" "$cw" $?
ver=$(coqchk --version | head -1); cw=$(coqchk -where 2>$tmpd/where.err); whereok "coqchk" "$ver" "$cw" $?
cw=$HOME/.opam/l0-testing/lib/coq   # what both printed
# Version 18 (review 17, R17T-2): coqc 8.18 reads COQLIB, COQCORELIB and COQPATH, where the environment
# does not set them, from a file coq_environment.txt beside its executable (the switch's
# lib/coq-core/boot/util.ml, getenv_from_file: Filename.dirname Sys.executable_name; boot/env.ml l.42,
# l.84; lib/envars.ml), so the unset above is the isolation only where no such file exists: review
# 17's envtxt (~/.cache/lp-ai0c/review17/trust/rc/envtxt/) loaded an unlisted library through COQPATH
# and moved the plugins directory through COQCORELIB. coqc reads the file beside the executable AS
# INVOKED, a symlink's own directory and not its target's [M: ~/.cache/lp-ai0c/v18/build/envtxt/]. So
# none may exist beside coqc or coqchk as PATH finds them (which must be the switch's bin/), nor, for
# good measure, with symlinks resolved; COQCORELIB, the plugins' directory that no other check sees,
# is printed as coqc -config reports it and must be the switch's lib/coq-core; and
# COQ_NATIVE_COMPILER_DEFAULT must be no, so that native_compute runs as vm_compute and no compile
# writes .coq-native files or runs ocamlfind. Exploiting the file needs write access to the switch's
# bin/, the trust coqc itself takes; the check makes it visible, not impossible.
for t in "coqc" "coqchk"; do
  ex=$(whence -p -- $t) || { print -r -- "FAIL: PATH finds no $t"; exit 1; }
  [[ $ex == $HOME/.opam/l0-testing/bin/$t ]] || { print -r -- "FAIL: PATH's $t is $ex, not the opam switch's $HOME/.opam/l0-testing/bin/$t"; exit 1; }
  for d in ${ex:h} ${ex:A:h}; do
    [[ -e $d/coq_environment.txt || -L $d/coq_environment.txt ]] \
      && { print -r -- "FAIL: $d/coq_environment.txt exists beside $t, which reads COQLIB, COQCORELIB and COQPATH from it"; exit 1; }
  done
done
cfg=$(coqc -q -config 2>&1) || { print -r -- "$cfg" | tail -3; print -r -- "FAIL: coqc -config"; exit 1; }
ccl=(${${(M)${(f)cfg}:#COQCORELIB=*}#COQCORELIB=}); cnd=(${${(M)${(f)cfg}:#COQ_NATIVE_COMPILER_DEFAULT=*}#*=})
cclw=$HOME/.opam/l0-testing/lib/coq-core
(( ${#ccl} == 1 )) && [[ ${ccl[1]:A} == "${cclw:A}" ]] \
  || { print -rl -- ${(M)${(f)cfg}:#COQCORELIB=*}; print -r -- "FAIL: coqc -config's COQCORELIB is not the opam switch's lib/coq-core"; exit 1; }
[[ ${(j: :)cnd} == no ]] || { print -r -- "FAIL: coqc -config's COQ_NATIVE_COMPILER_DEFAULT is ${(j: :)cnd}, not no"; exit 1; }
print -r -- "env: no coq_environment.txt beside coqc or coqchk (the switch's bin/, as PATH finds them and with symlinks resolved), and coqc -config reports COQCORELIB=${ccl[1]} (the switch's lib/coq-core), COQ_NATIVE_COMPILER_DEFAULT=no"
# Version 21 (brief §0.1): findlib, which coqc's plugin loading uses (linked into coqc, its configuration file compiled
# in as the switch's lib/findlib.conf; an OCAMLFIND_CONF naming a missing file made coqc fail with findlib's "Config
# file not found" [M: ~/.cache/lp-ai0c/v21/build/exp/fl/]), looks plugins up along OCAMLPATH, which is unset (and env -i
# drops it, and OCAMLFIND_CONF), and findlib.conf's path and destdir: each element must be an absolute path, and no
# findlib.conf.d is read (none may exist). Its ocamlc, ocamlopt, ocamldep and ocamldoc lines name programs that
# ocamlfind runs only to compile, which nothing here does (native compilation is off, Extraction TestCompile belted)
flc=$HOME/.opam/l0-testing/lib/findlib.conf
[[ -f $flc && ! -L $flc && ! -e $flc.d && ! -L $flc.d ]] \
  || { print -r -- "FAIL: the switch's $flc is not a regular file, or a $flc.d exists beside it"; exit 1; }
flv=$(perl -e 'open my $h, "<", $ARGV[0] or exit 2; my (@v, $n); while (<$h>) { next unless /\A\s*(path|destdir)\s*=\s*"([^"]*)"\s*\z/; my ($k, $l) = ($1, $2); $n++; push @v, map { "$k $_" } split /:/, $l, -1 } print "$_\n" for @v; exit($n ? 0 : 1)' -- $flc) \
  || { print -r -- "FAIL: the switch's findlib.conf names no path or destdir"; exit 1; }
flvv=("${(@f)flv}"); lkabs "findlib.conf's path and destdir" "${(@)flvv#* }"
psha $flc || { print -r -- "FAIL: /sbin/sha256 could not hash $flc"; exit 1; }
print -r -- "lookup: findlib.conf $flc (sha256 $REPLY): ${(j:; :)${(f)flv}}, every element an absolute path; no findlib.conf.d; OCAMLPATH and OCAMLFIND_CONF unset"
# Version 18 (review 17, R17C-3): THE TOKEN CHECK. Version 17's rc test (below) compiles its own file
# with -q, so it sees no rc whatever another call does, and nothing checked the other calls (review
# 17's rcq: stage 0's compile without -q read a planted .coqrc, and the log still said "-q on every
# call"). qcheck.pl lexes build.sh and mutants/mutants.sh as zsh does (comments, which begin a word
# outside quotes and ${...}; single and double quotes, a $(...) inside double quotes being code again;
# ${...}; $(...); backslashes; here-document bodies) and reads every word naming one of Coq's
# executables (coqc, coqchk, coqtop, coqidetop, coqworker, coqnative, coqdep, coqworkmgr, with a .byte or
# .opt suffix): in code it must be a bare coqc or coqchk in command position (a line's start, or after
# ( $( { ; | & ! do then else time exec command builtin noglob nohup nice env, assignments skipped),
# coqc's first argument -q, coqchk's --version, -where or -silent; quoted it is a mention, unless the
# string begins with it in command position; in a here-document body it is refused, since no file
# written here runs Coq. The numbers of calls and mentions are printed and the calls floored. What it
# cannot see: a call spelled through quoting, a variable, eval or another script; it guards build.sh's
# own edits, not a build.sh written to evade it (build.sh is itself a co-located pin).
# Version 19 (brief §2.2; review 18's build lens, B R18D-4 = R18C-5 LOW): the lexer did not read some of zsh's
# forms as zsh does: a `#` right after `(` (a glob flag, `(#i)x` in [[ ]]) or `|` starts no comment in zsh but
# did here; `(( ... ))` and `$(( ... ))`, which zsh reads like one double-quoted string, had their quotes and
# `#` (zsh's `##a` is a character code) read as quotes and comments, so `[[ ... == (#i)x ]] && coqc x.v`,
# `(( 0 #)); coqc x.v` and a quote inside (( )) hid a plain coqc call without -q (review 18's qplant: the rc
# test passed). Version 18's part 3 (left uncommitted and unbuilt) added refusals for these; version 19
# verified each against zsh itself, on the design check's probes and its own
# (~/.cache/lp-ai0c/v19/build/qc/: run_probes.zsh, probes.v19.out), kept them, fixed one (part 3's
# arithmetic rule refused build.sh's own `(( ... $(grep -c '^Example ' ...) ... ))`: a command substitution
# inside is code, as this lexer reads it, and is left out of the test) and added four forms zsh reads
# otherwise: an ANSI-C string `$'...'` (`$'coqc' x.v` runs coqc; `\'` does not end it), the arithmetic
# `$[ ... ]` (`$[ ##a ]`), a line continuation inside a word (`co\<newline>qc`), and a word in command
# position that names a Coq executable once zsh removes its quotes and backslashes (`co"q"c`, `co''qc`,
# `co\qc`, the probes p_bsl, my_dqspell, my_sqspell). So the check REFUSES: a `#` right after `(` or `|` in
# code; an arithmetic region holding a quote, a backtick or a `#` (other than `$#` and `${#`) outside a
# $(...) in it; `$'` and `$[` in code; a continuation inside a word; such a spelled word; and a quoted
# string that BEGINS with a Coq executable's name and white space (`zsh -c "coqc x.v"`, `print -r -- "coqc
# x.v" | zsh`), a command line another shell or eval could run. What it still cannot see: a variable, eval,
# or another program's own string (`perl -e 'system qq(...)'`, the probe p_perlsys).
# Version 19, part 3 (B R19D-2 LOW): zsh also EXPANDS a word before it runs it: an unquoted pattern (`?`, `*`,
# `[...]`, `(...|...)`, extendedglob's `#`, `^`, `~`) or brace (`{q,q}`, `{1..3}`) made `<dir>/co?c x.v`,
# `co[q]c`, `co*c`, `coq(c|)` and `co{q,q}c` run coqc, and another shell runs a string whose quoted pieces zsh
# JOINS (`zsh -fc 'coq''c x.v'`, `"co""qc x.v"`, `print -r -- 'coq''c x.v' | zsh`): the check passed all ten
# (the design check's forms) and `zsh -fc 'cd . && coqc x.v'` [M: ~/.cache/lp-ai0c/v19/audit/qc/, probes.head.out].
# So it reads each word as zsh joins it (up to an unquoted blank or ; & | < >; a blank inside ${...} splits none)
# and REFUSES: a word in command position holding such a pattern character or brace whose last path component's
# pattern, every expansion read as any text, could match a Coq executable's name; and a word holding a quote whose
# value (quotes and backslashes removed, a $(...) left out) names a Coq executable as a whole command word where a
# command begins in that value (its start, or after ; & | ( { ! or a newline), unless the value is the bare name
# (a mention). On version 19's audit probes it missed none [M: ~/.cache/lp-ai0c/v19/audit/qc/probes.new.out], and
# it also refused four that zsh does not run (a quote zsh reads as literal, and `coq[c] x.v`, which runs only where a
# file coqc is in the working directory). But it read every expansion as any text, so a Coq executable's name that
# an expansion BUILDS passed it (review 19's R19C-1: `"${:-coqc}"`, `co${:-qc}`, `${(L):-COQC}`, `$(print -n co)qc`,
# `co$(print -n qc)`; its row qhole, a build.sh line running coqc without -q, ended ALL OK).
# Version 20 (brief §3.3; review 19, R19C-1 LOW): the check also REFUSES every word in command position that is not a
# LITERAL once zsh removes its quotes and backslashes (no `$`, quoted or not: no parameter, arithmetic or command
# substitution; no backtick; no unquoted pattern, brace, tilde, `#`, `!` or leading `=` character), unless it is a
# plain `$NAME`, `${NAME}`, `"$NAME"` or `"${NAME}"` with NAME on an allow-list of build.sh's own variables, each
# assigned once to a literal naming no Coq executable: the list is EMPTY (version 19's $GV and $HV, the only
# variables in command position, became gq's arguments); every assignment to zsh's tables of functions, aliases,
# commands or builtins (`functions[c]=...`, `commands[c]=...`); and the commands alias, unalias, hash, unhash,
# enable, disable, functions, unfunction, autoload, zmodload, eval, source, `.`, emulate, setopt, unsetopt, sched, zle
# and bindkey, which change what a later literal word runs or run a string as code (none is used here). Command
# position: a line's start or the text after ; & | ( { !, after a case pattern's `)`, after a `)`, `))` or `]]` that
# closes a word-initial `(`, `((` or `[[` (zsh's short forms), after `repeat N`, and after the words do then else if
# elif while until time exec command builtin noglob nocorrect nohup nice env coproc and `-` (assignments skipped),
# read from the start of the innermost command list (the top, `$( )`, `( )`, `<( )`, `>( )`, `=( )`, a case's
# arms; words inside `(( ))`, `$(( ))`, `[[ ]]`, `${ }` and `name=( )` are not command words). The log prints the
# allow-list, the number of allow-listed non-literal command words found (0), and the literal command words, whose
# programs the tool line prints. On 323 probes (version 18's 54, version 19's audit's 106 and part 1's 88, review 19
# closure's 25, version 20's own 50, ~/.cache/lp-ai0c/v20/build/qc/probes.v20.list) it misses none, and version 19's
# check misses 38 of them [M: ~/.cache/lp-ai0c/v20/build/qc/probes.out]. What it does not see: a string another
# program or the shell runs as code (eval's, trap's, zsh -c's, a pipe into zsh), which it reads only for a Coq
# executable's name in its value; a command another program runs from its arguments (xargs, find -exec, nice -n N,
# env -S); and a literal command word naming a file the script made (a link to coqc). It guards build.sh's own
# edits, not a build.sh written to evade it: build.sh is the certified commit's own code (the threat model).
# Version 20, fix part (the design check of part 1, R20D-3 LOW): command positions the check did not recognize let a
# built Coq name run without -q while it exited 0 [M: ~/.cache/lp-ai0c/v20/dcheck/build/qp/]: a leading redirection
# (`2>&1 cmd`, `>out cmd`, `x=1 >out cmd`, `{ >&2 cmd }`: the `1` of `2>&1` was read as a command word), a function
# whose body is a simple command (`f() cmd`, `TRAPEXIT() cmd`), exec and command with options or -- (`exec -a x cmd`,
# `exec -c`, `exec -l`, `exec --`, `command --`), the parameter flag e (`${(e):-'$(cmd)'}`, which runs a string as
# code), and env, nice and nohup with --, env -u NAME and env -i. Now: a redirection's operator (an fd number or
# {name}, < > >> <> >& <& &> >| >! <<< << and their forms) and its target are skipped before a command word, the
# target is no command word and an fd number before an operator no word; `name() ` (one or more names) opens command
# position; exec (-c, -l, -a NAME, --), command (-p, -v, -V, --), builtin (--), nohup (--), nice (-n N, -N,
# --adjustment=N, --) and env (-i, -, -0, -v, -u NAME, -P PATH, -C DIR, -S STRING, --, NAME=VALUE words), each also
# named by a path (/usr/bin/env), open command position after their options, every reading of an option's argument
# taken; env -S (a string run as a command line) and env -P (another path searched) are refused; a parameter flag group
# holding e (read as zsh reads flags: g, I, j, s, Z, _ take one delimited argument, l and r up to three) and a glob
# qualifier group holding e or + (a parenthesized group in code that ends a word and holds no |) are refused. So
# build.sh's re-exec passes its NAME=VALUE words to zsh, not to env (above: env takes the first word without "=" as
# its command, and the check cannot see `$ea`'s value). On every earlier probe set (version 18's 54, version 19's
# audit's 106 and part 1's 88, review 19 closure's 25, version 20 part 1's 50) it misses none, on the design check's
# 61 one, r113 (`trap 'cmd' EXIT`, a trap's string, which it still does not read), and on this part's 54 none, where
# version 20, part 2's check missed 24 and 27 [M: ~/.cache/lp-ai0c/v20/fix/qc/probes.summary.txt]. What it still does
# not see: a string the shell or another program runs as code (eval's, which it refuses, trap's, zsh -c's, a pipe into
# zsh: it reads their values only for a Coq executable's name), and a command another program runs from its
# arguments other than those above (xargs, find -exec, perl's exec, sudo, timeout: treerun runs the tree's programs
# so, through perl).
# Version 21 (brief §0.2; review 20, R20C-1 LOW): it compared names case-sensitively, and the file system ignores case:
# COQC, Coqc, coqC, an absolute path ending in /COQC, COQTOP, `exec COQC` and a function calling COQC ran coqc without
# -q while it exited 0 (review 20's probes c01-c06 and n50), and review 20's qcase, a build.sh line running COQC under a
# HOME whose .coqrc wrote a file, ended ALL OK EXCEPT with the rc file read. Now every name test ignores case and a name
# in another case is refused; a Coq executable's name spelled through a backslash or a quote inside its word is refused
# anywhere in code, not only in command position (review 20's n12, `print co\qc x.v | /bin/zsh -f`); and a trap's string
# must be one of the two EXIT traps' (`rm -rf $tmpd`, mutants.sh's `rm -rf $tmp`), since a trap runs it as code (the
# design check's r113, `trap 'co${:-qc} x.v' EXIT`). And every literal command word is judged by the FILE it runs (the
# command-word rule, above, and the line after the tool lines): a link, a hard link or a copy of a Coq executable under
# another name is refused there. On every earlier probe set (version 20's 323, the design check's 61, the fix part's 54,
# review 20 closure's 58: 496) it misses none, where 5d2723b5's check missed 9 (r113, c01-c06, n12, n50) [M:
# ~/.cache/lp-ai0c/v21/build/qc/probes.summary.txt]. What it still does not see: a string another program runs as code or
# assembles from several arguments (`{ print -n co; print qc x.v } | zsh`), a command another program runs from its own
# code or arguments (a wrapper script, xargs, find -exec, perl's exec), and a file the script itself makes while it runs
# (a link to coqc made after the tool lines): it guards build.sh's own edits (the certified commit's code).
# Version 21, fix part (the design check of part 1, R21D-3, R21D-4, R21D-5 LOW): version 21 dropped from this list version
# 20's "a string the shell itself runs as code", and zsh's own evaluation of a parameter's VALUE ran a coqc without -q
# past the check (`x='y[$(co${:-qc} x.v)]'; (( z = x ))`, and so [[ $x -eq 1 ]], typeset -i, $(( x )), ${y[x]}, let,
# ${(P)n}, for (( )), repeat x and ${~x}: the design check's 10 probes and its row qarith21, ALL OK EXCEPT with the rc
# file read). Now a quoted string in code holding a substitution's text ($(, ${, $[ or a backtick; in double quotes
# their escaped forms), which is text where it is written and code where zsh evaluates the value later, is refused,
# and so are ${~...} and $~... (GLOB_SUBST), let, command -p (zsh's default path), a non-ASCII byte in code or in a
# literal command word (its name tests read ASCII, and APFS folds U+212A KELVIN SIGN to k: `coqch<U+212A>` ran coqchk,
# which the by-file check refused as well), a relative command word holding / outside build.sh's top level, and a
# second top-level cd in build.sh. Function names are printed (F lines) for the by-file check. On every probe set (526:
# the 496 above, the design check's 15, this part's 15) it misses none, where 001ef1c4's check misses 12 [M:
# ~/.cache/lp-ai0c/v21/fix/build/qc/probes.summary.txt]. What it still does not see, added to the list above: a VALUE
# zsh evaluates that comes from data at run time (a file, a program's output) rather than from a string written here.
# Version 22 (rule 3; review 21, R21C-2 LOW): values built from strings written here by printf's escapes and the (#) flag
# ran a coqc without -q past this list's claim; the check is now closed relative to the DERIVED TRANSFORMATION TABLE in the
# header, whose list of what the check still does not see replaces this one.
cat > $tmpd/qcheck.pl <<'PERL'
use strict; use warnings;
# qcheck.pl <script>...: prints one BAD line per refused word and exits 1, or prints "W <word>" per distinct literal
# command word (version 20), "L <allow-listed non-literal command words> <literal command words> allow-list: <names>"
# and "N <compiler calls> <checker calls> <quoted mentions>" and exits 0; exits 2 if a script does not lex.
# No word of this here-document names a Coq executable (the check refuses one here): the names are
# built from pieces.
my ($C, $K) = map { 'co' . 'q' . $_ } ('c', 'chk');
# version 21 (brief §0.2; review 20, R20C-1 LOW): every name test ignores case (a case-insensitive file system runs
# the Coq executable for its name in capitals, or in any mix of cases): a second belt to the test by file in build.sh
# (after this check)
my $X = qr/co[q](?:c|chk|top|idetop|worker|native|dep|workmgr)(?:\.(?:byte|opt))?/i;
# version 20, fix part (the design check of part 1, R20D-3 LOW): a word, its quotes kept; and each precommand modifier
# or program that runs its arguments, with the words its options may take before the command (each reading of an
# option's argument is taken: the word after the option and the word after its argument are both command positions)
my $WD = qr/(?:'[^']*'|"(?:[^"\\]|\\.)*"|[^\s'";&|()<>])+/;
my $AS = qr/['"]?[A-Za-z_][A-Za-z0-9_]*=(?:'[^']*'|"(?:[^"\\]|\\.)*"|[^\s;&|()<>])*/;
my %RUNOPT = (
  'exec'    => qr/(?:\s+(?:-[cl]*a(?:\s+$WD|$WD)|-[cl]+|--))*/,   # zsh: -c, -l, -a argv0
  'command' => qr/(?:\s+(?:-[pvV]+|--))*/,
  'builtin' => qr/(?:\s+--)?/,
  'nohup'   => qr/(?:\s+--)?/,
  'nice'    => qr/(?:\s+(?:-n(?:\s+$WD|$WD)|-[0-9]+|--adjustment=$WD|--))*/,
  'env'     => qr/(?:\s+(?:-[i0v]*[uPCS](?:\s+$WD|$WD)|-[i0v]+|-|--|$AS))*/,   # name=value words included
);
my $pre_ok; $pre_ok = sub {  # is the command position after this text (a line's start up to a word)?
  my $p = shift; $p =~ s/\s+\z//;
  # version 20, fix part: a redirection's operator: its target comes next, no command word
  return 0 if $p =~ /(?:[<>]|[<>]&|>\||>!|>&\||>&!|<<-)\z/;
  # assignments and (version 20, fix part) whole redirections before the command word: an fd number or {name}, the
  # operator, its target (`2>&1 cmd`, `>out cmd`, `x=1 >out cmd`, `{ >&2 cmd }`)
  1 while $p =~ s/(?:\A|(?<=\s))[A-Za-z_][A-Za-z0-9_]*(?:\[[^\]]*\])?\+?=(?:'[^']*'|"(?:[^"\\]|\\.)*"|[^\s'"])*\s*\z//
       || $p =~ s/(?:\A|(?<=[\s;&|(){}!]))(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})?(?:&>>|&>|>>&!|>>&\||>>&|>>!|>>\||>>|>&!|>&\||>&|<&|<<<|<<-|<<|<>|>!|>\||<|>)\s*$WD\s*\z//;
  $p =~ s/\s+\z//;
  return 1 if $p eq '' || $p =~ /[;&|({!]\z/;
  # version 20, fix part: `name() command`, `name () command` and `n1 n2 () command` define functions whose body is
  # that command (`TRAPEXIT() cmd` too), when the first name is in command position
  return $pre_ok->(substr($p, 0, $-[0])) if $p =~ /(?:\A|(?<=\s))[^\s;&|(){}<>'"]+(?:\s+[^\s;&|(){}<>'"]+)*\s*\(\s*\)\z/;
  # a reserved word or precommand modifier that is itself in command position (version 20: also if, elif, while,
  # until, nocorrect, coproc and -; and the word must itself be in command position, so `echo nice x` is not)
  return $pre_ok->(substr($p, 0, $-[1])) if $p =~ /(?:\A|(?<=\s))(do|then|else|if|elif|while|until|time|noglob|nocorrect|coproc|-)\z/;
  # version 20, fix part: exec, command, builtin, nohup, nice and env with their options (and env's name=value words
  # and --), each also named by a path (/usr/bin/env)
  for my $r (sort keys %RUNOPT) {
    return $pre_ok->(substr($p, 0, $-[1])) if $p =~ /(?:\A|(?<=\s))((?:[^\s;&|()<>'"]*\/)?\Q$r\E)$RUNOPT{$r}\z/;
  }
  return 0;
};
my ($nc, $nk, $nm, @bad) = (0, 0, 0); my (%cw, $nnl, $ncw, %fn, $tcd, %fixed, %fixedat);
my (%cwf, %fnf, %trapf, %hown);   # version 24 (rule 2): per file, its literal command words, its functions, its EXIT trap, the list its hash line pins
# version 20, fix part (R20D-3): the parameter flag e runs the value's substitutions as code (`${(e):-'$(cmd)'}`); a
# flag group is read as zsh reads it (g, I, j, s, Z and _ take one delimited argument, l and r up to three)
my $flag_e = sub {   # ($text, $at): at $at a "${"; 1 if its flag group holds e, 2 if the group cannot be read, else 0
  my ($s, $i) = @_; my $n = length $s;
  return 0 unless substr($s, $i + 2, 1) eq '(';
  my $q = $i + 3; my %cl = ('(' => ')', '[' => ']', '{' => '}', '<' => '>');
  while ($q < $n) {
    my $ch = substr($s, $q, 1);
    return 0 if $ch eq ')';
    return 1 if $ch eq 'e';
    if ($ch =~ /[gIjlrsZ_]/) {
      my $na = ($ch eq 'l' || $ch eq 'r') ? 3 : 1; $q++;
      my $d = substr($s, $q, 1); return 2 if $d eq '';
      my $c = $cl{$d} // $d;
      for my $k (1 .. $na) {
        last if $k > 1 && substr($s, $q, 1) ne $d;
        my $e = index($s, $c, $q + 1); return 2 if $e < 0; $q = $e + 1;
      }
      next;
    }
    $q++;
  }
  return 2;
};
my @ALLOW = ();   # version 20: build.sh's variables that may name a command (none: every command is named literally)   # version 20: the literal command words; the allow-listed non-literal ones
# version 22 (rule 3): the external programs (build.sh's pinned word list PINW, compared with build.sh's own list), whose
# arguments may hold a literal $ (their output is run-time data); the zsh parameters, from zshparam(1)'s PARAMETERS SET BY
# THE SHELL and PARAMETERS USED BY THE SHELL, that the scripts may not read (every one but those the scripts read, each with
# its reason in build.sh's header: HOME, PWD, USERNAME, ZSH_VERSION, path, fpath, module_path, cdpath, the positional and
# special ones); the zsh/parameter tables whose values are text a script wrote (read with (k) alone)
my %EXT = map { $_ => 1 } (qw(awk cat cmp cp cut diff getconf git grep head mkdir mktemp paste perl pgrep python3 rm sed sort tail uname), map { 'co' . 'q' . $_ } ('c', 'chk'));
my %SPECIAL = map { $_ => 1 } qw(- match mbegin mend MATCH MBEGIN MEND ARGC argv status pipestatus CPUTYPE EGID EUID ERRNO FUNCNEST GID HISTCMD HOST LINENO LOGNAME MACHTYPE OLDPWD OPTARG OPTIND OSTYPE PPID RANDOM SECONDS SHLVL signals TRY_BLOCK_ERROR TRY_BLOCK_INTERRUPT TTY TTYIDLE UID VENDOR zsh_eval_context ZSH_EVAL_CONTEXT ZSH_ARGZERO ZSH_EXECUTION_STRING ZSH_NAME ZSH_PATCHLEVEL zsh_scheduled_events ZSH_SCRIPT ZSH_SUBSHELL ARGV0 BAUD CDPATH COLUMNS CORRECT_IGNORE CORRECT_IGNORE_FILE DIRSTACKSIZE ENV FCEDIT fignore FIGNORE FPATH histchars HISTCHARS HISTFILE HISTORY_IGNORE HISTSIZE IFS KEYBOARD_HACK KEYTIMEOUT LANG LC_ALL LC_COLLATE LC_CTYPE LC_MESSAGES LC_NUMERIC LC_TIME LINES LISTMAX MAIL MAILCHECK mailpath MAILPATH manpath MANPATH MODULE_PATH NULLCMD POSTEDIT PROMPT PROMPT2 PROMPT3 PROMPT4 prompt PROMPT_EOL_MARK PS1 PS2 PS3 PS4 psvar PSVAR READNULLCMD REPORTMEMORY REPORTTIME reply RPROMPT RPROMPT2 RPS1 RPS2 SAVEHIST SPROMPT STTY TERM TERMINFO TERMINFO_DIRS TIMEFMT TMOUT TMPSUFFIX WORDCHARS ZBEEP ZDOTDIR zle_bracketed_paste zle_highlight ZLE_LINE_ABORTED ZLE_REMOVE_SUFFIX_CHARS ZLE_SPACE_SUFFIX_CHARS ZLE_RPROMPT_INDENT);
my %TEXTTAB = map { $_ => 1 } qw(functions dis_functions aliases dis_aliases galiases dis_galiases saliases dis_saliases history historywords jobtexts);
# VERSION 23, RULE 3 (brief §0.3; review 22, R22C-1, R22V-1, R22V-2 LOW): READS-BY-NAME, the features that read a parameter NAMED
# in their operand (derived from zsh 5.9's manual pages by ~/.cache/lp-ai0c/v23/build/derive/derive_rbn.py, which checks these sets):
# (P) (the operand's VALUE names it), every bare identifier in an arithmetic operand (( )), $(( )), for (( )), a subscript of an
# array that is not associative, ${x:o:l}, the flags l, r and I and the subscript flags n and b with an expression, the modifier F
# with one, [[ ]]'s -eq -ne -lt -gt -le -ge and -t, the numeric argument of exit, return, shift, break, continue and repeat, an
# assignment to an integer parameter zsh sets (SECONDS, RANDOM, ...: its value is arithmetic), the operands of :^ :^^ :* :|, and
# ~name (a named directory, or the scalar parameter of that name whose value begins with /). REFUSED, read by name: the 122
# parameters above (%SPECIAL), $_ and the text tables, wherever such a feature reads them; an arithmetic identifier must be a
# name this file assigns, outside that set and outside %PROT; (P) is refused everywhere; the zip and set operators and ~ take a
# literal name this file assigns (~$USERNAME, the HOME check's, is one fixed form)
my %RBN = map { $_ => 1 } ((grep { /\A[A-Za-z_][A-Za-z0-9_]*\z/ } keys %SPECIAL), '_', keys %TEXTTAB);
my %ARGARITH = map { $_ => 1 } qw(exit return shift break continue);   # their numeric argument is an arithmetic expression (zshbuiltins(1))
my %ASSOCTAB = map { $_ => 1 } qw(aliases builtins commands dis_aliases dis_builtins dis_functions dis_functions_source dis_galiases dis_reswords dis_saliases functions functions_source galiases history jobdirs jobstates jobtexts mapfile modules nameddirs options parameters reswords saliases userdirs usergroups);
my %ASSOC_KNOWN; for (keys %ASSOCTAB) { $ASSOC_KNOWN{$_} = 1 unless /\A(?:dis_reswords|reswords)\z/ }   # zsh/parameter's associative tables (reswords and dis_reswords are arrays)
# version 22, fix part (the design check of part 1, B R22D-2 LOW): the sets derived from zsh 5.9's manual pages
# (~/.cache/lp-ai0c/v22/fix/build/derive/derive_qc.py, which checks that these equal its table): every builtin zshbuiltins(1)
# lists and zsh/stat's zstat; the builtins the scripts may use (each in its forms, below); the names no assignment may target
# (every zsh/parameter table, zsh/mapfile's mapfile, every parameter of zshparam(1)'s PARAMETERS USED BY THE SHELL but REPLY,
# in which the scripts' own functions return their values)
my %ZB = map { $_ => 1 } qw(- . : [ alias autoload bg bindkey break builtin bye cap cd chdir clone command comparguments compcall compctl compdescribe compfiles compgroups compquote comptags comptry compvalues continue declare dirs disable disown echo echotc echoti emulate enable eval exec exit export false fc fg float functions getcap getln getopts hash history integer job jobs kill let limit local logout noglob popd print printf pushd pushln pwd r read readonly rehash return sched set setcap setopt shift source stat suspend test times trap true ttyctl type typeset ulimit umask unalias unfunction unhash unlimit unset unsetopt vared wait whence where which zcompile zformat zftp zle zmodload zparseopts zprof zpty zregexparse zsocket zstat zstyle ztcp);
my %BOK = map { $_ => 1 } qw(: break cd continue echo exit export hash local print read return set shift trap typeset ulimit umask unset wait whence zmodload zstat);   # version 24 (rule 2): umask and ulimit, each in its fixed forms (below)
my %PROT = map { $_ => 1 } qw(ARGV0 BAUD CDPATH COLUMNS CORRECT_IGNORE CORRECT_IGNORE_FILE DIRSTACKSIZE ENV FCEDIT FIGNORE FPATH HISTCHARS HISTFILE HISTORY_IGNORE HISTSIZE HOME IFS KEYBOARD_HACK KEYTIMEOUT LANG LC_ALL LC_COLLATE LC_CTYPE LC_MESSAGES LC_NUMERIC LC_TIME LINES LISTMAX MAIL MAILCHECK MAILPATH MANPATH MATCH MBEGIN MEND MODULE_PATH NULLCMD PATH POSTEDIT PROMPT PROMPT2 PROMPT3 PROMPT4 PROMPT_EOL_MARK PS1 PS2 PS3 PS4 PSVAR READNULLCMD REPORTMEMORY REPORTTIME RPROMPT RPROMPT2 RPS1 RPS2 SAVEHIST SPROMPT STTY TERM TERMINFO TERMINFO_DIRS TIMEFMT TMOUT TMPPREFIX TMPSUFFIX WORDCHARS ZBEEP ZDOTDIR ZLE_LINE_ABORTED ZLE_REMOVE_SUFFIX_CHARS ZLE_RPROMPT_INDENT ZLE_SPACE_SUFFIX_CHARS aliases builtins cdpath commands dirstack dis_aliases dis_builtins dis_functions dis_functions_source dis_galiases dis_patchars dis_reswords dis_saliases fignore fpath funcfiletrace funcsourcetrace funcstack functions functions_source functrace galiases histchars history historywords jobdirs jobstates jobtexts mailpath manpath mapfile match mbegin mend module_path modules nameddirs options parameters patchars path prompt psvar reply reswords saliases userdirs usergroups zle_bracketed_paste zle_highlight);
my $flagset = sub {   # ($text, $at): at $at a "${(": the letters of its flag group (each flag's arguments skipped), or undef if it cannot be read
  my ($s, $i) = @_; my $n = length $s; my $q = $i + 3; my %cl = ('(' => ')', '[' => ']', '{' => '}', '<' => '>'); my $L = '';
  while ($q < $n) {
    my $ch = substr($s, $q, 1);
    return $L if $ch eq ')';
    $L .= $ch;
    if ($ch =~ /[gIjlrsZ_]/) {
      my $na = ($ch eq 'l' || $ch eq 'r') ? 3 : 1; $q++;
      my $d = substr($s, $q, 1); return undef if $d eq '';
      my $c = $cl{$d} // $d;
      for my $k (1 .. $na) { last if $k > 1 && substr($s, $q, 1) ne $d; my $e = index($s, $c, $q + 1); return undef if $e < 0; $q = $e + 1 }
      next;
    }
    $q++;
  }
  return undef;
};
my (%pathx, %pathat);
for my $f (@ARGV) {
  open my $h, '<:raw', $f or exit 2; local $/; my $s = <$h>; close $h;
  my $n = length $s; my @x = ('c') x $n; my @inb; my %nasc; my $lnof0 = sub { 1 + (() = substr($s, 0, $_[0]) =~ /\n/g) };   # @inb: lexed inside a ${...} in code   # c code, q quoted, m comment, h here-document body
  my (@lit, @sq, @esc, @hdop);   # version 22 (rule 3): the literal $ characters; single-quoted and backslash-escaped positions; each << operator
  my (@fdef, @calls, @escsite, %fdn, %fd1);   # version 22 (rule 3): each function's definition, each literal command word, each escape-processing print or echo
  my (%asg, %assoc, @argar);   # version 23 (rule 3): the names this file assigns; its associative arrays; each arithmetic argument of exit, return, shift, break, continue, repeat
  my @st = (['top', 0]); my @pend; my $i = 0;
  while ($i < $n) {
    my $c = substr($s, $i, 1); my $two = substr($s, $i, 2); my $k = $st[-1][0];
    if ($c eq "\n" && @pend && ($k eq 'top' || $k eq 'par')) {   # the bodies begin after this line
      $i++;
      for my $p (@pend) {
        my ($dl, $tab) = @$p; my $done = 0;
        while ($i < $n) {
          my $e = index($s, "\n", $i); $e = $n if $e < 0;
          my $ln = substr($s, $i, $e - $i); $x[$_] = 'h' for $i .. ($e < $n ? $e : $n - 1);
          $i = $e + 1; $ln =~ s/\A\t+// if $tab;
          if ($ln eq $dl) { $done = 1; last }
        }
        $done or exit 2;
      }
      @pend = (); next;
    }
    if ($k eq 'top' || $k eq 'par' || $k eq 'brc') {
      $x[$i] = 'c'; $inb[$i] = 1 if $k eq 'brc';
      # version 19 (B R18D-4; version 18 part 3's rule, verified): zsh starts no comment at a `#` right after
      # `(` or `|` (the glob flags `(#i)`, `(a|#b)` in [[ ]]): such a `#` is refused, not read
      if ($k ne 'brc' && $c eq '#' && $i > 0 && substr($s, $i - 1, 1) =~ /[(|]/) {
        push @bad, "$f:" . (1 + (() = substr($s, 0, $i) =~ /\n/g)) . ": a # right after ( or | (a glob flag or pattern zsh does not read as a comment; not lexed here)"; $i++; next;
      }
      # and (version 18 part 3's rule, fixed) `(( ... ))` and `$(( ... ))` are read by zsh like a double-quoted
      # string, where a quote or a `#` is literal: an arithmetic region holding a quote, a backtick or a `#`
      # (other than `$#` and `${#`) outside a $(...) in it is refused; a $(...) inside is code, read as here
      if (substr($s, $i, 2) eq '((' || substr($s, $i, 3) eq '$((') {
        my $j = substr($s, $i, 1) eq '$' ? $i + 1 : $i; my ($dp, $e) = (0, -1);
        for (my $q = $j; $q < $n; $q++) {
          my $ch = substr($s, $q, 1);
          if ($ch eq '(') { $dp++ } elsif ($ch eq ')') { $dp--; if ($dp == 0) { $e = $q; last } }
        }
        $e > $j or exit 2;
        my $ar = substr($s, $j, $e - $j + 1);
        1 while $ar =~ s/\$\((?!\()[^()]*\)/ /;
        if ($ar =~ /['"`]|(?<![\$\{])#/) {
          push @bad, "$f:" . (1 + (() = substr($s, 0, $i) =~ /\n/g)) . ": an arithmetic (( )) holding a quote, a backtick or a # (zsh reads it as one quoted string; not lexed here): " . substr($ar, 0, 60);
        }
      }
      # version 19 (brief §2.2): an ANSI-C string `$'...'` (zsh does not end it at `\'`; `$'coqc' x.v` runs
      # coqc), an arithmetic `$[ ... ]` (where `##a` is code and `#` no comment), and a line continuation inside
      # a word (zsh joins `co\<newline>qc` into coqc) are refused
      if ($two eq "\$'") {
        push @bad, "$f:" . (1 + (() = substr($s, 0, $i) =~ /\n/g)) . ": an ANSI-C quoted string \$'...' (not lexed here)";
        $x[$i++] = 'q'; $x[$i++] = 'q';
        while ($i < $n && substr($s, $i, 1) ne "'") { $x[$i++] = 'q' if substr($s, $i, 1) eq '\\'; $x[$i++] = 'q' if $i < $n }
        $i < $n or exit 2; $x[$i++] = 'q'; next;
      }
      if ($two eq '$[') { push @bad, "$f:" . (1 + (() = substr($s, 0, $i) =~ /\n/g)) . ": an arithmetic \$[ ] (not lexed here; write \$(( )))"; $i += 2; next }
      if ($c eq '\\' && substr($s, $i + 1, 1) eq "\n" && $i > 0 && substr($s, $i - 1, 1) !~ /[ \t]/) {
        push @bad, "$f:" . (1 + (() = substr($s, 0, $i) =~ /\n/g)) . ": a line continuation inside a word (zsh joins the two lines into one word; not lexed here)"; $i += 2; next;
      }
      if ($k ne 'brc' && $c eq '#' && ($i == 0 || substr($s, $i - 1, 1) =~ /[\s;&|(]/)) {
        while ($i < $n && substr($s, $i, 1) ne "\n") { $x[$i++] = 'm' } next;
      }
      # version 21, fix part: a backslash-escaped character is part of its word, as zsh reads it (`binding\ *)`, a case
      # pattern, was read as the command word `binding`, which the by-file check now refuses as naming no file); a
      # continuation (a backslash before a new-line) is not
      if ($c eq '\\') { if ($i + 1 < $n) { $esc[$i + 1] = 1; push @lit, $i + 1 if substr($s, $i + 1, 1) eq '$' } $x[$i + 1] = 'q' if $i + 1 < $n && substr($s, $i + 1, 1) ne "\n"; $i += 2; next }
      if ($c eq "'") {
        my $q0 = $i;
        $x[$i++] = 'q'; while ($i < $n && substr($s, $i, 1) ne "'") { $x[$i++] = 'q' }
        $i < $n or exit 2; $x[$i++] = 'q';
        for my $k ($q0 + 1 .. $i - 2) { $sq[$k] = 1; push @lit, $k if substr($s, $k, 1) eq '$' }   # version 22 (rule 3): every $ inside is literal text
        # version 21, fix part (the design check's R21D-3 LOW): a quoted string holding a substitution's text ($(, ${, $[ or
        # a backtick) is text now, but zsh runs it where it evaluates the string later: a parameter's value read as
        # arithmetic (`(( z = x ))`, `[[ $x -eq 1 ]]`, `${y[x]}`, `let`, `repeat x`, a numeric argument), as a subscript or,
        # with ${~x}, as a pattern whose qualifiers run code (`x='y[$(cmd)]'`: the check's qarith21 ran a coqc without -q).
        # No such string is in code here (strings another program runs as its own code included)
        push @bad, "$f:" . $lnof0->($q0) . ": a quoted string holding a substitution's text (\$(, \${, \$[ or a backtick), which zsh runs where it evaluates the string later (arithmetic, a subscript, a pattern): " . substr($s, $q0, 50) if substr($s, $q0, $i - $q0) =~ /\$[(\[{]|`/;
        next;
      }
      if ($c eq '"') { $x[$i++] = 'q'; push @st, ['dq', 0]; next }
      if ($c eq '`') { push @bad, "$f: a backtick command substitution (not lexed here; write \$(...))"; $i++; next }
      if ($two eq '$(') { $x[$i + 1] = 'c'; $i += 2; push @st, ['par', 0]; next }
      if ($two eq '${') {
        my $fe = $flag_e->($s, $i);
        push @bad, "$f:" . (1 + (() = substr($s, 0, $i) =~ /\n/g)) . ": " . ($fe == 1 ? "the parameter flag e (it runs the value's substitutions as code)" : "a parameter flag group not read here") if $fe;
        push @bad, "$f:" . $lnof0->($i) . ": \${~...} (GLOB_SUBST: the value read as a pattern, whose glob qualifiers run code; the design check's R21D-3)" if substr($s, $i + 2, 1) eq '~';
        $x[$i + 1] = 'c'; $i += 2; push @st, ['brc', 0]; next;
      }
      if ($two eq '$~') { push @bad, "$f:" . $lnof0->($i) . ": \$~... (GLOB_SUBST: the value read as a pattern; the design check's R21D-3)"; $i += 2; next }
      # version 21, fix part (the design check's R21D-4 LOW): a non-ASCII byte in code is refused: the name tests here read
      # ASCII, and APFS folds some non-ASCII letters to ASCII ones (U+212A KELVIN SIGN to k: `coqch\x{212A}` ran coqchk)
      if (ord($c) > 127) { push @bad, "$f:" . $lnof0->($i) . ": a non-ASCII byte in code (a file system that folds case can fold it to an ASCII letter; the token check reads ASCII)" unless $nasc{"$f:" . $lnof0->($i)}++; $i++; next }
      if ($k ne 'brc' && $two eq '<<' && substr($s, $i, 3) ne '<<<') {
        pos($s) = $i;
        $s =~ /\G<<(-?)[ \t]*(?:'([^'\n]*)'|"([^"\n]*)"|\\?([A-Za-z0-9_]+))/gc or exit 2;
        push @hdop, $i; push @pend, [$2 // $3 // $4, $1 eq '-']; $x[$_] = 'c' for $i .. pos($s) - 1; $i = pos($s); next;
      }
      # version 22 (rule 3): a $ in code that begins no expansion is literal text ($" too: zsh prints $"abc" as $abc [M])
      push @lit, $i if $c eq '$' && substr($s, $i + 1, 1) !~ /[A-Za-z0-9_{(\[#?*@!\$\-~=^]/;
      if ($k eq 'par') { if ($c eq '(') { $st[-1][1]++ } elsif ($c eq ')') { $st[-1][1] ? $st[-1][1]-- : pop @st } }
      if ($k eq 'brc') { if ($c eq '{') { $st[-1][1]++ } elsif ($c eq '}') { $st[-1][1] ? $st[-1][1]-- : pop @st } }
      $i++; next;
    }
    # inside double quotes ('dq') or a ${...} inside them ('dbr'): quoted text, but $(...) is code
    $x[$i] = 'q';
    # version 21, fix part (R21D-3): an escaped substitution's text (\$(, \${, \$[, \`) is text now and code where zsh
    # evaluates the string later, as a single-quoted one (above)
    push @bad, "$f:" . $lnof0->($i) . ": a quoted string holding an escaped substitution's text (\\\$(, \\\${, \\\$[ or \\`), which zsh runs where it evaluates the string later" if substr($s, $i, 3) =~ /\A\\\$[(\[{]/ || substr($s, $i, 2) eq "\\`";
    if ($c eq '\\') { if ($i + 1 < $n) { $esc[$i + 1] = 1; push @lit, $i + 1 if substr($s, $i + 1, 1) eq '$' } $x[$i + 1] = 'q' if $i + 1 < $n; $i += 2; next }
    if ($c eq '`') { push @bad, "$f: a backtick command substitution (not lexed here; write \$(...))"; $i++; next }
    if ($two eq '$[') { push @bad, "$f:" . (1 + (() = substr($s, 0, $i) =~ /\n/g)) . ": an arithmetic \$[ ] (not lexed here; write \$(( )))"; $i += 2; next }
    push @lit, $i if $c eq '$' && substr($s, $i + 1, 1) !~ /[A-Za-z0-9_{(\[#?*@!\$\-~=^]/;   # version 22 (rule 3): a literal $ in double quotes
    if (substr($s, $i, 3) eq '$((') {
      my ($dp, $e) = (0, -1);
      for (my $q = $i + 1; $q < $n; $q++) {
        my $ch = substr($s, $q, 1);
        if ($ch eq '(') { $dp++ } elsif ($ch eq ')') { $dp--; if ($dp == 0) { $e = $q; last } }
      }
      $e > $i + 1 or exit 2;
      my $ar = substr($s, $i + 1, $e - $i);
      1 while $ar =~ s/\$\((?!\()[^()]*\)/ /;
      if ($ar =~ /['"`]|(?<![\$\{])#/) {
        push @bad, "$f:" . (1 + (() = substr($s, 0, $i) =~ /\n/g)) . ": an arithmetic \$(( )) holding a quote, a backtick or a # (zsh reads it as one quoted string; not lexed here): " . substr($ar, 0, 60);
      }
    }
    if ($two eq '$(') { $x[$i] = $x[$i + 1] = 'c'; $i += 2; push @st, ['par', 0]; next }
    if ($two eq '${') {
      my $fe = $flag_e->($s, $i);
      push @bad, "$f:" . (1 + (() = substr($s, 0, $i) =~ /\n/g)) . ": " . ($fe == 1 ? "the parameter flag e (it runs the value's substitutions as code)" : "a parameter flag group not read here") if $fe;
      push @bad, "$f:" . $lnof0->($i) . ": \${~...} (GLOB_SUBST: the value read as a pattern, whose glob qualifiers run code; the design check's R21D-3)" if substr($s, $i + 2, 1) eq '~';
      $x[$i + 1] = 'q'; $i += 2; push @st, ['dbr', 0]; next;
    }
    if ($two eq '$~') { push @bad, "$f:" . $lnof0->($i) . ": \$~... (GLOB_SUBST; the design check's R21D-3)"; $i += 2; next }
    if ($k eq 'dq' && $c eq '"') { pop @st; $i++; next }
    if ($k eq 'dbr') {
      if ($c eq '"') { push @st, ['dq', 0] }
      elsif ($c eq '{') { $st[-1][1]++ } elsif ($c eq '}') { $st[-1][1] ? $st[-1][1]-- : pop @st }
    }
    $i++;
  }
  (@st == 1 && !@pend) or exit 2;
  # the skeleton: comments and here-document bodies blanked (newlines kept), continuations joined
  my $sk = join '', map { my $ch = substr($s, $_, 1); ($x[$_] eq 'm' || $x[$_] eq 'h') && $ch ne "\n" ? ' ' : $ch } 0 .. $n - 1;
  for my $j (0 .. $n - 2) { substr($sk, $j, 2) = '  ' if $x[$j] eq 'c' && substr($sk, $j, 2) eq "\\\n" }
  my $lnof = sub { 1 + (() = substr($s, 0, $_[0]) =~ /\n/g) };
  # version 19 (brief §2.2): a word in command position that names a Coq executable once zsh removes its
  # quotes and backslashes (`co"q"c`, `co''qc`, `co\qc`, `"coq"c`) is refused: the scan below reads names as
  # written. A word ends at an unquoted blank or ; & | ( ) < > { }, where zsh splits words.
  for (my $j = 0; $j < $n; ) {
    if ($x[$j] eq 'c' && substr($sk, $j, 1) =~ /[\s;&|()<>{}]/) { $j++; next }
    my $l = $j; $j++ while $j < $n && !($x[$j] eq 'c' && substr($sk, $j, 1) =~ /[\s;&|()<>{}]/);
    my $word = substr($sk, $l, $j - $l);
    next unless $word =~ /['"\\]/;
    (my $dw = $word) =~ s/['"\\]//g;
    next unless $dw =~ /\A$X\z/;
    my $bol = $l > 0 ? rindex($sk, "\n", $l - 1) + 1 : 0;
    push @bad, "$f:" . $lnof->($l) . ": a Coq executable's name spelled through quoting or a backslash in command position: $word" if $pre_ok->(substr($sk, $bol, $l - $bol));
    # version 21 (review 20's n12: `print co\qc x.v | /bin/zsh -f`): such a spelling anywhere in code, where a pipe into
    # a shell or eval could run it, unless the whole word is one quoted name (a mention: `"coqc"`, `'coqchk'`)
    push @bad, "$f:" . $lnof->($l) . ": a Coq executable's name spelled through a backslash or a quote inside the word (a shell it is piped into runs it): $word" if !$pre_ok->(substr($sk, $bol, $l - $bol)) && $word !~ /\A(['"])$X\1\z/;
  }
  # version 19, part 3 (B R19D-2 LOW): zsh EXPANDS an unquoted pattern (? * [...] (...) and extendedglob's # ^ ~)
  # or brace ({a,b}, {1..3}) in a word, so `<dir>/co?c x.v`, `co[q]c`, `coq(c|)`, `co*c` and `co{q,q}c` in command
  # position run coqc although no word spells it; and another shell (`zsh -fc`, a pipe into zsh) runs a string
  # whose quoted pieces zsh JOINS into one word (`'coq''c x.v'`, `"co""qc x.v"`), or that names coqc after `&&`,
  # `;` or a newline (`'cd x && coqc x.v'`). So each word is read as zsh joins it (quoted pieces and their
  # unquoted neighbours, up to an unquoted blank or ; & | < >), with the help of its value (quotes and backslashes
  # removed; every $name, ${...}, $(...) read as any text): a word in command position holding such a pattern
  # character or brace whose pattern could match a Coq executable's name, or a path ending in one, is refused; and
  # a word holding a quote whose value names a Coq executable where a command begins IN that value (its start, or
  # after ; & | ( { ! or a newline, as the command-position test reads a line), unless the value is the bare name
  # alone (a mention: `whereok "coqc"`, `for t in "coqc" "coqchk"`), is refused. A $(...) inside is code, which
  # the scan below reads, and is left out of the value.
  my @XN = map { my $b = $_; ($b, "$b.byte", "$b.opt") } map { 'co' . 'q' . $_ } qw(c chk top idetop worker native dep workmgr);
  my $wval = sub {   # (value, pattern regex, has an unquoted pattern character or brace)
    my $w = shift; my ($v, $gl, $k, $L, @rp) = ('', 0, 0, length $w);   # @rp: the pattern's pieces, a '/' alone
    my $close = sub { my ($o, $c, $at) = @_; my $d = 0;   # the index of the bracket closing the one at $at
      for (my $q = $at; $q < $L; $q++) { my $ch = substr($w, $q, 1);
        if ($ch eq '\\') { $q++; next }
        if ($ch eq $o) { $d++ } elsif ($ch eq $c) { $d--; return $q if $d == 0 } }
      return -1 };
    my $dollar = sub {   # at a $: skip the expansion, return its end (exclusive)
      my $q = shift; my $nx = substr($w, $q + 1, 1);
      if ($nx eq '(' || $nx eq '{' || $nx eq '[') { my $e = $close->($nx, $nx eq '(' ? ')' : $nx eq '{' ? '}' : ']', $q + 1); return $e < 0 ? $L : $e + 1 }
      if ($nx =~ /[A-Za-z_]/) { my $e = $q + 1; $e++ while $e < $L && substr($w, $e, 1) =~ /[A-Za-z0-9_]/; return $e }
      return $q + ($nx =~ /[0-9#?\$!@*_-]/ ? 2 : 1) };
    while ($k < $L) {
      my $ch = substr($w, $k, 1);
      if ($ch eq "'") { my $e = index($w, "'", $k + 1); $e = $L if $e < 0; my $t = substr($w, $k + 1, $e - $k - 1); $v .= $t; push @rp, map { $_ eq '/' ? '/' : quotemeta } split //, $t; $k = $e + 1; next }
      if ($ch eq '"') {
        $k++;
        while ($k < $L && substr($w, $k, 1) ne '"') {
          my $c2 = substr($w, $k, 1);
          if ($c2 eq '\\') { my $t = substr($w, $k + 1, 1); if ($t =~ /[\$`"\\\n]/) { $v .= $t; push @rp, $t eq "/" ? "/" : quotemeta $t } else { $v .= "\\$t"; push @rp, quotemeta "\\$t" } $k += 2; next }
          if ($c2 eq '$') { my $e = $dollar->($k); $v .= "\x01"; push @rp, '.*'; $k = $e; next }
          $v .= $c2; push @rp, $c2 eq '/' ? '/' : quotemeta $c2; $k++;
        }
        $k++; next;
      }
      if ($ch eq '\\') { my $t = substr($w, $k + 1, 1); $v .= $t; push @rp, map { $_ eq '/' ? '/' : quotemeta } split //, $t; $k += 2; next }
      if ($ch eq '$') { my $e = $dollar->($k); $v .= "\x01"; push @rp, '.*'; $k = $e; next }
      if ($ch eq '?') { $v .= $ch; push @rp, '[^/]'; $gl = 1; $k++; next }
      if ($ch eq '*' || ($ch =~ /[#^~]/)) { $v .= $ch; push @rp, '.*'; $gl = 1; $k++; next }
      if ($ch eq '[' || $ch eq '(' || $ch eq '{') {
        my $e = $close->($ch, $ch eq '[' ? ']' : $ch eq '(' ? ')' : '}', $k);
        if ($e > $k && ($ch ne '{' || substr($w, $k, $e - $k) =~ /,|\.\./)) { $v .= substr($w, $k, $e - $k + 1); push @rp, '.*'; $gl = 1; $k = $e + 1; next }
        if ($e < 0 && $ch eq "(") { $v .= $ch; push @rp, ".*"; $gl = 1; $k++; next }   # a ( this word does not close: zsh's alternation split at its | (coq(c|))
      }
      $v .= $ch; push @rp, $ch eq '/' ? '/' : quotemeta $ch; $k++;
    }
    my $ls = -1; for my $i (0 .. $#rp) { $ls = $i if $rp[$i] eq '/' }
    return ($v, join('', @rp[$ls + 1 .. $#rp]), $gl);   # the pattern of the last path component
  };
  my $issep = sub { my $j = shift; $x[$j] eq 'm' || $x[$j] eq 'h' || ($x[$j] eq 'c' && !$inb[$j] && substr($sk, $j, 1) =~ /[\s;&|<>]/) };   # a blank inside ${...} splits no word
  for (my $j = 0; $j < $n; ) {
    if ($issep->($j)) { $j++; next }
    my $l = $j; my $hq = 0; while ($j < $n && !$issep->($j)) { $hq = 1 if $x[$j] eq 'q'; $j++ }
    my $word = substr($sk, $l, $j - $l);
    my ($v, $re, $gl) = $wval->($word);
    my $bol = $l > 0 ? rindex($sk, "\n", $l - 1) + 1 : 0;
    if ($gl && $word !~ /\A(?:\[\[|\]\]|\(\(?|\)\)?|\{|\}|!)\z/ && $word !~ /\A[A-Za-z_][A-Za-z0-9_]*(?:\[[^\]]*\])?\+?=/ && $pre_ok->(substr($sk, $bol, $l - $bol))) {
      for my $nm (@XN) {
        if ($nm =~ /\A(?:$re)\z/i) { push @bad, "$f:" . $lnof->($l) . ": a word in command position whose pattern or brace expansion could name a Coq executable ($nm), its last path component's pattern: $word"; last }
      }
    }
    if ($hq) {
      while ($v =~ /(?<![A-Za-z0-9_])$X(?![A-Za-z0-9_])/g) {
        my ($p0, $nm) = ($-[0], $&); next if $v eq $nm;
        next unless substr($v, $p0 + length $nm, 1) =~ /\A(?:[\s;&|)]|)\z/;   # the name is the whole command word
        $p0-- while $p0 > 0 && substr($v, $p0 - 1, 1) !~ /[\s;&|(){}!]/;   # the start of the token that holds it
        (my $b = substr($v, 0, $p0)) =~ s/\A.*\n//s;
        if ($pre_ok->($b)) { push @bad, "$f:" . $lnof->($l) . ": a quoted word whose value, its quotes joined, holds a command line naming a Coq executable (another shell or eval could run it): " . substr($word, 0, 60); last }
      }
    }
  }
  # version 20 (brief §3.3; review 19, R19C-1 LOW): EVERY WORD IN COMMAND POSITION IS A LITERAL. Version 19 read
  # each word's value with every expansion as any text, and so passed a Coq executable's name BUILT by one
  # (`"${:-coqc}"`, `co${:-qc}`, `${(L):-COQC}`, `$(print -n co)qc`, `co$(print -n qc)`: review 19's m02, m13-m19,
  # and its row qhole, a build.sh line running coqc without -q while the log said -q on every call). Now a word in
  # command position (as pre_ok reads it, and after a case pattern's `)`) whose innermost construct is a command
  # list (the top, a `$(...)` or `( ... )`, a case arm) must be, once its quotes and backslashes are removed, a
  # literal: no `$` (a parameter, an arithmetic or a command substitution, quoted or not), no backtick, no unquoted
  # pattern, brace, tilde, `#`, `!` or leading `=` (EQUALS) character, nothing of `<(`, `>(` or `=(` (every such
  # word holds `(`), unless it is exactly `$NAME`, `${NAME}`, `"$NAME"` or `"${NAME}"` with NAME on @ALLOW, a list
  # of build.sh's own variables (empty in version 20: build.sh and mutants/mutants.sh name every command
  # literally). Words inside `(( ))`, `$(( ))`, `[[ ]]`, `${...}` and an array's `name=( ... )` are not command
  # words; reserved words and `[[ ]] (( )) { } ! ( )` are not checked; a case pattern (a word a `)` follows) is not
  # a command. Each distinct literal command word is printed (a "W" line) for the build's tool lines.
  my @ctx = ('T') x $n;   # T the top, P $( ) or ( ), K a case's arms: command lists; A (( )) $(( )), C [[ ]], B ${ }, L name=( )
  my @copen = (0) x $n;   # where the innermost command list opens (its pre_ok text starts there or at the line's start)
  my @gclose;   # a `)`, `))` or `]]` closing a word-initial `(`, `((` or `[[` (zsh's short forms: a command may follow it)
  my (@capt, @eqps);   # version 22 (rule 3): inside a command or process substitution (its output a value or a file); each =( )
  {
    my @cs = (['T', 0, 0]);
    my $wstart = sub { my $j = shift; $j == 0 || substr($sk, $j - 1, 1) =~ /[\s;&|(!]/ };
    my $wend = sub { my $j = shift; $j >= $n || substr($sk, $j, 1) =~ /[\s;&|)]/ };
    for (my $j = 0; $j < $n; $j++) {
      my $ty = $cs[-1][0]; $ctx[$j] = $ty; $copen[$j] = $cs[-1][2]; $capt[$j] = (grep { $_->[4] } @cs) ? 1 : 0;
      next unless $x[$j] eq 'c';
      my $c = substr($sk, $j, 1);
      if (substr($sk, $j, 3) eq '$((') { push @cs, ['A', 2, $cs[-1][2]]; $ctx[$j + 1] = $ctx[$j + 2] = 'A'; $j += 2; next }
      if (substr($sk, $j, 2) eq '((' && $ty =~ /[TPK]/ && $wstart->($j)) { push @cs, ['A', 2, $cs[-1][2], 1]; $ctx[$j + 1] = 'A'; $j++; next }
      if (substr($sk, $j, 2) eq '$(') { push @cs, ['P', 1, $j + 2, undef, 1]; $ctx[$j + 1] = 'P'; $j++; next }
      if (substr($sk, $j, 2) eq '${') { push @cs, ['B', 1, $cs[-1][2]]; $ctx[$j + 1] = 'B'; $j++; next }
      if ($ty =~ /[TPK]/ && substr($sk, $j, 2) eq '[[' && $wstart->($j) && $wend->($j + 2)) { push @cs, ['C', 0, $cs[-1][2]]; $ctx[$j + 1] = 'C'; $j++; next }
      if ($ty eq 'C') { if (substr($sk, $j, 2) eq ']]' && $wstart->($j) && $wend->($j + 2)) { pop @cs; $j++; $gclose[$j] = 1 } next }
      if ($ty eq 'B') { if ($c eq '{') { $cs[-1][1]++ } elsif ($c eq '}') { pop @cs unless --$cs[-1][1] } next }
      if ($ty =~ /[TPK]/ && $wstart->($j)) {   # case ... esac
        if (substr($sk, $j) =~ /\Acase(?=[\s;])/) { push @cs, ['K', 0, $cs[-1][2]]; $j += 3; next }
        if ($ty eq 'K' && substr($sk, $j) =~ /\Aesac(?=[\s;)]|\z)/) { pop @cs; $j += 3; next }
      }
      if ($c eq '(') {
        my $pc = $j > 0 ? substr($sk, $j - 1, 1) : '';
        if ($ty =~ /[TPK]/ && $pc eq '=' && substr($sk, 0, $j - 1) =~ /[A-Za-z0-9_\]]\+?\z/) { push @cs, ['L', 1, $cs[-1][2]] }   # name=( ): an array
        elsif ($ty =~ /[TPK]/ && $pc =~ /[<>=]/) { push @cs, ['P', 1, $j + 1, undef, 1]; push @eqps, $j - 1 if $pc eq '=' }   # <( ) >( ) =( ): a process substitution
        elsif ($ty =~ /[TP]/ && $wstart->($j)) { push @cs, ['P', 1, $j + 1, 1] }   # a subshell
        elsif ($ty eq 'K' && $wstart->($j)) { }   # a case pattern's ( or a subshell in an arm: the arm is a command list
        elsif ($ty =~ /[TPK]/) { push @cs, ['L', 1, $cs[-1][2]] }   # inside a word: a glob's group or qualifier
        else { $cs[-1][1]++ }   # inside (( )) or name=( ): nested
        next;
      }
      if ($c eq ')') { if ($ty =~ /[APL]/ && !--$cs[-1][1]) { my $g = $cs[-1][3]; pop @cs; $gclose[$j] = 1 if $g } next }
    }
  }
  # version 20, fix part (R20D-3): a glob qualifier e or + runs code (`*(e:'cmd':)`, `*(+fn)`): a parenthesized group in
  # code that ends a word (after a word character, not $( <( >( =( (( or a word-initial subshell or array), holds
  # no | (an alternation) and holds e or +, is refused
  for my $j (1 .. $n - 1) {
    next unless $x[$j] eq 'c' && substr($sk, $j, 1) eq '(' && $ctx[$j] =~ /[TPKL]/;
    next if substr($sk, $j - 1, 1) =~ /[\s;&|(!<>=\$\{]/;
    my ($d, $e) = (0, -1);
    for my $q ($j .. $n - 1) { next unless $x[$q] eq 'c'; my $ch = substr($sk, $q, 1); if ($ch eq '(') { $d++ } elsif ($ch eq ')') { unless (--$d) { $e = $q; last } } }
    next if $e < 0;
    next unless $e + 1 >= $n || substr($sk, $e + 1, 1) =~ /[\s;&|)<>]/;
    my $in = substr($sk, $j + 1, $e - $j - 1);
    next if $in =~ /\|/;
    push @bad, "$f:" . $lnof->($j) . ": a glob qualifier e or + (it runs code): (" . substr($in, 0, 40) . ")" if $in =~ /[e+]/;
  }
  my $lit = sub {   # the word's value once quotes and backslashes are removed, or undef if it holds an expansion
    my $w = shift; my ($v, $k, $L) = ('', 0, length $w);
    while ($k < $L) {
      my $ch = substr($w, $k, 1);
      if ($ch eq "'") { my $e = index($w, "'", $k + 1); return undef if $e < 0; $v .= substr($w, $k + 1, $e - $k - 1); $k = $e + 1; next }
      if ($ch eq '"') {
        $k++;
        while ($k < $L && substr($w, $k, 1) ne '"') {
          my $c2 = substr($w, $k, 1);
          if ($c2 eq '\\') { $v .= substr($w, $k + 1, 1); $k += 2; next }
          return undef if $c2 eq '$' || $c2 eq '`';
          $v .= $c2; $k++;
        }
        return undef if $k >= $L; $k++; next;
      }
      if ($ch eq '\\') { $v .= substr($w, $k + 1, 1); $k += 2; next }
      return undef if $ch =~ /[\$`*?\[\]{}()~^#!<>|;&]/ || ($ch eq '=' && $k == 0);
      $v .= $ch; $k++;
    }
    return $v;
  };
  my %RES = map { $_ => 1 } qw(if then elif else fi for foreach while until do done case esac select function repeat time coproc nocorrect noglob exec command builtin - in { } [[ ]] (( )) ! ( ));
  my @nonlit;
  for (my $j = 0; $j < $n; ) {
    my $sep = sub { my $q = shift; $x[$q] eq 'm' || $x[$q] eq 'h' || ($x[$q] eq 'c' && $ctx[$q] ne 'B' && substr($sk, $q, 1) =~ /[\s;&|()<>]/) };
    if ($sep->($j)) { $j++; next }
    my $l = $j; $j++ while $j < $n && !$sep->($j);
    next unless $ctx[$l] =~ /[TPK]/;
    my $word = substr($sk, $l, $j - $l);
    next if $word =~ /\A(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})\z/ && $j < $n && substr($sk, $j, 1) =~ /[<>]/;   # version 20, fix part: an fd number
    my $bol = $l > 0 ? rindex($sk, "\n", $l - 1) + 1 : 0; $bol = $copen[$l] if $copen[$l] > $bol; my $pre = substr($sk, $bol, $l - $bol);
    my $pe = $l - 1; $pe-- while $pe >= $bol && substr($sk, $pe, 1) =~ /\s/;
    my $cmdpos = $pre_ok->($pre) || ($ctx[$l] eq 'K' && $pre =~ /\)\s*\z/) || ($pe >= $bol && $gclose[$pe]) || $pre =~ /(?:\A|\s)repeat\s+\S+\s*\z/;
    next unless $cmdpos;
    if ($word eq 'command') {   # version 21, fix part (the design check's R21D-5 LOW): command -p searches zsh's default path, not PATH
      my ($rest) = substr($sk, $j) =~ /\A([^\n;&|]*)/;
      for my $o (split ' ', $rest) { last if $o eq '--' || $o !~ /\A-/; if ($o =~ /p/) { push @bad, "$f:" . $lnof->($l) . ": command -p (it searches zsh's default path, not PATH, for the command: the file the tool lines print is not the one run): not used here"; last } }
    }
    next if $RES{$word};
    if ($word =~ /\A([A-Za-z_][A-Za-z0-9_]*)(?:\[.*?\])?\+?=/) {   # an assignment, unless to zsh's tables of what a word runs
      push @bad, "$f:" . $lnof->($l) . ": an assignment to zsh's table of functions, aliases, commands or builtins (it changes what a command word runs): $word" if $1 =~ /\A(?:functions|aliases|galiases|saliases|commands|builtins|dis_functions|dis_aliases|dis_galiases|dis_saliases|dis_builtins|reswords|dis_reswords|functions_source|options)\z/;
      # version 23 (rule 3, READS-BY-NAME): an assignment to a parameter zsh sets (SECONDS, RANDOM, LINENO, ... are integers, whose
      # assigned value zsh evaluates as arithmetic, reading the names it holds) is refused; every other name is one this file assigns
      push @bad, "$f:" . $lnof->($l) . ": an assignment to $1, a parameter zsh sets (an integer one evaluates the value as arithmetic, reading the parameters it names): rule 3 (READS-BY-NAME)" if $RBN{$1} && !$PROT{$1};   # %PROT's: rule (g), its fixed forms
      $asg{$1} = 1;
      next;
    }
    my $after = substr($sk, $j); next if $ctx[$l] eq 'K' && $after =~ /\A[ \t]*\)/;   # a case pattern
    if ($after =~ /\A[ \t]*\([ \t]*\)/) { my $fv = $lit->($word); if (defined $fv) { $fn{$fv} = $fnf{$f}{$fv} = 1; push @fdef, [$fv, $j] } next }   # a function's definition (version 21, fix part: its name printed, an F line; version 22: where its body begins)
    my $v = $lit->($word);
    # version 21, fix part (the design check's R21D-4 LOW): a literal command word holding a byte outside printable ASCII
    # is refused (APFS folds U+212A KELVIN SIGN to k, and so runs coqchk for `coqch\x{212A}`, which the ASCII name tests
    # passed; the command-word rule, by file, refused it too)
    if (defined $v && $v =~ /[^\x21-\x7e]/) { push @bad, "$f:" . $lnof->($l) . ": a command word holding a byte outside printable ASCII (a file system that folds case can fold it to an ASCII letter): $word"; next }
    # version 21, fix part (the design check's R21D-5 LOW): a command word holding a / runs the file that path names from
    # the working directory, which is the build directory only at build.sh's top level (its one top-level cd, counted
    # below): elsewhere (a subshell, a $(...), mutants.sh) it must be an absolute path
    if (defined $v && $v =~ m{/} && $v !~ m{\A/} && ($ctx[$l] ne 'T' || $f !~ m{(?:\A|/)build\.sh\z})) {
      push @bad, "$f:" . $lnof->($l) . ": a relative path as a command word outside build.sh's top level (where it runs depends on a cd the by-file check does not see): $word"; next;
    }
    $tcd++ if defined $v && $v eq 'cd' && $ctx[$l] eq 'T' && $f =~ m{(?:\A|/)build\.sh\z};
    # version 22 (rule 1): the two fixed forms the pinning needs, each once per file: zsh's command table pinned from the pin
    # table's array (build.sh's pinh, mutants.sh's mh), and zsh/stat's zstat alone loaded (no other module, no other builtin);
    # version 22, fix part (B R22D-1): and zsh/mapfile's mapfile alone, with which zsh reads a pinned file's bytes (the launcher test)
    if (defined $v && ($v eq 'hash' || $v eq 'zmodload')) {
      my ($rest) = substr($sk, $j) =~ /\A([^\n;&|]*)/;
      my $ok = $v eq 'hash' ? $rest =~ /\A[ \t]+--[ \t]+"\$\{(pinh|mh)\[\@\]\}"[ \t]*\z/ : $rest =~ /\A[ \t]+-F[ \t]+zsh\/(?:stat[ \t]+b:zstat|mapfile[ \t]+p:mapfile)[ \t]*\z/;
      my $fk = $v eq 'hash' ? "$f $v" : "$f $v " . ($rest =~ /mapfile/ ? 'mapfile' : 'stat');
      if ($ok && $ctx[$l] eq 'T' && !$fixed{$fk}++) { $fixedat{$fk} = $l; next }
    }
    # version 24 (rule 2; review 23's verification, R23VT-3 LOW): the inherited process state. umask is used in two forms alone,
    # `umask 022` (it sets the mask) and `$(umask)` (it prints the caller's), and ulimit in one, `$(ulimit -a)` (it prints the
    # limits and sets none); every other form of either (a mask or a limit set from a value, -S, -H, a limit raised or lowered) is refused
    if (defined $v && ($v eq 'umask' || $v eq 'ulimit')) {
      my ($rest) = substr($sk, $j) =~ /\A([^\n;&|]*)/;
      my $ok = $v eq 'umask' ? ($rest =~ /\A[ \t]+022[ \t]*\z/ || ($rest =~ /\A\)/ && substr($sk, $l - 2, 2) eq '$(')) : ($rest =~ /\A[ \t]+-a\)/ && substr($sk, $l - 2, 2) eq '$(');
      push @bad, "$f:" . $lnof->($l) . ": $v in a form other than `umask 022`, `\$(umask)` and `\$(ulimit -a)` (it would set a mask or a limit from a value this check does not read): rule 2 (version 24)" unless $ok;
    }
    if (defined $v && $v =~ /\A(?:alias|unalias|hash|unhash|rehash|enable|disable|functions|unfunction|autoload|zmodload|eval|source|\.|emulate|setopt|unsetopt|sched|zle|bindkey|let)\z/) {
      push @bad, "$f:" . $lnof->($l) . ": a command that changes what a later command word runs, or runs a string as code ($v): not used here"; next;
    }
    if (defined $v && $v eq 'trap') {   # version 21 (review 20's r113: `trap 'co${:-qc} x.v' EXIT`): a trap's string is code
      my ($rest) = substr($sk, $j) =~ /\A([^\n;&|]*)/;
      $rest =~ /\A[ \t]+'rm -rf \$tmpd?'[ \t]+EXIT[ \t]*\z/ and $trapf{$f} = 1 or push @bad, "$f:" . $lnof->($l) . ": a trap whose string is not 'rm -rf \$tmpd' or 'rm -rf \$tmp' with EXIT (a trap runs its string as code, which this check does not read): trap" . substr($rest, 0, 60);
    }
    if (defined $v && $v =~ m{(?:\A|/)env\z}) {   # version 20, fix part: env -S runs a string as a command line, env -P searches another path
      my ($rest) = substr($sk, $j) =~ /\A([^\n;&|]*)/;
      for my $o (split ' ', $rest) {
        last if $o eq '--' || ($o !~ /\A-/ && $o !~ /=/);
        if ($o =~ /\A-[^-=]*[SP]/) { push @bad, "$f:" . $lnof->($l) . ": env -S or -P (a string run as a command line, or another path searched for the command): not used here"; last }
      }
    }
    # VERSION 22, FIX PART (the design check of part 1, B R22D-2 LOW): EVERY BUILTIN IS DERIVED (%ZB, from zshbuiltins(1)), and
    # the scripts may use only %BOK, each in the forms below: version 22's part 1 listed builtins by hand, and which, whence -f,
    # type -f, where, set, typeset -p and -m and local -p printed a function's body or WORDCHARS's value, a $ among them, from
    # which a value built a coqc call without -q past the check (this part's w01-w10 [M: ~/.cache/lp-ai0c/v22/fix/build/qc/]);
    # and a builtin's NAME argument must be a literal identifier that no assignment may target (%PROT, derived): set -A $p,
    # typeset -g "${m[1]}[cat]"=..., read "commands[cat]" set zsh's command table to a Coq executable run as cat without -q
    # (t01-t04) and PATH to a directory of the script's (x01, x02, the design check's p16, p21-p23)
    if (defined $v && $ZB{$v} && !$BOK{$v}) { push @bad, "$f:" . $lnof->($l) . ": the builtin $v, which the scripts do not use (every builtin zshbuiltins(1) lists is refused but the derived allow-list: what $v prints or changes, a function's body, a parameter's value, an option, zsh's tables, is not read here): rule 3"; next }
    if (defined $v && $v =~ /\A(?:set|whence|typeset|local|export|unset|read|zstat)\z/) {
      my ($rest) = substr($sk, $j) =~ /\A([^\n;&|]*)/;
      1 while $rest =~ s/\([^()]*\)//;   # an array value name=( ... ) and every flag group: only the names are read here
      my @aw = $rest =~ /((?:'[^']*'|"(?:[^"\\]|\\.)*"|\\.|[^\s'"\\])+)/g; my @w2;
      for (my $q = 0; $q < @aw; $q++) {
        last if $aw[$q] =~ /\A[})]\z/;
        if ($aw[$q] =~ /\A(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})?(?:&>>|&>|>>|>&|<&|<<<|<>|>\||>!|<|>)\z/) { $q++; next }
        next if $aw[$q] =~ /\A(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})?[<>]/;
        push @w2, $aw[$q];
      }
      my $isb = $f =~ m{(?:\A|/)build\.sh\z}; my $why;
      my $nmok = sub {   # a name argument: (its identifier, or undef and why)
        my $w = shift; my ($k, $inq, $L) = (0, '', length $w);
        for (; $k < $L; $k++) { my $ch = substr($w, $k, 1); if ($inq) { $inq = '' if $ch eq $inq; next } if ($ch eq "'" || $ch eq '"') { $inq = $ch; next } if ($ch eq '\\') { $k++; next } last if $ch eq '=' }
        my $pv = $lit->(substr($w, 0, $k));
        return (undef, "a name that is not a literal (zsh builds it at run time, so it can name any parameter): $w") unless defined $pv && $pv =~ /\A([A-Za-z_][A-Za-z0-9_]*)(\[[^\]]*\])?\+?\z/;
        # version 23, fix part (the design check of part 1, B R23D-2 LOW): a name argument's SUBSCRIPT is evaluated as arithmetic
        # (unset 'a[x]', typeset 'a[x]'=2, export, read -r 'a[x]', zstat -A 'a[x]' read x, and run the code a value x names holds
        # [M: ~/.cache/lp-ai0c/v23/fix/derive/out/measured.tsv]): the scripts use none, so a subscript in a name argument is refused
        return (undef, "a name argument with a subscript ($w: zsh evaluates the subscript as arithmetic, reading the parameters it names: rule 3, READS-BY-NAME; not used here)") if defined $2;
        return ($1, undef);
      };
      if ($v eq 'set') { $why = "set other than `set -u` (set with no argument or + prints every parameter's value, WORDCHARS's holding a \$; set -A assigns a name)" unless "@w2" eq '-u' }
      elsif ($v eq 'whence') { for my $o (@w2) { last if $o eq '--' || $o !~ /\A-/; $why = "whence $o (only -p and -w: -f, -c, -v and -a print a function's body)" unless $o =~ /\A-[pw]+\z/ } }
      else {
        my (@nm, @opt); my $k = 0;
        while ($k < @w2) {
          my $o = $w2[$k];
          last if $o eq '--' && ++$k;
          last unless $o =~ /\A[-+]/;
          if ($v eq 'read' && $o =~ /\A-[ku]\z/ && $k + 1 < @w2 && $w2[$k + 1] =~ /\A[0-9]+\z/) { push @opt, $o; $k += 2; next }
          if ($v eq 'zstat' && $o =~ /\A-[HA]\z/ && $k + 1 < @w2) { push @opt, $o; push @nm, $w2[$k + 1]; $k += 2; next }
          if ($v eq 'zstat' && $o =~ /\A-[fF]\z/ && $k + 1 < @w2) { $k += 2; next }
          push @opt, $o; $k++;
        }
        my %okopt = (typeset => qr/\A-[Aagrx]+\z/, local => qr/\A-[Aagrx]+\z/, export => qr/\A\z/, unset => qr/\A\z/, read => qr/\A-(?:r|k|u)+\z/, zstat => qr/\A-(?:[gnNolLtTrs]+|[HA])\z/);
        my $fx = '';
        $fx = 'unsetm' if $v eq 'unset' && $isb && "@w2" eq "-m 'GIT_*'" && $ctx[$l] eq 'T';
        if ($v eq 'unset' && "@w2" eq '_' && $ctx[$l] eq 'T' && !$fixed{"$f unset_"}++) { $fx = 'unset_'; $fixedat{"$f unset_"} = $l }   # version 23 (rule 3)
        $fx = 'envclean' if $v eq 'export' && $isb && "@w2" eq '"$a"' && !$fixed{"$f export-a"}++;
        $fx = 'ropath' if $v eq 'typeset' && $isb && "@w2" eq '-r PATH path' && $ctx[$l] eq 'T' && !$fixed{"$f typeset-r-path"}++ && ($fixedat{"$f typeset-r-path"} = $l);
        $fx = 'rotmp' if $v eq 'typeset' && $isb && "@w2" eq '-r TMPPREFIX' && $ctx[$l] eq 'T' && !$fixed{"$f typeset-r-tmp"}++;
        $fx = 'path' if $v eq 'export' && $isb && "@w2" eq 'PATH=$HOME/.opam/l0-testing/bin:$PATH';
        unless ($fx) {
          for my $o (@opt) { $why //= "$v $o (a listing or printing form, or an option the scripts do not use: typeset -p, -m, -f and + print parameters' values)" unless $o =~ $okopt{$v} }
          # version 25 (rule 1; the decoding-site list): read without -r removes a backslash from what it reads and joins a line
          # that ends in one (a\x41b is read as ax41b [M: ~/.cache/lp-ai0c/v25/build/exp/dec/q.zsh]): every read here has -r
          $why //= "read without -r (it removes the backslashes of what it reads, so a value is not the bytes read: rule 1, version 25)" if $v eq 'read' && !grep({ /r/ } @opt);
          if ($v eq 'zstat') { $why //= "zstat with no -H or -A name" unless @nm } else { push @nm, @w2[$k .. $#w2] }
          $why //= "$v with no name (a listing form: it prints parameters' values)" if !@nm && $v ne 'zstat';
          for my $w (@nm) { my ($id, $e) = $nmok->($w); $why //= $e if $e; $why //= "$v names $id, which no assignment may target (a zsh/parameter table, zsh/mapfile's mapfile, or a parameter zsh uses: it changes what zsh runs, reads or writes)" if defined $id && $PROT{$id};
            $why //= "$v names $id, a parameter zsh sets (rule 3, READS-BY-NAME: an integer one evaluates what is assigned)" if defined $id && $RBN{$id};
            if (defined $id && $v ne 'unset') { $asg{$id} = 1; $assoc{$id} = 1 if ($v eq 'zstat' && grep({ $_ eq '-H' } @opt)) || grep({ /\A-[a-zA-Z]*A/ } @opt) } }
        }
      }
      if ($why) { push @bad, "$f:" . $lnof->($l) . ": $why: rule 3"; next }
    }
    # version 22 (rule 3; review 21, R21C-2): the commands that CREATE characters their arguments do not hold (the derived
    # table in build.sh's header): printf (its format's escapes and %b, %c, %q), print -f, -P, -b, -e, -s, -S, -v and -z, and
    # echo -e; print without -r (or -R) and echo process backslash escapes (\x24 is a $), refused where their output becomes
    # a value (below: inside a command substitution, in a pipeline, in a function called inside one)
    if (defined $v && $v eq 'printf') { push @bad, "$f:" . $lnof->($l) . ": printf (its format's escapes and its %b, %c and %q make characters its arguments do not hold, a \$ among them): rule 3" }
    if (defined $v && ($v eq 'print' || $v eq 'echo')) {
      my ($rest) = substr($sk, $j) =~ /\A([^\n;&|]*)/; my $os = '';
      for my $w (split ' ', $rest) { last if $w eq '--' || $w eq '-' || $w !~ /\A-[A-Za-z]+\z/; $os .= substr($w, 1) }
      if ($v eq 'print' && $os =~ /([fPbesSvz])/) { push @bad, "$f:" . $lnof->($l) . ": print -$1 (it makes characters its arguments do not hold, or assigns or pushes its output): rule 3" }
      if ($v eq 'echo' && $os =~ /e/) { push @bad, "$f:" . $lnof->($l) . ": echo -e (escapes): rule 3" }
      push @escsite, [$l, $j, $v] unless ($v eq 'print' && $os =~ /[rR]/) || ($v eq 'echo' && $os =~ /E/);
      # VERSION 25, RULE 1 (brief sections 0.1 and 1.1; review 24, R24T-1 MEDIUM: echo printed a PATH value's literal backslash-n
      # backslash-c as a new-line and the end of its output, and the pin line of a wrapper perl showed the installation's perl
      # record): EVERY LINE IS WRITTEN BY A PRIMITIVE THAT WRITES ITS ARGUMENTS VERBATIM. echo, and print without -r, decode
      # backslash escapes inside the values they print, anywhere, not only where their output becomes a value: echo is refused,
      # and print must have -r, no option but r, n and l, and -- before its arguments (a value that begins with - would be read
      # as print's options); printf is refused above in every form (rule 3, version 22: its format's escapes), so no format here
      # holds a value. Per file, as the by-file comparison (K32): each refusal names its file and line (K35)
      if ($v eq 'echo') { push @bad, "$f:" . $lnof->($l) . ": echo (it decodes backslash escapes inside the values it prints: \\n a new-line, \\c the end of its output; write print -r --): rule 1 (version 25)" }
      if ($v eq 'print') {
        my ($o2, $dd) = ('', 0);
        for my $w (split ' ', $rest) { if ($w eq '--') { $dd = 1; last } last if $w !~ /\A-[A-Za-z]+\z/; $o2 .= substr($w, 1) }
        push @bad, "$f:" . $lnof->($l) . ": print with the options '$o2' and " . ($dd ? '' : 'no ') . "-- before its arguments: print must have -r, no option but r, n and l, and -- (print without -r decodes backslash escapes inside the values it prints, and a value that begins with - is read as an option): rule 1 (version 25)" unless $o2 =~ /r/ && $o2 !~ /[^rnl]/ && $dd;
      }
    }
    push @calls, [$v, $l] if defined $v;
    if (defined $v && $ARGARITH{$v}) { my ($rest) = substr($sk, $j) =~ /\A([^\n;&|)}]*)/; my @aw = split ' ', $rest; shift @aw if $v eq 'shift' && @aw && $aw[0] eq '-p'; push @argar, [$aw[0], $l] if @aw;
      # version 23, fix part (B R23D-2 LOW): shift's NAME arguments (shift [n] name ...: it shifts the array a name names, an
      # assignment through a name) are refused: the scripts use shift and shift N alone
      if ($v eq 'shift' && @aw > 1 && $aw[1] !~ /\A(?:[0-9]*>|[0-9]*<|\})/) { push @bad, "$f:" . $lnof->($l) . ": shift with a name argument ($aw[1]: shift [n] name shifts the array its name names, an assignment through a name): rule 3 (READS-BY-NAME); not used here" } }
    if (defined $v) { $ncw++; $cw{$v} = $cwf{$f}{$v} = 1 unless $v =~ /\A-/; next }   # (version 20, fix part: an option word after a runner is no program)
    my ($nm) = $word =~ /\A"?\$\{?([A-Za-z_][A-Za-z0-9_]*)\}?"?\z/;
    if (defined $nm && grep { $_ eq $nm } @ALLOW) { push @nonlit, $word; next }
    push @bad, "$f:" . $lnof->($l) . ": a word in command position that is not a literal (an expansion, a substitution or a pattern: only a literal word, or a plain \$NAME on the allow-list, may name a command): $word";
  }
  $nnl += @nonlit;
  # VERSION 24, RULE 2 (brief section 0.2; review 23, R23C-2 = R23T-1 LOW, the evidence's O1): THIS FILE'S OWN LIST. Version 22
  # compared the UNION of both scripts' command words with build.sh's PINW, so a word that build.sh pins and mutants.sh does not
  # (head: mutants.sh hashed nine names and ran head at four lines, "command not found" under PATH's one empty directory) passed.
  # Each file's command words are now printed by file (V lines; its functions G, its EXIT trap T), with the list ITS OWN hash line
  # pins, read from its text (an H line): the array of the fixed line hash -- "${A[@]}" must be assigned twice in the file, A=()
  # and A+=("$w=...), the second inside the one `for w in LIST; do` loop that follows the first (no done and no assignment to w
  # between them), LIST being literal words or $NAME for a NAME this file assigns once, NAME=(literal words). build.sh compares
  # each file's words with that file's list (below the token check). What this reads is the file's TEXT: that the loop's body
  # hashes each word under its own name is the code's (build.sh's one line; mutants.sh's "$w=$r")
  if (exists $fixedat{"$f hash"}) {
    my $why; my @hw;
    my ($arr) = substr($sk, $fixedat{"$f hash"}, 60) =~ /\Ahash[ \t]+--[ \t]+"\$\{(pinh|mh)\[\@\]\}"/;
    if (!defined $arr) { $why = "its hash line names no array" }
    else {
      my (@set, @add); push @set, $-[0] while $sk =~ /(?<![A-Za-z0-9_{\$])\Q$arr\E=\(\)/g; push @add, $-[0] while $sk =~ /(?<![A-Za-z0-9_{\$])\Q$arr\E\+=\("\$w=/g;
      my $all = () = $sk =~ /(?<![A-Za-z0-9_{\$])\Q$arr\E(?:\[[^\]\n]*\])?\+?=/g;
      if (@set != 1 || @add != 1 || $all != 2 || $set[0] > $add[0] || $add[0] > $fixedat{"$f hash"}) { $why = "$arr, the array its hash line pins, is assigned $all times, not once as $arr=() and then once as $arr+=(\"\$w=...\") before that line" }
      else {
        my $mid = substr($sk, $set[0], $add[0] - $set[0]);
        my @for = $mid =~ /(?<![A-Za-z0-9_])for[ \t]+w[ \t]+in[ \t]+([^\n;]*);[ \t]*do(?![A-Za-z0-9_])/g;
        if (@for != 1 || $mid =~ /(?<![A-Za-z0-9_])done(?![A-Za-z0-9_])/ || $mid =~ /(?<![A-Za-z0-9_{\$])w(?:\[[^\]\n]*\])?\+?=/) { $why = "between $arr=() and $arr+=( there is not exactly one `for w in ...; do`, with no done and no assignment to w" }
        else {
          my $list = $for[0];
          if ($list =~ /\A\$([A-Za-z_][A-Za-z0-9_]*)[ \t]*\z/) {
            my $nm = $1; my @as = $sk =~ /(?<![A-Za-z0-9_{\$])\Q$nm\E(?:\[[^\]\n]*\])?\+?=/g; my @lv = $sk =~ /(?<![A-Za-z0-9_{\$])\Q$nm\E=\(([^()\n]*)\)/g;
            if (@as != 1 || @lv != 1) { $why = "$nm, the list its loop pins, is not assigned exactly once, as $nm=(literal words)" } else { $list = $lv[0] }
          }
          unless ($why) { for my $w (split ' ', $list) { if ($w =~ /\A"?([a-z][a-z0-9]*)"?\z/) { push @hw, $1 } else { $why = "the list its loop pins holds a word that is not a literal name: $w" } } }
          $why //= "the list its loop pins is empty" unless @hw;
        }
      }
    }
    if ($why) { push @bad, "$f: the list this file's hash line pins cannot be read from its text ($why): rule 2 (version 24)" } else { $hown{$f} = [$arr, @hw] }
  }
  while ($s =~ /(?<![A-Za-z0-9_])$X(?![A-Za-z0-9_])/g) {
    push @bad, "$f:" . $lnof->($-[0]) . ": in a here-document body: $&" if $x[$-[0]] eq 'h';
  }
  while ($sk =~ /(?<![A-Za-z0-9_])($X)(?![A-Za-z0-9_])/g) {
    my ($w, $p) = ($1, $-[0]); my $ln = $lnof->($p); my $save = pos($sk);
    if ($x[$p] eq 'c') {
      my $l = $p; $l-- while $l > 0 && substr($sk, $l - 1, 1) !~ /[\s;&|()<>{}]/;
      my $r = $p + length $w; $r++ while $r < $n && substr($sk, $r, 1) !~ /[\s;&|()<>{}]/;
      my $word = substr($sk, $l, $r - $l);
      if ($word ne $w) { push @bad, "$f:$ln: not a bare command word: $word"; pos($sk) = $save; next }
      my $bol = $l > 0 ? rindex($sk, "\n", $l - 1) + 1 : 0;
      unless ($pre_ok->(substr($sk, $bol, $l - $bol))) { push @bad, "$f:$ln: not in command position (an indirect use): " . substr($sk, $bol, $r - $bol); pos($sk) = $save; next }
      my ($arg) = substr($sk, $r) =~ /\A[ \t]+(\S+)/; $arg //= '';
      if ($w ne lc $w) { push @bad, "$f:$ln: a Coq executable's name in another case, $w (a file system that ignores case runs " . lc($w) . ": review 20's R20C-1)"; pos($sk) = $save; next }
      if ($w eq $C) { $nc++; $arg eq '-q' or push @bad, "$f:$ln: the first argument is '$arg', not -q: " . substr($sk, $bol, $r - $bol + 40) }
      elsif ($w eq $K) { $nk++; $arg =~ /\A(?:--version|-where|-silent)\z/ or push @bad, "$f:$ln: the first argument is '$arg', not --version, -where or -silent" }
      else { push @bad, "$f:$ln: another Coq executable: $w" }
    } else {
      my $o = $p; $o-- while $o > 0 && $x[$o - 1] eq 'q';
      if ($o + 1 == $p) {
        my $bol = $o > 0 ? rindex($sk, "\n", $o - 1) + 1 : 0;
        if ($pre_ok->(substr($sk, $bol, $o - $bol))) { push @bad, "$f:$ln: a quoted command word: " . substr($sk, $bol, $p + length($w) - $bol); pos($sk) = $save; next }
        # version 19 (B R18D-4; version 18 part 3's rule, verified): a quoted string that BEGINS with the name
        # and white space reads as a command line that another shell, eval or a here-string could run
        if (substr($sk, $p + length($w), 1) =~ /\s/) { push @bad, "$f:$ln: a quoted string that begins with a Coq executable's name and white space (a command line another shell or eval could run): " . substr($sk, $o, length($w) + 20); pos($sk) = $save; next }
      }
      $nm++;
    }
    pos($sk) = $save;
  }
  # VERSION 22, RULE 3 (brief §0.3; review 21, R21C-2 LOW): THE TOKEN CHECK CLOSED RELATIVE TO A DERIVED LIST OF
  # TRANSFORMATIONS (build.sh's header: the table derived from zsh 5.9's zshexpn, zshparam, zshbuiltins and zshmisc). Code in
  # a value zsh evaluates later (arithmetic, a subscript, a parameter name read by (P)) runs only through a substitution, a $
  # or a backtick in that value. So no value built from text written here may hold one: (a) the features that CREATE a
  # character their input does not hold are refused (the flags below, printf, print's and echo's escapes where their output
  # becomes a value); (b) every literal $ written here (in single quotes, escaped, or one that begins no expansion) must be in
  # the arguments of an external program (its output is run-time data, the class this check does not see), in [[ ]], in a
  # here-document body (a file only an external program reads) or in an EXIT trap's fixed string; (c) no zsh-provided
  # parameter whose value can hold one (WORDCHARS holds $ and ( [M]; the functions table holds build.sh's own bodies) is
  # read, nor $_ (the last argument of the last command, a literal $ an external program was given); (d) no expansion
  # assigns (name=, name:=, name::=); and the composing features (joins, splits, slices, replacements, case, sorting,
  # padding with written text, concatenation) are allowed: their output holds only their input's characters
  my $cmdof = sub {   # $p: (the literal command word of the simple command holding $p, or undef and why not)
    my $p = shift; my $o = $copen[$p]; my $st = $o;
    for (my $j = $p - 1; $j >= $o; $j--) {
      next unless $x[$j] eq 'c' && $copen[$j] == $o && $ctx[$j] =~ /[TPK]/;
      if (substr($sk, $j, 1) =~ /[;&|\n]/) { $st = $j + 1; last }
    }
    my $sep = sub { my $q = shift; $x[$q] eq 'c' && $copen[$q] == $o && $ctx[$q] =~ /[TPK]/ };
    my @w; my $j = $st;
    while ($j < $n) {
      $j++ while $j < $n && $sep->($j) && substr($sk, $j, 1) =~ /[ \t]/;
      last if $j >= $n || ($sep->($j) && substr($sk, $j, 1) =~ /[;&|\n]/);
      my $a = $j; $j++ while $j < $n && !($sep->($j) && substr($sk, $j, 1) =~ /[ \t;&|\n]/);
      push @w, [$a, $j];
    }
    my %pre = map { $_ => 1 } (qw[if then else elif do while until ! time noglob nocorrect exec command builtin -], "{", "(");
    for (my $k = 0; $k < @w; $k++) {
      my ($a, $e) = @{$w[$k]}; my $t = substr($sk, $a, $e - $a);
      if ($a <= $p && $p < $e) {
        return (undef, "an assignment's value") if $t =~ /\A[A-Za-z_][A-Za-z0-9_]*(?:\[[^\]]*\])?\+?=/;
        return (undef, "a redirection's target") if $t =~ /\A(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})?[<>]/;
        return (undef, "a command word");
      }
      next if $t =~ /\A[A-Za-z_][A-Za-z0-9_]*(?:\[[^\]]*\])?\+?=/ || $pre{$t};
      next if $ctx[$a] eq 'K' && $t =~ /\)\z/ && $t !~ /\A\(/;   # a case arm's pattern
      if ($t =~ /\A(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})?(?:&>>|&>|>>|>&|<&|<<<|<>|>\||>!|<|>)\z/) { $k++; next }
      next if $t =~ /\A(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})?[<>]/;
      my $v = $lit->($t); return defined $v ? ($v, undef) : (undef, "the arguments of a command word that is not a literal");
    }
    return (undef, "no command word");
  };
  # (a) the parameter flags that create characters: # (a character from a code), % (prompt escapes), g and p (print's
  # escapes in the value or in a flag's argument), q (quoting, $'...' among its forms), V (a visible form: \M-$ for a byte
  # of 0xa4), ~ (a flag's argument read as a pattern); e (code) and ${~...} are refused above; version 23, fix part (the design
  # check of part 1, B R23D-1 LOW): and D, which writes a new-line, a tab or any control byte as $'\n' as q does (x$'\n'y), so a
  # value composed from text written here held a $ and ran a coqc without -q past the check; DERIVED by running every flag and
  # modifier of zshexpn(1) on every byte (~/.cache/lp-ai0c/v23/fix/derive/derive_create.py: the flags # D V g q and the modifier q
  # create a $; REFUSED-MODIFIERS: q, refused below)
  for (my $j = 0; $j + 2 < $n; $j++) {
    next unless substr($sk, $j, 3) eq '${(' && ($x[$j] eq 'c' || ($x[$j] eq 'q' && !$sq[$j] && !$esc[$j]));
    my $fl = $flagset->($sk, $j);
    if (!defined $fl) { push @bad, "$f:" . $lnof->($j) . ": a parameter flag group not read here: rule 3"; next }
    push @bad, "$f:" . $lnof->($j) . ": the parameter flag $1 (it creates characters the value does not hold: a character code, prompt or print escapes, quoting (\$'\\n' for a new-line: q and D), a visible form, or a pattern from a flag's argument): rule 3" if $fl =~ /([#%gpqDV~_])/;
    # version 25 (rule 1; the decoding-site list): Q too, which removes one level of quoting and so DECODES a value's $'...'
    # escapes (${(Q)x} of $'\x41\n' is A and a new-line [M: ~/.cache/lp-ai0c/v25/build/exp/dec/q.zsh]); not used here
    push @bad, "$f:" . $lnof->($j) . ": the parameter flag Q (it removes quoting, and so decodes a value's \$'...' escapes: a value printed after it is not the value's bytes): rule 1 (version 25)" if $fl =~ /Q/;
    # version 25, fix part (the design check of parts 1 and 2, B R25D-2 LOW): and b, which writes a backslash before each pattern
    # character of the value (~/.cache/lp-ai0c/v25/dcheck/build/qc/pp/: p63; the decoding-site list's row Z4 runs every flag); not used here
    push @bad, "$f:" . $lnof->($j) . ": the parameter flag b (it writes a backslash before each pattern character: a value printed after it is not the value's bytes): rule 1 (version 25, fix part)" if $fl =~ /b/;
    push @bad, "$f:" . $lnof->($j) . ": the parameter flag P (it reads the parameter its operand's VALUE names, any parameter, a refused one too): rule 3 (READS-BY-NAME)" if $fl =~ /P/;
  }
  # (a) print without -r and echo, where their output becomes a value: inside a command or process substitution, in a pipeline,
  # or in the body of a function called inside a substitution (and the functions those call)
  my %body;   # a function's body: [start, end) of its { ... }
  for my $d (@fdef) {
    my ($nm, $at) = @$d; my $b = index($sk, '{', $at); next if $b < 0; my ($dp, $e) = (0, -1);
    for my $q ($b .. $n - 1) { next unless $x[$q] eq 'c' && $ctx[$q] =~ /[TPK]/; my $ch = substr($sk, $q, 1); if ($ch eq '{') { $dp++ } elsif ($ch eq '}') { unless (--$dp) { $e = $q; last } } }
    $body{$nm} = [$b, $e] if $e > $b;
  }
  # version 24 (rule 2; K32): the by-file comparison counts a literal command word as "a function of that file" when the file
  # defines a function of that name ANYWHERE: mutants.sh with `head` run at one line and `head() { ... }` defined at its last
  # line passed the comparison and ran no head (command not found under PATH's one empty directory: this part's pair probe p16,
  # ~/.cache/lp-ai0c/v24/build/qc/pairs/). So: each function is defined once in its file, its definition starts a line with the
  # literal name (`name() {`), outside every other function's body, and no literal use of the name as a command word comes
  # before the definition in the file's text (a use inside an earlier function's body is refused too: conservative). All 38
  # definitions of the two files meet it. NOT read here (a LIMIT): a definition at a line's start INSIDE a compound command
  # (an if, a loop, a brace group) is taken as unconditional. As zsh itself parses the two files (each file's text made a
  # function's body and printed back by zsh), version 24: 24 of the 38 at the top level and build.sh's other 14 inside the
  # escape filter's brace group alone [M: ~/.cache/lp-ai0c/v24/build/derive/fnnest.txt]; version 25: mutants.sh's 8 at the
  # top level and build.sh's 30 inside the brace group that holds stage 2 (the filter's left side) alone, whose lines run in
  # order; none is inside an if, a loop, a case or another function [M: ~/.cache/lp-ai0c/v25/build/derive/fnnest.txt]
  for my $d (@fdef) {
    my ($nm, $at) = @$d; $fdn{$nm}++; $fd1{$nm} = $at unless exists $fd1{$nm};
    my $bol = rindex($sk, "\n", $at - 1) + 1;
    push @bad, "$f:" . $lnof->($at) . ": the function $nm is not defined at its line's start by its literal name, or is defined inside the body of another function (a function of this file must be that function wherever its name runs): rule 2 (version 24)"
      if substr($sk, $bol, $at - $bol) ne $nm || grep({ $_ ne $nm && $at > $body{$_}[0] && $at < $body{$_}[1] } keys %body);
  }
  for my $nm (sort keys %fdn) { push @bad, "$f: the function $nm is defined $fdn{$nm} times in this file, not once (a function of this file must be that function wherever its name runs): rule 2 (version 24)" if $fdn{$nm} != 1 }
  for my $c (@calls) { my ($v, $l) = @$c; push @bad, "$f:" . $lnof->($l) . ": $v, a function of this file, is used as a command word before the line that defines it (there the word would name no function, and under PATH's one empty directory no program): rule 2 (version 24)" if exists $fd1{$v} && $l < $fd1{$v} }
  my %incapt; for my $c (@calls) { my ($v, $l) = @$c; $incapt{$v} = 1 if $capt[$l] && $body{$v} }
  for (1 .. 50) { my $add = 0; for my $c (@calls) { my ($v, $l) = @$c; next if $incapt{$v} || !$body{$v}; for my $g (keys %incapt) { my ($b, $e) = @{$body{$g}}; if ($l > $b && $l < $e) { $incapt{$v} = 1; $add++; last } } } last unless $add }
  for my $es (@escsite) {
    my ($l, $j, $v) = @$es; my $why;
    $why = "inside a command or process substitution" if $capt[$l];
    unless ($why) { for my $g (keys %incapt) { my ($b, $e) = @{$body{$g}}; $why = "in the body of $g, which a command substitution runs" if $l > $b && $l < $e } }
    unless ($why) {   # a | of the same command list after it, before the command ends (a ; & or new-line of that list)
      for (my $q = $j; $q < $n; $q++) {
        next unless $x[$q] eq 'c' && $copen[$q] == $copen[$l] && $ctx[$q] =~ /[TPK]/;
        my $ch = substr($sk, $q, 1); last if $ch =~ /[;&\n]/;
        if ($ch eq '|') { if (substr($sk, $q + 1, 1) eq '|') { last } $why = "in a pipeline"; last }
      }
    }
    push @bad, "$f:" . $lnof->($l) . ": $v " . ($v eq 'print' ? 'without -r ' : '') . "$why (it processes backslash escapes, \\x24 a \$, and its output becomes a value): rule 3" if $why;
  }
  # (b) every literal $ written here
  for my $p (@lit) {
    next if $x[$p] eq 'm' || $x[$p] eq 'h' || $ctx[$p] eq 'C';
    my ($cw, $why) = $cmdof->($p);
    next if defined $cw && ($EXT{$cw} || $cw =~ m{\A/} || $cw eq 'trap');
    push @bad, "$f:" . $lnof->($p) . ": a literal \$ in " . ($why // "the arguments of $cw (a builtin, a function or a reserved word, whose words can become a parameter's value)") . ": rule 3 (an evaluated value runs code only through a \$ or a backtick, and none may come from text written here)";
  }
  # (c) the zsh-provided parameters whose value can hold a $ or a backtick, $_, and (d) an expansion that assigns
  for (my $p = 0; $p < $n; $p++) {
    next unless substr($sk, $p, 1) eq '$' && ($x[$p] eq 'c' || ($x[$p] eq 'q' && !$sq[$p] && !$esc[$p]));
    next if grep { $_ == $p } @lit;
    my $r = substr($sk, $p, 200); my ($fl, $nm) = ('', undef);
    if ($r =~ /\A\$\{(\([^)]*\))?[#+^=~]*([A-Za-z_][A-Za-z0-9_]*|[0-9]+|[#?\$!@*_-])/) { ($fl, $nm) = ($1 // '', $2) }
    elsif ($r =~ /\A\$([A-Za-z_][A-Za-z0-9_]*|[0-9]|[#?\$!@*_-])/) { $nm = $1 }
    next unless defined $nm;
    if ($nm eq '_') { push @bad, "$f:" . $lnof->($p) . ": \$_ (the last argument of the last command: a literal \$ given to an external program): rule 3"; next }
    if ($nm eq 'pipestatus' && $f =~ m{(?:\A|/)build\.sh\z} && $copen[$p] == 0 && substr($sk, ($p >= 7 ? $p - 7 : 0), 7) eq "\x0abps=(\x22" && substr($sk, $p, 17) eq '${pipestatus[@]}"' && !$fixed{"$f pipestatus"}++) { next }   # version 23 (rule 1): the escape filter's statuses, integers
    if ($SPECIAL{$nm}) { push @bad, "$f:" . $lnof->($p) . ": the zsh parameter $nm, whose value zsh sets or uses and which can hold a \$ or a backtick (WORDCHARS holds \$ and ( [M]): rule 3"; next }
    if ($TEXTTAB{$nm} && ($fl !~ /k/ || $fl =~ /v/) && $r !~ /\A\$\{[#+]/ && $ctx[$p] ne 'C') { push @bad, "$f:" . $lnof->($p) . ": the values of zsh's table $nm (text written in a script, \$ among it), read without (k): rule 3"; next }
    push @bad, "$f:" . $lnof->($p) . ": an expansion that assigns (\${name=...}, \${name:=...}, \${name::=...}): rule 3" if $r =~ /\A\$\{(?:\([^)]*\))?[#+^=~]*[A-Za-z_][A-Za-z0-9_]*(?:\[[^\]]*\])?::?=/ || $r =~ /\A\$\{(?:\([^)]*\))?[#+^=~]*[A-Za-z_][A-Za-z0-9_]*(?:\[[^\]]*\])?=/;
  }

  # (c') VERSION 23, RULE 3: READS-BY-NAME (the header's table; ~/.cache/lp-ai0c/v23/build/derive/derive_rbn.py). Every operand of a
  # feature that reads a parameter NAMED in it is found here, in code and in double quotes: (P) is refused above; each arithmetic
  # operand's bare identifiers must be names this file assigns, outside %RBN and %PROT (an associative array's subscript is a key,
  # and only %RBN is refused there; a subscript whose flags make it a pattern, r R i I k K, reads no name but in its n: and b:
  # expressions); :^ :^^ :* :| take a literal name this file assigns, outside %RBN; ~name names no %RBN parameter, and ~$... is
  # build.sh's ~$USERNAME alone
  my $close2 = sub { my ($o, $c, $at) = @_; my $d = 0;   # the index of the bracket closing the one at $at, or -1
    for (my $q = $at; $q < $n; $q++) { my $ch = substr($sk, $q, 1); if ($ch eq '\\') { $q++; next } if ($ch eq $o) { $d++ } elsif ($ch eq $c) { $d--; return $q if $d == 0 } }
    return -1 };
  my $unexp = sub {   # an operand's text with every ${...}, $(...) and $name removed (their values are values, not names) and quotes removed
    my $t = shift; my $out = ''; my $L = length $t;
    for (my $k = 0; $k < $L; ) {
      my $ch = substr($t, $k, 1); my $nx = substr($t, $k + 1, 1);
      if ($ch eq '\\') { $out .= '  '; $k += 2; next }
      if ($ch eq "'") { my $e = index($t, "'", $k + 1); $e = $L - 1 if $e < 0; $out .= ' ' x ($e - $k + 1); $k = $e + 1; next }
      if ($ch eq '"') { $out .= ' '; $k++; next }
      if ($ch eq '$' && ($nx eq '{' || $nx eq '(')) { my ($o, $c) = $nx eq '{' ? ('{', '}') : ('(', ')'); my $d = 0; my $e = $L - 1;
        for (my $q = $k + 1; $q < $L; $q++) { my $cq = substr($t, $q, 1); if ($cq eq '\\') { $q++; next } if ($cq eq $o) { $d++ } elsif ($cq eq $c) { $d--; if ($d == 0) { $e = $q; last } } }
        $out .= ' ' x ($e - $k + 1); $k = $e + 1; next }
      if ($ch eq '$' && $nx =~ /[A-Za-z_]/) { my $e = $k + 1; $e++ while $e < $L && substr($t, $e, 1) =~ /[A-Za-z0-9_]/; $out .= ' ' x ($e - $k); $k = $e; next }
      if ($ch eq '$') { $out .= '  '; $k += 2; next }
      $out .= $ch; $k++;
    }
    return $out };
  my @arith;   # [text, at, kind]: every arithmetic operand (kind: A arithmetic, S a subscript, K an associative array's key)
  for (my $j = 0; $j + 1 < $n; $j++) {
    my $cd = $x[$j] eq 'c' || ($x[$j] eq 'q' && !$sq[$j] && !$esc[$j]);
    next unless $cd;
    if (substr($sk, $j, 3) eq '$((') { my $e = $close2->('(', ')', $j + 1); push @arith, [substr($sk, $j + 3, $e - 1 - ($j + 3)), $j, 'A'] if $e > $j + 3; next }
    if ($x[$j] eq 'c' && substr($sk, $j, 2) eq '((' && ($j == 0 || substr($sk, $j - 1, 1) =~ /[\s;&|(!{]/) && ($j == 0 || substr($sk, $j - 1, 1) ne '$')) {
      my $e = $close2->('(', ')', $j); push @arith, [substr($sk, $j + 2, $e - 1 - ($j + 2)), $j, 'A'] if $e > $j + 2; $j++; next }
  }
  # every ${...}: its flags' arithmetic arguments (l r I), its name, each subscript, its offset and length, its F expression, its
  # :^ :^^ :* :| operand
  for (my $j = 0; $j + 1 < $n; $j++) {
    next unless substr($sk, $j, 2) eq '${' && ($x[$j] eq 'c' || ($x[$j] eq 'q' && !$sq[$j] && !$esc[$j]));
    my $e = $close2->('{', '}', $j + 1); next if $e < 0;
    my $b = substr($sk, $j + 2, $e - $j - 2); my $k = 0; my $L = length $b;
    if (substr($b, 0, 1) eq '(') {   # the flag group: l and r take up to three arguments, the first an expression; I one, an expression
      my %cl = ('(' => ')', '[' => ']', '{' => '}', '<' => '>'); my $q = 1;
      while ($q < $L && substr($b, $q, 1) ne ')') {
        my $ch = substr($b, $q, 1);
        if ($ch =~ /[gIjlrsZ_]/) { my $na = ($ch eq 'l' || $ch eq 'r') ? 3 : 1; $q++; my $d = substr($b, $q, 1); last if $d eq ''; my $c = $cl{$d} // $d;
          for my $ai (1 .. $na) { last if $ai > 1 && substr($b, $q, 1) ne $d; my $ee = index($b, $c, $q + 1); last if $ee < 0;
            push @arith, [substr($b, $q + 1, $ee - $q - 1), $j, 'A'] if $ai == 1 && ($ch eq 'l' || $ch eq 'r' || $ch eq 'I'); $q = $ee + 1 }
          next }
        $q++;
      }
      $k = $q + 1;
    }
    $k++ while $k < $L && substr($b, $k, 1) =~ /[#+=~^]/;
    my $nm = ''; if (substr($b, $k) =~ /\A([A-Za-z_][A-Za-z0-9_]*|[0-9]+|[@*#?\$!_-])/) { $nm = $1; $k += length $nm }
    elsif (substr($b, $k, 2) eq '${' || substr($b, $k, 2) eq '$(') { my $d = 0; for (my $q = $k + 1; $q < $L; $q++) { my $cq = substr($b, $q, 1); if ($cq =~ /[({]/) { $d++ } elsif ($cq =~ /[)}]/) { $d--; if ($d == 0) { $k = $q + 1; last } } } }
    while (substr($b, $k, 1) eq '[') {   # a subscript
      my $d = 0; my $ee = -1; for (my $q = $k; $q < $L; $q++) { my $cq = substr($b, $q, 1); if ($cq eq '\\') { $q++; next } if ($cq eq '[') { $d++ } elsif ($cq eq ']') { $d--; if ($d == 0) { $ee = $q; last } } }
      last if $ee < 0;
      my $sub = substr($b, $k + 1, $ee - $k - 1); $k = $ee + 1;
      my $pat = 0;
      if ($sub =~ /\A\(([^)]*)\)/) { my $fl = $1; $sub = substr($sub, length($fl) + 2);
        while ($fl =~ /([nb])(.)(.*?)\2/g) { push @arith, [$3, $j, 'A'] }
        $pat = 1 if $fl =~ /[rRiIkK]/ }
      next if $pat;
      push @arith, [$sub, $j, (($nm ne '' && ($assoc{$nm} || $ASSOC_KNOWN{$nm})) ? 'K' : 'S')];
    }
    if (substr($b, $k, 1) eq ':') {
      my $r = substr($b, $k + 1);
      if ($r =~ /\A(\^\^|\^|\*|\|)([^}]*)\z/) {   # the zip and set operators: the operand is a NAME
        my ($op, $od) = ($1, $2);
        push @bad, "$f:" . $lnof->($j) . ": \${name:$op$od}: the operand of :$op is a name the operator reads, and must be a literal name this file assigns, outside the refused set: rule 3 (READS-BY-NAME)" unless $od =~ /\A[A-Za-z_][A-Za-z0-9_]*\z/ && $asg{$od} && !$RBN{$od};
      } elsif ($r =~ /\A[-=?+#:]/) { }   # :- := :? :+ :# ::=: a word, not a name
      elsif ($r =~ /\A[aAcehlpPqQrstuxfFwWg&]/) {   # the modifiers: F takes an expression
        while ($r =~ /(?:\A|:)F(.)(.*?)\1/g) { push @arith, [$2, $j, 'A'] }
        # version 23, fix part (B R23D-1 LOW): the modifier q CREATES (x$'\n'y for a new-line: derive_create.py), refused
        push @bad, "$f:" . $lnof->($j) . ": the modifier q (it creates characters the value does not hold: \$'\\n' for a new-line, a tab or any control byte): rule 3 (CREATE)" if $r =~ /(?:\A|:)q/;
        # version 25, fix part (the design check of parts 1 and 2, B R25D-2 LOW): the modifier Q removes one level of quoting, so it
        # DECODES a value's $'...' escapes as the flag Q does (${x:Q} of $'\x41\n'z is A, a new-line and z [M:
        # ~/.cache/lp-ai0c/v25/dcheck/build/qc/pp/: p11, p49, p59, p60]), and x quotes as q does, breaking at blanks; not used here
        push @bad, "$f:" . $lnof->($j) . ": the modifier $1 (Q removes quoting and so decodes a value's \$'...' escapes; x adds quoting: a value printed after it is not the value's bytes): rule 1 (version 25, fix part)" if $r =~ /(?:\A|:)([Qx])/;
      } else {   # an offset, and a length
        my ($o, $l2) = split /:/, $r, 2; push @arith, [$o, $j, 'A']; push @arith, [$l2, $j, 'A'] if defined $l2;
      }
    }
  }
  # $name[...], unbraced (zsh subscripts it)
  while ($sk =~ /\$([A-Za-z_][A-Za-z0-9_]*)\[/g) {
    my ($nm, $p0, $p1) = ($1, $-[0], $+[0]); next unless $x[$p0] eq 'c' || ($x[$p0] eq 'q' && !$sq[$p0] && !$esc[$p0]);
    my $ee = $close2->('[', ']', $p1 - 1); next if $ee < 0;
    my $sub = substr($sk, $p1, $ee - $p1); my $pat = 0;
    if ($sub =~ /\A\(([^)]*)\)/) { my $fl = $1; $sub = substr($sub, length($fl) + 2); while ($fl =~ /([nb])(.)(.*?)\2/g) { push @arith, [$3, $p0, 'A'] } $pat = 1 if $fl =~ /[rRiIkK]/ }
    push @arith, [$sub, $p0, ($assoc{$nm} || $ASSOC_KNOWN{$nm}) ? 'K' : 'S'] unless $pat;
  }
  # an assignment's subscript, name[...]= in command position (the command-word loop saw the word)
  while ($sk =~ /(?:\A|(?<=[\s;&|(]))([A-Za-z_][A-Za-z0-9_]*)\[/g) {
    my ($nm, $p0, $p1) = ($1, $-[0], $+[0]); next unless $x[$p0] eq 'c' && $ctx[$p0] =~ /[TPK]/;
    my $ee = $close2->('[', ']', $p1 - 1); next if $ee < 0;
    next unless substr($sk, $ee + 1, 2) =~ /\A\+?=/;
    my $sub = substr($sk, $p1, $ee - $p1);
    push @arith, [$sub, $p0, ($assoc{$nm} || $ASSOC_KNOWN{$nm}) ? 'K' : 'S'];
  }
  # [[ ]]: the operands of -eq -ne -lt -gt -le -ge, and of -t
  for (my $j = 0; $j + 1 < $n; $j++) {
    next unless substr($sk, $j, 2) eq '[[' && $x[$j] eq 'c' && $ctx[$j + 1] eq 'C';
    my $e = index($sk, ']]', $j + 2); next if $e < 0;
    my $in = substr($sk, $j + 2, $e - $j - 2);
    my @w = $in =~ /((?:'[^']*'|"(?:[^"\\]|\\.)*"|\\.|[^\s'"\\])+)/g;
    for my $i (0 .. $#w) {
      if ($w[$i] =~ /\A-(?:eq|ne|lt|gt|le|ge)\z/) { push @arith, [$w[$i - 1], $j, 'A'] if $i > 0; push @arith, [$w[$i + 1], $j, 'A'] if $i < $#w }
      elsif ($w[$i] eq '-t' && $i < $#w && ($i == 0 || $w[$i - 1] =~ /\A(?:&&|\|\||!|\()\z/)) { push @arith, [$w[$i + 1], $j, 'A'] }
      # version 23, fix part (the design check of part 1, B R23D-2 LOW): -v reads the parameter its operand's VALUE names, and
      # evaluates that name's subscript as arithmetic ([[ -v 'a[x]' ]] reads x; with y='a[$(...)]', [[ -v $y ]] runs the code
      # [M: ~/.cache/lp-ai0c/v23/fix/derive/out/measured.tsv]): its operand must be a literal name this file assigns, with no
      # subscript, outside %RBN
      elsif ($w[$i] eq '-v' && $i < $#w && ($i == 0 || $w[$i - 1] =~ /\A(?:&&|\|\||!|\()\z/)) {
        my $ov = $lit->($w[$i + 1]);
        push @bad, "$f:" . $lnof->($j) . ": [[ -v $w[$i + 1] ]]: -v reads the parameter its operand names, its subscript as arithmetic, and its operand must be a literal name this file assigns, with no subscript, outside the refused set: rule 3 (READS-BY-NAME)" unless defined $ov && $ov =~ /\A[A-Za-z_][A-Za-z0-9_]*\z/ && $asg{$ov} && !$RBN{$ov};
      }
    }
    $j = $e + 1;
  }
  # exit, return, shift, break, continue: the numeric argument; repeat's word
  push @arith, [$_->[0], $_->[1], 'A'] for @argar;
  while ($sk =~ /(?:\A|(?<=[\s;&|(]))repeat[ \t]+(\S+)/g) { push @arith, [$1, $-[0], 'A'] if $x[$-[0]] eq 'c' }
  # a glob qualifier's subscript [beg,end] (arithmetic): not used here; version 23, fix part (B R23D-1 LOW): nor a glob qualifier's
  # modifier q (x$'\n'y for a file named with a new-line, made from text written here)
  for my $j (1 .. $n - 1) { next unless $x[$j] eq 'c' && substr($sk, $j - 1, 2) =~ /\A[^\s;&|(!<>=\$\{]\(/ && $ctx[$j] =~ /[TPKL]/; my $e = index($sk, ')', $j); next if $e < 0; my $in = substr($sk, $j, $e - $j); push @bad, "$f:" . $lnof->($j) . ": a glob qualifier's subscript [...] (an arithmetic operand): not used here: rule 3 (READS-BY-NAME)" if $in =~ /\A\([^|\s]*\[/;
    push @bad, "$f:" . $lnof->($j) . ": a glob qualifier's modifier q (it creates \$'\\n' for a new-line in a file's name): rule 3 (CREATE)" if $in =~ /\A\([^|\s]*:q/;
    push @bad, "$f:" . $lnof->($j) . ": a glob qualifier's modifier $1 (Q decodes a name's quoting, x adds quoting: a name printed after it is not the name's bytes): rule 1 (version 25, fix part)" if $in =~ /\A\([^|\s]*:([Qx])/ }
  # version 23, fix part (B R23D-1 LOW): an unbraced parameter's modifiers ($name:q, $name[1]:h:q, "$name:q"): zsh applies them in
  # code and in double quotes alike [M: ~/.cache/lp-ai0c/v23/fix/exp/d3.zsh]; the modifier q refused
  while ($sk =~ /\$([A-Za-z_][A-Za-z0-9_]*|[0-9]|[#?!@*_-])/g) {
    my ($p0, $q) = ($-[0], $+[0]); next unless $x[$p0] eq 'c' || ($x[$p0] eq 'q' && !$sq[$p0] && !$esc[$p0]);
    while (substr($sk, $q, 1) eq '[') { my $ee = $close2->('[', ']', $q); last if $ee < 0; $q = $ee + 1 }
    next unless substr($sk, $q, 1) eq ':';
    my ($run) = substr($sk, $q) =~ /\A([^\s"'`;&|()<>{}\$\\]*)/;
    push @bad, "$f:" . $lnof->($p0) . ": the modifier q on an unbraced parameter (it creates \$'\\n' for a new-line, a tab or any control byte): rule 3 (CREATE)" if $run =~ /:q/;
    push @bad, "$f:" . $lnof->($p0) . ": the modifier $1 on an unbraced parameter (Q decodes a value's \$'...' escapes, x adds quoting: a value printed after it is not the value's bytes): rule 1 (version 25, fix part)" if $run =~ /:([Qx])/;
  }
  # the names an arithmetic operand assigns ((( x = ... )), x++, for (( i = ... ))): assigned names too
  for my $a (@arith) { next unless $a->[2] eq 'A'; my $t = $unexp->($a->[0]);
    while ($t =~ /(?<![A-Za-z0-9_.#])([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\]\s*)?(?:(?:\*\*|<<|>>|&&|\|\||\^\^|[-+*\/%&|^])?=(?!=)|\+\+|--)/g) { $asg{$1} = 1 }
    while ($t =~ /(?:\+\+|--)\s*([A-Za-z_][A-Za-z0-9_]*)/g) { $asg{$1} = 1 } }
  for my $a (@arith) {
    my ($t0, $at, $kind) = @$a; my $t = $unexp->($t0);
    while ($t =~ /(?<![A-Za-z0-9_.#])([A-Za-z_][A-Za-z0-9_]*)/g) {
      my $id = $1; my $why;
      if ($RBN{$id}) { $why = "the parameter $id, which it reads by name" }
      elsif ($kind eq 'K') { next }
      elsif ($PROT{$id}) { $why = "$id, a name no assignment may target (a table or a parameter zsh uses)" }
      elsif (!$asg{$id}) { $why = "$id, which this file does not assign" }
      next unless $why;
      push @bad, "$f:" . $lnof->($at) . ": an arithmetic operand (" . ($kind eq 'A' ? 'arithmetic' : $kind eq 'S' ? "an array's subscript" : "an associative array's key") . ") names $why: an arithmetic identifier must be a name this file assigns, outside the refused parameters: rule 3 (READS-BY-NAME): " . substr($t0, 0, 50);
    }
  }
  # {name}> and {name}< (zshmisc(1), OPENING FILE DESCRIPTORS USING PARAMETERS): the redirection assigns the descriptor's number to name
  while ($sk =~ /\{([A-Za-z_][A-Za-z0-9_]*)\}(?=[<>])/g) {
    my ($w, $p0) = ($1, $-[0]); next unless $x[$p0] eq 'c';
    if ($RBN{$w} || $PROT{$w}) { push @bad, "$f:" . $lnof->($p0) . ": {$w}> assigns a descriptor's number to $w, a parameter zsh sets or uses: rule 3 (READS-BY-NAME)" } else { $asg{$w} = 1 }
  }
  # ~name: a named directory, or the scalar parameter of that name whose value begins with / (zshexpn(1), Filename Expansion)
  while ($sk =~ /(?:\A|(?<=[\s;&|(=:]))~([A-Za-z0-9_.-]+|\$)/g) {
    my ($w, $p0) = ($1, $-[0]); next unless $x[$p0] eq 'c';
    if ($w eq '$') { push @bad, "$f:" . $lnof->($p0) . ": ~\$...: a named directory named by a value (any parameter whose value begins with /): rule 3 (READS-BY-NAME)" unless $f =~ m{(?:\A|/)build\.sh\z} && $ctx[$p0] eq 'T' && substr($sk, $p0, 10) eq '~$USERNAME' && substr($sk, $p0 + 10, 1) =~ /[;\n]/ && substr($sk, ($p0 >= 4 ? $p0 - 4 : 0), 4) eq 'hpw=' && !$fixed{"$f tildeuser"}++; next }
    push @bad, "$f:" . $lnof->($p0) . ": ~$w names the parameter $w, read by name (a scalar whose value begins with / is a named directory): rule 3 (READS-BY-NAME)" if $RBN{$w};
  }
  # VERSION 22, FIX PART (B R22D-2 LOW): (e) a BRACE CHARACTER RANGE {c1..c2} (zshexpn(1)'s BRACE EXPANSION, derived: it CREATES
  # every character between its endpoints, so {#..%} holds a $ and {Z..b} a backtick; the design check's b01-b03 ran a coqc
  # without -q past version 22's part 1 check); lists and integer ranges compose and are allowed; BRACE_CCL needs setopt
  for (my $j = 0; $j < $n; $j++) {
    next unless substr($sk, $j, 1) eq '{' && $x[$j] eq 'c' && ($j == 0 || substr($sk, $j - 1, 1) ne '$');
    next if $j + 1 >= $n || substr($sk, $j + 1, 1) =~ /[\s}]/;
    my ($d, $e) = (0, -1);
    for my $q ($j .. $n - 1) {
      my $ch = substr($sk, $q, 1);
      next unless $x[$q] eq 'c';
      last if $ch =~ /\s/;
      if ($ch eq '{') { $d++ } elsif ($ch eq '}') { unless (--$d) { $e = $q; last } }
    }
    next if $e < 0;
    (my $in = substr($sk, $j + 1, $e - $j - 1)) =~ s/\\(.)/$1/g;
    next if $in =~ /,/ || $in !~ /\.\./;
    my @ep = split /\.\./, $in, -1;
    next unless @ep == 2 || @ep == 3;
    push @bad, "$f:" . $lnof->($j) . ": a brace character range {$in} (it creates every character between its endpoints: {#..%} holds a \$, {Z..b} a backtick): rule 3" unless 2 == grep({ /\A[-+]?[0-9]+\z/ } @ep[0, 1]) && (@ep == 2 || $ep[2] =~ /\A[-+]?[0-9]+\z/);
  }
  # (f) a for, foreach or select variable: a literal identifier that no assignment may target
  while ($sk =~ /(?:\A|(?<=[\s;&|(){]))(for|foreach|select)[ \t]+(?!\(\()((?:[^\s;&|()<>]+[ \t]+)*?)(?:in(?=[\s;])|\()/g) {
    my ($p, $kw, $ns) = ($-[0], $1, $2); next unless $x[$p] eq 'c';
    for my $w (split ' ', $ns) {
      my $v = $lit->($w);
      push @bad, "$f:" . $lnof->($p) . ": the $kw variable $w is not a literal identifier, or names what no assignment may target: rule 3" unless defined $v && $v =~ /\A[A-Za-z_][A-Za-z0-9_]*\z/ && !$PROT{$v} && !$RBN{$v};
      $asg{$v} = 1 if defined $v;
    }
  }
  # (g) version 22 (rule 1) and its fix part (B R22D-2): a name no assignment may target (%PROT: PATH and path among them) is
  # named in code only as a parameter's value, but for the fixed forms: build.sh's one PATH assignment, `export
  # PATH=$HOME/.opam/l0-testing/bin:$PATH`, before the line pinning zsh's command table (assigning PATH empties the table), and
  # its `typeset -r PATH path` after that line (every later assignment refused at run time); `cdpath=()`; each script's one
  # TMPPREFIX=$tmpd/zsh or $tmp/zsh (rule 2) and build.sh's `typeset -r TMPPREFIX`; and IFS= as a read's prefix assignment
  my $PRX = join '|', map { quotemeta } sort { length $b <=> length $a } keys %PROT;
  while ($sk =~ /(?:\A|(?<=[\s;&|(]))($PRX)(?=[\s=+\[;&|)]|\z)/g) {
    my ($p, $nm) = ($-[0], $1); next unless $x[$p] eq 'c';
    next if $ctx[$p] eq 'L';   # an element of an array value name=( ... ): a value, not a name
    my $pre = substr($sk, ($p > 60 ? $p - 60 : 0), ($p > 60 ? 60 : $p));
    next if $pre =~ /\$\z/ || $pre =~ /\$\{(?:\([^)]*\))?[#+^=~]*\z/;
    my $isb = $f =~ m{(?:\A|/)build\.sh\z}; my $aft = substr($sk, $p, 120);
    if ($nm eq 'PATH' && $isb && $pre =~ /(?:\A|\n)export \z/ && $aft =~ /\APATH=\$HOME\/\.opam\/l0-testing\/bin:\$PATH\n/ && !$pathx{$f}++) { $pathat{$f} = $p; next }
    next if $isb && ($nm eq 'PATH' || $nm eq 'path') && $pre =~ /(?:\A|\n)typeset -r (?:PATH )?\z/ && $aft =~ /\A(?:PATH path|path)\n/;
    if ($nm eq 'PATH' && $isb && $ctx[$p] eq 'T' && $pre =~ /(?:\A|\n)\z/ && $aft =~ /\APATH=\/private\/var\/empty\n/ && !$fixed{"$f path-empty"}++) { $fixedat{"$f path-empty"} = $p; next }   # version 23, rule 2
    next if $nm eq 'cdpath' && $ctx[$p] eq 'T' && $pre =~ /(?:\A|\n|;[ \t]*)\z/ && $aft =~ /\Acdpath=\(\)\n/ && !$fixed{"$f cdpath"}++;
    next if $nm eq 'LC_ALL' && $aft =~ /\ALC_ALL=C[ \t]+([a-z]+)(?=[\s;&|)])/ && $EXT{$1};   # a prefix assignment of a pinned external program: its environment only
    next if $nm eq 'TMPPREFIX' && $pre =~ /(?:\A|\n)\z/ && $aft =~ /\ATMPPREFIX=\$(?:tmpd|tmp)\/zsh\n/;
    next if $isb && $nm eq 'TMPPREFIX' && $pre =~ /(?:\A|\n)typeset -r \z/ && $aft =~ /\ATMPPREFIX\n/;
    next if $nm eq 'IFS' && $aft =~ /\AIFS=[ \t]+read[ \t]/;
    push @bad, "$f:" . $lnof->($p) . ": $nm named in code other than as a parameter's value (an assignment, a declaration, a for or read variable; it is a name no assignment may target but in the fixed forms: zsh's tables, zsh/mapfile's mapfile, the parameters zsh uses, PATH and path among them): rules 1 and 3";
  }
  push @bad, "$f: the PATH assignment is not before the line pinning zsh's command table: rule 1" if exists $pathat{$f} && (!exists $fixedat{"$f hash"} || $fixedat{"$f hash"} < $pathat{$f});
  { my ($fe) = sort { $a <=> $b } map { $_->[1] } grep { $EXT{$_->[0]} || $_->[0] =~ m{\A/} } @calls;   # version 23 (rule 3): unset _ before the first external program
    push @bad, "$f: no `unset _` at the top level before the first external program (zsh would set \$_ to an external program's last argument, a literal \$ among them, which a name composed here reads by name in arithmetic): rule 3 (READS-BY-NAME)" unless exists $fixedat{"$f unset_"} && (!defined $fe || $fixedat{"$f unset_"} < $fe) }
  push @bad, "$f: build.sh's PATH=/private/var/empty is not once, after its PATH assignment and before the line pinning zsh's command table: rule 2" if $f =~ m{(?:\A|/)build\.sh\z} && (!exists $fixedat{"$f path-empty"} || !exists $pathat{$f} || !exists $fixedat{"$f hash"} || $fixedat{"$f path-empty"} < $pathat{$f} || $fixedat{"$f hash"} < $fixedat{"$f path-empty"});
  push @bad, "$f: build.sh's typeset -r PATH path is not after the line pinning zsh's command table: rule 1" if $f =~ m{(?:\A|/)build\.sh\z} && (!exists $fixedat{"$f typeset-r-path"} || !exists $fixedat{"$f hash"} || $fixedat{"$f typeset-r-path"} < $fixedat{"$f hash"});
  # version 22 (rule 2): zsh writes each here-document, here-string and =( ) to a file named by TMPPREFIX: none before the
  # one TMPPREFIX assignment (to the script's own mktemp -d directory), and each here-document feeds `cat > <file>`
  my @tp; while ($sk =~ /(?:\A|\n)TMPPREFIX=\$(?:tmpd|tmp)\/zsh\n/g) { push @tp, $-[0] }
  my @tf; for my $q (@hdop) { push @tf, $q } push @tf, @eqps; while ($sk =~ /<<</g) { push @tf, $-[0] if $x[$-[0]] eq 'c' }
  if (@tf) {
    my ($first) = sort { $a <=> $b } @tf;
    (@tp == 1 && $tp[0] < $first) or push @bad, "$f:" . $lnof->($first) . ": a here-document, a here-string or =( ) before the script's one TMPPREFIX assignment to its own mktemp -d directory (zsh would write it to /tmp/zsh*): rule 2";
  }
  for my $q (@hdop) {
    my $bol = rindex($sk, "\n", $q - 1) + 1; my $t = substr($sk, $bol, $q - $bol);
    $t =~ /\A\s*cat\s+>\s*\S+\s*\z/ or push @bad, "$f:" . $lnof->($q) . ": a here-document that does not feed `cat > <file>` (its body is text written here, which a builtin would make a value): rule 3";
  }
}
# version 20: each allow-listed name is assigned exactly once in the scripts, to a literal that names no Coq executable
for my $nm (@ALLOW) {
  my @as; for my $f (@ARGV) { open my $h, '<:raw', $f or exit 2; local $/; my $t = <$h>; close $h; push @as, $t =~ /(?:\A|[\s;&|(])\Q$nm\E=(\S*)/g }
  (@as == 1 && $as[0] =~ m{\A/?[A-Za-z0-9_./-]+\z} && $as[0] !~ /(?<![A-Za-z0-9_])$X\z/) or push @bad, "the allow-listed variable $nm is not assigned exactly once to a literal that names no Coq executable";
}
# version 21, fix part (R21D-5): build.sh's one top-level cd is its first, `cd ${0:a:h}`, so its top-level relative command
# words run from the build directory, where the by-file check resolves them
push @bad, "build.sh holds " . ($tcd // 0) . " top-level cd commands, not exactly one (cd \${0:a:h})" if grep({ m{(?:\A|/)build\.sh\z} } @ARGV) && ($tcd // 0) != 1;
if (@bad) { print "BAD $_\n" for @bad; exit 1 }
print "X ", join(' ', sort keys %EXT), "\n";   # version 22: the external programs, which build.sh compares with PINW
print "W $_\n" for sort keys %cw;
print "F $_\n" for sort keys %fn;
# version 24 (rule 2): by file, numbered in the order of the arguments: V its literal command words, G its functions, T if it sets
# the EXIT trap (whose fixed string runs rm), H the array of its hash line and the list that array pins (H n - if it has no hash line)
{ my $i = 0;
  for my $f (@ARGV) { $i++;
    print "V $i $_\n" for sort keys %{ $cwf{$f} // {} };
    print "G $i $_\n" for sort keys %{ $fnf{$f} // {} };
    print "T $i\n" if $trapf{$f};
    print "H $i ", ($hown{$f} ? join(' ', @{ $hown{$f} }) : '-'), "\n" } }
print "L ", ($nnl // 0), " ", ($ncw // 0), " allow-list: ", (@ALLOW ? join(' ', @ALLOW) : '(none)'), "\n";
print "N $nc $nk $nm\n"; exit 0;
PERL
qc=$(perl $tmpd/qcheck.pl build.sh mutants/mutants.sh); rc=$?
(( rc == 0 )) || { print -r -- "$qc" | head -8; print -r -- "FAIL: the token check: a coqc call whose first argument is not -q, a coqchk call of another form, or another use of a Coq executable (rc $rc)"; exit 1; }
ql=(${=${(M)${(f)qc}:#N *}#N }); qn=(${=${(M)${(f)qc}:#L *}#L }); qw=(${${(M)${(f)qc}:#W *}#W }); qf=(${${(M)${(f)qc}:#F *}#F })
(( ${#ql} == 3 && ql[1] >= 20 && ql[2] >= 3 )) || { print -r -- "$qc"; print -r -- "FAIL: the token check read ${ql[1]:-no} coqc and ${ql[2]:-no} coqchk calls (at least 20 and 3)"; exit 1; }
(( ${#qn} >= 4 && ${#qw} >= 20 )) || { print -r -- "$qc" | tail -3; print -r -- "FAIL: the token check printed no count of command words"; exit 1; }
# Version 22 (rule 1): the token check's command words ARE the pinned word list. Every literal command word of build.sh and
# mutants/mutants.sh that is no builtin, reserved word or function the scripts define (whence -w; the token check's F
# lines), and rm, which the EXIT traps run, must be a PINW name and every PINW name one of them; a word with a / is a path
# of its own (/bin/zsh, /usr/bin/env and /sbin/sha256, pinned above, and mutants/mutants.sh, a source the kernel runs by its
# #! line, /bin/zsh -f). So every program the build runs by name was resolved and printed before the first one ran. The tool
# lines print each from the pin table (the reader compares them with their installation: TRUSTED), and every name, pinned
# file and PATH directory is checked again here (pinchk)
# VERSION 24, RULE 2 (brief section 0.2; review 23, R23C-2 = R23T-1 LOW; the evidence's O1): EACH FILE'S COMMAND WORDS ARE CHECKED
# AGAINST THAT FILE'S OWN LIST. The comparison above this version was of the union of both scripts' words with PINW: mutants.sh,
# whose own hash line pinned nine names, ran head, a PINW name, at four lines, and under PATH's one empty directory each was
# "command not found" (reproduced on fd886443: ~/.cache/lp-ai0c/v24/build/repro/o1/mutants.fd88.out; the comparison below refuses
# that mutants.sh, naming head: ~/.cache/lp-ai0c/v24/build/rows/o1_oldmutants.out). For each file (the token check's V, G, T and H
# lines, numbered in the order build.sh gives the files): its literal command words that are no builtin or reserved word (whence
# -w: both files run under this /bin/zsh -f; a word that names a builtin of a module build.sh loaded and the other file did not
# fails there, command not found) and no function THAT FILE defines, and rm if it sets the EXIT trap, must each be in the list its
# own hash line pins (run and not pinned: refused). build.sh's list must be PINW, as zsh holds it here; mutants.sh's must be a
# part of PINW (build.sh's table, pins.txt, names each: mutants.sh refuses a name the table lacks) and hold no name mutants.sh
# does not run; every PINW name must be run by build.sh or pinned by mutants.sh (cut is mutants.sh's alone: build.sh pins it
# for that file); the token check's own table of external programs (its X line: the words whose arguments may hold a literal $)
# must be PINW too (version 22's comment said build.sh compared it, and no line did)
pw=(${(ou)PINW}); tp=(); qi=0
typeset -A qown qrun
for f in build.sh mutants/mutants.sh; do
  (( qi += 1 ))
  qv=(${${(M)${(f)qc}:#V $qi *}#V $qi }); qg=(${${(M)${(f)qc}:#G $qi *}#G $qi }); qh=(${=${${(M)${(f)qc}:#H $qi *}#H $qi }})
  [[ -n ${(M)${(f)qc}:#T $qi} ]] && qv+=(rm)
  tw=(); for w in ${(u)qv}; do
    if [[ $w == */* ]]; then tp+=($w)
    elif [[ $(whence -w -- $w) == *": "(builtin|reserved) ]] || (( ${qg[(Ie)$w]} )); then :
    else tw+=($w); fi
  done
  tw=(${(ou)tw}); ho=(${(ou)qh[2,-1]}); tx=(${tw:|ho})
  (( ${#qh} >= 2 && ${#tx} == 0 )) \
    || { print -r -- "FAIL: the token check: $f runs a literal command word that is no builtin, reserved word or function of that file and is not in the list its own hash line pins: ${tx[*]:-none} (its words: ${tw[*]:-none}; its list: ${ho[*]:-none}; version 24, rule 2: PATH is one empty directory, so a word outside its file's own list finds no program)"; exit 1; }
  qown[$f]="${ho[*]}"; qrun[$f]="${tw[*]}"
done
qx=(${=${(M)${(f)qc}:#X *}#X }); qx=(${(ou)qx}); hm=(${=qown[mutants/mutants.sh]}); rb=(${=qrun[build.sh]}); rmu=(${=qrun[mutants/mutants.sh]})
hx=(${hm:|PINW}); mx=(${hm:|rmu}); px=(${pw:|rb}); px=(${px:|hm})
[[ ${qown[build.sh]} == ${(j: :)pw} && ${(j: :)qx} == ${(j: :)pw} && ${#hx} == 0 && ${#mx} == 0 && ${#px} == 0 ]] \
  || { print -r -- "FAIL: the token check: the list build.sh's hash line pins, as its text gives it (${qown[build.sh]}), or the token check's table of external programs (${qx[*]}), is not the pinned word list PINW (${pw[*]}); or mutants/mutants.sh's own list holds a name outside PINW (${hx[*]:-none}) or one it does not run (${mx[*]:-none}); or PINW holds a name that build.sh does not run and mutants/mutants.sh does not pin (${px[*]:-none}): a program the build runs was not resolved and printed before the first one ran, or one printed is not run"; exit 1; }
tpx=(${tp:|PINX}); tpx=(${tpx:#mutants/mutants.sh})
(( ${#tpx} == 0 )) \
  || { print -r -- "FAIL: the token check's path words (${tp[*]}) are not the pinned ones (${PINX[*]}) and mutants/mutants.sh: a program the build runs by a path was not stat-ed, hashed and printed before the first one ran"; exit 1; }
px=(${pw:|rb})
print -r -- "tool: by file (version 24, rule 2), the literal command words that are no builtin, reserved word or function of the file, and rm, which its EXIT trap runs: build.sh's ${#rb} (${rb[*]}), each in the list its own hash line pins, the pinned word list's ${#pw} names; mutants/mutants.sh's ${#rmu}, exactly the list its own hash line pins (${hm[*]}), each a pinned word; the pinned words build.sh does not run itself, pinned for mutants/mutants.sh: ${px[*]:-none}; the path words ${(ou)tp[*]}: the pinned ones and mutants/mutants.sh, a source run by its #! interpreter /bin/zsh"
for w in $PINW; do pinline ${pinr[$w]}; print -r -- "tool: $w ${pinp[$w]} -> ${pinr[$w]} ($REPLY)"; done
pinchk "at the tool lines"
print -r -- "pin: at the tool lines every name resolves to the file printed at the start (a fresh search of the start's PATH, whence -p and zsh's table), every pinned file has its start's zstat record and sha256, every directory on a pinned file's path its start's device and inode and no change time moved together with its parent's (K37), every directory of the start's PATH its start's listing and no csdp (by lookup and by listing), and PATH is still the one empty directory"
# Version 21 (brief §0.2; review 20, R20C-1 LOW): EVERY COMMAND WORD IS JUDGED BY THE FILE IT RUNS, not by its
# spelling. The token check reads names, and a name is not a file: on this case-insensitive file system (APFS) a
# build.sh line `... COQC Rc.v` ran coqc without -q while the check passed it and the log said -q on every coqc call
# (review 20's qcase: ALL OK EXCEPT with the rc file read); a hard or symbolic link, or a copy, gives coqc another
# name too. So every literal command word the token check printed, and rm, is resolved by a path search (whence -p,
# under the absolute PATH: the file zsh, perl's exec and git run for that word from every directory; a word with a /
# is that path, resolved against the build directory, where it runs) and compared, by device and inode and by
# sha256, with each Coq executable of the switch's bin/ (every file there whose name begins with coq, in any case;
# the line below lists them): a word whose file is one of them must be coqc or coqchk itself, the names whose calls
# the token check reads (coqc's -q first, coqchk's three forms); any other word is refused. The token check's
# case-folded name test is a second belt.
# Version 21, fix part (the design check's R21D-5 LOW): a word whose path search found no file was skipped silently. Now
# every literal command word is a builtin or reserved word (whence -w), a function the scripts define (the token check's
# F lines), or a file a path search finds (a word with a / is a path: an absolute one, or at build.sh's top level, whose
# one cd is to the build directory, relative to it); any other is refused, since it would run a file made after this check
# Version 24 (rule 2; review 23, R23C-2's verification: "a path search finds" was stale wording, and this check was blind to
# mutants.sh's head, which whence -p answered from BUILD.SH's table): no path search runs since version 23's rule 2 (PATH is one
# empty directory), and whence -p answers from zsh's pinned table, the file the word runs in build.sh. The words judged are each
# file's own, the by-file comparison's above (no builtin, no reserved word, no function OF THAT FILE; version 23 skipped a word
# that either file defined as a function), each in its file's own list: a word of mutants.sh runs the file mutants.sh's table
# holds, which is build.sh's pin table's for that name (pins.txt), the file whence -p answers here
cwl=(${(u)tp} $rb $rmu)
cwf=(); cwnf=(); for w in ${(u)cwl}; do
  if [[ $w == */* ]]; then cwf+=("$w" "${w:a}")
  elif cwx=$(whence -p -- $w); then cwf+=("$w" "$cwx")
  else cwnf+=("$w"); fi
done
(( ${#cwnf} == 0 )) || { print -r -- "FAIL: a literal command word of build.sh or mutants/mutants.sh that is no builtin, reserved word or function of its file names no file zsh's pinned table runs: ${cwnf[*]} (a file made later would run under it)"; exit 1; }
cwo=$(perl -MDigest::SHA -e 'my ($bin, @p) = @ARGV; my ($C, $K) = map { "co" . "q" . $_ } ("c", "chk");
  opendir my $d, $bin or exit 2; my @cx = sort grep { /\Acoq/i && -f "$bin/$_" } readdir $d; closedir $d;
  my (%di, %sh, @bad);
  sub sh { my $h = Digest::SHA->new(256); $h->addfile($_[0], "b"); $h->hexdigest }
  for my $c (@cx) { my @s = stat "$bin/$c" or exit 2; $di{"$s[0] $s[1]"} = $c; $sh{sh("$bin/$c")} = $c }
  my $n = 0;
  while (@p) { my ($w, $f) = splice @p, 0, 2; my @s = stat $f; unless (@s && -f _) { push @bad, "$w ($f) is no file"; next } $n++;
    my $c = $di{"$s[0] $s[1]"} // $sh{sh($f)}; next unless defined $c;
    push @bad, "$w ($f) is the switch\x27s $c" unless $w eq $c && ($c eq $C || $c eq $K) }
  print "X ", scalar(@cx), " ", join(" ", @cx), "\n", "N $n\n"; print "BAD $_\n" for @bad; exit(@bad ? 1 : 0)' -- $HOME/.opam/l0-testing/bin "${cwf[@]}"); rc=$?
cwn=${${(M)${(f)cwo}:#N *}#N }; cwc=(${=${(M)${(f)cwo}:#X *}#X })
if (( rc != 0 )) || [[ $cwn != <1-> ]] || (( ${#cwc} < 3 )); then
  print -rl -- ${(M)${(f)cwo}:#BAD *} | head -5
  print -r -- "FAIL: a literal command word runs a Coq executable of the switch under another name (its file, by device and inode or by sha256: the token check reads the calls of coqc and coqchk by those names alone), or the comparison could not run (rc $rc)"; exit 1
fi
print -r -- "command words: the $cwn files that zsh's pinned table runs for the literal command words of build.sh and of mutants/mutants.sh that are no builtin, reserved word or function of their file, and rm (each in its file's own list: the tool line above), and their path words, each compared by device and inode and by sha256 with the switch's ${cwc[1]} Coq executables (${cwc[2,-1]}): none is one but coqc's and coqchk's, under those names"
# version 17 (review 16, R16T-3): no rc file is read (the header above); the compiled Test prints
# the option's value, which an rc setting it would change
print -r -- "Test Printing Width." > $tmpd/Rc.v
rco=$(cd $tmpd && coqc -q Rc.v 2>&1) || { print -r -- "$rco" | tail -3; print -r -- "FAIL: the rc test did not compile"; exit 1; }
[[ $rco == "Current value of Printing Width is 78" ]] \
  || { print -r -- "$rco" | head -3; print -r -- "FAIL: coqc read an rc file (a compiled Test Printing Width is not Coq's default 78)"; exit 1; }
[[ -z $(print -rl -- $tmpd/xdg/*(DN)) ]] || { print -r -- "FAIL: the XDG directory is not empty"; exit 1; }
# version 24 (brief section 1.3; review 23, R23C-4 LOW): this line opened "coqc reads no rc file: -q first on every one of the N
# coqc calls", which says more than the token check reads: a coqc call that run-time DATA builds (review 22's qunder, its
# second line: a program's output evaluated in arithmetic) is written in no script, passes the check and reads the rc file,
# the build ending ALL OK EXCEPT with this line printed [M: the LIMIT row ~/.cache/lp-ai0c/v24/build/rows/q_underval/]. The
# opening now says what was read: no coqc call WRITTEN in the scripts lacks -q
print -r -- "rc: no coqc call written in the scripts lacks -q: -q is first on each of the ${ql[1]} coqc calls in build.sh and mutants/mutants.sh (the token check; ${ql[2]} coqchk calls, which take no -q, and ${ql[3]} quoted mentions; every command word a literal: ${qn[2]} literal command words, ${qn[1]} non-literal ones on the ${qn[3,-1]}), XDG_CONFIG_HOME the empty directory; a compiled Test Printing Width prints Coq's default 78; the token check reads the scripts' text, not run-time DATA (a value from a file, a program's output or the environment that zsh evaluates: the header's list, version 23), so a coqc call that such data builds is not among those read (a LIMIT)"
exc=()   # what this copy cannot check; the last line names each
# 0. h2/coq's Syntax.v, Values.v and Interp.v are part of what AI0c.v's statements mean (a
#    helper defined there shadows a standard one inside AI0c.v, which Imports PS after
#    Coq's List: review 7, R7F-3), and stages 1-4 read only the ai0c files. So each is
#    pinned, BEFORE it is compiled, by its sha256 in the committed h2.sha256, which must be
#    byte for byte the three lines `<sha256>  <File>.v` built here. Wherever git can see
#    f4f50725 (the commit whose h2/coq AI0c.v was written against), h2.sha256 must also be
#    the hashes of f4f50725's three blobs, and (version 20: the tie; version 21 rewords version 19's
#    `git diff f4f50725 -- h2/coq`, which no line runs since version 20, review 20's R20C-4) where a
#    commit is compared, REV's h2/coq must be the same tree object as H2REV's, both re-hashed in perl
#    (treeat, below), so every file under it is f4f50725's, the three among them.
#    Since version 15 (review 14, R14T-1): PS is EXACTLY the three pinned files. They are copied
#    into a fresh directory $PSD under $tmpd, the COPIES are hashed against h2.sha256 and
#    compiled there, and every -Q ... PS of every coqc and coqchk call, at every stage and in
#    every generated file (mutants/mutants.sh takes it as its argument), names $PSD, never
#    h2/coq: so no other file under h2/coq (untracked, ignored or compiled beforehand, like
#    review 14's PL1 Ext.v and Ext.vo) can load as PS. Stage 4a also refuses a PS name outside
#    PS.Syntax, PS.Values and PS.Interp (R14T-1 (a)).
#    Version 18 (review 17, R17T-4): f4f50725 and 15c59737 are pinned by their full 40-hex ids, which
#    git does not resolve as prefixes (version 17 pinned the 8-hex abbreviations, which any commit with
#    that prefix in whatever repository encloses this directory answered), and where git can see the
#    commit the log prints `git rev-parse --show-toplevel`, the repository that answered.
H2REV=f4f50725d8850e05f08fce10f4bb0afb6a3d4592
PSD=$tmpd/ps
mkdir $PSD || exit 1
# Version 19 (brief §0, §1.4, §1.5; B R18D-2): WHICH COMMIT the manifest below is compared with. Where git's
# checkout here is docs/v27/spike/ai/ai0c (the worktree, a clone), HEAD (gmode checkout); where none is (a copy:
# the reader's protocol, NOTE.md §5, or a git archive), the commit AI0C_REV, a full 40-hex id, in the
# repository AI0C_GIT_DIR, an absolute path, when both are set (gmode given); else none (gmode none), and the
# last line names the manifest's digest and the command that ties it to a commit. AI0C_GIT_DIR or AI0C_REV in
# a checkout fails: there HEAD is the commit. Version 20: every git command is gq (above); GA holds the arguments
# that name REV's repository (none in a checkout, --git-dir=AI0C_GIT_DIR in a copy), so no variable names a command.
P=docs/v27/spike/ai/ai0c PH=docs/v27/spike/h2/coq
GA=()
if [[ $(gq rev-parse --show-prefix 2>/dev/null) == $P/ ]]; then
  [[ -z ${AI0C_GIT_DIR:-}${AI0C_REV:-} ]] \
    || { print -r -- "FAIL: AI0C_GIT_DIR or AI0C_REV is set, but git's checkout here is $P, whose commit is HEAD"; exit 1; }
  gmode=checkout
  # version 23 (review 22, R22C-4 LOW): git's stderr here goes to /dev/null, as at the given mode's rev-parse below (version 22 left
  # it uncaptured, so a repository config's warning reached the log, a line class no derivation saw)
  REV=$(gq rev-parse --verify --quiet "HEAD^{commit}" 2>/dev/null) && [[ ${#REV} == 40 && $REV != *[^0-9a-f]* ]] \
    || { print -r -- "FAIL: git's checkout here has no HEAD commit (a full 40-hex id)"; exit 1; }
elif [[ -n ${AI0C_GIT_DIR:-}${AI0C_REV:-} ]]; then
  [[ ${AI0C_GIT_DIR:-} == /* && -d ${AI0C_GIT_DIR:-} ]] \
    || { print -r -- "FAIL: AI0C_GIT_DIR is not a directory's absolute path (AI0C_GIT_DIR and AI0C_REV are set together)"; exit 1; }
  [[ ${#${AI0C_REV:-}} == 40 && ${AI0C_REV:-} != *[^0-9a-f]* ]] \
    || { print -r -- "FAIL: AI0C_REV is not a commit's full 40-hex id (AI0C_GIT_DIR and AI0C_REV are set together)"; exit 1; }
  gmode=given; GA=(--git-dir=$AI0C_GIT_DIR); REV=$AI0C_REV
  [[ $(gq $GA rev-parse --verify --quiet "$REV^{commit}" 2>/dev/null) == $REV ]] \
    || { print -r -- "FAIL: AI0C_GIT_DIR ($AI0C_GIT_DIR) holds no commit $REV"; exit 1; }
else
  gmode=none; REV=
fi
# Version 20 (brief §1.1; review 19, R19T-1 MEDIUM): THE TIE (the header). walk.pl re-hashes in perl every object it
# reads from git (git is its byte source only) and walks the trees itself; tiewalk runs it for one commit and prints its
# counts, or every refusal (naming the object id) and FAILs; its git command is gq's, with the repository arguments
# given after --; tiecross, the cross-check (a belt), runs git ls-tree -r -z of the same paths, which must print perl's walk
cat > $tmpd/walk.pl <<'PERL'
use strict; use warnings; use Digest::SHA ();
# walk.pl <out dir> <copy dir, or -> <label> <commit id> <spec>... -- <git command>...: THE TIE, in perl. git is a
# byte source only: every object is read with `git cat-file <type> <id>` (its raw bytes, no filter, no textconv) and
# re-hashed here, the SHA-1 of "<type> <length>\0" and the bytes, which must be its id (and, a belt, git hash-object
# --no-filters --literally over the same bytes must agree: git's SHA-1, SHA1_DC where git is built with it, refuses a
# known collision attack's blocks); the commit's tree line and every tree's entries are parsed here from those bytes
# (git's tree format, "<mode> <name>\0<20-byte id>": the modes 100644, 100755, 120000, 160000 and 40000 only, names
# neither empty, ".", "..", ".git" nor holding "/" or (version 20, fix part: the design check's R20D-1) a control
# character, a byte below 0x20 or 0x7f, sorted as git sorts them, none twice). A spec is d:<path> (a
# directory: every tree under it read, every entry listed), f:<path> (a file: its entry), x:<path> (a file whose
# blob is read, re-hashed and written to <copy dir>/<path>) or D:<path> (a directory whose every blob is so
# written). Prints "W <label> <commit> <root tree>", "T <tree id> <path>" per tree read, "B <blob id> <path>" per
# blob read, "E <mode> <type> <id> <path>" per entry listed, then "N <label> <objects> <trees> <blobs> <objects git
# hash-object agreed on>"; writes <out dir>/walk.z, the entries as `git ls-tree -r -z --full-tree <commit> -- <the
# specs' paths>` prints them (tree order), <out dir>/walk.txt, the same with a newline for each NUL, and <out
# dir>/paths.z, their paths alone. A refusal prints "X <why, naming the object id>" and exits 1, before anything is
# written to the copy directory (every blob is read and re-hashed first); a usage error exits 2.
my ($out, $cdir, $label, $cid, @a) = @ARGV;
my $i = 0; $i++ while $i < @a && $a[$i] ne '--';
(defined $cid && $cid =~ /\A[0-9a-f]{40}\z/ && $i < @a && $i > 0 && $i < $#a && -d $out) or exit 2;
my @spec = @a[0 .. $i - 1]; my @git = @a[$i + 1 .. $#a];
my (%want, %on, @wl);   # %want: path => d, f, x or D; %on: every directory on the way to one
for (@spec) {
  my ($k, $p) = /\A([dfxD]):([^\/\0].*)\z/s or exit 2;
  ($p !~ m{(?:\A|/)\.\.?(?:/|\z)} && $p !~ m{//|/\z}) or exit 2;
  exists $want{$p} and exit 2; $want{$p} = $k; push @wl, $p;
  my $q = $p; while ($q =~ s{/[^/]+\z}{}) { $on{$q} = 1 }
}
(grep { /[xD]/ } values %want) and ($cdir ne '-' && -d $cdir || exit 2);
my ($nt, $nb, $ndc, @E, @rec, @xb, %found) = (0, 0, 0);
sub refuse { print "X $_[0]\n"; exit 1 }
sub obj {   # ($type, $id, $what): the object's bytes, re-hashed
  my ($t, $id, $what) = @_;
  open(my $h, '-|', @git, 'cat-file', $t, $id) or refuse("git cat-file $t $id could not run ($what)");
  binmode $h; local $/; my $b = <$h>; $b = '' unless defined $b;
  close $h or refuse("git cat-file $t $id failed (rc " . ($? >> 8) . "): the store gives no $t $id ($what)");
  my $h1 = Digest::SHA::sha1_hex("$t " . length($b) . "\0" . $b);
  $h1 eq $id or refuse("the $t object $id ($what) is not the bytes of $id: they hash to $h1 (a forged or corrupt object in the store)");
  # a belt (brief §1.4): git's own SHA-1, SHA1_DC where git is built with it (the log prints its build options), which
  # refuses bytes holding a known SHA-1 collision attack's blocks, must give the same id
  open my $o, '>:raw', "$out/obj" or refuse("cannot write $out/obj"); print $o $b; close $o or refuse("cannot write $out/obj");
  open(my $g, '-|', @git, 'hash-object', '--no-filters', '--literally', '-t', $t, "$out/obj") or refuse("git hash-object could not run ($what)");
  my $h2 = do { local $/; <$g> }; $h2 = '' unless defined $h2; $h2 =~ s{\n\z}{};
  close $g && $h2 eq $id or refuse("git hash-object --no-filters --literally -t $t gives " . ($h2 eq '' ? 'no id' : $h2) . " (rc " . ($? >> 8) . ") for the bytes of $id ($what): git's SHA-1 (SHA1_DC refuses a collision attack's blocks) does not agree");
  $ndc++;
  return $b;
}
sub tree {   # ($id, $path): the tree's entries [mode, name, id], each tree re-hashed and parsed
  my ($tid, $path) = @_; my $w = $path eq '' ? 'the root' : $path;
  my $b = obj('tree', $tid, "$label tree $w"); $nt++;
  print "T $tid ", ($path eq '' ? '.' : $path), "\n";
  my (@e, $prev, %nm); my $at = 0; pos($b) = 0;
  while ($at < length $b) {
    $b =~ /\G(100644|100755|120000|160000|40000) ([^\0\/]+)\0(.{20})/gcs
      or refuse("the tree $tid ($label, $w) is not in git's tree format at byte $at (a mode other than 100644, 100755, 120000, 160000 or 40000, an empty name or one holding /, or no NUL)");
    my ($m, $n, $id) = ($1, $2, unpack('H*', $3)); $at = pos($b);
    ($n ne '.' && $n ne '..' && lc($n) ne '.git') or refuse("the tree $tid ($label, $w) holds the name '$n'");
    # version 20, fix part (the design check's R20D-1 MEDIUM): walk.txt, the digest's text, and the walk's "T" and "E"
    # lines hold one record per line, so a name holding a new-line character (or any control character) could read as
    # two records: a commit whose tree held "NOTE.md\n100644 blob <id>\t<path>/Proofs.v" printed the digest of a copy
    # whose Proofs.v was not its blob
    if ($n =~ /[\x00-\x1f\x7f]/) { (my $e = $n) =~ s/([\x00-\x1f\x7f\\])/sprintf('\\x%02x', ord $1)/ge; refuse("the tree $tid ($label, $w) holds a name with a control character (a byte below 0x20, or 0x7f): '$e' (the name as perl renders it: each control character and each backslash written \\xHH)") }
    my $k = $m eq '40000' ? "$n/" : $n;
    (!$nm{$n}++ && (!defined $prev || ($prev cmp $k) < 0)) or refuse("the tree $tid ($label, $w): its entries are not in git's order, or a name repeats ($n)");
    $prev = $k; push @e, [$m, $n, $id];
  }
  return @e;
}
sub visit {   # ($tree id, its path, the spec it lies in or '')
  my ($tid, $path, $in) = @_;
  for my $e (tree($tid, $path)) {
    my ($m, $n, $id) = @$e; my $p = $path eq '' ? $n : "$path/$n";
    my $k = $in || $want{$p} || '';
    $found{$p} = 1 if !$in && exists $want{$p};
    if ($k eq 'd' || $k eq 'D') {
      if ($m eq '40000') { visit($id, $p, $k); next }
      $in or refuse("$p in $label $cid is mode $m, not a directory (40000)");
    } elsif ($k eq 'f' || $k eq 'x') {
      ($m eq '100644' || $m eq '100755') or refuse("$p in $label $cid is mode $m, not a regular file (100644 or 100755)" . ($m eq '40000' ? ': a directory where a file is expected' : ''));
    } elsif ($on{$p}) {
      $m eq '40000' or refuse("$p in $label $cid is mode $m, not a directory (40000), on the way to " . join(', ', grep { index($_, "$p/") == 0 } @wl));
      visit($id, $p, ''); next;
    } else { next }
    my $ty = $m eq '160000' ? 'commit' : $m eq '40000' ? 'tree' : 'blob';
    push @E, "$m $ty $id $p"; push @rec, "$m $ty $id\t$p";
    push @xb, [$m, $id, $p] if $k eq 'x' || $k eq 'D';
  }
}
my $cb = obj('commit', $cid, "$label commit");
$cb =~ /\Atree ([0-9a-f]{40})\n/ or refuse("the commit $cid ($label) does not begin with a tree line");
my $root = $1;
print "W $label $cid $root\n";
visit($root, '', '');
for my $p (@wl) { $found{$p} or refuse("no $p in $label ${cid}'s tree $root") }
for (@xb) { my ($m) = @$_; ($m eq '100644' || $m eq '100755') or refuse("$_->[2] in $label $cid is mode $m, not a regular file (100644 or 100755): nothing is written") }
my @bytes;
for (@xb) { my ($m, $id, $p) = @$_; push @bytes, [obj('blob', $id, "$label blob $p"), $m, $p]; $nb++; print "B $id $p\n" }
for (@bytes) {   # every blob verified: now the copy is written
  my ($b, $m, $p) = @$_; my $f = "$cdir/$p"; my $d = $f; $d =~ s{/[^/]+\z}{};
  my $q = ''; for my $c (split m{/}, substr($d, length($cdir) + 1)) { $q .= "/$c"; my $dd = "$cdir$q"; -d $dd or mkdir $dd or refuse("cannot make $dd") }
  -e $f || -l $f and refuse("$f exists already");
  open my $o, '>:raw', $f or refuse("cannot write $f"); print $o $b; close $o or refuse("cannot write $f");
  chmod($m eq '100755' ? 0755 : 0644, $f) or refuse("cannot chmod $f");
}
for ([ 'walk.z', "\0", @rec ], [ 'walk.txt', "\n", @rec ], [ 'paths.z', "\0", map { (split /\t/, $_, 2)[1] } @rec ]) {
  my ($fn, $t, @l) = @$_; open my $o, '>:raw', "$out/$fn" or exit 2; print $o map { "$_$t" } @l; close $o or exit 2;
}
print "E $_\n" for @E;
unlink "$out/obj";
print "N $label ", 1 + $nt + $nb, " $nt $nb $ndc\n";
exit 0;
PERL
typeset -A tien   # each commit's "<objects> <trees> <blobs> <agreed>", for the ok lines
tiewalk() {  # $1 = label, $2 = commit, $3 = the walk's directory, $4 = the copy directory or -, then the specs, --, gq's repository arguments
  local lb=$1 c=$2 d=$3 x=$4 wo rc; shift 4
  mkdir -p $d || exit 1; [[ $x == - ]] || mkdir -p $x || exit 1
  wo=$(perl $tmpd/walk.pl $d $x $lb $c "${@[1,${@[(i)--]}]}" $GITX -c core.fsmonitor=false "${@[${@[(i)--]}+1,-1]}" 2>&1); rc=$?
  print -r -- "$wo" > $d/out.txt
  if (( rc != 0 )); then
    print -rl -- ${(M)${(f)wo}:#X *} | head -4
    local xl=(${(M)${(f)wo}:#X *}); (( ${#xl} )) || print -r -- "$wo" | tail -3
    print -r -- "FAIL: the tie: $lb $c: an object on the path from the commit to the files the build reads is not the object its id names (re-hashed in perl from git cat-file's bytes), or the walk found what the build cannot read (rc $rc)"; exit 1
  fi
  local nl=(${=${(M)${(f)wo}:#N $lb *}#N $lb })
  (( ${#nl} == 4 && nl[1] == 1 + nl[2] + nl[3] && nl[4] == nl[1] && nl[2] >= 1 )) \
    || { print -r -- "$wo" | tail -3; print -r -- "FAIL: the tie: $lb's walk printed no count line of the expected form"; exit 1; }
  tien[$lb]="${(j: :)nl}"
}
tiecross() {  # $1 = label, $2 = commit, $3 = the walk's directory, then the paths ls-tree lists, --, gq's repository arguments: the belt
  local lb=$1 c=$2 d=$3; shift 3
  gq "${@[${@[(i)--]}+1,-1]}" ls-tree -r -z --full-tree $c -- "${@[1,${@[(i)--]}-1]}" > $d/git.z 2> $d/git.err \
    || { head -3 $d/git.err; print -r -- "FAIL: git ls-tree -r -z --full-tree $c (the tie's cross-check)"; exit 1; }
  cmp -s $d/git.z $d/walk.z \
    || { print -r -- "FAIL: git ls-tree -r -z --full-tree $c does not print perl's walk of $lb (a belt: git's own reading of the trees disagrees with the re-hashed objects)"; exit 1; }
}
if [[ $gmode != none ]]; then
  tiewalk REV $REV $tmpd/w.rev - d:$P f:$PH/Syntax.v f:$PH/Values.v f:$PH/Interp.v -- $GA
  tiecross REV $REV $tmpd/w.rev $P $PH/Syntax.v $PH/Values.v $PH/Interp.v -- $GA
  tn=(${=tien[REV]})
  print -r -- "ok the tie: $REV's commit object and the ${tn[2]} trees from its root tree to all of $P and to h2/coq's three files, ${tn[1]} objects, each re-hashed in perl from git cat-file's raw bytes (and agreed by git hash-object, ${gbo[1]:-SHA-1}); the walk over them is perl's: $(grep -c '^E ' $tmpd/w.rev/out.txt) entries; git ls-tree -r -z prints exactly that walk (a belt)"
fi
# Since version 9 (review 8, R8C-2, R8F-4): the sha256 of every source file the build reads
# in this directory, the generator and the vendored oracle excerpt included, so that no
# change to a source leaves the log byte for byte the same (h2/coq's three files are the
# `pin` lines below). A listed file that is missing fails. Since version 11 also twin/'s
# scan and its output G.txt, which AI0c.v's twin cites (§3), so that a change to G shows in
# the log too; since version 12 also the precision check and pdftex.web's pinned sha256,
# which the G check below reads; since version 13, part 3 also twin/G.roots, the manifest of
# the scan's ROOTS, STOP and INPUT sets; since version 14 also options.allow (stage 1's option
# whitelist), twin/errs.txt and twin/errs_ch.txt; since version 15 also twin/tests.txt, the
# choosing tests dout dictates; since version 16 also twin/caps.txt, the overflow sites and
# CapErr's bytes.
SRCLIST=(build.sh ${^FILES}.v Check.v Check.heads Check.defs h2.sha256 gen_loop_table.py
         oracle_excerpt.py mutants/mutants.sh mutants/RefuteM1.v mutants/RefuteM2.v mutants/RefuteM3.v
         twin/gscan.py twin/G.txt twin/G.roots twin/precision_check.py twin/pdftex.web.sha256
         options.allow twin/errs.txt twin/errs_ch.txt twin/tests.txt twin/caps.txt)
DOCLIST=(NOTE.md)
# Version 19 (brief §1.3; review 18, R18T-2 = R18C-1 = B R18D-1 MEDIUM): NO SYMBOLIC LINK. Version 18 tested each
# source with [[ -f ]], which a link passes, and hashed, copied and re-hashed the link's target, so a commit whose
# Proofs.v is a link to a file outside every commit built ALL OK (review 18's sym, gsym, gsymclone). Refused,
# before any file is read: the build root, a listed path or any directory on it from the build root down
# (twin/, mutants/), $H2's two directories and three files, and anything under this directory or under $H2
# that is a link. Hard links need no check: a hard link is the file itself, whose bytes the manifest below
# hashes and compares with the commit's blob, and which the end hashes again.
lnk=(); [[ -L $here ]] && lnk+=($here)
for f in $SRCLIST $DOCLIST; do
  q=$f; while :; do [[ -L $q ]] && lnk+=($q); [[ $q == */* ]] || break; q=${q%/*}; done
done
for q in ${H2:h} $H2 $H2/Syntax.v $H2/Values.v $H2/Interp.v; do [[ -L $q ]] && lnk+=($q); done
lnk+=(**/*(D@N) $H2/**/*(D@N)); lnk=(${(u)lnk})
if (( ${#lnk} )); then
  # version 25, fix part (the design check of parts 1 and 2, B R25D-4 LOW): perl renders the link's text before the filter, so a
  # backslash in it is written \x5c too (version 24 left it, and "\x1b" in a text and an ESC byte printed alike), and the line says
  # whose rendering it is: the filter's inverse applied twice gives the text's bytes
  for x in $lnk; do pname $x; print -r -- "a symbolic link: $REPLY -> $(perl -e 'my $t = readlink $ARGV[0]; $t = "?" unless defined $t; $t =~ s/([^\x20-\x5b\x5d-\x7e])/sprintf("\\x%02x", ord $1)/ge; print $t' -- $x) (its text as perl renders it: each byte outside printable ASCII and each backslash written \xHH)"; done
  print -r -- "FAIL: a symbolic link among the files the build reads or the directories that hold them (the build root, a listed path or a directory on it, h2/coq's, anything under this directory or under h2/coq)"; exit 1
fi
print -r -- "ok no symbolic link: the build root, the ${#SRCLIST} sources and ${#DOCLIST} other listed file, every directory on their paths, h2/coq and its directory and three files, and anything under this directory or under h2/coq (a hard link is the file itself: the manifest hashes its bytes)"
typeset -A srcsha   # version 18: each source's sha256 as printed, which the end compares
for f in $SRCLIST; do
  [[ -f $f ]] || { print -r -- "FAIL: the source $f is missing"; exit 1; }
  srcsha[$f]=$(sha256 $f)
  print -r -- "sha256 $f ${srcsha[$f]}"
done
# Version 18 (review 17, R17T-1): the files of this directory that the build reads nowhere, and what
# the directory holds now (the end requires the same: the build writes nothing here)
here0=(**/*(DN^/))
# Where git's checkout here is docs/v27/spike/ai/ai0c, its tracked files must be exactly SRCLIST's
# and DOCLIST's: a tracked file the build does not list (review 17's D3: a committed Proofs.vo, which
# version 17 loaded) and a listed file git does not track both fail. Version 19: the files are HEAD's tree's
# (git ls-tree), not the index's (version 18's git ls-files), and the manifest below compares each with its
# entry there (version 20: perl's walk, the tie). Elsewhere (a copy) the directory's own files must be exactly those, so a committed file the
# build does not list fails there too, and so does a copy holding an old build's .vo files (review 17's
# D); and (version 19, brief §1.7) which files and BYTES a copy holds is tied to a commit by the manifest
# alone: a git archive need not hold the committed bytes (export-subst rewrites them; review 18, R18T-1).
listed=($SRCLIST $DOCLIST)
if [[ $gmode == checkout ]]; then
  trk=(${${(M)${(0)"$(<$tmpd/w.rev/paths.z)"}:#$P/*}#$P/}); what=tracked
  how="perl's walk of $REV (HEAD; version 19 read git ls-tree): the ${#trk} files HEAD's tree holds in this directory"
else
  trk=($here0); what=here
  how="no git checkout of $P here: the ${#trk} files this directory holds (a copy's bytes are tied to a commit by the manifest below alone: a git archive need not hold the committed bytes, since .gitattributes' export-subst rewrites them)"
fi
xtra=(${trk:|listed}); xmis=(${listed:|trk}); xuniq=(${(u)listed})   # zsh: ${#${...}} would count characters
if (( ${#xtra} || ${#xmis} || ${#trk} != ${#listed} || ${#xuniq} != ${#listed} )); then
  for x in $xtra; do pname $x; print -r -- "$what, not listed by the build (SRCLIST or DOCLIST): $REPLY"; done
  for x in $xmis; do pname $x; print -r -- "listed by the build, not $what: $REPLY"; done
  print -r -- "FAIL: this directory's ${what} files are not exactly the build's SRCLIST and DOCLIST"; exit 1
fi
print -r -- "ok $how are exactly SRCLIST's ${#SRCLIST} and DOCLIST's ${#DOCLIST} (${DOCLIST[*]}, which no stage reads)"
# Version 18 (review 17, R17T-1): the FRESH DIRECTORY, holding only the build's Coq sources, copied, each
# byte for byte the file hashed above; stage 0 compiles them there and every later stage loads AI0c
# from it alone
AID=$tmpd/fresh
mkdir $AID || exit 1
csrc=(${^FILES}.v Check.v)
for f in $csrc; do
  cp $f $AID/$f && cmp -s $f $AID/$f || { print -r -- "FAIL: $f could not be copied into the fresh directory"; exit 1; }
done
aidf=($AID/*(DN:t))
xtra=(${aidf:|csrc})
(( ${#aidf} == ${#csrc} && ${#xtra} == 0 )) || { print -r -- "${aidf[*]}"; print -r -- "FAIL: the fresh directory holds other files than the build's Coq sources"; exit 1; }
print -r -- "ok the fresh directory holds only the build's ${#csrc} Coq sources (${csrc[*]}), each byte for byte the file hashed above; stage 0 compiles them there, and every coqc and coqchk call loads AI0c from it alone"
# version 19 (review 18, R18P-3 LOW): each hash line is appended inside the loop, so that a FAIL line reaches the
# log (version 18 redirected the whole loop into $tmpd/h2.sha256, FAIL lines included)
: > $tmpd/h2.sha256 || exit 1
for f in Syntax Values Interp; do
  [[ -f $H2/$f.v ]] || { print -r -- "FAIL: $H2/$f.v is missing"; exit 1; }
  cp $H2/$f.v $PSD/$f.v || { print -r -- "FAIL: $H2/$f.v could not be copied into the fresh PS directory"; exit 1; }
  print -r -- "$(sha256 $PSD/$f.v)  $f.v" >> $tmpd/h2.sha256
done
if ! cmp -s $tmpd/h2.sha256 h2.sha256; then
  diff h2.sha256 $tmpd/h2.sha256 | sed 's/^/  /'
  print -r -- "FAIL: h2/coq's Syntax.v, Values.v and Interp.v are not the files h2.sha256 pins"; exit 1
fi
for l in ${(f)"$(<h2.sha256)"}; do print -r -- "pin ${l#*  } ${l%%  *}"; done
# Version 19 (brief §0, §1.2, §1.4, §1.5; review 18, R18T-1 MEDIUM, R18T-2 = R18C-1 = B R18D-1 MEDIUM, B R18D-2 =
# R18C-3 LOW): THE MANIFEST, which ALL OK certifies: (path, git mode, git blob id, sha256) of every file the build
# reads from the repository, SRCLIST's, DOCLIST's and h2/coq's three, computed here from the very bytes compiled
# (the fresh directory's copies of the Coq sources, the PS directory's of h2/coq's three files, every other file
# as read here) with no git and no filter: the blob id is the SHA-1 of "blob <length>\0" and the bytes, the mode
# 100755 where the owner may execute the file, else 100644 (perl's Digest::SHA; a file is opened without following
# a link). Each entry is printed, and one sha256 over the entries sorted by path, each written as git ls-tree -r
# writes a tree entry ("<mode> blob <blob id>\t<path>\n"), the manifest's DIGEST. Where git sees the commit
# (gmode checkout: HEAD; gmode given: AI0C_REV in AI0C_GIT_DIR) every entry must be that tree's entry IN PERL'S
# WALK (version 20, the tie; version 19 compared `git ls-tree -r -z`, which reads the store unverified: review 19's
# R19T-1) (a regular file, mode 100644 or 100755, never a link 120000 or a submodule; the same blob id), every path
# the tree holds under this directory must be an entry (so every tracked path here is in the manifest), and the
# walk, each entry so written, must hash to the digest; elsewhere the last line names the digest and the reader's
# protocol's digest mode, which computes a commit's from a perl walk of its objects (NOTE.md §5; version 19 named
# `git ls-tree -r | shasum -a 256`, which trusts the store). At the end every entry is computed again and must be
# unchanged.
cat > $tmpd/manifest.pl <<'PERL'
use strict; use warnings; use Digest::SHA; use Fcntl;
# manifest.pl <list> [<tree.z>]: <list> holds one line per file the build reads, "<path in the repository> <file
# read here>"; prints "M <mode> <blob id> <sha256> <path>" per file, sorted by path, then "D <digest>", the sha256
# over "<mode> blob <blob id>\t<path>\n" in that order. With <tree.z>, a commit's `git ls-tree -r -z` of those
# paths, it compares: each record a regular file, the paths exactly the list's, each mode and blob id the same;
# it prints "X <difference>" for each and exits 1 (version 20: <tree.z> is perl's walk, walk.pl's walk.z, in that form)
my ($list, $tz) = @ARGV;
open my $l, '<', $list or exit 2; my @in = <$l>; close $l;
my %m;
for (@in) {
  chomp; my ($p, $f) = /\A(\S+) (.+)\z/ or exit 2;
  exists $m{$p} and do { print "listed twice: $p\n"; exit 1 };
  sysopen my $h, $f, O_RDONLY | O_NOFOLLOW or do { print "cannot open $f (missing, or a symbolic link)\n"; exit 1 };
  my @st = stat $h or exit 2; -f _ or do { print "not a regular file: $f\n"; exit 1 };
  binmode $h; local $/; my $b = <$h>; $b = '' unless defined $b; close $h;
  $m{$p} = [($st[2] & 0100) ? '100755' : '100644', Digest::SHA::sha1_hex("blob " . length($b) . "\0" . $b), Digest::SHA::sha256_hex($b)];
}
my $t = '';
for my $p (sort keys %m) { my ($md, $id, $sh) = @{$m{$p}}; print "M $md $id $sh $p\n"; $t .= "$md blob $id\t$p\n" }
print "D ", Digest::SHA::sha256_hex($t), "\n";
exit 0 unless defined $tz;
open my $z, '<:raw', $tz or exit 2; my $zs = do { local $/; <$z> }; close $z;
my (%g, @bad);
for my $r (split /\0/, defined $zs ? $zs : '') {
  my ($md, $ty, $id, $p) = $r =~ /\A([0-7]{6}) ([a-z]+) ([0-9a-f]{40})\t(.+)\z/s or do { print "X a git ls-tree record of an unexpected form\n"; exit 1 };
  $g{$p} = 1;
  if ($ty ne 'blob' || ($md ne '100644' && $md ne '100755')) {
    push @bad, "in the commit, $p is " . ($md eq '120000' ? 'a symbolic link' : $md eq '160000' ? 'a submodule' : "a $ty") . " (mode $md), not a regular file (100644 or 100755)"; next;
  }
  exists $m{$p} or do { push @bad, "in the commit's tree, not read by the build (not in the manifest): $p"; next };
  my ($mm, $mi) = @{$m{$p}};
  $mi eq $id or push @bad, "$p: the bytes read here are blob $mi, the commit's blob is $id";
  $mm eq $md or push @bad, "$p: mode $mm here, $md in the commit";
}
for my $p (sort keys %m) { $g{$p} or push @bad, "in the manifest, not in the commit's tree: $p" }
if (@bad) { print "X $_\n" for @bad; exit 1 }
exit 0;
PERL
: > $tmpd/manifest.in || exit 1
for f in $SRCLIST $DOCLIST; do
  src=$f; (( ${csrc[(Ie)$f]} )) && src=$AID/$f
  print -r -- "$P/$f $src" >> $tmpd/manifest.in
done
for f in Syntax Values Interp; do print -r -- "$PH/$f.v $PSD/$f.v" >> $tmpd/manifest.in; done
mo=$(perl $tmpd/manifest.pl $tmpd/manifest.in); rc=$?
(( rc == 0 )) || { print -r -- "$mo" | head -3; print -r -- "FAIL: the manifest could not be computed (rc $rc)"; exit 1; }
mfe=(${(M)${(f)mo}:#M *}); mdig=${${(M)${(f)mo}:#D *}#D }
(( ${#mfe} == ${#listed} + 3 )) && [[ ${#mdig} == 64 && $mdig != *[^0-9a-f]* ]] \
  || { print -r -- "$mo" | head -3; print -r -- "FAIL: the manifest has ${#mfe} entries for the ${#listed} listed files and h2/coq's three"; exit 1; }
typeset -A h2sha; for l in ${(f)"$(<$tmpd/h2.sha256)"}; do h2sha[$PH/${l#*  }]=${l%%  *}; done
for e in $mfe; do
  ee=(${=e}); print -r -- "manifest ${ee[2]} ${ee[3]} ${ee[4]} ${ee[5]}"
  f=${ee[5]#$P/}
  if [[ ${ee[5]} == $P/* ]] && (( ${+srcsha[$f]} )); then
    [[ ${srcsha[$f]} == ${ee[4]} ]] || { print -r -- "FAIL: ${ee[5]}'s sha256 in the manifest is not the one printed above"; exit 1; }
  elif (( ${+h2sha[${ee[5]}]} )); then
    [[ ${h2sha[${ee[5]}]} == ${ee[4]} ]] || { print -r -- "FAIL: ${ee[5]}'s sha256 in the manifest is not the PS directory's copy's"; exit 1; }
  fi
done
print -r -- "manifest: ${#mfe} entries (SRCLIST's ${#SRCLIST}, DOCLIST's ${#DOCLIST}, h2/coq's 3), each from the bytes compiled or read here, with no git and no filter; digest $mdig (the sha256 over the entries sorted by path, each as git ls-tree -r writes it)"
# version 19, part 3 (B R19D-1): each entry's sha256 by its path (the compile loop below checks each fresh copy
# against it, before and after its compile); bytesok, the re-check of every source, every fresh copy and the whole
# manifest (once every tree program before stage 1 has run, and at the end); treerun, which runs one of the tree's
# programs (build code: the header) in a process group of its own, its output to a file, and fails if a member of
# the group outlives it
typeset -A msha; for e in $mfe; do ee=(${=e}); msha[${ee[5]}]=${ee[4]}; done
bytesok() {  # $1 = when (for the FAIL line)
  local f mo1 rc
  for f in $SRCLIST; do [[ $(sha256 $f) == ${srcsha[$f]} ]] || { print -r -- "FAIL: $f changed $1 (its sha256 is not the one printed above)"; exit 1; }; done
  for f in $csrc; do [[ $(sha256 $AID/$f) == ${srcsha[$f]} ]] || { print -r -- "FAIL: the fresh directory's copy of $f changed $1"; exit 1; }; done
  mo1=$(perl $tmpd/manifest.pl $tmpd/manifest.in); rc=$?
  if (( rc != 0 )) || [[ $mo1 != $mo ]]; then
    diff <(print -r -- "$mo") <(print -r -- "$mo1") | head -6
    print -r -- "FAIL: a file the manifest lists changed $1 (rc $rc)"; exit 1
  fi
}
cpok() {  # $1 = a fresh copy, $2 = its path in the manifest, $3 = before or after
  [[ $(sha256 $1) == ${msha[$2]} ]] || { print -r -- "FAIL: ${1:t}, the copy compiled, is not its manifest entry's bytes $3 its compile"; exit 1; }
}
treerun() {  # $1 = the output file, then the command (a tree program)
  local o=$1 pg rc prc; shift
  perl -e 'setpgrp(0, 0) or die "setpgrp: $!\n"; exec @ARGV or die "exec: $!\n"' "$@" > $o 2>&1 < /dev/null &
  pg=$!; wait $pg; rc=$?
  pgrep -g $pg > $tmpd/treerun.left 2>&1; prc=$?
  local what=${${(M)@:#*.py}[1]:-$1}   # the tree program's file (the command, python3 -I -S <file> ...)
  (( prc == 1 )) || { cat $tmpd/treerun.left | head -3; print -r -- "FAIL: a process of ${what:t}'s group outlived it, or pgrep could not run (pgrep rc $prc): a tree program must leave no process behind"; exit 1; }
  return $rc
}
if [[ $gmode == none ]]; then
  exc+=("the manifest's commit: no git checkout of $P here, and AI0C_GIT_DIR and AI0C_REV are not set; the manifest's digest is $mdig, a commit C's when the reader's protocol (NOTE.md section 5) prints it for C: zsh -f reader.zsh digest <C's repository> C, which walks C's objects in perl, re-hashing each (SHA-1 and SHA-256 TRUSTED); or check this copy with reader.zsh check and build it with AI0C_GIT_DIR and AI0C_REV set")
  print -r -- "manifest: NOT CHECKED here: that it is a commit's tree (no git checkout of $P here, and AI0C_GIT_DIR and AI0C_REV are not set)"
else
  # version 23, fix part (the design check of part 1, B R23D-4 LOW): git's view of the checkout's path (its physical path, which a
  # symbolic link to an ancestor named with a new-line made three lines of this log) is printed through pname, here and below
  if [[ $gmode == checkout ]]; then gtop; print -r -- "git: the manifest is compared with $REV, HEAD of git's checkout here ($REPLY)"
  else print -r -- "git: the manifest is compared with $REV, AI0C_REV in AI0C_GIT_DIR ($AI0C_GIT_DIR)"; fi
  mc=$(perl $tmpd/manifest.pl $tmpd/manifest.in $tmpd/w.rev/walk.z); rc=$?
  if (( rc != 0 )); then
    print -rl -- ${${(M)${(f)mc}:#X *}#X } | head -12
    print -r -- "FAIL: the manifest is not $REV's tree as perl's walk reads it (the bytes read here are not that commit's blobs, a file is not a regular file there, or the files differ; rc $rc)"; exit 1
  fi
  [[ $(sha256 $tmpd/w.rev/walk.txt) == $mdig ]] \
    || { print -r -- "FAIL: perl's walk of $REV, each entry as git ls-tree -r writes it, does not hash to the manifest's digest"; exit 1; }
  print -r -- "ok the manifest is $REV's tree as perl's walk reads it (the tie): each of its ${#mfe} entries is that tree's entry (a regular file, the same mode and blob id), every path the tree holds under $P is one of them, and the walk, each entry as git ls-tree -r writes it, hashes to its digest"
  # (a belt) no git attribute applies to a file the build reads: export-subst, ident, eol, text, filter or
  # working-tree-encoding rewrite a checkout's or an archive's bytes (the comparison above refuses the bytes
  # they rewrite; this names the attribute), in the working tree's view (gmode checkout) and in the commit's
  rp=($P/${^listed} $PH/Syntax.v $PH/Values.v $PH/Interp.v)
  if [[ $gmode == checkout ]]; then
    ca=$(gq check-attr -a -- $listed $H2/Syntax.v $H2/Values.v $H2/Interp.v 2>&1) || ca+=" (git check-attr failed)"
    cs=$(gq check-attr --source=$REV -a -- $listed $H2/Syntax.v $H2/Values.v $H2/Interp.v 2>&1) || cs+=" (git check-attr --source failed)"
  else
    ca=; cs=$(gq $GA check-attr --source=$REV -a -- $rp 2>&1) || cs+=" (git check-attr --source failed)"
  fi
  if [[ -n $ca$cs ]]; then
    print -rl -- ${(f)ca} ${(f)cs} | head -8
    print -r -- "FAIL: a git attribute applies to a file the build reads (git check-attr -a; export-subst, ident, eol, text, filter and working-tree-encoding rewrite a checkout's or an archive's bytes)"; exit 1
  fi
  av=; [[ $gmode == checkout ]] && av="the working tree's view and "
  print -r -- "ok git check-attr -a: no attribute applies to any of the ${#rp} files the build reads, in ${av}$REV's"
fi
# Version 19 (brief §1.5): with AI0C_GIT_DIR and AI0C_REV set (gmode given) both provenance items are checked as
# where git sees the commits, through AI0C_GIT_DIR (HA below). Version 20 (brief §1.1): by the tie: H2REV's three
# blobs and OREV's _oracle.py are read by walk.pl, each re-hashed with every tree on its path; h2.sha256 must be the
# sha256 of H2REV's three; and where a commit is compared (gmode checkout or given) its h2/coq tree must be H2REV's:
# the same tree object, re-hashed in both walks, so every file under it is H2REV's, the three the build reads among
# them (version 19 compared them with git diff in a checkout, the working tree, and git diff-tree in a copy, both of
# which trusted git's reading of the trees and ran core.fsmonitor's program)
HA=(); [[ $gmode == given ]] && HA=($GA)
# version 20, fix part (the design check's R20D-2 LOW): the id of the one tree a walk read at EXACTLY that path, from
# its "T <id> <path>" lines (version 20, part 2 matched the pattern "T * <path>" on new-line-split lines, which a
# name holding a new-line character fooled; walk.pl now refuses such a name, and the path is compared whole)
treeat() {  # $1 = a walk's out.txt, $2 = a path
  local l ids=()
  for l in ${(f)"$(<$1)"}; do [[ ${l[1,2]} == "T " && ${l[43]} == " " && ${l[44,-1]} == "$2" ]] && ids+=(${l[3,42]}); done
  (( ${#ids} == 1 )) && print -r -- ${ids[1]}
}
if gq $HA cat-file -e "$H2REV^{commit}" 2>/dev/null; then
  if [[ $gmode == given ]]; then print -r -- "git: the repository that sees $H2REV here is AI0C_GIT_DIR, $AI0C_GIT_DIR"
  else gtop; print -r -- "git: the repository that sees $H2REV here is $REPLY (git rev-parse --show-toplevel)"; fi
  tiewalk H2REV $H2REV $tmpd/w.h2 $tmpd/w.h2/x x:$PH/Syntax.v x:$PH/Values.v x:$PH/Interp.v -- $HA
  tiecross H2REV $H2REV $tmpd/w.h2 $PH/Syntax.v $PH/Values.v $PH/Interp.v -- $HA
  : > $tmpd/h2.git || exit 1
  for f in Syntax Values Interp; do print -r -- "$(sha256 $tmpd/w.h2/x/$PH/$f.v)  $f.v" >> $tmpd/h2.git; done
  cmp -s $tmpd/h2.git h2.sha256 \
    || { diff h2.sha256 $tmpd/h2.git | sed 's/^/  /'; print -r -- "FAIL: h2.sha256 is not $H2REV's h2/coq (its three blobs, re-hashed in perl)"; exit 1; }
  tn=(${=tien[H2REV]})
  h2t=$(treeat $tmpd/w.h2/out.txt $PH)
  if [[ $gmode != none ]]; then
    rvt=$(treeat $tmpd/w.rev/out.txt $PH)
    [[ ${#h2t} == 40 && $rvt == $h2t ]] \
      || { print -r -- "FAIL: $REV's h2/coq is the tree ${rvt:-?}, $H2REV's is ${h2t:-?} (both re-hashed in perl): not the same"; exit 1; }
    print -r -- "ok the tie: $H2REV's commit object, ${tn[2]} trees and three blobs, ${tn[1]} objects, re-hashed in perl; h2.sha256 is $H2REV's three blobs' sha256; $REV's h2/coq is $H2REV's: the same tree object $h2t in both walks"
  else
    exc+=("h2/coq's tree: no commit here to compare with $H2REV's")
    print -r -- "ok the tie: $H2REV's commit object, ${tn[2]} trees and three blobs, ${tn[1]} objects, re-hashed in perl; h2.sha256 is $H2REV's three blobs' sha256; NOT CHECKED here: that a commit's h2/coq is $H2REV's (no commit is compared here)"
  fi
else
  exc+=("h2.sha256's provenance: git cannot see $H2REV here")
  print -r -- "git: no repository here sees $H2REV"
  print -r -- "ok h2/coq's three files are h2.sha256's; NOT CHECKED here: that h2.sha256 is $H2REV's h2/coq"
fi
# LoopTable.v must be what the generator makes from the vendored oracle excerpt, and the
# excerpt must be the oracle's code at 15c59737 wherever git can see that revision (in a
# copy outside the repository it cannot, and the last line says so). Version 18 (R17T-4): the
# revision is pinned by its full id OREV; the excerpt's own header names it by the abbreviation OABB.
# Version 20: OABB must be OREV's prefix (version 19 also required git to resolve it to OREV, since
# gen_loop_table.py --extract then ran `git show OABB:scripts/tools/_oracle.py`; no git command reads it now).
OREV=15c597379f72c298c59488cc7ef8217e8e9dcf60 OABB=15c59737
[[ $OREV == $OABB* ]] || { print -r -- "FAIL: the abbreviation $OABB is not a prefix of $OREV"; exit 1; }
# Version 19, part 3 (B R19D-1 MEDIUM): the excerpt is compared with OREV's text BEFORE anything runs it (parts 1
# and 2 ran the generator, which runs the excerpt's body, first): gen_loop_table.py --extract writes the excerpt that
# OREV's _oracle.py holds, without running the committed one. Version 20 (brief §1.1): it reads OREV's _oracle.py
# from the file the tie wrote, the blob re-hashed in perl with every tree on its path (version 19's ran git show)
if gq $HA cat-file -e "$OREV^{commit}" 2>/dev/null; then
  if [[ $gmode == given ]]; then print -r -- "git: the repository that sees $OREV here is AI0C_GIT_DIR, $AI0C_GIT_DIR"
  else gtop; print -r -- "git: the repository that sees $OREV here is $REPLY (git rev-parse --show-toplevel)"; fi
  tiewalk OREV $OREV $tmpd/w.or $tmpd/w.or/x x:scripts/tools/_oracle.py -- $HA
  tiecross OREV $OREV $tmpd/w.or scripts/tools/_oracle.py -- $HA
  tn=(${=tien[OREV]})
  print -r -- "ok the tie: $OREV's commit object, ${tn[2]} trees and scripts/tools/_oracle.py's blob, ${tn[1]} objects, re-hashed in perl"
  treerun $tmpd/extract.out $PYX -I -S gen_loop_table.py --extract $OABB $tmpd/oracle_excerpt.py $tmpd/w.or/x/scripts/tools/_oracle.py \
    || { cat $tmpd/extract.out | tail -3; print -r -- "FAIL: could not extract the oracle's code at $OREV"; exit 1; }
  cmp -s $tmpd/oracle_excerpt.py oracle_excerpt.py \
    || { print -r -- "FAIL: oracle_excerpt.py is not the oracle's code at $OREV (compared before anything runs it)"; exit 1; }
  oexc="oracle_excerpt.py is ${OREV}:scripts/tools/_oracle.py's code (its blob re-hashed in perl; $OABB, as its header names it, is that id's prefix), compared before the generator ran it"
else
  exc+=("the oracle excerpt's provenance: git cannot see $OREV here (the excerpt ran unchecked, as build code)")
  print -r -- "git: no repository here sees $OREV"
  oexc="NOT CHECKED here: that oracle_excerpt.py is the oracle's code (it ran unchecked, as build code)"
fi
treerun $tmpd/gen.out $PYX -I -S gen_loop_table.py $tmpd/LoopTable.v \
  || { cat $tmpd/gen.out | tail -3; print -r -- "FAIL: gen_loop_table.py"; exit 1; }
cmp -s $tmpd/LoopTable.v LoopTable.v || { print -r -- "FAIL: LoopTable.v is not the generator's output"; exit 1; }
print -r -- "ok LoopTable.v is gen_loop_table.py's output; $oexc"
# Since version 12 (review 11, R11F-3): G.txt must be what gscan.py makes from pdftex.web,
# which is not in the repository; twin/pdftex.web.sha256 pins its sha256. Where a file with
# that sha256 is found ($PDFTEX_WEB, else the spike's source tree, whose absence is not a
# failure), gscan.py is re-run into the temporary directory: its recall check must pass
# (exit 0, and its last line RECALL PASS), G.txt must be byte for byte its output, and
# precision_check.py, which shares no code with gscan.py, must confirm every entry it prints
# (exit 0, and its counts of unconfirmed entries 0). Elsewhere a LIMIT line says so, and the
# last line names it.
# Since version 13, part 3 (review 12, R12T-2): what G is the scan OF (its ROOTS, STOP and
# INPUT sets: since version 13 the decision spans' routines, line_break and vert_break) is
# pinned by the committed manifest twin/G.roots, three lines `roots: ...`, `stop: ...`,
# `input side: ...`, which must be G.txt's three header lines (in every copy: G.txt is
# committed), so a scan with a routine moved into STOP or out of ROOTS, shipped with its own
# G.txt, fails (review 12's pg); and precision_check.py, reading the sets from G.roots, not
# from gscan.py, must find with its own call graph exactly the closure G.json lists (layout
# closure and input side, each routine's line range), so a scan that drops a callee any
# other way fails too. Only G.roots, gscan.py and G.txt changed together pass: a LIMIT (NOTE
# §7), like every co-located pin, which the three sha256 lines show.
web=${PDFTEX_WEB:-$HOME/.cache/lp-spike-h1/src/texk/web2c/pdftexdir/pdftex.web}
# version 21, fix part (the design check's R21D-8 LOW: L16): the path is printed, and a file there must be a regular file,
# not a link (its bytes are then pinned by twin/pdftex.web.sha256, below)
wsrc=${PDFTEX_WEB:+PDFTEX_WEB}; [[ -n $wsrc ]] || wsrc="the default path, PDFTEX_WEB unset"
if [[ -e $web || -L $web ]]; then
  [[ -f $web && ! -L $web ]] || { print -r -- "FAIL: pdftex.web's path $web ($wsrc) is not a regular file, or is a link"; exit 1; }
  print -r -- "pdftex.web: $web ($wsrc), a regular file, not a link"
else print -r -- "pdftex.web: $web ($wsrc): no file there"; fi
wl=$(<twin/pdftex.web.sha256); wsha=${wl%%  *}
[[ ${#wsha} == 64 && $wsha != *[^0-9a-f]* && $wl == "$wsha  pdftex.web" ]] \
  || { print -r -- "FAIL: twin/pdftex.web.sha256 is not one line '<sha256>  pdftex.web'"; exit 1; }
grep -q "^# G, generated by gscan.py (version 13) from pdftex.web (sha256 $wsha)" twin/G.txt \
  || { print -r -- "FAIL: twin/G.txt's first line does not name pdftex.web's pinned sha256"; exit 1; }
grm=(${(f)"$(<twin/G.roots)"})
(( ${#grm} == 3 )) && [[ ${grm[1]} == "roots: "[a-z]* && ${grm[2]} == "stop: "[a-z]* && ${grm[3]} == "input side: "[a-z]* ]] \
  || { print -r -- "FAIL: twin/G.roots is not the three lines 'roots: ...', 'stop: ...', 'input side: ...'"; exit 1; }
grh=(${(f)"$(grep -E '^# (roots|stop|input side): ' twin/G.txt)"})
if [[ ${(F)grh} != ${(F)${grm/#/# }} ]]; then
  diff <(print -rl -- ${grm/#/# }) <(print -rl -- $grh) | sed 's/^/  /'
  print -r -- "FAIL: twin/G.txt's roots, stop and input-side sets are not twin/G.roots'"; exit 1
fi
print -r -- "ok twin/G.txt's roots, stop and input-side sets are twin/G.roots' (${#${=grm[1]#roots: }} roots, ${#${=grm[2]#stop: }} stop, ${#${=grm[3]#input side: }} input)"
# Version 14 (brief §3; review 13, R13T-2, R13P-2): twin/errs.txt, the ERROR SITES of the spans'
# closures (every routine there that calls error, pdf_error, succumb, overflow, fatal_error,
# confusion or char_warning, with the lines), which precision_check.py writes from its own call
# graph on G.roots: in every copy its first line names pdftex.web's pinned sha256 and its three
# set lines are G.roots'; where pdftex.web is found, it is byte for byte precision_check.py's
# output (below), and elsewhere the last line names twin/errs.txt (version 15; review 14, R14T-2:
# version 14's named only G.txt). Evidence of which spans can raise an error that halts the run
# (a DHalt), not a definition; twin/errs_ch.txt lists the change files' sites by hand.
grep -q "^# errs, generated by precision_check.py (version 14) from pdftex.web (sha256 $wsha) and twin/G.roots: " twin/errs.txt \
  || { print -r -- "FAIL: twin/errs.txt's first line does not name pdftex.web's pinned sha256 and twin/G.roots"; exit 1; }
geh=(${(f)"$(grep -E '^# (roots|stop|input side): ' twin/errs.txt)"})
if [[ ${(F)geh} != ${(F)${grm/#/# }} ]]; then
  diff <(print -rl -- ${grm/#/# }) <(print -rl -- $geh) | sed 's/^/  /'
  print -r -- "FAIL: twin/errs.txt's roots, stop and input-side sets are not twin/G.roots'"; exit 1
fi
print -r -- "ok twin/errs.txt's roots, stop and input-side sets are twin/G.roots'; $(grep -c '^layout ' twin/errs.txt) layout and $(grep -c '^input ' twin/errs.txt) input-side routines listed as calling an error routine"
# Version 15 (brief §1 (h); review 14, R14P-4): twin/tests.txt, the CHOOSING TESTS of the decision
# spans that AI0c.v's dout (§3, item (b)) dictates, one line per test, `D<k> l.<n> <the exact text
# of pdftex.web line n> | <what the decision dictates>`, the tests left to pdfTeX's code marked
# `own:`. dout's prose cites this file for the tests' texts. In every copy its first line must be
# byte for byte the line below, which names pdftex.web's pinned sha256 and the counts pinned here
# (tests_n lines, tests_d dictated), and the file must hold exactly tests_n test lines of that
# form, tests_n - tests_d of them `own:`, with no line number twice and no `|` in a dictation;
# where pdftex.web is found, each text must be byte for byte pdftex.web's line n (below), else the
# last line names twin/tests.txt. Since review 15 (R15A-5) the SEQUENCE of the lines' keys,
# `D<k>:<n>:dict` or `D<k>:<n>:own`, must also be exactly tests_keys below in every copy: version
# 15's part 1 checked only the counts, so an own/dictated pair swapped, a test replaced by another
# line of pdftex.web with its exact text, or a D tag changed passed even where pdftex.web is found
# (~/.cache/lp-ai0c/v15/dcheck/all/plant/results.txt, P3-P5). So a test deleted, added, swapped,
# relabelled, moved to another line or kind, or the header edited, fails in every copy; a wrong
# text where pdftex.web is found. What each test dictates is prose, which nothing checks.
# Version 16, part 2 (review 15, R15C-2): the header (tests_h, and twin/tests.txt's first line,
# pinned byte for byte together) names the key-sequence check too.
tests_n=25 tests_d=20
tests_keys="D1:25447:dict D1:25457:dict D1:25544:dict D1:24809:dict D1:24831:dict D1:25223:dict D1:25227:dict D1:25284:dict D1:25288:dict D1:25307:dict D1:25720:dict D1:25724:dict D1:25730:dict D1:25746:dict D1:25751:dict D1:24751:own D1:25312:own D1:25478:own D1:25722:own D2:28264:dict D2:28273:dict D2:28290:own D2:28317:dict D3:27667:dict D3:27671:dict"
tests_h="# tests, the choosing tests of AI0c.v's dout (version 15) in pdftex.web (sha256 $wsha): $tests_n lines below, one per test, \"D<k> l.<n> <the exact text of pdftex.web line n> | <what the decision dictates>\"; $tests_d dictated, $(( tests_n - tests_d )) marked \"own:\" (pdfTeX's own in every dictated run, with why); a test of the spans not listed is pdfTeX's own; build.sh checks this line, the count and the sequence of the lines' keys in every copy, and each text against pdftex.web byte for byte where pdftex.web with this sha256 is found"
cat > $tmpd/tests.pl <<'PERL'
use strict; use warnings;
# tests.pl <tests.txt> <header> <n> <n dictated> <keys> [<pdftex.web>]: exit 0 and one summary
# line, or 1
my ($f, $hdr, $n, $nd, $keys, $web) = @ARGV;
open my $h, '<:raw', $f or exit 2; local $/ = "\n"; my @l = <$h>; close $h;
(@l && $l[-1] =~ /\n\z/) or do { print "the file does not end with a newline\n"; exit 1 };
chomp @l;
$l[0] eq $hdr or do { print "its first line is not the pinned header\n"; exit 1 };
my @t = @l[1 .. $#l];
@t == $n or do { printf "%d test lines, not %d\n", scalar @t, $n; exit 1 };
my (%seen, $own, @w, @k);
if (defined $web) { open my $g, '<:raw', $web or exit 2; @w = <$g>; close $g; chomp @w; }
for my $i (0 .. $#t) {
  my ($k, $ln, $txt, $dict) = $t[$i] =~ /^(D[123]) l\.([1-9][0-9]*) (.*) \| ([^|]+)\z/s
    or do { printf "line %d is not 'D<k> l.<n> <text> | <dictation>'\n", $i + 2; exit 1 };
  $seen{$ln}++ and do { print "l.$ln is listed twice\n"; exit 1 };
  $own++ if $dict =~ /^own: /;
  push @k, "$k:$ln:" . ($dict =~ /^own: / ? 'own' : 'dict');
  if (defined $web) {
    ($ln <= @w && $txt eq $w[$ln - 1])
      or do { printf "line %d: its text is not pdftex.web's l.%d\n", $i + 2, $ln; exit 1 };
  }
}
$own //= 0;
$n - $own == $nd or do { printf "%d dictated tests, not %d\n", $n - $own, $nd; exit 1 };
my @pk = split ' ', $keys;
for my $i (0 .. $#t) {
  ($i <= $#pk && $k[$i] eq $pk[$i])
    or do { printf "line %d's key is %s, not the pinned %s\n", $i + 2, $k[$i], $pk[$i] // 'none'; exit 1 };
}
@pk == @t or do { printf "%d pinned keys, %d lines\n", scalar @pk, scalar @t; exit 1 };
print defined $web ? "$n texts, each byte for byte pdftex.web's line\n"
                   : "$n tests (" . ($n - $own) . " dictated, $own own), each 'D<k> l.<n> <text> | <dictation>', no line number twice, their keys the pinned sequence\n";
exit 0;
PERL
tt=$(perl $tmpd/tests.pl twin/tests.txt "$tests_h" $tests_n $tests_d "$tests_keys"); rc=$?
(( rc == 0 )) || { print -r -- "$tt"; print -r -- "FAIL: twin/tests.txt (its header, count, form or keys; rc $rc)"; exit 1; }
print -r -- "ok twin/tests.txt: its first line names pdftex.web's pinned sha256; $tt"
# Version 16 (brief §1 (b); review 15, R15K-1): twin/caps.txt, every OVERFLOW SITE of pdftex.web
# (each line holding `overflow("`), one line each, `<key> l.<n> <the exact text of pdftex.web line
# n> | <why>`, key `cap_<name>` for a site of a cumulative capacity AI0c.v's CapErr names and `out`
# for every other, the `part:<definitions>` lines whose string literal is part of CapErr's other
# byte lists (cap_text, cap_room_text, cap_room_suffix), concatenated in the file's order, and
# (version 16, part 2; review 16, R16S-2, R16S-4) the `form` lines, the printing sites CapErr's
# form rests on (print_err's "! ", which CapErr leaves free, and print_char's new-line test, which
# nl_subst models), which carry no bytes. In every copy: its first line must be byte for byte caps_h
# below (pdftex.web's pinned sha256 and the counts), its lines exactly caps_n of that form with no
# line number twice, their keys exactly caps_keys. Where pdftex.web is found: each text byte for
# byte pdftex.web's line n, and the `cap_` and `out` lines exactly every line of pdftex.web that
# holds `overflow("`; elsewhere the last line names twin/caps.txt. Why a site is in or out is prose
# (AI0c.v §1's CapErr comment, §3's dout (f), (g); NOTE.md §6), which nothing checks; caps.txt changed together with
# caps_keys passes where pdftex.web is not found (the co-located pins' LIMIT below).
# Version 17 (review 16, R16T-1 MEDIUM): AI0c.v's BYTES are compared as COQ VALUES. Version 16's
# caps.pl read them from AI0c.v's raw source with a regex anchored at column 0, so a
# Definition-shaped line inside a comment passed as AI0c.v's bytes while the real definition,
# indented one space, was never read (review 16's p1: CapErr without font_max's overflow, a KILL on
# a cumulative capacity, ALL OK with pdftex.web found). Now caps.pl reads twin/caps.txt alone and
# WRITES CapsV.v, which Requires AI0c and states, by eq_refl, for each `cap_<name>` line
# `AI0c.AI0c.cap_<name> = [<the bytes of its overflow string>]`, for each part definition its
# lines' strings concatenated in the file's order, and `AI0c.AI0c.cap_names = [<the cap_ lines'
# byte lists, each name once, in the file's order>]`; stage 3b compiles it against the compiled
# libraries and fails, naming the Example, if Coq does not accept one. Version 18 (review 17,
# R17C-2 LOW): those Examples state cap_names' VALUE, not that CapErr's body READS it, so CapErr with
# `In nm cap_names` narrowed to an explicit list without font_max (review 17's plant capfmx) passed them
# all, refused only by Check.v's CapErr_eq pin and two proof shapes. So caps.pl also writes, for each
# `cap_<name>` line, `Example capm_cap_<name>_l<n> : AI0c.AI0c.CapErr (AI0c.AI0c.mkErr [<bytes>] []
# None). Proof. capm. Qed.`, the bytes those of the message line `! TeX capacity exceeded, sorry
# [<name>=1].` (the form line's print_nl prefix, the part:cap_text string, the cap_ line's overflow
# string, then overflow's "=", a number, "]" (l.2220) and error's "." (l.2029)), and capm is ONE
# fixed tactic, defined once in CapsV.v's header, that knows no name: it picks, by backtracking, the
# member of the list CapErr's body reads whose bytes close the equation. A name CapErr does not read
# leaves its Example unproved. Version 19, part 2 (review 18, C R18D-2, C R18D-3 = R18C-7, R18K-1): each
# capm Example is `forall (rest : list Z) (ctx : list (list Z)) (ln : option Z), AI0c.AI0c.CapErr
# (AI0c.AI0c.mkErr ([<prefix, cap_text, name, "=">] ++ rest) ctx ln)`, so a CapErr that reads the tail
# after "=" for some name (review 18's capnum2: the tail narrowed for every name but main memory's),
# er_context (ctx) or er_line (line) fails at a statement that narrowing makes false; and for each
# `out` line caps.pl writes `Example capn_out_l<n> : forall (ctx : list (list Z)) (ln : option Z), ~
# AI0c.AI0c.CapErr (AI0c.AI0c.mkErr [<the message line with "=1].">] ctx ln). Proof. capn. Qed.`,
# capn being ONE fixed tactic in CapsV.v's header that names no capacity (it rules out each member of
# the list CapErr's body reads, and the room form, by computing on the message's bytes), so a CapErr
# that reads an out name (review 18's capwide, "grouping levels"; capwsave, "save size") fails there.
# CapsV.v's lemmas for capn are Sentinels.v §O (d)'s for save_not_caperr, restated so that CapsV.v
# Requires AI0c alone. And stage 1 reads decl.pl's
# comment-blanked AI0c.v: every `Definition cap_...` (any defining command, anywhere) must be
# `Definition cap_<name> : list Z := [<integers>].` for exactly caps.txt's names and part
# definitions, or `Definition cap_names : list (list Z) := [<cap_ names>].`, or one of the two
# cap_-named definitions that are not CapErr's (cap_val, a capacity's value in a store; and
# cap_ok_sound_stmt, an Obligation's statement), named there.
caps_n=43
caps_keys="form:1888 form:1621 part:cap_text:2218 part:cap_room_text:13124 part:cap_room_suffix:13230 part:cap_room_suffix:2029 cap_pool:1322 cap_strings:1333 cap_main_memory:3127 cap_main_memory:3224 cap_strings:12217 cap_font_memory:13527 cap_pdf_mem:15327 cap_font_max:17419 cap_font_mem_size:17446 cap_font_max:17880 cap_font_mem_size:17912 out:1176 out:5030 out:6590 out:6657 out:6792 out:7100 out:7128 out:8202 out:8320 out:8322 out:9137 out:9365 out:15376 out:15663 out:16792 out:16812 out:18288 out:18422 out:26980 out:27073 out:27076 out:27287 out:27460 out:36503 out:38705 out:38961"
caps_h="# caps, the overflow sites of pdftex.web (sha256 $wsha) and the bytes of AI0c.v's CapErr (version 16): $caps_n lines below, \"<key> l.<n> <the exact text of pdftex.web line n> | <why>\"; 2 \"form\" lines, the printing sites CapErr's form rests on (its free prefix, its new-line substitution), with why; 4 \"part:<definitions>\" lines whose string is part of those definitions' bytes, in order; 11 \"cap_<name>\" lines, the sites of a cumulative capacity CapErr names, whose overflow string is that definition's bytes; 26 \"out\" lines, every other overflow site, with why; build.sh checks this line, the count, the keys and the bytes against AI0c.v in every copy, and each text byte for byte and that every overflow site is listed where pdftex.web with this sha256 is found"
cat > $tmpd/caps.pl <<'PERL'
use strict; use warnings;
# caps.pl <caps.txt> <header> <n> <keys> <CapsV.v> <names out> [<pdftex.web>]: exit 0 and one summary
# line, or 1. Version 17 (review 16, R16T-1): it reads no Coq source; it writes CapsV.v, the Examples
# stage 3b compiles, and the file `<names out>`, one line per byte-list definition caps.txt names
# (`cap <name>` or `part <name>`), which stage 1's form check reads
my ($f, $hdr, $n, $keys, $cv, $nout, $web) = @ARGV;
open my $h, '<:raw', $f or exit 2; local $/ = "\n"; my @l = <$h>; close $h;
(@l && $l[-1] =~ /\n\z/) or do { print "the file does not end with a newline\n"; exit 1 };
chomp @l;
$l[0] eq $hdr or do { print "its first line is not the pinned header\n"; exit 1 };
my @t = @l[1 .. $#l];
@t == $n or do { printf "%d lines, not %d\n", scalar @t, $n; exit 1 };
my (%seen, %cat, @catord, %named, @nameord, %nbytes, @ex, @k, @w, @capl, @outl, $npre);
my $bytes = sub { join '; ', map { ord } split //, $_[0] };
if (defined $web) { open my $g, '<:raw', $web or exit 2; local $/ = "\n"; @w = <$g>; close $g; chomp @w; }
for my $i (0 .. $#t) {
  my ($key, $ln, $txt, $why) = $t[$i] =~ /^(\S+) l\.([1-9][0-9]*) (.*) \| ([^|]+)\z/s
    or do { printf "line %d is not '<key> l.<n> <text> | <why>'\n", $i + 2; exit 1 };
  $seen{$ln}++ and do { print "l.$ln is listed twice\n"; exit 1 };
  push @k, "$key:$ln";
  if ($key =~ /^cap_[a-z_]+\z/) {
    my @s = $txt =~ /overflow\("([^"]*)"/g;
    @s == 1 or do { printf "line %d: not one overflow(\"...\") string\n", $i + 2; exit 1 };
    length $s[0] or do { printf "line %d: an empty overflow string\n", $i + 2; exit 1 };
    if (exists $nbytes{$key}) { $nbytes{$key} eq $s[0] or do { printf "line %d: %s's string differs from its earlier line's\n", $i + 2, $key; exit 1 } }
    else { $nbytes{$key} = $s[0]; push @nameord, $key }
    push @ex, "Example caps_${key}_l$ln : AI0c.AI0c.$key = [" . $bytes->($s[0]) . "] := eq_refl.";
    push @capl, [$key, $ln, $s[0]];
    $named{$key} = 1;
  } elsif ($key =~ /^part:(cap_[a-z_]+(?:,cap_[a-z_]+)*)\z/) {
    my @ds = split /,/, $1;
    my ($lit) = $txt =~ /"([^"]*)"/ or do { printf "line %d: no string\n", $i + 2; exit 1 };
    for (@ds) { push @catord, $_ unless exists $cat{$_}; $cat{$_} .= $lit }
  } elsif ($key eq 'form') {
    if ($txt =~ /print_nl\("([^"]*)"\)/) { defined $npre and do { print "two form lines print_nl a prefix\n"; exit 1 }; $npre = $1 }
  } elsif ($key eq 'out') {   # version 19, part 2 (review 18, C R18D-2): its overflow string, for capn
    my @s = $txt =~ /overflow\("([^"]*)"/g;
    @s == 1 or do { printf "line %d: not one overflow(\"...\") string\n", $i + 2; exit 1 };
    length $s[0] or do { printf "line %d: an empty overflow string\n", $i + 2; exit 1 };
    push @outl, [$ln, $s[0]];
  } else { printf "line %d: key %s is not cap_<name>, part:<definitions>, form or out\n", $i + 2, $key; exit 1 }
  if (defined $web) {
    ($ln <= @w && $txt eq $w[$ln - 1]) or do { printf "line %d: its text is not pdftex.web's l.%d\n", $i + 2, $ln; exit 1 };
  }
}
my @pk = split ' ', $keys;
for my $i (0 .. $#t) {
  ($i <= $#pk && $k[$i] eq $pk[$i]) or do { printf "line %d's key is %s, not the pinned %s\n", $i + 2, $k[$i], $pk[$i] // 'none'; exit 1 };
}
@pk == @t or do { printf "%d pinned keys, %d lines\n", scalar @pk, scalar @t; exit 1 };
for my $d (@catord) { exists $named{$d} and do { print "$d is both a cap_ line's name and a part definition\n"; exit 1 } }
(@nameord && @catord) or do { print "no cap_ line or no part line\n"; exit 1 };
push @ex, "Example caps_part_$_ : AI0c.AI0c.$_ = [" . $bytes->($cat{$_}) . "] := eq_refl." for @catord;
push @ex, "Example caps_cap_names : AI0c.AI0c.cap_names = [" . join('; ', map { "[" . $bytes->($nbytes{$_}) . "]" } @nameord) . "] := eq_refl.";
(defined $npre && length $npre && exists $cat{cap_text}) or do { print "no form line's print_nl prefix, or no part:cap_text line\n"; exit 1 };
# version 19, part 2 (review 18, C R18D-3 = R18C-7, R18K-1): the tail after "=", the context and the line are FREE,
# as in CapErr's body; and (C R18D-2) each out line's message line, with its own name, is NOT CapErr
# version 19, part 3 (C R19D-1 MEDIUM): and the PREFIX and the NEW-LINE CHARACTER free too, so a CapErr narrowed on
# any axis, alone or combined with another (the check's fctx: context-free errors for every prefix but "! "), fails
# at a statement it makes false; and one capr Example, the room form, likewise
push @ex, "Example capm_$_->[0]_l$_->[1] : forall (nl : option Z) (pre rest : list Z) (ctx : list (list Z)) (ln : option Z), AI0c.AI0c.CapErr (AI0c.AI0c.mkErr (pre ++ AI0c.AI0c.nl_subst nl [" . $bytes->($cat{cap_text} . $_->[2] . "=") . "] ++ rest) ctx ln). Proof. capm. Qed." for @capl;
(exists $cat{cap_room_text} && exists $cat{cap_room_suffix}) or do { print "no part:cap_room_text or part:cap_room_suffix line\n"; exit 1 };
push @ex, "Example capr_room : forall (nl : option Z) (pre mid : list Z) (ctx : list (list Z)) (ln : option Z), AI0c.AI0c.CapErr (AI0c.AI0c.mkErr (pre ++ AI0c.AI0c.nl_subst nl [" . $bytes->($cat{cap_room_text}) . "] ++ mid ++ AI0c.AI0c.nl_subst nl [" . $bytes->($cat{cap_room_suffix}) . "]) ctx ln). Proof. capr. Qed.";
@outl or do { print "no out line\n"; exit 1 };
push @ex, "Example capn_out_l$_->[0] : forall (ctx : list (list Z)) (ln : option Z), ~ AI0c.AI0c.CapErr (AI0c.AI0c.mkErr [" . $bytes->($npre . $cat{cap_text} . $_->[1] . "=1].") . "] ctx ln). Proof. capn. Qed." for @outl;
open my $o, '>', $cv or exit 2;
print $o "(* generated by build.sh from twin/caps.txt (version 17; review 16, R16T-1): CapErr's byte lists as Coq values; version 18 (review 17, R17C-2): each cap_ line's message line is CapErr, by the one tactic capm; version 19, part 2 (review 18, R18C-7, R18K-1): with any tail after its \"=\", any context and any line, and each out line's message line is not CapErr, by the one tactic capn; version 19, part 3 (C R19D-1): after any prefix and under any new-line character too, and the room form so (capr) *)\n",
  "From Coq Require Import ZArith List Bool.\nFrom AI0c Require AI0c.\nImport ListNotations.\nOpen Scope Z_scope.\n",
  "(* capn's lemmas: Sentinels.v §O (d)'s for save_not_caperr, restated so that CapsV.v Requires AI0c alone *)\n",
  "Fixpoint capn_prefixb (x m : list Z) : bool := match x, m with [], _ => true | a :: x', b :: m' => (a =? b) && capn_prefixb x' m' | _ :: _, [] => false end.\n",
  "Fixpoint capn_infixb (x m : list Z) {struct m} : bool := capn_prefixb x m || match m with [] => false | _ :: m' => capn_infixb x m' end.\n",
  "Lemma capn_prefixb_app : forall x r, capn_prefixb x (x ++ r) = true.\n",
  "Proof. induction x as [|a x IH]; intros r; [destruct r; reflexivity|]. cbn. rewrite Z.eqb_refl, IH. reflexivity. Qed.\n",
  "Lemma capn_infixb_unfold : forall x m, capn_infixb x m = capn_prefixb x m || match m with [] => false | _ :: m' => capn_infixb x m' end.\n",
  "Proof. intros x m. destruct m; reflexivity. Qed.\n",
  "Lemma capn_infixb_app : forall pre x r, capn_infixb x (pre ++ x ++ r) = true.\n",
  "Proof. induction pre as [|a pre IH]; intros x r; [cbn [app]; rewrite capn_infixb_unfold, capn_prefixb_app; reflexivity|cbn [app]; rewrite capn_infixb_unfold, IH; apply orb_true_r]. Qed.\n",
  "Lemma capn_nl_subst_no10 : forall nl p, existsb (Z.eqb 10) (AI0c.AI0c.nl_subst nl p) = false -> AI0c.AI0c.nl_subst nl p = p.\n",
  "Proof. intros [c|] p H; [|reflexivity]. cbn in *. induction p as [|a p IH]; [reflexivity|]. cbn in H |- *. destruct (a =? c); [discriminate H|apply orb_false_elim in H as [_ H]; rewrite (IH H); reflexivity]. Qed.\n",
  "Ltac capm_pick := (left; reflexivity) + (right; capm_pick).\n",
  "Ltac capm := let nl := fresh \"nl\" in let p := fresh \"p\" in let r := fresh \"r\" in let cx := fresh \"cx\" in let lx := fresh \"lx\" in intros nl p r cx lx; exists nl, p; left; eexists; exists r; split; [cbv [In AI0c.AI0c.cap_names]; capm_pick | reflexivity].\n",
  "Ltac capr := let nl := fresh \"nl\" in let p := fresh \"p\" in let m := fresh \"m\" in let cx := fresh \"cx\" in let lx := fresh \"lx\" in intros nl p m cx lx; exists nl, p; right; exists m; reflexivity.\n",
  "Ltac capn := let cx := fresh \"cx\" in let lx := fresh \"lx\" in intros cx lx; lazymatch goal with |- ~ AI0c.AI0c.CapErr ?e =>\n",
  "  let Hm := fresh \"Hm\" in let Hb := fresh \"Hb\" in let nl := fresh \"nl\" in let pre := fresh \"pre\" in let nm := fresh \"nm\" in\n",
  "  let rest := fresh \"rest\" in let Hin := fresh \"Hin\" in let Heq := fresh \"Heq\" in let mid := fresh \"mid\" in let Hq := fresh \"Hq\" in\n",
  "  assert (Hm : existsb (Z.eqb 10) (AI0c.AI0c.er_msg e) = false) by reflexivity;\n",
  "  intros (nl & pre & [(nm & rest & Hin & Heq)|(mid & Heq)]);\n",
  "  [ rewrite Heq, !existsb_app in Hm; apply orb_false_elim in Hm as [_ Hm]; apply orb_false_elim in Hm as [Hm _];\n",
  "    rewrite (capn_nl_subst_no10 _ _ Hm) in Heq;\n",
  "    pose proof (capn_infixb_app pre (AI0c.AI0c.cap_text ++ nm ++ [61]) rest) as Hb; rewrite <- Heq in Hb;\n",
  "    cbv [In AI0c.AI0c.cap_names] in Hin; repeat (destruct Hin as [<-|Hin]; [vm_compute in Hb; discriminate Hb|]); destruct Hin\n",
  "  | assert (Hq : AI0c.AI0c.er_msg e = (pre ++ AI0c.AI0c.nl_subst nl AI0c.AI0c.cap_room_text ++ mid) ++ AI0c.AI0c.nl_subst nl AI0c.AI0c.cap_room_suffix ++ [])\n",
  "      by (rewrite Heq, app_nil_r, <- !app_assoc; reflexivity);\n",
  "    rewrite Hq, !existsb_app in Hm; apply orb_false_elim in Hm as [_ Hm]; apply orb_false_elim in Hm as [Hm _];\n",
  "    rewrite (capn_nl_subst_no10 _ _ Hm) in Hq;\n",
  "    pose proof (capn_infixb_app (pre ++ AI0c.AI0c.nl_subst nl AI0c.AI0c.cap_room_text ++ mid) AI0c.AI0c.cap_room_suffix []) as Hb;\n",
  "    rewrite <- Hq in Hb; vm_compute in Hb; discriminate Hb ] end.\n",
  map { "$_\n" } @ex;
close $o or exit 2;
open my $no, '>', $nout or exit 2; print $no "cap $_\n" for @nameord; print $no "part $_\n" for @catord; close $no or exit 2;
if (defined $web) {
  my @ov = grep { $w[$_ - 1] =~ /overflow\("/ } 1 .. @w;
  my %ls = map { /^(?:cap_[a-z_]+|out) l\.([0-9]+) / ? ($1 => 1) : () } @t;
  join(' ', @ov) eq join(' ', sort { $a <=> $b } keys %ls) or do { print "the cap_ and out lines are not exactly pdftex.web's " . scalar(@ov) . " overflow sites\n"; exit 1 };
  print "$n texts, each byte for byte pdftex.web's line; its " . scalar(@ov) . " cap_ and out lines exactly pdftex.web's overflow sites\n";
} else {
  print "$n lines, their keys the pinned sequence; " . scalar(@nameord) . " capacity names, " . scalar(@catord) . " other byte lists and " . scalar(@outl) . " out lines, written as " . scalar(@ex) . " Coq Examples (CapsV.v, compiled at stage 3b)\n";
}
exit 0;
PERL
ct=$(perl $tmpd/caps.pl twin/caps.txt "$caps_h" $caps_n "$caps_keys" $tmpd/CapsV.v $tmpd/caps.names); rc=$?
(( rc == 0 )) || { print -r -- "$ct"; print -r -- "FAIL: twin/caps.txt (its header, count, form or keys; rc $rc)"; exit 1; }
print -r -- "ok twin/caps.txt: its first line names pdftex.web's pinned sha256; $ct"
if [[ -f $web && $(sha256 $web) == $wsha ]]; then
  tt=$(perl $tmpd/tests.pl twin/tests.txt "$tests_h" $tests_n $tests_d "$tests_keys" $web); rc=$?
  (( rc == 0 )) || { print -r -- "$tt"; print -r -- "FAIL: twin/tests.txt is not pdftex.web's lines (rc $rc)"; exit 1; }
  print -r -- "ok twin/tests.txt's $tt"
  ct=$(perl $tmpd/caps.pl twin/caps.txt "$caps_h" $caps_n "$caps_keys" $tmpd/CapsV.web $tmpd/caps.names.web $web); rc=$?
  (( rc == 0 )) || { print -r -- "$ct"; print -r -- "FAIL: twin/caps.txt is not pdftex.web's overflow sites (rc $rc)"; exit 1; }
  print -r -- "ok twin/caps.txt's $ct"
  treerun $tmpd/gscan.out $PYX -I -S twin/gscan.py $web $tmpd/gscan; rc=$?; gs=$(<$tmpd/gscan.out)
  (( rc == 0 )) && [[ ${${(f)gs}[-1]} == "RECALL PASS" ]] \
    || { print -r -- "$gs" | tail -3; print -r -- "FAIL: gscan.py's recall check (rc $rc)"; exit 1; }
  cmp -s $tmpd/gscan/G.txt twin/G.txt \
    || { diff twin/G.txt $tmpd/gscan/G.txt | head -5; print -r -- "FAIL: twin/G.txt is not gscan.py's output"; exit 1; }
  treerun $tmpd/precision.out $PYX -I -S twin/precision_check.py $web $tmpd/gscan/G.json twin/G.roots $tmpd/gscan/errs.txt; rc=$?; pc=$(<$tmpd/precision.out)
  (( rc == 0 )) && [[ $(print -r -- "$pc" | grep -c ' confirmed, 0 not$') == 2 ]] \
    && [[ $(print -r -- "$pc" | grep -c "^completeness: .*, 0 differences from G.json's closure$") == 1 ]] \
    && [[ $(print -r -- "$pc" | grep -c '^errors: [0-9]* layout routines and [0-9]* input-side routines call ') == 1 ]] \
    || { print -r -- "$pc" | grep -v '^  ' | tail -3; print -r -- "$pc" | grep '^  ' | head -5; print -r -- "FAIL: precision_check.py (rc $rc)"; exit 1; }
  cmp -s $tmpd/gscan/errs.txt twin/errs.txt \
    || { diff twin/errs.txt $tmpd/gscan/errs.txt | head -5; print -r -- "FAIL: twin/errs.txt is not precision_check.py's output"; exit 1; }
  print -r -- "ok twin/G.txt is gscan.py's output on pdftex.web ($wsha); ${${(f)gs}[-2]}"
  for l in ${(f)pc}; do print -r -- "ok $l"; done
  print -r -- "ok twin/errs.txt is precision_check.py's output"
else
  # version 15 (review 14, R14T-2): the exception names every file whose body only pdftex.web
  # checks: G.txt (gscan.py's output), errs.txt (precision_check.py's) and tests.txt's texts
  exc+=("twin/G.txt's, twin/errs.txt's, twin/tests.txt's and twin/caps.txt's provenance: no pdftex.web with the pinned sha256 here")
  print -r -- "gscan: LIMIT (NOTE section 7): no pdftex.web with sha256 $wsha at $web, so twin/G.txt, twin/errs.txt's site lines, twin/tests.txt's texts and twin/caps.txt's texts and completeness are NOT CHECKED here"
fi
# what no copy checks (version 12, part 3): pdfTeX is built from pdftex.web with web2c's
# change files tied in (pdftexdir/change-files.txt: tex.ch0, tex.ch, tex.ch1, tex.pch, and
# feature files), which the scan does not read; gscan.py takes the three names it needs from
# tex.ch by hand, cited (EXT_MACROS, EXT_GLOBALS)
# version 13, part 2b (review 12, R12W-3): nor the C library the closure calls (pdftex.h's
# pdfmarkchar writes pdf_char_used from pdf_print_char, pdftex.web l.15708; vfpacket.c's
# vf_packet_length), whose state G does not list
# version 14 (brief §3): nor do precision_check.py's error sites (twin/errs.txt); the change files'
# error sites in the spans' closures are twin/errs_ch.txt's, read by hand, which nothing checks
print -r -- "gscan: LIMIT (NOTE section 7): the scan and twin/errs.txt read pdftex.web alone, not web2c's change files tied into the built pdfTeX (three tex.ch names taken by hand; the change files' error sites in the spans' closures listed by hand in twin/errs_ch.txt, which nothing checks), nor the C library its routines call (pdf_char_used, vf_packet_length and the like: C-side state G does not list)"
print -r -- "gscan: LIMIT (NOTE section 7): twin/G.roots, twin/gscan.py and twin/G.txt changed together pass, and so do twin/errs.txt and twin/precision_check.py (co-located pins; their sha256 lines show it)"
print -r -- "tests: LIMIT (NOTE section 7): twin/tests.txt changed together with build.sh's pinned counts and keys passes where pdftex.web is not found, and what each test dictates is prose, which nothing checks (co-located pins; their sha256 lines show it)"
print -r -- "caps: LIMIT (NOTE section 7): twin/caps.txt changed (with build.sh's pinned counts and keys where its lines or keys change) together with AI0c.v's CapErr bytes and Check.v's pins of them, passes where pdftex.web is not found, and why each overflow site is in or out is prose, which nothing checks (co-located pins; their sha256 lines show it)"
# Version 14, part 2a (brief §2): the capacities clause of Resumable's dout (AI0c.v §3) is trusted,
# not checked: an outcome of a decision span that overflows where pdfTeX's own does not. Version 15
# (brief §1 (g); review 14, R14K-5): only AI-5's four capacities are trusted out; every other
# capacity halt (push_node's hlist_stack above all) is an ordinary outcome, counted as layout.
# Version 16 (brief §1 (b); review 15, R15K-1): the clause is trusted for the PASS alone; the KILL
# side is checked in Coq, DecisionSplit and DecisionSplitV refusing any pair whose first errors
# include a cumulative capacity's (AI0c.v's CapErr, its bytes checked against twin/caps.txt above);
# version 16, part 2 (review 16, R16S-1): on the split pass, not on the last pass's first error
# alone; version 17 (review 16, R16K-1): on the split pass ONLY (version 16 read every later pass
# too), a later pass being pdfTeX's own fresh run, whose overflow is the layout's or one of the
# numbering, transcript, name and pool LIMIT's channels.
print -r -- "dout: LIMIT (NOTE section 6): the capacities clause (AI0c.v section 3, dout) trusts OUT, for the PASS, every decision outcome that exceeds AI-5's main-memory bound, font_max, font_mem_size or the string pool where pdfTeX's own outcome of the call does not (pdftex.web l.17418-17419, l.17445-17446, l.13215-13216, l.17408); for the KILL, DecisionSplit and DecisionSplitV refuse in Coq any pair either of whose split passes has a first error that is a cumulative capacity's (NoCapOut, CapErr), in either direction; a later pass's overflow is not excluded (version 17), and one that the numbering, transcript, name or pool channels cause rests on this LIMIT"
# Version 15, part 2 (review 15, R15A-2): pdfTeX's own search loads expanded font instances for
# candidate lines it never chooses (try_break, l.25197-25198), which the dictated run of its own
# decision does not load, so a later font's or string's number differs (AI0c.v §3, dout (f)).
# Version 16 (brief §1 (a)): the search's transcript too, which a document can read back by
# \openin of its own log (~/.cache/lp-ai0c/v16/design/tex/logread/), and the residual of dout
# (f)'s resolution (an edge instance of a font without autoexpand that only a dictated run loads).
# Version 16, part 2 (review 16, R16S-3, R16S-5): the instances are also read BY NAME (tfm_lookup,
# l.17500-17525, which a later base font of the same name and size, expanded, hits; and
# copy_expand_params, l.17465-17499, which rebinds the hit instance to that font's \lpcode,
# \rpcode and \efcode, ~/.cache/lp-ai0c/v16/coq/verify/share/), and their strings fill the pool,
# which print_char's and show_token_list's silent bounds read (l.1643, l.15782-15786).
# Version 17, part 2 (review 17's design checks, R17SP-1): the transcript's trigger is not
# \tracingparagraphs>0 alone: under \tracingstats>1 every ship_out's memory report prints
# hi_mem_min-lo_mem_max-1 (l.15036-15037, from pdf_ship_out at l.19149), which the search's growth
# of lo_mem_max lowers (~/.cache/lp-ai0c/v17/dcheck/pass/tstats/, re-run in
# ~/.cache/lp-ai0c/v17/coq/dcheck/tstats/).
# Version 22, part 2 (review 21, R21K-2): the transcript read back also splits TWO LEGAL DECISIONS OF ONE LAYOUT
# through the decision's own trace: under \tracingparagraphs>0 a P1 start prints "@firstpass" and a P2 start no
# header (pdftex.web l.25447-25453), and h shows where no hyphen break is taken, so a document that reads its own log
# grades the decisions (P1, false, B) and (P2, true, B) apart on one layout (~/.cache/lp-ai0c/v22/coq/tex/pi, review
# 21's case re-run: rc 1 against rc 0, the page streams byte-identical without the \errmessage).
# Version 23, part 2 (review 22, R22K-1, R22K-3 LOW): h is no one-layout channel: two decisions that differ in h are TWO
# LAYOUTS by dout (b), L(h) keeping the hyphenated words' discretionaries in the packed lines, which a later \unhbox or
# re-break reads with no transcript (~/.cache/lp-ai0c/review22/killmeaning/tex/hdisc: (P1, false, B) rc 0, (P2, true, B)
# rc 1 at its re-break, the content streams byte-equal), so the pair version 22 named is two layouts and the one-layout
# pair is (P1, false, B) against (P2, false, B); and D2 (a)'s record is a second channel of the same kind: a record
# without a fire changes, until a later record overwrites it, only least_page_cost, which \tracingpages's # mark prints
# (pdftex.web l.28290), so the log read back splits two legal decisions of one layout at a page-builder call too
# (~/.cache/lp-ai0c/review22/verify/kill/tex/recpg, a stand-in: the PDFs byte-identical, rc 0 against rc 1); the
# log-reading document's scope is therefore not "after such a paragraph", which the line now says of the other readers only.
# Version 23, fix part (the design check of part 2, C R23D-5 LOW): A one-layout pair is any two decisions with equal h and B
# that differ in pi ((P1, true, B) against (P2, true, B) too: part 2 said "the" pair); and a record sets best_page_break,
# best_size and best_ins_ptr besides least_page_cost (l.28265-28270), read by fire_up alone, so a record and a non-record
# are one layout where a later record overwrites them before a fire (part 2 said "only least_page_cost").
# Version 24, part 2 (review 23, R23K-3 LOW): three wordings. Two decisions that differ in h are two layouts WHERE HYPHENATE
# MAKES A DISCRETIONARY; where it makes none L(true) is L(false) and they are one layout, and no channel that splits such a
# pair is known (by reading). A one-layout pair differs only between P1 and P2, or between P2 and P3 where \lastlinefit does
# not act: versions 22 and 23 said "that differ in pi", wider than dout (a) allows, since where \lastlinefit acts P3's
# background enters the last line's \parfillskip (pdftex.web l.40090-40093, l.40162-40167).
print -r -- "dout: LIMIT (NOTE section 6): pdfTeX's own outcome is its own decision's dictated outcome only up to font and string NUMBERS, the TRANSCRIPT, the instances' NAMES and the POOL's silent bounds: under \\pdfadjustspacing>1 and \\pdfprotrudechars>1 its search loads expanded font instances for candidate lines it never chooses (pdftex.web l.25197-25198), which a later base font of the same name and size finds by name and rebinds (tfm_lookup, l.17500-17525; copy_expand_params, l.17465-17499), changing a later paragraph's breaks, and whose strings bring the pool nearer the bound at which print_char and show_token_list drop characters silently (l.1643, l.15782-15786); and under \\tracingparagraphs>0 it writes feasible breaks the dictated run does not, and its trace tells apart two legal decisions of one layout (the pass: a P1 start prints firstpass and a P2 start no header, l.25447-25453, so any two decisions with equal h and B that differ only between P1 and P2, or between P2 and P3 where \\lastlinefit does not act, (P1, false, B) and (P2, false, B) among them; two decisions that differ in h are two layouts where hyphenate makes a discretionary, by the discretionaries L(h) keeps, and one layout where it makes none: version 23, review 22's R22K-1; version 24, review 23's R23K-3), as under \\tracingpages>0 a page-builder call's record without a fire, which sets least_page_cost, marked in the trace with a # (l.28290), and best_page_break, best_size and best_ins_ptr, which fire_up alone reads (l.28265-28270), is one layout with a non-record where a later record overwrites them before a fire (version 23, review 22's R22K-3; its fix part's wording), so the transcript read back also splits two decisions of one layout (version 22: review 21, R21K-2), and under \\tracingstats>1 every ship_out's memory report prints the main memory the search grew (hi_mem_min-lo_mem_max-1, l.15036-15037), so a document whose graded outcome reads its own log, or, after such a paragraph, a font or string number, a later paragraph in a second expanded base font of the instance's name and size, or a string built near a full pool, can show a DecisionSplit on one layout; and where its search halts before deciding, one residual of dout (f)'s resolution (an edge instance of a font without autoexpand that only a dictated run loads) may leave its halt no dout outcome; no Coq check excludes these, nor (version 17: NoCapOut reads the split pass alone) a later pass's capacity overflow that one of them causes"
# Version 17 (review 16, R16P-1; brief §2 (b)): Resumable's dstuck field is TRUSTED prose (AI0c.v
# §3), like dout; version 17, part 2 (review 17's design checks, R17S-2) prints it as a LIMIT, and
# (R17S-1 MEDIUM) the continuation's absurd box with it: the class (i) rule stops at the span.
# Version 23 (part 2: review 22, R22P-1 MEDIUM, R22V-P1 LOW; fix part: the design check's C R23D-1 MEDIUM, C R23D-2 to C
# R23D-4 LOW) restated the line from the sum sites of pdftex.web: the main vertical list's current page is summed like a box
# wherever no legal page breakpoint separates the lines (build_page, l.28220, the too-full test only at a legal breakpoint,
# l.28254), and a value read through scan_dimen halts at "Dimension too large" from 2^30 sp (l.10425), a halting outcome
# (version 23, withdrawn: a read with a fraction coefficient does not halt there, AI0c.v section 8 (1c); review 24's R24VK-1). It
# also classed named environments from a few measured files each.
# Version 24, part 2 (review 23, R23VP-1, R23P-1, R23P-2 MEDIUM; R23K-2, R23K-5, R23VK-1, R23VP-2, R23VP-3, R23P-4 LOW; brief
# section 0 rule 1): THOSE CLASSES ARE WITHDRAWN, each having been found in another row by the next check (framed, mdframed
# and beamer's frames: rows fr_1100_hs, md_1100_hs, bm_1000_hs; a breakable tcolorbox: rows tct_1300_s0_hs, tcd_1300_s470_hs,
# tct_1300_s0_late; longtable's chunk box: rows lt_100x12_late, lt_100x22_hs; multicols: rows mc_1100_hs, poster_hs). The line
# now holds ENGINE STATEMENTS, each with its pdftex.web lines and R's step (~/.cache/lp-ai0c/v24/coq/sumsites.tsv, derived;
# ~/.cache/lp-ai0c/v24/coq/toy/SumSites.v, XnProbe.v), says once why no environment is classed by name (what reads a box or a
# page is macro code, and which of it runs depends on the D1, D2 and D3 decisions, on where the material falls on the page and
# on its content), and points to the MEASURED INSTANCES (~/.cache/lp-ai0c/v24/coq/instances.tsv). The owner's item (6) is a
# question, not decided here; version 23's "which does not reach the KILL band" is withdrawn with the classes (review 23's
# R23K-5: the threshold, 2^31 or 2^30 sp, is part of the question).
# Version 24, fix part (the design check of part 2: R24D-1 MEDIUM; R24D-3, R24D-4, R24D-5, R24D-7 LOW): PART 2'S LINE STILL
# SAID A RESULT OF A SHAPE (of a breakable tcolorbox that opens with text) and rows refuted it (rows cw3_s480_hs and
# cw3_s480_rs: rc 1; rows cw3_s440_hs and cw3_s440_rs, the same text 40pt higher on the page: rc 0). THE KIND IS REMOVED: the
# line says a result of ROWS only, by id, and ~/.cache/lp-ai0c/v24/coq/claims/claims.py checks each such clause against the
# table (R1 to R5 in its header). The line also said that pdfTeX halts ONLY where a value is read, with three tests:
# \multiply's test is a fourth (the table's row S21) and scan_glue's and scan_int's reads make none (the rows eng_*), so it
# now lists the tests the derived table has and says that the list is the table's, not a proof that there is no other. The
# reaches of the owner's item (6) are counted from the table (instances/mk_text.py) and named in AI0c.v section 8.
# Version 25, part 2 (review 24's R24P-1 = R24C-2 MEDIUM; R24C-3 = R24P-4, R24K-3, R24VK-1, R24VK-3, R24VC-1, R24VP-1 LOW;
# brief rule 2): version 24's line graded ROWS, and called rows lt_100x22_hs and lt_100x22_rs GRAY at both legalities
# (version 24, withdrawn); a grade at a legality belongs to a DOCUMENT and depends on all its layouts, and the document
# lt_100x22 is a KILL at LegalAll (a mix of its rows at a stand-in with a dictated late split: rows lt22m_k50all_late and
# lt22m_k50rs_late, rc 1 at longtable.sty l.231 on the laptop). The line now says a grade of a document only, as
# ~/.cache/lp-ai0c/v25/coq/grades/grades.tsv has it (grade_docs.py; claims/claims.py checks it); the KILL clause checks
# R's state first; \advance's clause names the sum (its operand is read by scan_dimen, which tests it: review 24's
# rb_25x60 rows halt at \@begin@tempboxa's \advance\totalheight\depth); a read site names both installations.
# Version 25, fix part (the design check of parts 1 and 2, C R25D-3 and C R25D-7 (c) LOW): the line counts the battery's rows
# (a rotated tabular and document fr_1100's hybrid chain added), says at which call a DecisionSplit's two outcomes part (one call
# where two measured rows differ at one call; otherwise every hybrid run halting is assumed, [I]: AI0c.v section 8 (1c) and (4)),
# and that a 2^30 sp
# threshold would make lt_100x22's BAND HALT no outcome (part 2 wrote "it", the document).
print -r -- "dstuck: LIMIT (NOTE section 5, section 6): dstuck (AI0c.v section 3) is trusted prose that nothing checks against AI-7: which dictated runs are Stuck on realistic material (class (ii): a count-scaled room or height, a negative \\splitmaxdepth's per-node term, an expansion ratio on an almost unstretchable line, a parameter sum; ~/.cache/lp-ai0c/v17/design/stuck/inventory.md) and which only on an ABSURD layout (class (i): a line, box, page or insertion box of it past 2^31 sp), which keeps no outcome and which the PASS does NOT cover; Coq sees only that LTwinsHalt refuses a reached dstuck call (no PASS) and that ChosenSub carries it to LegalChosen; and the class (i) rule stops at the span. AFTER THE CALL'S RETURN (version 24: engine statements and measured instances; no environment is classed by name, since what reads a box or a page is macro code, and which of it runs depends on the D1, D2 and D3 decisions, on where the material falls on the page and on its content). ENGINE: vpackage sums a vertical list's boxes and rules, kerns and glue with no test (pdftex.web l.21317, l.21309, l.21323-21324), and build_page sums the current page at l.28220 and l.28251 and tests for a too-full page only at a legal breakpoint (l.28254); past 2^31 sp R is Stuck at such a sum (toy/SumSites.v: bp0_stuck, vp0_stuck), so pdfTeX's own continuation is Stuck there, LTwinsHalt fails and the document has no PASS at each legality that admits that layout; from 2^30 sp to 2^31 sp (the band) no sum is Stuck and none raises anything (bp0_band, vp0_band), and the tests the derived table has for a value there are these (the list is the table's, rows S15, S19, S20, S21 and S23, not a proof that pdfTeX has no other): scan_dimen at Dimension too large for a dimension read with no coefficient (l.10425, l.10627-10632; with a coefficient n+f the fraction's product is computed first and with no test, R Stuck once f*v reaches about 2^30 sp, xn_over_d l.2444-2460, toy/XnProbe.v, and otherwise the error comes once n*v plus that product would pass 2^30-1 sp, l.10540, l.2406-2414), an e-TeX expression's sum or product at Arithmetic overflow (l.38965-38969; add_or_sub, l.39140-39147; the product, l.39177-39179), \\multiply on a register at Arithmetic overflow for any multiplier but 0 (l.32108-32110, l.2411, l.32029-32035; row eng_mul1_own: rc 1), ship_out at Huge page cannot be shipped out (l.15059-15062; pdf_ship_out, l.19152-19154); NOT EVERY READ TESTS: the sum \\advance stores (l.32081; its operand is read by scan_dimen, which tests it), \\divide by a number other than 0 (l.2419-2435), a glue's width taken from an internal dimension (scan_glue, l.10652-10660) and an integer taken from one (scan_int, l.10272-10273) pass a band value on with no error (rows eng_adv_own, eng_div1_own, eng_skipht_own, eng_vskipht_own, eng_ifnumht_own: rc 0); a D3 split packs its split-off part with no test of its natural size (vsplit, l.27742-27749), and no listed parameter moves D3; a halt at one of those tests, where R is not Stuck before it, is a halting outcome the own layout does not have, a KILL (a read whose fraction's product leaves R Stuck at xn_over_d is GRAY unless a KILL rests on other outcomes, not a KILL: version 25, review 24's R24VK-3); the 32 sites, derived from pdftex.web, with what pdfTeX tests at each and the step that makes R Stuck: ~/.cache/lp-ai0c/v24/coq/sumsites.tsv. ROWS OF THE KERNEL'S PAGE CODE: rows pg_figend_hs and pg_mpend_hs halt, rc 1, at latex.ltx l.21288 on the laptop, l.20841 on the oracle (this laptop's TeX Live 2026, LaTeX2e 2026-11-01; the pinned oracle's LaTeX2e 2026-06-01), where the kernel places a float or a marginal note on a band page; rows pg_ftn_all, pg_ftn_hs and pg_ftn_rs, a band page with a footnote, did not end in 90 s. INSTANCES (version 25): ~/.cache/lp-ai0c/v25/coq/instances/instances25_tl2026-laptop.tsv, 292 rows of a fixed battery, and the pinned oracle's cells of version 24's 234 rows (instances25_oracle.tsv): each row's measured cells and no grade, not a classification; a result is said of ROWS, by id, and of no environment and no shape: one text falls in two rows with its start position on the page alone differing (rows cw3_s480_hs and cw3_s480_rs: rc 1; rows cw3_s440_hs and cw3_s440_rs, the same text 40pt higher: rc 0), and a stand-in (hs: \\hsize=0pt alone; rs: \\rightskip=\\hsize alone) is a document, not the dictated run. GRADES (version 25): a grade at a legality is a DOCUMENT's, computed from all its rows by ~/.cache/lp-ai0c/v25/coq/grades/grade_docs.py (grades.tsv; AI0c.v section 8 (4) states its rule): a KILL needs a row the legality admits that halts with R not Stuck before the halt, and its split lies at one call where that row and a row that compiles differ at one call (both measured: 7 documents) and otherwise only where every hybrid run between the layouts halts (assumed, not measured); a document with no such row is not measured at that legality, never GRAY by inference; GRAY is not monotone in the legality. THE OWNER'S ITEM (6), a question not decided here: should a legal layout that makes a box or a page absurd after its call's return be no outcome, and from 2^31 sp, R's range, or from 2^30 sp, TeX's largest dimension, which would also decide the band's coefficient reads that leave R Stuck? Its reaches are a lower bound, measured so far and not closed; on this laptop 22 documents are a KILL at both legalities and 6 documents a KILL at LegalAll and not measured at LegalChosen (AI0c.v section 8 (4) and the owner's item (6) name each); document lt_100x22, a longtable of 100 rows with a wrapped cell of 22 words, 8 pages under its own layout, is a KILL at LegalAll and not measured at LegalChosen, so at the 2^31 sp threshold it is a KILL at LegalAll and only a 2^30 sp threshold would make its band halt no outcome; documents cjk_1500 and xl_100x12, one page of CJK text in a minipage and an xltabular of 100 rows of 12 words, are a KILL at both legalities; documents tct_1300_s0, tcd_1300_s0, lst_45, lt_100x12, lt_100x22, lx_100x12, a KILL at LegalAll and not measured at LegalChosen, weigh on the owner's item (1) too"
# Version 19, part 3 (B R19D-1): every tree program before stage 1 has run (gen_loop_table.py, and gscan.py and
# precision_check.py where pdftex.web is found); what they could change is checked now, before any source text is
# read: every source and every fresh copy still has its printed sha256 and the manifest is unchanged, so stage 1's
# belts, which read the sources here, read the very bytes stage 0 compiles
bytesok "while the tree's programs ran (gen_loop_table.py, gscan.py, precision_check.py)"
print -r -- "ok after the tree's programs (each in a process group of its own, none left a process behind): the ${#SRCLIST} sources and the fresh directory's ${#csrc} copies still have the sha256 printed above, and the manifest computed again is unchanged; the belts below read these bytes"
# 1. (Since version 19, brief §2.1: run before stage 0's first coqc, over the sources and h2/coq's three files.)
#    A belt: no assumption, checker-weakening, search-hiding, locality, file-loading,
#    module-including, notation, hint, class, instance or coercion command in any file,
#    comments included (`Import ListNotations` stays legal: the word is not Notation).
#    Section variables (Variable, Hypothesis) become premises when their Section closes,
#    which Check.v's bindings catch; AI0c.v uses no Hypothesis or Context at all. grep's
#    exit status is checked: 0 = a match (fail), 1 = none (ok), anything else fails.
SRCS=(${(M)SRCLIST:#*.v})   # version 18: SRCLIST's .v files (version 17's glob mutants/*.v read untracked ones too)
belt() {  # $1 = how a match ends (W: a character that is no letter or _, or the line's end; N: one that is no letter, digit, _ or ', or the line's end; -: the regex alone), $2 = extended regex, $3 = what it forbids, the rest = files
  local end=$1 re=$2 what=$3 rc; shift 3
  # version 22 (rule 3): the line's end, $, is written here, in grep's own argument, not in a value (version 21's W)
  if [[ $end == W ]]; then grep -nE "${re}([^A-Za-z_]|$)" "$@"
  elif [[ $end == N ]]; then grep -nE "${re}([^A-Za-z0-9_']|$)" "$@"
  else grep -nE "$re" "$@"; fi; rc=$?
  if (( rc == 0 )); then print -r -- "FAIL: a forbidden command ($what)"; exit 1; fi
  if (( rc != 1 )); then print -r -- "FAIL: the grep could not run (rc $rc)"; exit 1; fi
}
belt W "(^|[^A-Za-z_])(Admitted|admit|Admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures|Module|Unset|bypass_check|Blacklist|Strategy|Opaque|Transparent)" \
     "assumption, module, flag, search blacklist or reduction strategy" $SRCS
belt W "(^|[^A-Za-z_])(Load|Include|Declare|Notation|Infix|Hint|Class|Instance|Existing|Canonical|Coercion)" \
     "a loaded file, an included or declared module, a notation, a hint, a class, an instance or a coercion" $SRCS
belt - '#\[' "an attribute" $SRCS
# version 18 (review 17, R17T-1): every command of 8.18 that changes coqc's working directory or load
# path or writes a file (the header: Cd; Redirect; the Extraction family; Print [Sorted] Universes
# "<file>"; LoadPath and ML, which 8.18 does not parse as commands), comments included; stage 0's
# fresh-directory checks catch the output each moves or writes there, this belt the command itself
belt W "(^|[^A-Za-z_])(Cd|Redirect|Extraction|Extract|Universes|LoadPath|ML)" \
     "a command that changes coqc's working directory or load path or writes a file (Cd, Redirect, Extraction, Extract, Print Universes, LoadPath, ML Path)" $SRCS
# version 10: Check.v pins every inductive and record by its eliminator <I>_ind, whose type
# Coq computes from the declaration; so no declaration in an AI0c library of a name ending
# in _ind, _rect, _rec or _sind may be written by hand, and no Scheme command may name one
# (Check.v's own bindings <File>_<I>_ind live in Check, which no head may name)
belt N "(^|[^A-Za-z_])(Definition|Fixpoint|CoFixpoint|Let|Lemma|Theorem|Example|Corollary|Remark|Fact|Proposition|Property|Program|Function|Instance|Record|Structure|Inductive|CoInductive|Variant|Class)[[:space:]]+[A-Za-z0-9_']*_(ind|rect|rec|sind)" \
     "a hand-written declaration of an eliminator's name" ${^FILES}.v mutants/*.v
belt W "(^|[^A-Za-z_])Scheme" "a Scheme command" $SRCS
belt W "(^|[^A-Za-z_])Local[[:space:]]+(Definition|Theorem|Lemma|Fixpoint|CoFixpoint|Inductive|CoInductive|Variant|Record|Structure|Class|Instance|Example|Corollary|Remark|Fact|Proposition|Let|Notation|Ltac|Canonical|Coercion|Arguments|Hint|Existing|Set)" \
     "a Local declaration" $SRCS
belt W "(^|[^A-Za-z_])(Hypothesis|Hypotheses|Context)" "a hypothesis in AI0c.v" AI0c.v
# version 13, part 3 (review 12, R12T-1): no coinductive type or cofixpoint in any file,
# comments included (none is used). A CoInductive record is never given an induction scheme
# by Coq, so it could carry a hand-written <I>_ind of a weaker type (review 12's pob); stage
# 4c compares every pinned eliminator with the scheme Coq generates for its inductive
belt W "(^|[^A-Za-z_])(CoInductive|CoFixpoint|cofix)" "a coinductive type or a cofixpoint" $SRCS
# version 22 (rule 2; review 21, R21T-5 LOW): micromega's psatz, whose plugin runs the switch's csdpcert, which runs csdp
# along PATH through /bin/sh from TMPDIR [M: ~/.cache/lp-ai0c/v22/build/exp/tmpdir/] (a belt: the fresh-directory check refuses
# the .csdp.cache and trace files psatz writes, K17)
belt W "(^|[^A-Za-z_])(psatz|Psatz)" "micromega's psatz, which runs csdpcert and csdp, a program PATH finds" $SRCS
# version 23 (rule 2; review 22, R22T-1, R22C-2 LOW: K19's belt named psatz alone, and micromega's ML tactics xsos_Z/Q/R and
# xpsatz_Z/Q/R, which Require Import Lia provides, ran csdpcert and an adversary's csdp along PATH, ALL OK: reproduced on 324534c2,
# ~/.cache/lp-ai0c/v23/build/plants/xsos/build324.out): also the witness forms wsos_* and wpsatz_*, Lra's and Lqa's Ltac xpsatz,
# and Ltac2's Ltac1.ref, which calls a tactic whose name it builds from strings (review 22's verification, micro/t7). A BELT
# ONLY: a list of tactic names cannot close the class (Ltac2 builds any name); the class is closed by rule 2 (no child sees a
# csdp: PATH is one empty directory, and the start's PATH holds none)
belt - "(^|[^A-Za-z0-9_'])([xw](sos|psatz)[A-Za-z0-9_']*|Ltac1[[:space:]]*[.][[:space:]]*ref)" "micromega's ML tactics that run csdpcert and csdp (xsos_*, wsos_*, xpsatz*, wpsatz*) or Ltac2's Ltac1.ref, which runs a tactic named by built strings" $SRCS
# Since version 11 (review 10, R10T-1): a Record, Structure, Class, Inductive, CoInductive or
# Variant command holds no `:=` but its own, in every library. A manifest field `f : T := t`,
# a let parameter `(x := t)` or a let among a constructor's binders becomes a let in the
# constructor's type, which conversion erases where nothing uses it: so the eliminator's
# binding does not pin t, and a definition routed through such a field changed meaning with
# Check.v byte for byte the same (review10/trust/mfB). Stage 4a refuses the let too. A
# mutual block (`with`) or a `where` notation also holds a second `:=` and is refused, so
# such a declaration needs this line changed first. Comments and string literals are
# skipped, as Coq lexes them; the scan prints file:line:command and fails like a grep.
# Since version 13, part 3 (review 12, R12T-1) decl.pl also writes each file's blanked text
# (comments and strings blanked, newlines kept) under $tmpd/blank/, which belt0 reads.
cat > $tmpd/decl.pl <<'PERL'
use strict; use warnings;
my $hit = 0; my $bdir = shift @ARGV;
for my $f (@ARGV) {
  open my $h, '<', $f or exit 2; local $/; my $s = <$h>; close $h;
  my ($t, $d, $q) = ('', 0, 0);   # comment depth, inside a string; blanked, newlines kept
  for (my $i = 0; $i < length $s; $i++) {
    my $c = substr($s, $i, 1); my $two = substr($s, $i, 2);
    if ($q) { if ($two eq '""') { $t .= '  '; $i++; next } $q = 0 if $c eq '"'; $t .= $c eq "\n" ? "\n" : ' '; next }
    if ($c eq '"') { $q = 1; $t .= ' '; next }
    if ($two eq '(*') { $d++; $t .= '  '; $i++; next }
    if ($d && $two eq '*)') { $d--; $t .= '  '; $i++; next }
    $t .= $d ? ($c eq "\n" ? "\n" : ' ') : $c;
  }
  ($d == 0 && !$q) or exit 2;
  (my $bf = "$bdir/$f") =~ s{/[^/]*\z}{};
  -d $bf or mkdir $bf or exit 2;
  open my $o, '>', "$bdir/$f" or exit 2; print $o $t; close $o or exit 2;
  while ($t =~ /(?<![A-Za-z0-9_'.])(Record|Structure|Class|Inductive|CoInductive|Variant)\s(.*?)\.(?=\s|\z)/gs) {
    my ($k, $b) = ($1, $2); my $ln = 1 + (() = substr($t, 0, $-[0]) =~ /\n/g);
    my $n = () = $b =~ /:=/g;
    if ($n != 1) { (my $one = "$k $b") =~ s/\s+/ /g; print "$f:$ln:", substr($one, 0, 160), "\n"; $hit++ }
  }
}
exit($hit ? 1 : 0);
PERL
mkdir $tmpd/blank || exit 1
perl $tmpd/decl.pl $tmpd/blank $SRCS; rc=$?
if (( rc == 1 )); then print -r -- "FAIL: a forbidden command (a := in a record, class or inductive declaration other than its own: a manifest field or a let binder)"; exit 1; fi
if (( rc != 0 )); then print -r -- "FAIL: the declaration scan could not run (rc $rc)"; exit 1; fi
# Version 17 (brief §3; review 16, R16T-1): THE SWEEP of every check here and in mutants/mutants.sh
# that reads Coq source, for a regex over the raw text (comments included) or anchored at column 0:
#   - caps.pl (stage 0): CONVERTED. It reads twin/caps.txt alone; AI0c.v's bytes are Coq values
#     (stage 3b), and the form check below reads the blanked text, matched anywhere.
#   - errcite.pl (moved here, stage 1): dout's prose IS a comment, so its citations are read raw;
#     its two anchors are CONVERTED to the blanked text (the start inside a comment, the end the
#     dout field as code), with R16T-2's range rule.
#   - stage 1's grep belts (raw, line by line): SAFE. Each refuses a match, so reading comments too
#     only adds refusals; none is anchored (each keyword is matched after a non-letter or at a
#     line's start, and before a non-letter or its end); a comment or a newline splits no token, so
#     every keyword token of the blanked text is one of the raw text; what a line-based grep misses
#     (a keyword and its object on two lines, a comment between them) belt0 reads on the blanked text.
#   - decl.pl (the lexer itself), belt0 and the option scan (the blanked text, matched anywhere),
#     checkv.pl (Check.v with its comments stripped as Coq lexes them, parsed as a whole): SAFE.
#   - stage 4's primitive whitelist (Coq's PrimInt63.v, PrimFloat.v and PArray.v, read raw with
#     `^Primitive`, `^Module`, `^End`): CONVERTED to decl.pl's blanked copies, matched anywhere as
#     tokens (a comment line beginning "Primitive array_ext" added the axiom to the whitelist).
#   - the generated files (Stand.v, Loc.v, Alias.v, Reach.v, PSLib.v, LibAll.v, Lib.v, Scheme.v,
#     the audit, CapsV.v, Rc.v): written here, never read as source; LoopTable.v's `^Example
#     loop_table_ok` (mutants.sh): SAFE, LoopTable.v being byte for byte the generator's output.
#   - mutants.sh: its mutations' "did not apply" test, the Example naming a refusal, the "test not
#     removed" test and RefuteM*.v's `^Proof.` line: CONVERTED to decl.pl's blanked text (build.sh
#     passes $tmpd/decl.pl), matched anywhere; its mutations and test removals themselves stay raw
#     edits, each checked on the blanked text afterwards.
# Version 16 (brief §8; review 15, R15T-2): every site line of twin/errs.txt's layout rows is CITED in
# AI0c.v's dout prose (Resumable's comment, from "DECISION OUTCOMES, BY DECISION" to the dout field),
# as l.N or inside a cited range l.A-B (a change file's or pdftex.am's line not counted), so that
# no error site of a span is left unclassified by (c) or (g); version 15's prose classified five
# of them nowhere (pop_node's l.24583, pause_for_instructions' l.2284, open_log_file's l.12203,
# l.12217 and l.12453). In every copy: errs.txt's site lines are committed, and so is AI0c.v.
# Version 16, part 2 (review 16, R16R-5): and every LAYOUT-CLOSURE block of twin/errs_ch.txt (a row
# naming "(layout closure") is cited there by its change file's name and a line inside its @x..@z
# lines (`<file> l.N` or `<file> l.A-B`), so that the change files' sites are classified too.
# Version 17 (review 16, R16T-1's sweep; R16T-2): the check runs at stage 1, after decl.pl, and reads
# the comment-blanked AI0c.v too. dout's prose is a comment, so its citations are read from the raw
# text, but the region's ANCHORS are checked on the blanked text: the start "(* DECISION OUTCOMES, BY
# DECISION" must occur once in the raw text and lie inside a comment (blank in the blanked text), and
# the end must be the dout field's line as CODE, the only occurrence of `  dout : Legality -> conf ->
# DOut conf -> Prop;` in the blanked text (version 16 took its first occurrence in the raw text, so a
# comment holding that line, with the field written otherwise, moved the region's end past later
# prose). And (R16T-2) a range l.A-B counts only when it is at most 15 lines wide (B-A+1 <= 15):
# version 16 counted any range, so a classification deleted and replaced by one broad range passed
# (review 16's p2, "l.24500-24700"); the number of sites a counted range alone covers is printed.
cat > $tmpd/errcite.pl <<'PERL'
use strict; use warnings;
# errcite.pl <AI0c.v> <its blanked text> <errs.txt> <errs_ch.txt>: every site line of errs.txt's
# layout rows is cited in dout's prose (Resumable's comment from "DECISION OUTCOMES, BY DECISION" to
# the dout field), as l.N or inside a cited range l.A-B at most 15 lines wide; a citation of a change
# file's or pdftex.am's line is not counted; and every layout-closure block of errs_ch.txt is cited
# as `<its file> l.N` or `<its file> l.A-B` with A inside its @x..@z lines. Version 17 (brief §2 (b)):
# Resumable's dstuck field follows dout, so the prose ends at the dout field's line (dstuck's own
# comment, after it, is not dout's prose and counts for nothing here). Version 17 (R16T-1's sweep):
# the start lies in a comment and the end is code, both read on the blanked text.
my ($v, $vb, $e, $ech) = @ARGV;
open my $h, '<:raw', $v or exit 2; local $/; my $s = <$h>; close $h;
open my $hb, '<:raw', $vb or exit 2; my $t = <$hb>; close $hb;
length($s) == length($t) or do { print "the blanked text is not as long as AI0c.v\n"; exit 1 };
my $sm = '(* DECISION OUTCOMES, BY DECISION'; my $em = "  dout : Legality -> conf -> DOut conf -> Prop;\n";
my $a = index($s, $sm); my $b = index($t, $em);
($a >= 0 && index($s, $sm, $a + 1) < 0) or do { print "dout's prose not found once\n"; exit 1 };
substr($t, $a, length $sm) =~ /\A *\z/ or do { print "dout's prose's start is not inside a comment\n"; exit 1 };
($b > $a && index($t, $em, $b + 1) < 0) or do { print "the dout field is not once code after dout's prose\n"; exit 1 };
substr($s, $b, length $em) eq $em or do { print "the dout field's line is not AI0c.v's\n"; exit 1 };
# version 18 (review 17, R17T-3): the start lies INSIDE RESUMABLE'S DECLARATION: after the blanked text's
# only `Record Resumable`, with no command-ending period (a `.` before white space) from there to the
# dout field, so that the start and the field are in that one command (version 17 took the start from
# any comment before the field: review 17's plant E moved it up to §1, before CapErr, and a
# classification deleted from dout's prose still counted as cited there)
my @rr; while ($t =~ /(?<![A-Za-z0-9_'.])Record\s+Resumable(?![A-Za-z0-9_'])/g) { push @rr, $-[0] }
@rr == 1 or do { printf "%d declarations Record Resumable in the blanked text, not one\n", scalar @rr; exit 1 };
my $lnof = sub { 1 + (() = substr($s, 0, $_[0]) =~ /\n/g) };
$rr[0] < $a or do { printf "dout's prose's start (l.%d) is not inside Resumable's declaration (Record Resumable, l.%d, follows it)\n", $lnof->($a), $lnof->($rr[0]); exit 1 };
if (substr($t, $rr[0], $b - $rr[0]) =~ /\.(?=\s)/g) { printf "a command ends at l.%d, between Record Resumable (l.%d) and the dout field (l.%d): dout's prose's start is not inside Resumable's declaration\n", $lnof->($rr[0] + $-[0]), $lnof->($rr[0]), $lnof->($b); exit 1 }
my $p = substr($s, $a, $b - $a);
my $reg = sprintf "dout's prose from l.%d, %d lines, inside Resumable's declaration (Record Resumable l.%d, the dout field l.%d)", $lnof->($a), scalar(() = $p =~ /\n/g), $lnof->($rr[0]), $lnof->($b);
my (@one, @rng, @wide);
while ($p =~ /((?:tex\.ch|pdftex\.am|\.ch's|\bits)\s+)?l\.([0-9]+)(?:-([0-9]+))?/g) {
  next if defined $1;
  if (defined $3) { if ($3 >= $2 && $3 - $2 + 1 <= 15) { push @rng, [$2, $3] } else { push @wide, "l.$2-$3" } } else { push @one, $2 }
}
my %one = map { $_ => 1 } @one;
open my $g, '<:raw', $e or exit 2; local $/ = "\n"; my @l = grep { /^layout / } <$g>; close $g;
my (@sites, @miss); my $byr = 0;
for my $r (@l) {
  my ($rt, $rest) = $r =~ /^layout (\S+) l\.[0-9]+-[0-9]+: (.*)$/ or do { print "an errs.txt layout row of an unexpected form\n"; exit 1 };
  for my $n ($rest =~ /l\.([0-9]+)/g) {
    push @sites, "$rt l.$n";
    next if $one{$n};
    if (grep { $_->[0] <= $n && $n <= $_->[1] } @rng) { $byr++; next }
    push @miss, "$rt l.$n";
  }
}
@sites or do { print "no site lines read\n"; exit 1 };
if (@miss) { print scalar(@miss) . " of " . scalar(@sites) . " site lines not cited: @miss\n"; exit 1 }
open my $gc, '<:raw', $ech or exit 2; local $/ = "\n"; my @ch = grep { !/^#/ && /\(layout closure/ } <$gc>; close $gc;
@ch or do { print "no layout-closure block of errs_ch.txt read\n"; exit 1 };
my @chmiss;
for my $r (@ch) {
  my ($file, $xa, $za) = $r =~ /^(\S+) \@x l\.([0-9]+) \@y l\.[0-9]+ \@z l\.([0-9]+)[ :]/ or do { print "an errs_ch.txt row of an unexpected form\n"; exit 1 };
  my $base = $file =~ s{.*/}{}r;
  my $hit = 0;
  while ($p =~ /(?<![A-Za-z0-9_-])\Q$base\E l\.([0-9]+)/g) { $hit = 1 if $1 >= $xa && $1 <= $za }
  push @chmiss, "$file \@x l.$xa" unless $hit;
}
if (@chmiss) { print scalar(@chmiss) . " of " . scalar(@ch) . " layout-closure blocks of errs_ch.txt not cited: @chmiss\n"; exit 1 }
print scalar(@sites) . " site lines of " . scalar(@l) . " layout rows, each cited in dout's prose (" . scalar(@one) . " l.N and " . scalar(@rng) . " ranges at most 15 lines wide read, " . scalar(@wide) . " wider ranges not counted; $byr sites cited by a range alone), and errs_ch.txt's " . scalar(@ch) . " layout-closure blocks, each cited by its file and a line inside it; $reg\n";
exit 0;
PERL
ec=$(perl $tmpd/errcite.pl AI0c.v $tmpd/blank/AI0c.v twin/errs.txt twin/errs_ch.txt); rc=$?
(( rc == 0 )) || { print -r -- "$ec"; print -r -- "FAIL: an error site of twin/errs.txt or twin/errs_ch.txt is not cited in AI0c.v's dout prose (rc $rc)"; exit 1; }
print -r -- "ok twin/errs.txt's $ec"
# Version 17 (brief §3; review 16, R16T-1): the form of AI0c.v's cap_ definitions, on decl.pl's
# comment-blanked text, matched anywhere (no column anchor): every defining command of a cap_ name is
# a byte list `Definition cap_<name> : list Z := [<integers>].` of a name twin/caps.txt's lines give
# (caps.pl's caps.names, each defined once, all of them), `Definition cap_names : list (list Z) :=
# [<cap_ names>].`, or cap_val or cap_ok_sound_stmt, the two cap_-named definitions that are not
# CapErr's (a capacity's value in a store, §4; an Obligation's statement, §10); their VALUES are stage
# 3b's
cf=$(perl -e 'my ($b, $nf) = @ARGV; open my $h, "<", $b or exit 2; local $/; my $t = <$h>; close $h;
  open my $g, "<", $nf or exit 2; my @nl = split /\n/, <$g>; close $g;
  my %want = map { (split / /)[1] => 1 } @nl; my %exempt = (cap_val => 1, cap_ok_sound_stmt => 1);
  my (%got, $names, @bad);
  while ($t =~ /(?<![A-Za-z0-9_\x27.])(?:Definition|Fixpoint|CoFixpoint|Let|Example|Lemma|Theorem|Corollary|Remark|Fact|Proposition|Property|Program|Function|Instance)\s+(cap_[A-Za-z0-9_\x27]*)/g) {
    my ($nm, $at) = ($1, $-[0]); my $rest = substr($t, $at);
    my $ln = 1 + (() = substr($t, 0, $at) =~ /\n/g);
    if ($rest =~ /\ADefinition\s+\Q$nm\E\s*:\s*list\s+Z\s*:=\s*\[\s*[0-9]+(?:\s*;\s*[0-9]+)*\s*\]\s*\.(?=\s)/ && $want{$nm}) {
      $got{$nm}++ and push @bad, "l.$ln: $nm defined twice";
    } elsif ($nm eq "cap_names" && $rest =~ /\ADefinition\s+cap_names\s*:\s*list\s*\(\s*list\s+Z\s*\)\s*:=\s*\[\s*cap_[a-z_]+(?:\s*;\s*cap_[a-z_]+)*\s*\]\s*\.(?=\s)/) {
      $names++ and push @bad, "l.$ln: cap_names defined twice";
    } elsif ($exempt{$nm} && $rest =~ /\ADefinition\s+\Q$nm\E\s/) { $exempt{$nm} = 2 }
    else { (my $m = substr($rest, 0, 90)) =~ s/\s+/ /g; push @bad, "l.$ln: $m" }
  }
  for (sort keys %want) { $got{$_} or push @bad, "no Definition $_ : list Z := [<integers>]." }
  $names or push @bad, "no Definition cap_names : list (list Z) := [<cap_ names>].";
  if (@bad) { print "$_\n" for @bad; exit 1 }
  print scalar(keys %got) . " byte lists and cap_names\n"; exit 0' -- $tmpd/blank/AI0c.v $tmpd/caps.names); rc=$?
(( rc == 0 )) || { print -r -- "$cf" | head -5; print -r -- "FAIL: a cap_ definition of AI0c.v is not of twin/caps.txt's bracketed-bytes form (rc $rc)"; exit 1; }
print -r -- "caps: AI0c.v's cap_ definitions on the comment-blanked text, matched anywhere: $cf, each of the bracketed form, for exactly twin/caps.txt's names and part definitions (and cap_val, cap_ok_sound_stmt, not CapErr's); their values are stage 3b's"
# version 13, part 3 (review 12, R12T-1): the eliminator-name and Local belts again, on the
# blanked text, where a comment is the blank Coq lexes it as and a match may span lines, so
# `Definition (**) X_ind`, `Local (**) Definition` and a newline after the keyword are seen
# (the grep above needs [[:space:]]+ on one line); `with` is a keyword here too (a mutual
# block's second name). Same messages; the scan prints file:line:text like the grep and
# fails like it (0 = a match, 1 = none, anything else = the scan could not run).
belt0() {  # $1 = a perl regex over a whole blanked file, $2 = what it forbids, the rest = files
  local re=$1 what=$2 rc; shift 2
  ( cd $tmpd/blank && RE=$re perl -e 'my $hit = 0; my $re = $ENV{RE};
      for my $f (@ARGV) { open my $h, "<", $f or exit 2; local $/; my $s = <$h>; close $h;
        while ($s =~ /$re/g) { my $ln = 1 + (() = substr($s, 0, $-[0]) =~ /\n/g);
          (my $m = $&) =~ s/\s+/ /g; print "$f:$ln:$m\n"; $hit++ } }
      exit($hit ? 0 : 1)' -- "$@" ); rc=$?
  if (( rc == 0 )); then print -r -- "FAIL: a forbidden command ($what)"; exit 1; fi
  if (( rc != 1 )); then print -r -- "FAIL: the blanked-text scan could not run (rc $rc)"; exit 1; fi
}
belt0 "(?<![A-Za-z0-9_'])(?:Definition|Fixpoint|CoFixpoint|Let|Lemma|Theorem|Example|Corollary|Remark|Fact|Proposition|Property|Program|Function|Instance|Record|Structure|Inductive|CoInductive|Variant|Class|with)\\s+[A-Za-z0-9_']*_(?:ind|rect|rec|sind)(?![A-Za-z0-9_'])" \
      "a hand-written declaration of an eliminator's name" ${^FILES}.v mutants/*.v
belt0 "(?<![A-Za-z0-9_'])Local\\s+(?:Definition|Theorem|Lemma|Fixpoint|CoFixpoint|Inductive|CoInductive|Variant|Record|Structure|Class|Instance|Example|Corollary|Remark|Fact|Proposition|Let|Notation|Ltac|Canonical|Coercion|Arguments|Hint|Existing|Set)(?![A-Za-z0-9_'])" \
      "a Local declaration" $SRCS
# version 14 (review 13, trust item 13): OPTIONS. A flag a library sets with `Global Set` (or
# `#[global] Set`, `Export Set`) is on in a file that only Requires it (review 13, exp/g1:
# Asymmetric Patterns, Program Mode, Implicit Arguments, Printing Width), so it reaches Check.v,
# Stand.v, Reach.v and Scheme.v across their Require-only boundary. On the blanked text: no
# Global command at all (the attributes #[global], #[export], #[local] are refused above, by
# `#[`); and every option command (Set, Unset, Test, Add, Remove, with or without Local, Global
# or Export, to the `.` that ends it), one line `<file>: <command>` with its whitespace collapsed,
# sorted, must be byte for byte the committed whitelist options.allow, the ones in use: so an
# added one fails, and a whitelist line no file holds fails too. options.allow lists `Set
# Nonrecursive Elimination Schemes.` in AI0c.v, Holes.v and Split.v, a flag local to its file.
belt0 "(?<![A-Za-z0-9_'.])Global(?![A-Za-z0-9_'])" "a Global command" $SRCS
( cd $tmpd/blank && perl -e 'my @o;
    for my $f (@ARGV) { open my $h, "<", $f or exit 2; local $/; my $s = <$h>; close $h;
      while ($s =~ /(?<![A-Za-z0-9_\x27.])((?:(?:Local|Global|Export)\s+)?(?:Set|Unset|Test|Add|Remove)\s+[A-Z].*?\.)(?=\s|\z)/gs) {
        (my $m = $1) =~ s/\s+/ /g; push @o, "$f: $m\n" } }
    print sort @o' -- $SRCS ) > $tmpd/options.found; rc=$?
(( rc == 0 )) || { print -r -- "FAIL: the option-command scan could not run (rc $rc)"; exit 1; }
cmp -s $tmpd/options.found options.allow \
  || { diff options.allow $tmpd/options.found | sed 's/^/  /'; print -r -- "FAIL: a forbidden command (an option command options.allow does not list, or a line of options.allow no file holds)"; exit 1; }
print -r -- "grep: ${#SRCS} files, no assumption, checker-weakening, hiding, local, loading, notation, hint, class or coercion command, no command that changes coqc's working directory or load path or writes a file, no := in a record, class or inductive declaration but its own"
print -r -- "options: no Global command; the $(grep -c . $tmpd/options.found) option commands on the blanked text are exactly options.allow's ($(sed 's/^\([^:]*\): \(.*\)$/\2 in \1/' options.allow | paste -sd ';' - | sed 's/;/; /g'))"
# Version 19 (brief §2.1; B R18D-3 = R18C-4 LOW): the same source-text checks over h2/coq's three files, read as
# the fresh PS directory's copies (the bytes stage 0 compiles) and named h2/coq/<f>.v: the raw-text belts above
# (the hypothesis belt, AI0c.v's, included), decl.pl's blanking with belt0's eliminator-name, Local and Global
# scans, and the option scan, which must find NO option command there (options.allow lists the AI0c libraries').
# decl.pl's own rule, no := in a record or inductive declaration but its own, is not applied to them: h2/coq's
# Syntax.v declares a mutual inductive (Inductive lexp ... with expr), and the rule guards what Check.v's
# eliminator bindings pin, while h2/coq's definitions are pinned byte for byte by h2.sha256 (by f4f50725's blobs
# where git sees it; by the commit's tree with the manifest); its hits are printed
H2F=(Syntax.v Values.v Interp.v)
belth() {  # belt() over the PS directory's copies of h2/coq's three files: $1 = how a match ends (as belt's), $2 = extended regex, $3 = what it forbids
  local end=$1 re=$2 what=$3 out rc
  if [[ $end == W ]]; then out=$(cd $PSD && grep -nE -- "${re}([^A-Za-z_]|$)" $H2F)
  elif [[ $end == N ]]; then out=$(cd $PSD && grep -nE -- "${re}([^A-Za-z0-9_']|$)" $H2F)
  else out=$(cd $PSD && grep -nE -- "$re" $H2F); fi; rc=$?
  if (( rc == 0 )); then print -rl -- ${${(f)out}/#/h2/coq/}; print -r -- "FAIL: a forbidden command in h2/coq ($what)"; exit 1; fi
  if (( rc != 1 )); then print -r -- "FAIL: the grep over h2/coq could not run (rc $rc)"; exit 1; fi
}
belth W "(^|[^A-Za-z_])(Admitted|admit|Admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures|Module|Unset|bypass_check|Blacklist|Strategy|Opaque|Transparent)" \
      "assumption, module, flag, search blacklist or reduction strategy"
belth W "(^|[^A-Za-z_])(Load|Include|Declare|Notation|Infix|Hint|Class|Instance|Existing|Canonical|Coercion)" \
      "a loaded file, an included or declared module, a notation, a hint, a class, an instance or a coercion"
belth - '#\[' "an attribute"
belth W "(^|[^A-Za-z_])(Cd|Redirect|Extraction|Extract|Universes|LoadPath|ML)" \
      "a command that changes coqc's working directory or load path or writes a file (Cd, Redirect, Extraction, Extract, Print Universes, LoadPath, ML Path)"
belth N "(^|[^A-Za-z_])(Definition|Fixpoint|CoFixpoint|Let|Lemma|Theorem|Example|Corollary|Remark|Fact|Proposition|Property|Program|Function|Instance|Record|Structure|Inductive|CoInductive|Variant|Class)[[:space:]]+[A-Za-z0-9_']*_(ind|rect|rec|sind)" \
      "a hand-written declaration of an eliminator's name"
belth W "(^|[^A-Za-z_])Scheme" "a Scheme command"
belth W "(^|[^A-Za-z_])Local[[:space:]]+(Definition|Theorem|Lemma|Fixpoint|CoFixpoint|Inductive|CoInductive|Variant|Record|Structure|Class|Instance|Example|Corollary|Remark|Fact|Proposition|Let|Notation|Ltac|Canonical|Coercion|Arguments|Hint|Existing|Set)" \
      "a Local declaration"
belth W "(^|[^A-Za-z_])(Hypothesis|Hypotheses|Context)" "a hypothesis"
belth W "(^|[^A-Za-z_])(CoInductive|CoFixpoint|cofix)" "a coinductive type or a cofixpoint"
belth W "(^|[^A-Za-z_])(psatz|Psatz)" "micromega's psatz, which runs csdpcert and csdp, a program PATH finds"
belth - "(^|[^A-Za-z0-9_'])([xw](sos|psatz)[A-Za-z0-9_']*|Ltac1[[:space:]]*[.][[:space:]]*ref)" "micromega's ML tactics that run csdpcert and csdp, or Ltac2's Ltac1.ref"
mkdir $tmpd/blankh2 || exit 1
dh=$(cd $PSD && perl $tmpd/decl.pl $tmpd/blankh2 $H2F); rc=$?
(( rc == 0 || rc == 1 )) && [[ -f $tmpd/blankh2/Syntax.v && -f $tmpd/blankh2/Values.v && -f $tmpd/blankh2/Interp.v ]] \
  || { print -r -- "FAIL: decl.pl could not blank h2/coq's three files (rc $rc)"; exit 1; }
dhl=(${(f)dh}); dhl=(${dhl%%:[A-Z]*})
for b in "(?<![A-Za-z0-9_'])(?:Definition|Fixpoint|CoFixpoint|Let|Lemma|Theorem|Example|Corollary|Remark|Fact|Proposition|Property|Program|Function|Instance|Record|Structure|Inductive|CoInductive|Variant|Class|with)\\s+[A-Za-z0-9_']*_(?:ind|rect|rec|sind)(?![A-Za-z0-9_'])" \
         "(?<![A-Za-z0-9_'])Local\\s+(?:Definition|Theorem|Lemma|Fixpoint|CoFixpoint|Inductive|CoInductive|Variant|Record|Structure|Class|Instance|Example|Corollary|Remark|Fact|Proposition|Let|Notation|Ltac|Canonical|Coercion|Arguments|Hint|Existing|Set)(?![A-Za-z0-9_'])" \
         "(?<![A-Za-z0-9_'.])Global(?![A-Za-z0-9_'])"; do
  bo=$(cd $tmpd/blankh2 && RE=$b perl -e 'my $hit = 0; my $re = $ENV{RE};
      for my $f (@ARGV) { open my $h, "<", $f or exit 2; local $/; my $s = <$h>; close $h;
        while ($s =~ /$re/g) { my $ln = 1 + (() = substr($s, 0, $-[0]) =~ /\n/g); (my $m = $&) =~ s/\s+/ /g; print "h2/coq/$f:$ln:$m\n"; $hit++ } }
      exit($hit ? 0 : 1)' -- $H2F); rc=$?
  (( rc == 0 )) && { print -r -- "$bo"; print -r -- "FAIL: a forbidden command in h2/coq (a hand-written eliminator's name, a Local declaration or a Global command, on the blanked text)"; exit 1; }
  (( rc == 1 )) || { print -r -- "FAIL: the blanked-text scan over h2/coq could not run (rc $rc)"; exit 1; }
done
ho=$(cd $tmpd/blankh2 && perl -e 'my @o;
    for my $f (@ARGV) { open my $h, "<", $f or exit 2; local $/; my $s = <$h>; close $h;
      while ($s =~ /(?<![A-Za-z0-9_\x27.])((?:(?:Local|Global|Export)\s+)?(?:Set|Unset|Test|Add|Remove)\s+[A-Z].*?\.)(?=\s|\z)/gs) {
        (my $m = $1) =~ s/\s+/ /g; push @o, "h2/coq/$f: $m\n" } }
    print sort @o' -- $H2F); rc=$?
(( rc == 0 )) || { print -r -- "FAIL: the option-command scan over h2/coq could not run (rc $rc)"; exit 1; }
[[ -z $ho ]] || { print -r -- "$ho" | head -5; print -r -- "FAIL: a forbidden command in h2/coq (an option command)"; exit 1; }
print -r -- "grep: h2/coq's ${#H2F} files (the PS directory's copies, before stage 0 compiles them): the same belts, none matched; no option command; decl.pl's := rule not applied there (${#dhl} declaration${${${#dhl}:#1}:+s} with a second :=: ${dhl[*]})"

# Stage 0 (version 19: after stage 1's source-text checks, brief §2.1): h2/coq's three files, compiled in the fresh
# PS directory
for f in Syntax Values Interp; do
  cpok $PSD/$f.v $PH/$f.v before
  ( cd $PSD && coqc -q -Q $PSD PS $f.v ) || { print -r -- "FAIL $f.v"; exit 1; }   # version 21: -Q names $PSD, not .
  cpok $PSD/$f.v $PH/$f.v after
  print -r -- "ok $H2/$f.v (compiled as PS.$f in the fresh PS directory; the copy its manifest entry's bytes before and after)"
done
psdok() {  # the fresh PS directory holds only the three pinned files and their compiled forms (version 18:
          # its dot files too, the three .<f>.aux, which version 17's listing left out)
  local psf psw x y; psf=($PSD/*(DN:t)); psw=()
  for x in Syntax Values Interp; do psw+=($x.v $x.vo $x.vos $x.vok $x.glob .$x.aux); done
  x=(${psf:|psw}); y=(${psw:|psf})
  (( ${#psf} == ${#psw} && ${#x} == 0 && ${#y} == 0 )) \
    || { print -r -- "${psf[*]}"; print -r -- "FAIL: the fresh PS directory holds other files than the three pinned ones and their compiled forms"; exit 1; }
}
psdok
print -r -- "ok PS is the fresh directory holding only h2.sha256's three files, compiled there; every -Q ... PS below names it"
# Version 18 (review 17, R17T-1): each file is compiled in the FRESH directory, from it as the working
# directory (so its warnings name ./<f>.v as before), loading AI0c from it alone; then <fresh>/<f>.vo must
# exist and be newer than $tmpd/start (a Cd or any command that moved coqc's output elsewhere fails
# here: version 17 checked only coqc's exit status), and its sha256 is printed
newer() {  # $1 is newer than the build's start (sub-second modification times)
  perl -MTime::HiRes=stat -e 'my @a = stat $ARGV[0] or exit 2; my @b = stat $ARGV[1] or exit 2; exit($a[9] > $b[9] ? 0 : 1)' -- "$1" $tmpd/start
}
for f in $FILES Check; do
  cpok $AID/$f.v $P/$f.v before
  ( cd $AID && coqc -q -Q $PSD PS -Q $AID AI0c $f.v >/dev/null ) || { print -r -- "FAIL $f.v"; exit 1; }
  cpok $AID/$f.v $P/$f.v after
  [[ -f $AID/$f.vo && ! -L $AID/$f.vo ]] || { print -r -- "FAIL: $f.v compiled, but no $f.vo in the fresh directory (its output went elsewhere: a Cd, or another command that moves coqc's output)"; exit 1; }
  newer $AID/$f.vo || { print -r -- "FAIL: the fresh directory's $f.vo is not newer than the build's start"; exit 1; }
  print -r -- "ok $f.v (compiled in the fresh directory, the copy its manifest entry's bytes before and after; $f.vo sha256 $(sha256 $AID/$f.vo), written by this run)"
done
# and the fresh directory (and the PS directory) now hold exactly the sources and their compiled forms:
# a command that wrote a file into either fails here (Redirect's .out, Extraction's .ml and .mli, Print
# Universes' graph, with a relative name). One more file may be there: micromega's cache .lia.cache
# (.nia.cache, .nra.cache), which lia writes into coqc's working directory and READS from it [M: version
# 17's fresh archives built here hold one; ~/.cache/lp-ai0c/v18/build/lia/]. Version 17 compiled in this
# directory, so every compile read the .lia.cache left here by earlier builds, an input that nothing
# hashed (lia's certificates are checked by the kernel, so a planted cache could change whether a proof
# compiles, not what it proves); the fresh directory starts without one, and a later stage never runs
# in it.
aidw=(); for f in $FILES Check; do aidw+=($f.v $f.vo $f.vos $f.vok $f.glob .$f.aux); done
aidf=($AID/*(DN:t)); mcache=(.lia.cache .nia.cache .nra.cache)
xtra=(${aidf:|aidw}); xtra=(${xtra:|mcache}); xmis=(${aidw:|aidf}); xc=(${aidf:*mcache})
if (( ${#aidf} != ${#aidw} + ${#xc} || ${#xtra} || ${#xmis} )); then
  for x in $xtra; do print -r -- "in the fresh directory, not a source or its compiled form: $x"; done
  for x in $xmis; do print -r -- "not in the fresh directory: $x"; done
  print -r -- "FAIL: the fresh directory does not hold exactly the ${#csrc} sources and their compiled forms"; exit 1
fi
psdok
print -r -- "ok the fresh directory holds exactly the ${#csrc} sources, their ${#csrc} .vo, .vos, .vok, .glob and .aux files${xc:+ and micromega's ${(j:, :)xc}}, the PS directory its three and their compiled forms: no compile wrote another file into either"

# 2. coqchk, Coq's independent kernel checker, re-checks every library and lists every
#    axiom they rest on, FULLY QUALIFIED: none may be declared outside Coq's own standard
#    library, and nothing may rely on type-in-type, unsafe fixpoints or assumed
#    positivity. Its summary is parsed by a strict grammar: any other line fails.
#    Version 18 (R17T-1): it checks the fresh directory's libraries, from an empty working directory
#    (coqchk too puts its working directory on the load path)
mkdir $tmpd/chk || exit 1
chk=$(cd $tmpd/chk && coqchk -silent -o -Q $PSD PS -Q $AID AI0c ${(@)AUD/#/AI0c.} 2>&1) \
  || { print -r -- "$chk" | tail -5; print -r -- "FAIL: coqchk"; exit 1; }
gram=$(print -r -- "$chk" | awk '
  BEGIN { st = 0; hdr = 0; n = 0; bad = 0 }
  /^\* Axioms:$/ { hdr++; st = 1; next }
  st == 1 && /^    [A-Za-z0-9_.'"'"']+$/ { n++; next }
  st == 1 { st = 2 }
  /^$/ || /^  $/ || /^CONTEXT SUMMARY$/ || /^===============$/ || /^\* Theory: Set is predicative$/ ||
  /^\* Constants\/Inductives relying on type-in-type: <none>$/ ||
  /^\* Constants\/Inductives relying on unsafe \(co\)fixpoints: <none>$/ ||
  /^\* Inductives whose positivity is assumed: <none>$/ { next }
  { print "unexpected: " $0; bad++ }
  END { print "headers " hdr " axioms " n " bad " bad }')
print -r -- "$gram" | grep '^unexpected' && { print -r -- "FAIL: coqchk's summary has lines it should not"; exit 1; }
[[ $gram == *"headers 1 axioms "*" bad 0" ]] || { print -r -- "$gram"; print -r -- "FAIL: coqchk's summary"; exit 1; }
nax=${${gram#*axioms }%% *}
for need in "* Theory: Set is predicative" "relying on type-in-type: <none>" \
            "relying on unsafe (co)fixpoints: <none>" "positivity is assumed: <none>"; do
  [[ $chk == *"$need"* ]] || { print -r -- "FAIL: coqchk does not report \"$need\""; exit 1; }
done
(( nax >= 100 )) || { print -r -- "FAIL: only $nax axioms listed; the parser missed the block"; exit 1; }
foreign=$(print -r -- "$chk" | awk '/^\* Axioms:$/{on=1; next} on && /^    /{print substr($0,5); next} {on=0}' | grep -v '^Coq\.')
if [[ -n $foreign ]]; then print -r -- "$foreign"; print -r -- "FAIL: an axiom outside Coq's library"; exit 1; fi
print -r -- "coqchk: libraries re-checked; $nax axioms in their closure, all in Coq's standard library"

# 3. Check.v (review 6, A6-2, A6-3, R6C-6). Its form is parsed: after its three preamble
#    lines (the AI0c libraries Required, NOT Imported, so no AI0c name can shadow a
#    standard one in a statement) it holds nothing but bindings
#      Definition <File>_<name> : <statement> := @AI0c.<File>.<name>.
#    each named after its head, none twice, no statement ending a command or running a
#    tactic. The `@` stops implicit insertion and a Definition refuses unresolved holes,
#    so a head with an extra premise, implicit or not, does not compile. Every AI0c name
#    it mentions is written AI0c.<File>.<name> with File one of the six (a partially
#    qualified or nested name fails), and `Locate` must print exactly one line for it:
#    `Constant AI0c.<File>.<name>` for a head, or Constant, Inductive or Constructor for a
#    name in a statement. A Notation or an abbreviation standing in for a theorem fails
#    here. All these names join stage 4's Print Assumptions blocks.
#    Since version 8 (review 7, R7C-3, R7F-4): a Definition fills a hole in its statement
#    from the head's own type, so `_` or `forall E O W L R K, _` bound a theorem restated
#    as True. A standalone `_` token and every `?` (an existential, `?[P]`) are refused
#    anywhere in a statement; and the sorted heads, one per line, must be byte for byte
#    the committed manifest Check.heads, so a dropped, added or doubled binding fails (the
#    message names it). Check.v's and Check.heads' sha256 are printed.
#    Since version 9 (review 8, R8C-2, R8F-4) Check.v also holds DEFINITIONAL EQUATIONS
#      Definition <Name>_eq : forall <binders>, AI0c.AI0c.<Name> <args> = (<body>)
#        := fun <args> => eq_refl.
#    with the same refusals on the statement, the left side AI0c.AI0c.<Name> applied to the
#    fun's own arguments in order, at most one equation per name; and the sorted names,
#    one per line, must be byte for byte the committed manifest Check.defs (the message
#    names a missing or an extra one). The equations' names join the audit like the rest.
#    Also since version 9 (review 8, R8C-1, R8F-1): the `_` and `?` refusals are lexical, and
#    a binder written without its type is a hole too, which the Definition filled from the
#    head's type, so `forall h E O W L R K, ...` bound a theorem with a hidden False premise.
#    So each statement is now ELABORATED ALONE: checkv.pl writes Stand.v, which holds, for
#    each binding b in Check.v's order, `Definition S_<b> := <statement>.` and then
#    `Definition <b> : S_<b> := @<head>.` (or `:= fun <args> => eq_refl.`), and stage 3
#    compiles Stand.v (Check.v's own compile, at stage 0, is kept). A statement that does not
#    elaborate to a closed term with no head in sight fails, whatever the hole: `_`, `?`, an
#    untyped binder nothing in the statement determines, an implicit argument it does not
#    fix; the message names the binding. Coq's sort of each S_<b> is printed: every one is a
#    Prop but the field bindings whose statement is a Type, which are named.
#    Since version 10 (review 9, R9F-1, R9F-3, R9C-F1): Check.v pins every definition its
#    statements reach, computational ones and the toys' included, and every inductive and
#    record. So (a) an equation's left side is @AI0c.<File>.<Name> or AI0c.<File>.<Name>,
#    the equation named <Name>_eq for AI0c.v and <File>_<Name>_eq otherwise, and a body Coq
#    prints as no fun (a fixpoint, a constant) is pinned by `Definition <..>_eq :
#    @AI0c.<File>.<Name> = (<body>) := eq_refl.`; (b) a binding whose head is an eliminator
#    AI0c.<File>.<I>_ind pins <I>, and Check.defs lists every name pinned either way (a pin
#    Check.defs lacks, or a Check.defs line without its pin, fails); (c) a statement may
#    hold `:=` (records, let, fix), so it ends at the `:=` an `@<head>.` or an equation's
#    `eq_refl.` follows; (d) a `_` in a match branch's flat pattern `| C x _ =>` is a
#    pattern wildcard, or a parameter Coq requires as `_`, and is not refused (no
#    Definition fills it from the head); every other `_` still is; (e) a `?` is refused
#    where it begins an existential (`?x`, `?[x]`), not in `=?`, `<?` or `?=`; (f) the
#    preamble imports Uint63, so that the toys' primitive integers print and parse.
#    Since version 12 (review 11, R11T-1): checkv.pl strips comments as Coq lexes them,
#    strings inside comments included, as decl.pl does: `(* "(*" *) ... (* "*)" *)` is two
#    comments with code between them, which version 11's stripper read as one comment, so
#    an Import and a Definition there compiled into Check unseen (review11/trust/pc1). And
#    stage 4's audit compares the Check library's constants, as `Search _ inside AI0c.Check`
#    lists them, with the bindings checkv.pl parsed (its T and P lines): a constant of
#    Check that checkv.pl did not see fails, by name.
cat > $tmpd/checkv.pl <<'PERL'
use strict; use warnings; use Digest::SHA;
my ($file, $man, $dman, $stand, @files) = @ARGV; my %F = map { $_ => 1 } @files;
open my $fh, '<', $file or die "cannot read $file\n"; local $/; my $s = <$fh>; close $fh;
open my $mh, '<', $man or die "cannot read the manifest $man\n"; my $m = <$mh> // ''; close $mh;
open my $dh, '<', $dman or die "cannot read the manifest $dman\n"; my $dm = <$dh> // ''; close $dh;
# strip the comments as Coq lexes them (version 12; review 11, R11T-1): comments nest, and
# a string literal is lexed inside a comment as outside one, so a "(*" or "*)" in it opens or
# closes nothing (decl.pl's lexer, stage 1); a string outside every comment is kept, and
# refused below
my ($t, $d, $q) = ('', 0, 0);              # comment depth, inside a string
for (my $i = 0; $i < length $s; $i++) {
  my $c = substr($s, $i, 1); my $two = substr($s, $i, 2);
  if ($q) { if ($two eq '""') { $t .= '""' unless $d; $i++; next } $q = 0 if $c eq '"'; $t .= $c unless $d; next }
  if ($c eq '"') { $q = 1; $t .= $c unless $d; next }
  if ($two eq '(*') { $d++; $i++; next }
  if ($d && $two eq '*)') { $d--; $i++; next }
  $t .= $c unless $d;
}
$d == 0 or die "an unclosed comment\n";
$q and die "an unclosed string literal\n";
$t =~ /"/ and die "a string literal\n";
$t =~ /ltac/ and die "a tactic in a statement\n";
my $pre = "From Coq Require Import ZArith List Uint63.\nFrom AI0c Require " . join(' ', @files)
          . ".\nImport ListNotations.";
$t =~ s/\A\s*\Q$pre\E(?=\s)//s or die "the preamble is not the three expected lines\n";
my (%seen, @heads, @body, @eqs, %eqn, @bind, @inds, @pinb, @thmb, @gr);
my $id = qr/(?:[A-Za-z]|_[A-Za-z0-9'])[A-Za-z0-9_']*/;   # an identifier; a lone _ is not one
# what may follow a statement's := (version 10: a statement may hold := itself, in a record
# {| f := v |}, a let or a fix, so the statement ends at the := that one of these follows)
my $rhs = qr/(?:\@\S+?|fun(?:\s+$id)+\s*=>\s*eq_refl|eq_refl)\.(?=\s|\z)/;
# a match branch's flat pattern `| C x _ y =>`: its `_` are pattern wildcards or, for a
# constructor whose inductive's parameters are explicit (Sel), the parameters Coq requires
# as `_`; never a hole a Definition fills (version 10)
my $branch = qr/(?<![|{])\|(\s+\@?$id(?:\.$id)*(?:\s+(?:_|$id))*\s*)(?==>)/;
while ($t =~ /\G\s*Definition\s+(\S+)\s+:/gc) {
  my $b = $1;
  $t =~ /\G(.*?):=(?=\s*$rhs)/gcs or die "binding $b: no := followed by \@<head>. or an equation's eq_refl\n";
  my $ty = $1;
  $ty =~ /\.(\s|\z)/ and die "binding $b: its statement ends a command\n";
  (my $nop = $ty) =~ s/$branch/my $p = $1; $p =~ s{(?<![A-Za-z0-9_'])_(?![A-Za-z0-9_'])}{ }g; "|$p"/ge;
  $nop =~ /(?<![A-Za-z0-9_'])_(?![A-Za-z0-9_'])/ and die "binding $b: a hole `_` in its statement\n";
  $ty =~ /\?(?=[A-Za-z_\[])/ and die "binding $b: a `?` (an existential) in its statement\n";
  $seen{$b}++ and die "binding $b twice\n";
  if ($t =~ /\G\s*\@(\S+?)\.(?=\s|\z)/gc) {
    my $h = $1;
    $h =~ /\AAI0c\.([^.\s]+)\.([^.\s]+)\z/ && $F{$1} or die "binding $b: its head $h is not AI0c.<File>.<name>\n";
    my ($hf, $hn) = ($1, $2);
    $b eq "${hf}_$hn" or die "binding $b is not named after its head $h\n";
    push @heads, $h; push @body, $ty; push @bind, [$b, $ty, "\@$h"];
    # version 10: a binding of the eliminator <I>_ind pins the inductive or record <I>
    if ($hn =~ /\A($id)_ind\z/) { push @inds, "AI0c.$hf.$1"; push @pinb, $b; push @gr, ['ind', "AI0c.$hf.$1", $b, $ty, []] }
    else { push @thmb, $b }
  } elsif ($t =~ /\G\s*(?:fun((?:\s+$id)+)\s*=>\s*)?eq_refl\.(?=\s|\z)/gc) {
    my @args = defined $1 ? split(' ', $1) : ();
    my ($lf, $ln, $la, $rb);
    if (@args) {
      $ty =~ /\A\s*forall\s.*?,\s*\@?AI0c\.([A-Za-z0-9]+)\.($id)((?:\s+$id)*)\s*=\s*\((.*)\)\s*\z/s
        or die "equation $b: not forall <binders>, AI0c.<File>.<name> <args> = (<body>)\n";
      ($lf, $ln, $la, $rb) = ($1, $2, $3, $4);
    } else {
      $ty =~ /\A\s*\@?AI0c\.([A-Za-z0-9]+)\.($id)\s*=\s*\((.*)\)\s*\z/s
        or die "equation $b: not AI0c.<File>.<name> = (<body>)\n";
      ($lf, $ln, $la, $rb) = ($1, $2, '', $3);
    }
    $F{$lf} or die "equation $b: AI0c.$lf is not one of the libraries\n";
    # version 13, part 3 (review 12's trust inventory, item 8): an equation whose right side
    # names the pinned constant itself pins nothing (`X = (X)` holds of every X by eq_refl,
    # and so do `X = (fun a => X a)` and the like); a definition's body never names it, and a
    # fixpoint's names its own fix-bound variable, which Coq prints unqualified
    $rb =~ /(?<![\w'.])\@?AI0c\.\Q$lf\E\.\Q$ln\E(?![\w'.])/
      and die "equation $b: its right side names AI0c.$lf.$ln itself, so it pins nothing (a vacuous pin)\n";
    my $want = $lf eq 'AI0c' ? "${ln}_eq" : "${lf}_${ln}_eq";
    $b eq $want or die "equation $b is not named $want\n";
    my @lhs = split ' ', $la;
    "@lhs" eq "@args" or die "equation $b: AI0c.$lf.$ln is applied to (@lhs), its fun binds (@args)\n";
    $eqn{"AI0c.$lf.$ln"}++ and die "two equations for AI0c.$lf.$ln\n";
    push @eqs, "AI0c.$lf.$ln"; push @body, $ty;
    push @bind, [$b, $ty, @args ? "fun @args => eq_refl" : "eq_refl"];
    push @pinb, $b; push @gr, ['eq', "AI0c.$lf.$ln", $b, $rb, [@args]];
  } else {
    die "binding $b: neither := \@<head>. nor := fun <args> => eq_refl. nor := eq_refl.\n";
  }
}
my $rest = substr($t, pos($t) // 0); $rest =~ s/\A\s+//;
length $rest and die "not a binding: " . substr($rest, 0, 70) . "\n";
# version 14 (review 13, R13T-1): THE PIN GRAPH. Two equations that name each other pin nothing
# either: `X v = (Y v)` and `Y v = (X v)` hold of every X and Y by eq_refl, so a changed X
# passed with neither text its body (review 13's P1). A pin's real body, and an inductive's
# real eliminator type, name only objects declared before it, so where Check.v's texts are the
# bodies and types Coq holds, the graph "the statement of pin X names pin Y" (an equation's
# right side; an eliminator binding's statement, its own inductive left out) has NO CYCLE: a
# cycle is refused, and its members named. And an ALIAS is refused: an equation whose right
# side is, parentheses stripped, one name applied to the fun's own variables only (in any order
# or number, a superset of the brief's "in order"), which hands X's pin to that name; the A lines
# give each one's head, and the stage below requires Coq to call it a constructor or an
# inductive, never a constant (the three Check.v had at version 13 are constructors).
my %pin = map { $_ => 1 } (@eqs, @inds);
my (%edge, @alias); my $nedge = 0;
for my $g (@gr) {
  my ($kind, $x, $b, $txt, $args) = @$g; my %to;
  while ($txt =~ /(?<![\w'.])\@?(AI0c\.[A-Za-z0-9]+\.$id)(?![\w'.])/g) { $to{$1} = 1 if $1 ne $x && $pin{$1} }
  $edge{$x} = [sort keys %to]; $nedge += keys %to;
  next unless $kind eq 'eq';
  (my $s = $txt) =~ tr/()/  /; $s =~ s/\A\s+//; $s =~ s/\s+\z//; my @w = split /\s+/, $s;
  my %a = map { $_ => 1 } @$args;
  push @alias, [$b, $1] if @w && $w[0] =~ /\A\@?($id(?:\.$id)*)\z/ && !$a{$1} && !grep { !$a{$_} } @w[1 .. $#w];
}
my (%ix, %low, %on, @st, @cyc); my $nx = 0;
sub scc { no warnings 'recursion'; my $v = shift; $ix{$v} = $low{$v} = $nx++; push @st, $v; $on{$v} = 1;
  for my $w (@{ $edge{$v} // [] }) {
    if (!exists $ix{$w}) { scc($w); $low{$v} = $low{$w} if $low{$w} < $low{$v} }
    elsif ($on{$w}) { $low{$v} = $ix{$w} if $ix{$w} < $low{$v} } }
  if ($low{$v} == $ix{$v}) { my @c; my $w; do { $w = pop @st; $on{$w} = 0; push @c, $w } until $w eq $v;
    push @cyc, [sort @c] if @c > 1 } }
for my $v (sort keys %edge) { scc($v) unless exists $ix{$v} }
@cyc and die "the pins' statements name each other in a cycle (" . join('; ', map { join(' -> ', @$_) } @cyc)
  . "), so neither text need be its pin's body: pins naming each other pin nothing\n";
my (%nm, @names);
for my $ty (@body) {
  while ($ty =~ /(?<![\w'.])([^\s().,:;%\[\]{}@|&<>=~\/\\-]+(?:\.[^\s().,:;%\[\]{}@|&<>=~\/\\-]+)+)/g) {
    my $q = $1; my @c = split /\./, $q;
    next unless $c[0] eq 'AI0c' || $F{$c[0]};
    $c[0] eq 'AI0c' && @c == 3 && $F{$c[1]} or die "the name $q is not AI0c.<File>.<name>\n";
    push @names, $q unless $nm{$q}++;
  }
}
@heads >= 40 or die "only " . scalar(@heads) . " bindings\n";
my $want = join('', map { "$_\n" } sort @heads);
if ($m ne $want) {
  my (%inm, %inc); my @ml = split /\n/, $m, -1; pop @ml if @ml && $ml[-1] eq '';
  $inm{$_}++ for @ml; $inc{$_}++ for @heads;
  print STDERR "missing from Check.v: $_\n" for grep { !$inc{$_} } sort keys %inm;
  print STDERR "not in Check.heads: $_\n" for grep { !$inm{$_} } sort keys %inc;
  print STDERR "twice in Check.heads: $_\n" for grep { $inm{$_} > 1 } sort keys %inm;
  print STDERR "twice in Check.v: $_\n" for grep { $inc{$_} > 1 } sort keys %inc;
  die "the sorted heads are not Check.heads (" . scalar(@heads) . " heads, " . scalar(@ml) . " manifest lines)\n";
}
# version 10: Check.defs lists every PINNED name: each definition an equation pins and
# each inductive or record its eliminator's binding pins
my @pins = (@eqs, @inds);
my $wantd = join('', map { "$_\n" } sort @pins);
if ($dm ne $wantd) {
  my (%ind, %ine); my @dl = split /\n/, $dm, -1; pop @dl if @dl && $dl[-1] eq '';
  $ind{$_}++ for @dl; $ine{$_}++ for @pins;
  print STDERR "no equation or eliminator binding in Check.v: $_\n" for grep { !$ine{$_} } sort keys %ind;
  print STDERR "not in Check.defs: $_\n" for grep { !$ind{$_} } sort keys %ine;
  print STDERR "twice in Check.defs: $_\n" for grep { $ind{$_} > 1 } sort keys %ind;
  print STDERR "pinned twice in Check.v: $_\n" for grep { $ine{$_} > 1 } sort keys %ine;
  die "the pins are not Check.defs (" . scalar(@eqs) . " equations, " . scalar(@inds)
      . " eliminator bindings, " . scalar(@dl) . " manifest lines)\n";
}
# Stand.v: each statement elaborated alone, then bound; M lines map Stand.v's lines to bindings
open my $sh, '>', $stand or die "cannot write $stand\n";
my $out = "$pre\n"; my $ln = () = $out =~ /\n/g; $ln++;
my @map;
for my $x (@bind) {
  my ($b, $ty, $rhs) = @$x;
  my $sd = "Definition S_$b :=$ty.\n"; my $n = () = $sd =~ /\n/g;
  push @map, "M $ln " . ($ln + $n - 1) . " statement $b"; $out .= $sd; $ln += $n;
  push @map, "M $ln $ln binding $b"; $out .= "Definition $b : S_$b := $rhs.\n"; $ln++;
}
$out .= "Set Printing Width 1000.\n";
$out .= "Check S_$_->[0].\n" for @bind;
print $sh $out; close $sh;
print "$_\n" for @map;
print "S ", Digest::SHA::sha256_hex($s), " ", Digest::SHA::sha256_hex($m), "\n";
print "E ", scalar(@eqs), "\n";
print "I ", scalar(@inds), "\n";
print "H $_\n" for @heads;
print "T $_\n" for @thmb;
print "P $_\n" for @pinb;
print "N $_\n" for grep { my $x = $_; !grep { $_ eq $x } @heads } @names;
print "G ", scalar(keys %edge), " $nedge ", scalar(@cyc), "\n";
print "A $_->[0] $_->[1]\n" for @alias;
PERL
cv=$(perl $tmpd/checkv.pl Check.v Check.heads Check.defs $tmpd/Stand.v $FILES 2>&1) || { print -r -- "$cv"; print -r -- "FAIL: Check.v's form"; exit 1; }
sl=$(print -r -- "$cv" | sed -n 's/^S //p'); csha=(${=sl})
(( ${#csha} == 2 )) || { print -r -- "$cv" | head -3; print -r -- "FAIL: Check.v's form: no sha256 line"; exit 1; }
cheads=(${(f)"$(print -r -- "$cv" | sed -n 's/^H //p')"})
cnames=(${(f)"$(print -r -- "$cv" | sed -n 's/^N //p')"})
neq=$(print -r -- "$cv" | sed -n 's/^E //p')
[[ $neq == <1-> ]] || { print -r -- "FAIL: Check.v's form: no equation count"; exit 1; }
nind=$(print -r -- "$cv" | sed -n 's/^I //p')
[[ $nind == <1-> ]] || { print -r -- "FAIL: Check.v's form: no eliminator count"; exit 1; }
lv=$tmpd/Loc.v
print -rl -- "From AI0c Require ${FILES[*]}." "Set Printing Width 1000." > $lv
for q in $cheads $cnames; do print -r -- "Locate $q." >> $lv; done
lo=$(cd $tmpd && coqc -q -Q $PSD PS -Q $AID AI0c Loc.v 2>&1) \
  || { print -r -- "$lo" | tail -3; print -r -- "FAIL: Check.v's Locate did not compile"; exit 1; }
lol=(${(f)lo})
(( ${#lol} == ${#cheads} + ${#cnames} )) \
  || { print -r -- "$lo" | grep -vE '^(Constant|Inductive|Constructor) AI0c\.'; print -r -- "FAIL: Locate printed ${#lol} lines for $(( ${#cheads} + ${#cnames} )) names"; exit 1; }
i=0
for q in $cheads $cnames; do
  i=$(( i + 1 )); l=${lol[$i]}; kind=${l%% *}; rest=${${l#* }%% *}
  if (( i <= ${#cheads} )); then okk=(Constant); else okk=(Constant Inductive Constructor); fi
  if [[ $rest != $q || ${okk[(Ie)$kind]} == 0 || ( $l != "$kind $q" && $l != "$kind $q (shorter name to refer to it in current context is "*")" ) ]]; then
    print -r -- "$l"; print -r -- "FAIL: Check.v's $q is not a $okk[*] of that name"; exit 1
  fi
done
# each statement elaborated alone (Stand.v); a failure names the binding at Coq's error line
st=$(cd $tmpd && coqc -q -Q $PSD PS -Q $AID AI0c Stand.v 2>&1); rc=$?
if (( rc != 0 )); then
  eln=$(print -r -- "$st" | sed -n 's/^File "[^"]*Stand\.v", line \([0-9][0-9]*\),.*/\1/p' | head -1)
  who=$(print -r -- "$cv" | awk -v l="$eln" '$1 == "M" && l != "" && $2 <= l+0 && l+0 <= $3 { print $4 " " $5; exit }')
  print -r -- "$st" | grep -v '^Warning' | head -8
  case $who in
    statement\ *) print -r -- "FAIL: Check.v's statement of ${who#* } does not elaborate alone" ;;
    binding\ *) print -r -- "FAIL: Check.v's ${who#* } is not bound by the statement it elaborates to alone" ;;
    *) print -r -- "FAIL: Check.v's statements do not elaborate alone (Stand.v line ${eln:-?})" ;;
  esac
  exit 1
fi
nbind=$(print -r -- "$cv" | grep -c '^M .* binding ')
sorts=$(print -r -- "$st" | awk '/^S_[A-Za-z0-9_'"'"']+$/ { n = substr($0, 3); next }
  n != "" && /^     : / { s = substr($0, 8); print s " " n; n = ""; next } { n = "" }')
nsort=$(print -r -- "$sorts" | grep -c .)
nprop=$(print -r -- "$sorts" | grep -c '^Prop ')
ntype=(${(f)"$(print -r -- "$sorts" | grep -v '^Prop ' | awk '{print $2}')"})
(( nsort == nbind && nbind == ${#cheads} + neq )) \
  || { print -r -- "FAIL: Stand.v: $nsort sorts for $nbind bindings (${#cheads} heads, $neq equations)"; exit 1; }
for x in ${(f)"$(print -r -- "$sorts" | grep -v '^Prop ')"}; do
  [[ ${x%% *} == Type ]] || { print -r -- "FAIL: Stand.v: S_${x#* }'s sort is ${x%% *}, neither Prop nor Type"; exit 1; }
done
print -r -- "Check.v: each of the $nbind statements elaborates alone (Stand.v sha256 $(sha256 $tmpd/Stand.v)): $nprop Props, ${#ntype} Types (${ntype[*]})"
print -r -- "Check.v: sha256 ${csha[1]}; Check.heads: sha256 ${csha[2]}, ${#cheads} heads, exactly Check.v's"
print -r -- "Check.v: ${#cheads} bindings, each head a Constant, $nind of them eliminators; $neq definitional equations; the $(( neq + nind )) names they pin are exactly Check.defs's; ${#cnames} more AI0c names in their statements, each a Constant, Inductive or Constructor"
# version 14 (review 13, R13T-1): the pin graph (checkv.pl's G line: pins, edges, cycles, the
# cycles refused there) and the ALIASES (its A lines), each head classified by Coq itself
# (Constr.Unsafe.kind of the elaborated name, in Check.v's preamble): a constructor or an
# inductive pins its alias, a constant (or anything else) is refused.
gl=(${=${(M)${(f)cv}:#G *}#G }); (( ${#gl} == 3 )) || { print -r -- "FAIL: Check.v's form: no pin graph line"; exit 1; }
(( gl[3] == 0 )) || { print -r -- "FAIL: Check.v's form: ${gl[3]} cycles in the pin graph"; exit 1; }
al=(${(f)"$(print -r -- "$cv" | sed -n 's/^A //p')"}); ak=()
if (( ${#al} )); then
  print -r -- "From Coq Require Import ZArith List Uint63.
From AI0c Require ${FILES[*]}.
Import ListNotations.
From Ltac2 Require Import Ltac2.
Ltac2 kind (c : constr) : string :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constructor _ _ => \"constructor\" | Constr.Unsafe.Ind _ _ => \"inductive\"
  | Constr.Unsafe.Constant _ _ => \"constant\" | _ => \"other\" end." > $tmpd/Alias.v
  for a in $al; do
    print -r -- "Ltac2 Eval Message.print (Message.of_string (String.concat \"\" [\"K \"; kind constr:(@${a#* }); \" $a\"]))." >> $tmpd/Alias.v
  done
  ao=$(cd $tmpd && coqc -q -Q $PSD PS -Q $AID AI0c Alias.v 2>&1) \
    || { print -r -- "$ao" | tail -3; print -r -- "FAIL: Check.v's aliases could not be classified"; exit 1; }
  ak=(${(M)${(f)ao}:#K *})
  (( ${#ak} == ${#al} )) || { print -r -- "$ao" | head -5; print -r -- "FAIL: ${#ak} alias kinds for ${#al} aliases"; exit 1; }
  for x in $ak; do
    xs=(${=x})
    [[ ${xs[2]} == (constructor|inductive) ]] \
      || { print -r -- "FAIL: Check.v's equation ${xs[3]} is an alias: its right side is ${xs[4]}, a ${xs[2]}, applied to its own variables only, so its pin is ${xs[4]}'s (aliases naming each other pin nothing: review 13, R13T-1)"; exit 1; }
  done
fi
print -r -- "Check.v: the pin graph (a pin's statement naming another pin): ${gl[1]} pins, ${gl[2]} edges, no cycle; ${#al} aliases (a right side that is one name applied to the fun's own variables only), each to a constructor or an inductive${ak:+ (${(j:, :)${ak[@]#K }})}"

# 3b. CapErr's bytes as COQ VALUES (version 17; brief §3; review 16, R16T-1 MEDIUM). caps.pl wrote
#    CapsV.v from twin/caps.txt alone (stage 0): one eq_refl Example per cap_ line, one per part
#    definition and one for cap_names in caps.txt's order. Coq must accept every one against the
#    compiled AI0c library; a refusal names the Example and so the caps.txt line. What is compared is
#    the definitions' values as Coq holds them, whatever their source text says or wherever a
#    comment holds a Definition-shaped line.
#    Version 19, part 2 (review 18, R18C-7, R18K-1): the capm Examples with a free tail, context and line,
#    and the capn Examples, one per out line, each of the one fixed form below. Version 19, part 3 (C R19D-1):
#    capm's prefix and new-line character free too, and the one capr Example, the room form on every axis.
nce=$(grep -c '^Example caps_' $tmpd/CapsV.v)
nmx=$(grep -c '^Example capm_cap_[a-z_]*_l[0-9]* : forall (nl : option Z) (pre rest : list Z) (ctx : list (list Z)) (ln : option Z), AI0c\.AI0c\.CapErr (AI0c\.AI0c\.mkErr (pre ++ AI0c\.AI0c\.nl_subst nl \[[0-9; ]*\] ++ rest) ctx ln)\. Proof\. capm\. Qed\.$' $tmpd/CapsV.v)
nrx=$(grep -c '^Example capr_room : forall (nl : option Z) (pre mid : list Z) (ctx : list (list Z)) (ln : option Z), AI0c\.AI0c\.CapErr (AI0c\.AI0c\.mkErr (pre ++ AI0c\.AI0c\.nl_subst nl \[[0-9; ]*\] ++ mid ++ AI0c\.AI0c\.nl_subst nl \[[0-9; ]*\]) ctx ln)\. Proof\. capr\. Qed\.$' $tmpd/CapsV.v)
nnx=$(grep -c '^Example capn_out_l[0-9]* : forall (ctx : list (list Z)) (ln : option Z), ~ AI0c\.AI0c\.CapErr (AI0c\.AI0c\.mkErr \[[0-9; ]*\] ctx ln)\. Proof\. capn\. Qed\.$' $tmpd/CapsV.v)
nex=$(grep -c '^Example ' $tmpd/CapsV.v); nol=$(grep -c '^out l\.' twin/caps.txt)
cvo=$(cd $tmpd && coqc -q -Q $PSD PS -Q $AID AI0c CapsV.v 2>&1); rc=$?
if (( rc != 0 )); then
  eln=$(print -r -- "$cvo" | sed -n 's/^File "[^"]*CapsV\.v", line \([0-9][0-9]*\),.*/\1/p' | head -1)
  who=; [[ -n $eln ]] && who=$(sed -n "${eln}p" $tmpd/CapsV.v | sed -n 's/^Example \([^ ]*\) :.*/\1/p')
  print -r -- "$cvo" | grep -v '^Warning' | head -4
  [[ $who == capm_* ]] && { print -r -- "FAIL: CapErr's body does not read twin/caps.txt's capacity names with any prefix, new-line character, tail, context and line: capm does not prove $who's message line CapErr (at $who)"; exit 1; }
  [[ $who == capr_* ]] && { print -r -- "FAIL: CapErr's body does not read the room form with any prefix, new-line character, middle, context and line: capr does not prove it CapErr (at $who)"; exit 1; }
  [[ $who == capn_* ]] && { print -r -- "FAIL: CapErr's body reads an overflow name twin/caps.txt lists as out: capn does not prove $who's message line not CapErr (at $who)"; exit 1; }
  print -r -- "FAIL: AI0c.v's CapErr bytes are not twin/caps.txt's as Coq values${who:+ (at $who)}"; exit 1
fi
[[ -z $cvo ]] || { print -r -- "$cvo" | head -3; print -r -- "FAIL: CapsV.v printed output"; exit 1; }
(( nce >= 10 )) || { print -r -- "FAIL: CapsV.v holds only $nce Examples"; exit 1; }
ncl=$(grep -c '^Example caps_cap_[a-z_]*_l' $tmpd/CapsV.v)
(( nmx == ncl && nmx >= 7 && nnx == nol && nnx >= 20 && nrx == 1 && nex == nce + nmx + nnx + nrx )) \
  || { print -r -- "FAIL: CapsV.v holds $nmx capm Examples of the fixed form for $ncl cap_ lines, $nnx capn Examples for $nol out lines and $nrx capr Examples ($nex Examples in all)"; exit 1; }
print -r -- "caps: CapErr's byte lists are twin/caps.txt's as Coq values: Coq accepts the $nce eq_refl Examples of CapsV.v (sha256 $(sha256 $tmpd/CapsV.v)), $ncl cap_ lines, $(grep -c '^Example caps_part_' $tmpd/CapsV.v) part definitions and cap_names in caps.txt's order"
print -r -- "caps: CapErr's body reads each of twin/caps.txt's capacity names: Coq accepts, by the one tactic capm (CapsV.v's header; it names no capacity), the $nmx Examples, one per cap_ line, that its message line \"TeX capacity exceeded, sorry [<name>=\" after ANY prefix, under ANY new-line character, followed by ANY bytes, with ANY show_context lines and ANY line, is CapErr; and by the one tactic capr, the room form \"Font <any bytes> not loaded: Not enough room left.\" on the same axes"
print -r -- "caps: CapErr's body reads none of twin/caps.txt's out names: Coq accepts, by the one tactic capn (CapsV.v's header; it names no capacity), the $nnx Examples, one per out line, that its message line \"! TeX capacity exceeded, sorry [<name>=1].\", with any show_context lines and any line, is not CapErr (LIMIT, NOTE section 5: each out name is tied at that tail and prefix only, so a CapErr widened by an out name for another tail meets only proof shapes and Check.v's CapErr_eq pin, the conservative direction)"

# 4a. What the statements mean is pinned, and nothing else is (version 10; review 9,
#    R9F-1, R9F-3, R9C-F1), COMPUTED BY COQ: an Ltac2 search starts from the statement of
#    every Check.v binding that is not a pin (the theorems', the sentinels' and the field
#    bindings', checkv.pl's T lines) and follows every AI0c object it meets: a constant's
#    type and its body (one delta step on that constant alone, so a definition's or
#    fixpoint's real body as Coq holds it, not the text Check.v writes, and with nothing
#    reduced away: Coq's unfold, which version 9's search used, returns the body
#    beta-iota-zeta-normal, which drops a name in a subterm reduction erases, and fails,
#    uncatchably, on an opaque constant [M: ~/.cache/lp-ai0c/v10/scratch/zeta/Z.v, O.v,
#    O3.v]), an inductive's or record's arity and its constructors, and a constructor's
#    type (so a record's fields). It stops at PS and Coq's library, and any other name fails.
#    PS is the fresh directory stage 0 compiled from h2.sha256's three files alone, and since
#    version 15 (review 14, R14T-1 (a)) a PS name is accepted only where its library is
#    PS.Syntax, PS.Values or PS.Interp (each name's library is the longest library Coq's Print
#    Libraries lists, after the statements' libraries are Required, that is a prefix of it), and
#    the PS libraries the search stops in are printed: version 14's comment said "h2/coq (PS,
#    which h2.sha256 pins)", but PS was all of h2/coq and any PS.* name passed, so a pin routed
#    through an unpinned h2/coq library (review 14's PL1, Ext.v) ended ALL OK. Since version 16,
#    part 3 (review 15, R15T-1), every library Coq loads with the statements' libraries must be
#    AI0c's FILES or Check, those three PS libraries, or Coq's own from <coqc -where>/theories
#    (the check after the PS one below). Every AI0c
#    definition or fixpoint it reaches, computational or Prop-valued, the toys' included, but a record's
#    field that is a PLAIN PROJECTION (below), must have its equation in Check.v, and every
#    inductive or record its eliminator binding: so a reached object WITHOUT A PIN fails.
#    Every pin must name an object this search reaches: so a PIN OF AN UNREACHED NAME fails
#    (stage 3 has already failed on a Check.defs line without its pin, and on a pin
#    Check.defs lacks). A second search, from the pins' own statements (the text Check.v
#    writes for each body and eliminator), continues from what the first one saw, and every
#    AI0c object it adds must have a pin too, which then fails as unreached: so the written
#    bodies bring in no object the theorems do not reach. A reached constant without a body
#    (opaque) fails: no equation can pin it.
#    Since version 11 (review 10, R10T-1), what makes a field's pin its record's eliminator:
#    a reached inductive's or constructor's type that holds a let (LetIn) FAILS, since a
#    manifest field or a let binder is a let in the constructor's type, which the
#    eliminator's binding does not pin where it is unused (review10/trust/mfB); and a field
#    (Search is:Field names them) is exempt from needing an equation only when its body, as
#    the one delta step gives it, is a plain projection, `fun <params> r => match r with
#    <ctor> x1 .. xn => xj end` (an xj the branch binds). Then the field's type is the
#    constructor's j-th argument's, which the eliminator's type fixes, and its body is
#    determined by the declaration. A field that is not a plain projection is a definition
#    like any other: it needs its own equation. What this stage cannot see is an object
#    changed TOGETHER with its pin: a LIMIT (NOTE §7), which Check.v's sha256 line above shows.
#    Ltac2 requires bfs's match on a reference to have a VarRef arm. It cannot run: refs
#    collects only Constant, Ind and Constructor nodes (a Var node falls into its last arm),
#    and the roots are constants of compiled libraries, whose terms hold no section variable
#    (a Section's variables are discharged when it closes); were it reached, the search
#    would stop with an error and stage 4a fail at Reach.v's compile. No line of the log
#    reports on section variables (version 10's "the search met a section variable" check
#    could not fire: review 10, R10T-3).
rv=$tmpd/Reach.v
cat > $rv <<'LTAC'
From Ltac2 Require Import Ltac2.
Ltac2 fold_arr (f : constr -> 'a -> 'a) (a : constr array) (acc : 'a) : 'a :=
  Array.fold_left (fun acc x => f x acc) acc a.
Ltac2 rec refs (c : constr) (acc : Std.reference list) : Std.reference list :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constant k _ => Std.ConstRef k :: acc
  | Constr.Unsafe.Ind i _ => Std.IndRef i :: acc
  | Constr.Unsafe.Constructor k _ => Std.ConstructRef k :: acc
  | Constr.Unsafe.App f a => fold_arr refs a (refs f acc)
  | Constr.Unsafe.Prod b t => refs t (refs (Constr.Binder.type b) acc)
  | Constr.Unsafe.Lambda b t => refs t (refs (Constr.Binder.type b) acc)
  | Constr.Unsafe.LetIn b v t => refs t (refs v (refs (Constr.Binder.type b) acc))
  | Constr.Unsafe.Cast x _ t => refs t (refs x acc)
  | Constr.Unsafe.Case _ ret _ scr brs => fold_arr refs brs (refs scr (refs ret acc))
  | Constr.Unsafe.Fix _ _ bs ds => fold_arr refs ds (fold_arr refs (Array.map Constr.Binder.type bs) acc)
  | Constr.Unsafe.CoFix _ bs ds => fold_arr refs ds (fold_arr refs (Array.map Constr.Binder.type bs) acc)
  | Constr.Unsafe.Proj _ x => refs x acc
  | Constr.Unsafe.Evar _ a => fold_arr refs a acc
  | Constr.Unsafe.Array _ a d t => fold_arr refs a (refs d (refs t acc))
  | _ => acc
  end.
Ltac2 ref_eq (r1 : Std.reference) (r2 : Std.reference) : bool :=
  match r1 with
  | Std.ConstRef a => match r2 with Std.ConstRef b => Constant.equal a b | _ => false end
  | Std.IndRef a => match r2 with Std.IndRef b => Ind.equal a b | _ => false end
  | Std.ConstructRef a => match r2 with Std.ConstructRef b => Constructor.equal a b | _ => false end
  | Std.VarRef a => match r2 with Std.VarRef b => Ident.equal a b | _ => false end
  end.
Ltac2 rec mem (r : Std.reference) (l : Std.reference list) : bool :=
  match l with [] => false | x :: t => if ref_eq r x then true else mem r t end.
Ltac2 name (r : Std.reference) : string := String.concat "." (List.map Ident.to_string (Env.path r)).
Ltac2 is_ai0c (r : Std.reference) : bool :=
  match Env.path r with x :: _ => Ident.equal x @AI0c | [] => false end.
(* a constant's body as written, by a delta step on it alone (no beta, iota or zeta, so no
   name in its body is reduced away); an opaque constant is left as it is (None) *)
Ltac2 body (r : Std.reference) : constr option :=
  let t := Env.instantiate r in
  let b := Std.eval_cbv {Std.rBeta := false; Std.rMatch := false; Std.rFix := false;
                         Std.rCofix := false; Std.rZeta := false; Std.rDelta := false;
                         Std.rConst := [r]} t in
  if Constr.equal b t then None else Some b.
Ltac2 say (s : string) : unit := Message.print (Message.of_string s).
(* version 11: does a term hold a let anywhere (LetIn)? *)
Ltac2 rec has_let (c : constr) : bool :=
  let any := Array.fold_left (fun acc x => if acc then true else has_let x) false in
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.LetIn _ _ _ => true
  | Constr.Unsafe.App f a => if has_let f then true else any a
  | Constr.Unsafe.Prod b t => if has_let (Constr.Binder.type b) then true else has_let t
  | Constr.Unsafe.Lambda b t => if has_let (Constr.Binder.type b) then true else has_let t
  | Constr.Unsafe.Cast x _ t => if has_let x then true else has_let t
  | Constr.Unsafe.Case _ ret _ scr brs => if has_let ret then true else if has_let scr then true else any brs
  | Constr.Unsafe.Fix _ _ bs ds => if any (Array.map Constr.Binder.type bs) then true else any ds
  | Constr.Unsafe.CoFix _ bs ds => if any (Array.map Constr.Binder.type bs) then true else any ds
  | Constr.Unsafe.Proj _ x => has_let x
  | Constr.Unsafe.Evar _ a => any a
  | Constr.Unsafe.Array _ a d t => if any a then true else if has_let d then true else has_let t
  | _ => false
  end.
(* version 11: a plain projection, fun <params> r => match r with C x1 .. xn => xj end: the
   scrutinee the last lambda's variable, one branch, and the branch, under its own n
   binders, one of them *)
Ltac2 rec lams (c : constr) (n : int) : constr * int :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Lambda _ t => lams t (Int.add n 1)
  | _ => (c, n)
  end.
Ltac2 plain_proj (b : constr) : bool :=
  let (c, _) := lams b 0 in
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Case _ _ _ scr brs =>
      if Bool.neg (Int.equal (Array.length brs) 1) then false else
      match Constr.Unsafe.kind scr with
      | Constr.Unsafe.Rel k =>
          if Bool.neg (Int.equal k 1) then false else
          let (bb, m) := lams (Array.get brs 0) 0 in
          match Constr.Unsafe.kind bb with
          | Constr.Unsafe.Rel j => Bool.and (Int.le 1 j) (Int.le j m)
          | _ => false
          end
      | _ => false
      end
  | _ => false
  end.
Ltac2 rec bfs (tag : string) (todo : Std.reference list) (seen : Std.reference list) : Std.reference list :=
  match todo with
  | [] => seen
  | r :: rest =>
    if mem r seen then bfs tag rest seen else
    if Bool.neg (is_ai0c r) then (say (String.concat "" [tag; "out "; name r]); bfs tag rest (r :: seen)) else
    let ty := Constr.type (Env.instantiate r) in
    match r with
    | Std.ConstRef _ =>
        match body r with
        | Some b =>
            say (String.concat "" [tag; "def "; name r]);
            (if plain_proj b then say (String.concat "" [tag; "proj "; name r]) else ());
            bfs tag (refs b (refs ty rest)) (r :: seen)
        | None => say (String.concat "" [tag; "opaque "; name r]); bfs tag (refs ty rest) (r :: seen)
        end
    | Std.IndRef i =>
        let d := Ind.data i in
        let n := Ind.nconstructors d in
        let rec cs k acc := if Int.equal k n then acc else
          cs (Int.add k 1) (Std.ConstructRef (Ind.get_constructor d k) :: acc) in
        say (String.concat "" [tag; "ind "; name r]);
        (if has_let ty then say (String.concat "" [tag; "let "; name r]) else ());
        bfs tag (cs 0 (refs ty rest)) (r :: seen)
    | Std.ConstructRef _ =>
        say (String.concat "" [tag; "ctor "; name r]);
        (if has_let ty then say (String.concat "" [tag; "let "; name r]) else ());
        bfs tag (refs ty rest) (r :: seen)
    | Std.VarRef _ => Control.throw (Invalid_argument (Some (Message.of_string "the search met a section variable, which refs never collects")))
    end
  end.
Ltac2 root (p : ident list) : Std.reference :=
  match Env.get p with
  | Some r => r
  | None => Control.throw (Invalid_argument (Some (Message.of_string "a root does not resolve")))
  end.
Ltac2 rec stmts (l : Std.reference list) (acc : Std.reference list) : Std.reference list :=
  match l with [] => acc | r :: t => stmts t (refs (Constr.type (Env.instantiate r)) acc) end.
LTAC
tb=(${(f)"$(print -r -- "$cv" | sed -n 's/^T //p')"})
pb=(${(f)"$(print -r -- "$cv" | sed -n 's/^P //p')"})
(( ${#tb} + ${#pb} == nbind && ${#tb} >= 100 && ${#pb} == neq + nind )) \
  || { print -r -- "FAIL: the search's roots: ${#tb} statements and ${#pb} pins for $nbind bindings ($neq equations, $nind eliminators)"; exit 1; }
{ print -r -- "From AI0c Require ${FILES[*]} Check."
  print -rn -- "Ltac2 rootsT () := ["; sep=""
  for b in $tb; do print -rn -- "${sep}root [@AI0c; @Check; @$b]"; sep="; "; done; print -r -- "]."
  print -rn -- "Ltac2 rootsP () := ["; sep=""
  for b in $pb; do print -rn -- "${sep}root [@AI0c; @Check; @$b]"; sep="; "; done; print -r -- "]."
  print -r -- 'Ltac2 Eval say (String.concat " " ["ROOTS"; Message.to_string (Message.of_int (List.length (rootsT ()))); Message.to_string (Message.of_int (List.length (rootsP ())))]).'
  print -r -- 'Ltac2 Eval let s := bfs "A " (stmts (rootsT ()) []) [] in (say "A END"; let _ := bfs "B " (stmts (rootsP ()) []) s in say "B END").'
  for f in $FILES; do print -r -- "Search is:Field inside AI0c.$f."; done } >> $rv
ro=$(cd $tmpd && coqc -q -Q $PSD PS -Q $AID AI0c Reach.v 2>&1) \
  || { print -r -- "$ro" | grep -v '^Warning' | tail -5; print -r -- "FAIL: the reachability search did not compile"; exit 1; }
[[ $(print -r -- "$ro" | grep '^ROOTS ') == "ROOTS ${#tb} ${#pb}" ]] && print -r -- "$ro" | grep -qx 'A END' && print -r -- "$ro" | grep -qx 'B END' \
  || { print -r -- "$ro" | grep -vE '^(A|B) ' | head -5; print -r -- "FAIL: the reachability search did not run to its end over ${#tb} + ${#pb} roots"; exit 1; }
rsel() { print -r -- "$ro" | sed -n "s/^$1 //p" | sort -u; }   # $1 = "A def", "B ind", ...
opq=$(rsel '[AB] opaque')
[[ -z $opq ]] || { print -r -- "$opq"; print -r -- "FAIL: the statements reach an opaque AI0c constant (no equation can pin it)"; exit 1; }
# version 11 (review 10, R10T-1): a let in a reached inductive's or constructor's type
lets=$(rsel '[AB] let')
[[ -z $lets ]] || { print -r -- "$lets"; print -r -- "FAIL: a reached inductive's or constructor's type holds a let (a manifest field or a let binder), which its eliminator's binding does not pin"; exit 1; }
outs=(${(f)"$(rsel '[AB] out')"})
bad=(${outs:#(PS|Coq).*})
(( ${#bad} == 0 )) || { print -rl -- $bad; print -r -- "FAIL: the statements reach a name outside AI0c, PS and Coq's library"; exit 1; }
# version 15 (review 14, R14T-1 (a)): each reached PS name's library, the longest PS library Coq
# loads with the statements' libraries that is a prefix of it, must be PS.Syntax, PS.Values or
# PS.Interp, h2.sha256's three; the libraries are printed
print -r -- "From AI0c Require ${FILES[*]} Check.
Print Libraries." > $tmpd/PSLib.v
pl=$(cd $tmpd && coqc -q -Q $PSD PS -Q $AID AI0c PSLib.v 2>&1) || { print -r -- "$pl" | tail -3; print -r -- "FAIL: Print Libraries after the statements' libraries"; exit 1; }
[[ ${${(f)pl}[1]} == "Loaded library files: " ]] || { print -r -- "$pl" | head -2; print -r -- "FAIL: Print Libraries' output"; exit 1; }
psl=(${(M)${(f)"$(print -r -- "$pl" | tail -n +2 | sed -n 's/^  \([^ ]*\)$/\1/p')"}:#PS.*})
psout=(${(M)outs:#PS.*}); pslib=(); psbad=()
for q in $psout; do
  lib=; for l in $psl; do [[ $q == $l.* && ${#l} -gt ${#lib} ]] && lib=$l; done
  if [[ $lib == PS.(Syntax|Values|Interp) ]]; then pslib+=($lib); else psbad+=("$q (library ${lib:-none})"); fi
done
if (( ${#psbad} )); then
  print -rl -- $psbad
  print -r -- "FAIL: the statements reach a PS name whose library is not PS.Syntax, PS.Values or PS.Interp (h2.sha256's three files)"; exit 1
fi
(( ${#psout} >= 1 )) || { print -r -- "FAIL: the search stops at no PS name"; exit 1; }
pslu=(${(ou)pslib}); psls=(${(o)psl})
print -r -- "reach: the search stops at ${#psout} PS names, in the PS libraries ${(j:, :)pslu}; Coq loads ${#psls} PS libraries, ${(j:, :)psls}"
# Version 16, part 3 (brief §7; review 15, R15T-1): EVERY LIBRARY Coq loads with the statements'
#    libraries (PSLib.v's Print Libraries above) must be AI0c's FILES or Check, h2.sha256's three
#    under PS (PS.Syntax, PS.Values, PS.Interp), or a Coq.* library whose file, by Locate Library in
#    that same context, is a .vo under <coqc -where>/theories; and each of the eleven must be among
#    them. Stage 1's belts, decl.pl and the option scan read SRCS alone, so a library outside them
#    in the AI0c namespace (review 15's T3b: ai0c/Ext.v, compiled beforehand and Required by
#    Sentinels.v, carrying a Global option and a #[global] Hint into Check.v unseen) or in PS (stage
#    0's fresh directory already holds only the three) is refused here. The list and its count are
#    printed.
allf=(${(f)"$(print -r -- "$pl" | tail -n +2)"})
alll=(${(f)"$(print -r -- "$pl" | tail -n +2 | sed -n 's/^  \([^ ]*\)$/\1/p')"})
(( ${#alll} == ${#allf} && ${#alll} >= 1 )) || { print -r -- "FAIL: Print Libraries listed ${#alll} libraries in ${#allf} lines"; exit 1; }
libok=(${FILES/#/AI0c.} AI0c.Check PS.Syntax PS.Values PS.Interp)
libbad=(); libcoq=()
for l in $alll; do
  if (( ${libok[(Ie)$l]} )); then :
  elif [[ $l == Coq.* ]]; then libcoq+=($l)
  else libbad+=($l); fi
done
if (( ${#libbad} )); then
  print -rl -- $libbad
  print -r -- "FAIL: Coq loads a library with the statements' libraries that is not AI0c's FILES or Check, PS.Syntax, PS.Values, PS.Interp or one of Coq's"; exit 1
fi
for l in $libok; do (( ${alll[(Ie)$l]} )) || { print -r -- "FAIL: $l is not among the libraries Coq loads with the statements'"; exit 1; }; done
(( ${#libcoq} >= 1 )) || { print -r -- "FAIL: Coq loads none of its own libraries with the statements'"; exit 1; }
# Version 18 (review 17, R17T-1): Locate Library names, in the same context, the file each AI0c and PS
# library is loaded from too, which must be the fresh directory's <f>.vo and the fresh PS directory's
# (symlinks resolved on both sides: $tmpd may sit under one)
libq=($libcoq ${AUD/#/AI0c.} PS.Syntax PS.Values PS.Interp)
{ print -r -- "From AI0c Require ${FILES[*]} Check."; for l in $libq; do print -r -- "Locate Library $l."; done } > $tmpd/LibAll.v
la=$(cd $tmpd && coqc -q -Q $PSD PS -Q $AID AI0c LibAll.v 2>&1) || { print -r -- "$la" | tail -3; print -r -- "FAIL: Locate Library after the statements' libraries"; exit 1; }
export LIBCOQ=${(F)libq}
lvo=(${(f)"$(print -r -- "$la" | perl -0ne 'my @l = split /\n/, $ENV{LIBCOQ};
  my $i = 0; while (/\G\s*(\S+)\s+has\s+been\s+loaded\s+from\s+file\s+(\S+)/gc) {
    $1 eq $l[$i] or do { print "unexpected: $1 for $l[$i]\n"; exit }; print "$2\n"; $i++ }
  /\G\s*\z/gc or print "unexpected: ", substr($_, pos($_) // 0, 70), "\n"; print "n $i\n"')"})
[[ ${lvo[-1]} == "n ${#libq}" && -z ${(M)lvo:#unexpected: *} ]] || { print -rl -- ${(M)lvo:#unexpected: *} | head -3; print -r -- "FAIL: Locate Library named ${lvo[-1]#n } files for ${#libq} libraries (${#libcoq} of Coq's, ${#AUD} AI0c's, 3 PS's)"; exit 1; }
for v in ${lvo[1,${#libcoq}]}; do [[ $v == $cw/theories/*.vo && -f $v ]] || { print -r -- "FAIL: a Coq library is loaded with the statements' from $v, not a .vo under $cw/theories"; exit 1; }; done
i=${#libcoq}
for l in ${libq[$(( ${#libcoq} + 1 )),-1]}; do
  i=$(( i + 1 )); v=${lvo[$i]}
  if [[ $l == AI0c.* ]]; then want=${AID:A}/${l#AI0c.}.vo; wd="fresh directory"; else want=${PSD:A}/${l#PS.}.vo; wd="fresh PS directory"; fi
  [[ -f $v && ${v:A} == "$want" ]] || { print -r -- "FAIL: $l is loaded from $v, not from the $wd's ${want:t}"; exit 1; }
done
libown=(${alll:*libok})
print -r -- "libraries: Coq loads ${#alll} libraries with the statements' libraries, ${#libown} of them AI0c's and PS's (${(j:, :)libown}) and ${#libcoq} Coq's, each from a .vo under coqc -where's theories; no other; by Locate Library each of the ${#AUD} AI0c libraries is the fresh directory's .vo and each of the 3 PS libraries the fresh PS directory's"
print -r -- "libraries: Coq's ${#libcoq}: ${(j: :)libcoq}"
fld=(${(f)"$(print -r -- "$ro" | grep -E '^[A-Za-z0-9_]+\.[^ :]+:( |$)' | sed 's/:.*//' | sed 's/^/AI0c./' | sort -u)"})
# a field is exempt from an equation only if Search lists it AND its body is a plain projection
prj=(${(f)"$(rsel '[AB] proj')"}); pfld=(${fld:*prj})
adef=(${(f)"$(rsel 'A def')"}); aind=(${(f)"$(rsel 'A ind')"}); actor=(${(f)"$(rsel 'A ctor')"})
bdef=(${(f)"$(rsel 'B def')"}); bind=(${(f)"$(rsel 'B ind')"})
anp=(${${adef:*fld}:|pfld}); bnp=(${${bdef:*fld}:|pfld})   # reached fields that are not plain projections
afld=(${adef:*pfld}); adef=(${adef:|pfld}); bfld=(${bdef:*pfld}); bdef=(${bdef:|pfld})
(( ${#adef} >= 100 && ${#aind} >= 20 && ${#afld} >= 20 && ${#fld} >= 50 && ${#outs} >= 20 )) \
  || { print -r -- "FAIL: the search reached ${#adef} definitions, ${#aind} inductives, ${#afld} fields (of ${#fld}) and ${#outs} outside names"; exit 1; }
for q in $anp $bnp; do print -r -- "reach: the field $q is not a plain projection: it needs its own equation"; done
cdefs=(${(f)"$(<Check.defs)"})
reached=($adef $aind)
allr=($reached $bdef $bind)
unpinned=(${allr:|cdefs})
if (( ${#unpinned} )); then
  for q in $unpinned; do print -r -- "reached, no pin in Check.v: $q"; done
  print -r -- "FAIL: an AI0c definition, inductive or record the statements reach has no equation or eliminator binding in Check.v"; exit 1
fi
unreached=(${cdefs:|reached})
if (( ${#unreached} )); then
  for q in $unreached; do print -r -- "pinned, not reached: $q"; done
  print -r -- "FAIL: Check.v pins a name the statements do not reach"; exit 1
fi
print -r -- "reach: from Check.v's ${#tb} statements but its pins, Coq's search reaches ${#adef} AI0c definitions and fixpoints, ${#aind} inductives and records (${#actor} constructors, ${#afld} of the ${#fld} record fields, each a plain projection; no let in their types), none opaque, and stops at ${#outs} names of PS and Coq's library; the ${#reached} definitions, inductives and records are exactly Check.defs's ${#cdefs} pins (each definition its equation, each inductive and record its eliminator binding, which pins its plain-projection fields); from the ${#pb} pins' own statements it reaches $(( ${#bdef} + ${#bind} + ${#bfld} )) AI0c objects more"
print -r -- "reach: LIMIT (NOTE section 7): an object changed TOGETHER with its pin passes this stage; Check.v's sha256 line above shows it"

# 4b. Coq's standard library (version 11; review 10, R10T-2). The search above stops at the
#    Coq.* names the statements reach, whose definitions are therefore TRUSTED (NOTE §5),
#    and coqc loads them from `coqc -where`, which the header pins to the opam switch with
#    COQLIB, COQCORELIB and COQPATH unset. Each reached Coq.* name's library is the longest
#    prefix of it that is a .vo file under <coqc -where>/theories (a name with none fails);
#    a file that Requires those libraries and nothing else lists, by Coq's Print Libraries,
#    every library they load, Coq's prelude included, and Coq's Locate Library names the file
#    each is loaded from, which must be under <coqc -where>/theories. One sha256 is printed
#    over the sorted lines `<path> <sha256>` (paths relative to coqc -where) of those .vo
#    files and of the three .v files stage 4's whitelist of primitives is read from. It is
#    compared with nothing (the .vo bytes are an installation's): a changed library file
#    shows only in that line, a LIMIT (NOTE §7).
TH=$cw/theories
cq=(${(M)outs:#Coq.*})
(( ${#cq} >= 20 )) || { print -r -- "FAIL: the search stops at only ${#cq} of Coq's names"; exit 1; }
libs=()
for q in $cq; do
  p=${${q#Coq.}//.//}; lib=
  while [[ $p == */* ]]; do p=${p%/*}; [[ -f $TH/$p.vo ]] && { lib=$p; break; }; done
  [[ -n $lib ]] || { print -r -- "FAIL: the reached $q is in no library under $TH"; exit 1; }
  libs+=(Coq.${lib//\//.})
done
libs=(${(ou)libs})
{ print -r -- "Require ${libs[*]}."; print -r -- "Print Libraries." } > $tmpd/Lib.v
lb=$(cd $tmpd && coqc -q Lib.v 2>&1) || { print -r -- "$lb" | tail -3; print -r -- "FAIL: the reached libraries do not load"; exit 1; }
[[ ${${(f)lb}[1]} == "Loaded library files: " ]] || { print -r -- "$lb" | head -2; print -r -- "FAIL: Print Libraries' output (the reached libraries of Coq's)"; exit 1; }
loaded=(${(f)"$(print -r -- "$lb" | tail -n +2 | sed -n 's/^  \([^ ]*\)$/\1/p')"})
(( ${#loaded} == ${#${(f)lb}} - 1 && ${#loaded} >= ${#libs} )) || { print -r -- "FAIL: Print Libraries listed ${#loaded} libraries in $(( ${#${(f)lb}} - 1 )) lines"; exit 1; }
for l in $libs; do (( ${loaded[(Ie)$l]} )) || { print -r -- "FAIL: $l is not among the libraries Coq loaded"; exit 1; }; done
{ print -r -- "Require ${loaded[*]}."; for l in $loaded; do print -r -- "Locate Library $l."; done } > $tmpd/Lib.v
lb=$(cd $tmpd && coqc -q Lib.v 2>&1) || { print -r -- "$lb" | tail -3; print -r -- "FAIL: Locate Library"; exit 1; }
export LOADED=${(F)loaded}
# each answer is `<lib> has been loaded from file <path>`, however Coq breaks its lines; the
# libraries in the order asked, and nothing else in the output
vos=(${(f)"$(print -r -- "$lb" | perl -0ne 'my @l = split /\n/, $ENV{LOADED};
  my $i = 0; while (/\G\s*(\S+)\s+has\s+been\s+loaded\s+from\s+file\s+(\S+)/gc) {
    $1 eq $l[$i] or do { print "unexpected: $1 for $l[$i]\n"; exit }; print "$2\n"; $i++ }
  /\G\s*\z/gc or print "unexpected: ", substr($_, pos($_) // 0, 70), "\n"; print "n $i\n"')"})
[[ ${vos[-1]} == "n ${#loaded}" && -z ${(M)vos:#unexpected: *} ]] || { print -rl -- ${(M)vos:#unexpected: *} | head -3; print -r -- "FAIL: Locate Library named ${vos[-1]#n } files for ${#loaded} libraries"; exit 1; }
vos=(${vos[1,-2]})
for v in $vos; do [[ $v == $TH/*.vo && -f $v ]] || { print -r -- "FAIL: a library is loaded from $v, not a .vo under $TH"; exit 1; }; done
pv=($TH/Numbers/Cyclic/Int63/PrimInt63.v $TH/Floats/PrimFloat.v $TH/Array/PArray.v)
stdl=$(for v in $vos $pv; do print -r -- "${v#$cw/} $(sha256 $v)"; done | LC_ALL=C sort)
print -r -- "stdlib: the search stops at ${#cq} of Coq's names, from ${#libs} libraries, which load ${#loaded}; sha256 $(print -r -- "$stdl" | sha256 -) over the sorted (path, sha256) of their ${#vos} .vo files and the ${#pv} .v files the primitive whitelist is read from, paths relative to coqc -where"
print -r -- "stdlib: LIMIT (NOTE section 7): nothing compares this sha256; a changed library file shows only in it"

# 4c. Every pinned eliminator is the scheme Coq generates (version 13, part 3; review 12,
#    R12T-1). Check.v pins an inductive or record <I> by its eliminator's binding
#    <File>_<I>_ind, whose type must say what <I> is: the belts refuse a hand-written
#    <I>_ind, and this stage checks it MECHANICALLY. The inductives the eliminator bindings
#    pin must be exactly those stage 4a reached (so none is pinned by an equation instead,
#    and no `_ind` binding pins a definition); then a file generated here runs, for each,
#      Scheme <S>_d := Induction for <I> Sort Prop.   Scheme <S>_m := Minimality for <I> Sort Prop.
#    (the command fails where <I> is not an inductive), and an Ltac2 check requires the
#    type of <I>_ind to be Constr.equal (syntactically equal, as Coq's kernel holds them) to
#    the type of the scheme Coq generates for <I> by default: Minimality (non-dependent)
#    where <I>'s sort is Prop, Induction (dependent) otherwise. A record declared
#    CoInductive with a hand-written Obligations_ind of version 11's type (review 12's pob)
#    fails here (and at the coinductive belt): its type omits the added field, the scheme's
#    does not.
elimi=(${(o)${${(M)cheads:#*_ind}%_ind}}); aindo=(${(o)aind})
if [[ ${(j: :)elimi} != ${(j: :)aindo} ]]; then
  for x in ${elimi:|aindo}; do print -r -- "an eliminator binding pins $x, which stage 4a did not reach as an inductive"; done
  for x in ${aindo:|elimi}; do print -r -- "the reached inductive $x has no eliminator binding (${x##*.}_ind)"; done
  print -r -- "FAIL: the eliminator bindings' inductives (${#elimi}) are not the ${#aind} inductives and records the statements reach"; exit 1
fi
sv=$tmpd/Scheme.v
{ print -r -- "From AI0c Require ${FILES[*]}."
  print -r -- "From Ltac2 Require Import Ltac2."
  print -r -- 'Ltac2 say (s : string) : unit := Message.print (Message.of_string s).'
  print -r -- 'Ltac2 rec concl (c : constr) : constr := match Constr.Unsafe.kind c with Constr.Unsafe.Prod _ t => concl t | _ => c end.'
  print -r -- 'Ltac2 chk (n : string) (i : constr) (e : constr) (d : constr) (m : constr) : unit :='
  print -r -- '  let isprop := Constr.equal (concl (Constr.type i)) constr:(Prop) in'
  print -r -- '  let want := if isprop then m else d in'
  print -r -- '  say (String.concat " " ["SCHEME"; n; if isprop then "Prop" else "Type";'
  print -r -- '    if Constr.equal (Constr.type e) (Constr.type want) then "ok" else "differs"]).'
  k=0
  for q in $aind; do
    k=$(( k + 1 ))
    print -r -- "Scheme S${k}_d := Induction for $q Sort Prop."
    print -r -- "Scheme S${k}_m := Minimality for $q Sort Prop."
    print -r -- "Ltac2 Eval chk \"$q\" '@$q '@${q}_ind '@S${k}_d '@S${k}_m."
  done } > $sv
so=$(cd $tmpd && coqc -q -Q $PSD PS -Q $AID AI0c Scheme.v 2>&1); rc=$?
if (( rc != 0 )); then
  eln=$(print -r -- "$so" | sed -n 's/^File "[^"]*Scheme\.v", line \([0-9][0-9]*\),.*/\1/p' | head -1)
  print -r -- "$so" | grep -v '^Warning' | head -6
  who=; [[ -n $eln ]] && who=$(sed -n "${eln}p" $sv | sed -n 's/^Scheme [^ ]* := [A-Za-z]* for \([^ ]*\) Sort Prop\.$/\1/p; s/^Ltac2 Eval chk "\([^"]*\)".*/\1/p')
  print -r -- "FAIL: the eliminators' scheme check did not compile${who:+ (at $who)}"; exit 1
fi
sch=(${(f)"$(print -r -- "$so" | grep '^SCHEME ')"})
sok=(${(M)sch:#SCHEME * ok})
if (( ${#sch} != ${#aind} || ${#sok} != ${#aind} )); then
  print -rl -- ${sch:#SCHEME * ok}
  print -r -- "FAIL: an eliminator binding's <I>_ind is not the scheme Coq generates for <I> (${#sok} of ${#aind} equal)"; exit 1
fi
print -r -- "schemes: each of the ${#aind} inductives and records the statements reach is pinned by its eliminator binding, and its <I>_ind's type is Constr.equal to the scheme Coq generates for it ($(print -rl -- $sch | grep -c ' Prop ok') Prop: Minimality; $(print -rl -- $sch | grep -c ' Type ok') Type: Induction)"

# 4. Print Assumptions of EVERY constant Coq lists in each module, Check.v's bindings
#    included, and of every name Check.v mentions, by its FULLY QUALIFIED name, with Coq's
#    search blacklist emptied first, so neither a shadowing name, a non-ASCII or local one,
#    nor a Private_/_subproof one escapes (review 5, A5-1). The modules are Required, not
#    Imported, so Search prints each entry as <File>.<name>; an entry under a nested module
#    (<File>.<M>.<name>) fails, it is never truncated to a namesake (review 6, A6-4). Every
#    assumption used must be, by About's "Expands to", one of the names Coq's three
#    primitive files declare with `Primitive`: the whitelist is read from the installed
#    files, so an Axiom of PArray (array_ext, ...) fails (A5-3).
#    Since version 12 (review 11, R11T-1): Check's Search entries must be exactly the
#    bindings checkv.pl parsed at stage 3, both ways, and a constant that is only one of
#    them is named.
# version 17 (brief §3's sweep): the three files are read on decl.pl's comment-blanked copies, and
# Module, End and Primitive are matched anywhere as tokens (version 16 read the raw text, a line
# anchored at column 0, so a comment line "Primitive <axiom> ..." whitelisted that axiom)
mkdir -p $tmpd/prim/Numbers/Cyclic/Int63 $tmpd/prim/Floats $tmpd/prim/Array $tmpd/primb/Numbers/Cyclic/Int63 $tmpd/primb/Floats $tmpd/primb/Array || exit 1
for spec in Numbers/Cyclic/Int63/PrimInt63 Floats/PrimFloat Array/PArray; do cp $TH/$spec.v $tmpd/prim/$spec.v || exit 1; done
( cd $tmpd/prim && perl $tmpd/decl.pl $tmpd/primb Numbers/Cyclic/Int63/PrimInt63.v Floats/PrimFloat.v Array/PArray.v >/dev/null ); rc=$?
(( rc == 0 || rc == 1 )) || { print -r -- "FAIL: the primitive files could not be blanked (rc $rc)"; exit 1; }
wl=$(for spec in Numbers/Cyclic/Int63/PrimInt63:Coq.Numbers.Cyclic.Int63.PrimInt63 \
                 Floats/PrimFloat:Coq.Floats.PrimFloat Array/PArray:Coq.Array.PArray; do
  perl -e 'my ($f, $base) = @ARGV; open my $h, "<", $f or exit 2; local $/; my $t = <$h>; close $h; my @m;
    while ($t =~ /(?<![A-Za-z0-9_\x27.])(?:Module\s+(?:(?:Import|Export)\s+)?([A-Za-z0-9_\x27]+)\s*\.|End\s+([A-Za-z0-9_\x27]+)\s*\.|Primitive\s+([A-Za-z0-9_\x27]+))/g) {
      if (defined $1) { push @m, $1 } elsif (defined $2) { @m && $m[-1] eq $2 or exit 3; pop @m } else { print join(".", $base, @m, $3), "\n" } }
    @m and exit 3' -- $tmpd/primb/${spec%%:*}.v ${spec#*:} || print -r -- "BAD $spec"
done | sort -u)
[[ $wl != *BAD* ]] || { print -r -- "FAIL: the primitive files' Module and End do not nest"; exit 1; }
nwl=$(print -r -- "$wl" | grep -c .)
(( nwl >= 50 )) || { print -r -- "FAIL: the primitive whitelist has $nwl names"; exit 1; }
# version 18 (R17T-1): the audit is compiled under $tmpd, loading AI0c from the fresh directory (version 17
# compiled it here, with -Q . AI0c, so it read this directory's .vo files)
mkdir $tmpd/aud || exit 1
audit=$tmpd/aud/_audit.v
names=()
for f in $AUD; do
  { print -r -- "From AI0c Require ${AUD[*]}."
    print -r -- 'Remove Search Blacklist "Private_" "_subproof" "_subterm".'
    print -r -- "Print Table Search Blacklist."
    print -r -- "Search _ inside AI0c.$f." } > $audit
  so=$(cd $tmpd/aud && coqc -q -Q $PSD PS -Q $AID AI0c _audit.v 2>&1) || { print -r -- "$so" | tail -3; print -r -- "FAIL: Search $f"; exit 1; }
  bl=$(print -r -- "$so" | head -1)
  [[ $bl == "Current search blacklist :  is empty." ]] || { print -r -- "$bl"; print -r -- "FAIL: the search blacklist is not empty"; exit 1; }
  entries=$(print -r -- "$so" | tail -n +2 | grep -v '^ ' | grep -v '^$')
  nent=$(print -r -- "$entries" | grep -c .)
  ok=$(print -r -- "$entries" | grep -cE "^$f\.[^.: ]+:( |\$)")
  if (( nent != ok || nent == 0 )); then
    print -r -- "$entries" | grep -vE "^$f\.[^.: ]+:( |\$)" | head -5
    print -r -- "FAIL: $f: $nent Search entries, $ok of the form $f.<name> (a nested module's name is refused)"; exit 1
  fi
  for e in ${(f)entries}; do names+=("AI0c.${e%%:*}"); done
  if [[ $f == Check ]]; then
    # version 12 (review 11, R11T-1): the Check library's constants are exactly the bindings
    # checkv.pl parsed (stage 3's T and P lines), so nothing compiles into Check that the
    # form check, Stand.v and the manifests did not see
    cc=(${(o)${(f)"$(print -r -- "$entries" | sed 's/:.*//; s/^Check\.//')"}})
    cp=(${(o)tb} ${pb}); cp=(${(o)cp})
    if [[ ${(j: :)cc} != ${(j: :)cp} ]]; then
      for x in ${cc:|cp}; do print -r -- "compiled into Check, not parsed by checkv.pl: Check.$x"; done
      for x in ${cp:|cc}; do print -r -- "parsed by checkv.pl, not compiled into Check: Check.$x"; done
      print -r -- "FAIL: the Check library's ${#cc} constants are not the ${#cp} bindings checkv.pl parsed"; exit 1
    fi
    ncheck=${#cc}
  fi
done
(( ${ncheck:-0} == nbind )) || { print -r -- "FAIL: the Check library's constants were not compared with checkv.pl's bindings"; exit 1; }
print -r -- "audit: the Check library's $ncheck constants are exactly the bindings checkv.pl parsed"
nsearch=${#names}
names+=($cheads $cnames)
n=${#names}
print -rl -- "From AI0c Require Import ${AUD[*]}." "Set Printing Width 1000." > $audit
for name in $names; do print -r -- "Print Assumptions $name." >> $audit; done
out=$(cd $tmpd/aud && coqc -q -Q $PSD PS -Q $AID AI0c _audit.v 2>&1) || { print -r -- "$out" | tail -5; print -r -- "FAIL: audit did not compile"; exit 1; }
blocks=$(print -r -- "$out" | grep -cE '^(Closed under the global context|Axioms:)$')
closed=$(print -r -- "$out" | grep -c '^Closed under the global context$')
heads=$(print -r -- "$out" | grep -v '^ ' | grep -vE '^(Closed under the global context|Axioms:)$')
odd=$(print -r -- "$heads" | grep -vE "^[^ ]+( : .*| :)?$" | grep .)
if [[ -n $odd ]]; then print -r -- "$odd"; print -r -- "FAIL: unexpected Print Assumptions output"; exit 1; fi
used=$(print -r -- "$heads" | sed 's/ :.*//' | grep . | sort -u)
nused=$(print -r -- "$used" | grep -c .)
print -rl -- "From AI0c Require Import ${AUD[*]}." "Set Printing Width 1000." > $audit
for a in ${(f)used}; do print -r -- "About $a." >> $audit; done
loc=$(cd $tmpd/aud && coqc -q -Q $PSD PS -Q $AID AI0c _audit.v 2>&1)
res=$(print -r -- "$loc" | grep '^Expands to: ' | sed 's/^Expands to: //')
nres=$(print -r -- "$res" | grep -c .)
badloc=$(print -r -- "$res" | while read -r kind q; do
  [[ $kind == Constant ]] && print -r -- "$wl" | grep -qxF -- "$q" || print -r -- "$kind $q"; done)
if [[ -n $badloc ]]; then print -r -- "$badloc"; print -r -- "FAIL: an assumption that is not one of Coq's primitives"; exit 1; fi
(( nres == nused )) || { print -r -- "FAIL: $nused assumptions, $nres resolved"; exit 1; }
(( blocks == n && nsearch >= 300 )) || { print -r -- "FAIL: audit covered $blocks of $n names"; exit 1; }
print -r -- "audit: $nsearch constants in the ${#AUD} libraries and Check.v's $(( n - nsearch )) names, $blocks blocks, $closed closed; $nused assumptions used, all among the $nwl Primitive declarations"

# 5. The protocol tests discriminate: three wrong LoopRels proved wrong, eight wrong
#    retries refused by the loop table, each at the table's own check.
mutants/mutants.sh $PSD $tmpd/decl.pl $tmpd/pins.txt || { print -r -- "FAIL: mutants"; exit 1; }

# 6. Version 18 (review 17, R17T-1): what this run read and compiled is still what it hashed. The build
#    wrote no file into this directory and removed none (every compile, coqchk and the audit ran under
#    $tmpd), and every source, and every fresh copy, still has the sha256 the log printed at the start:
#    so no command run here (a compile that wrote a file by an absolute or relative name included)
#    changed what a stage read after it was hashed.
here1=(**/*(DN^/))
if [[ "${(j:/:)here1}" != "${(j:/:)here0}" ]]; then
  for x in ${here1:|here0}; do pname $x; print -r -- "written here during the build: $REPLY"; done
  for x in ${here0:|here1}; do pname $x; print -r -- "removed from here during the build: $REPLY"; done
  print -r -- "FAIL: the build changed which files this directory holds"; exit 1
fi
# version 19: and every manifest entry, computed again from the same files, is unchanged (the PS directory's copies
# of h2/coq's three and NOTE.md included: mode, blob id and sha256); version 19, part 3: by bytesok, as before stage 1
bytesok "during the build"
print -r -- "ok the build wrote no file in this directory; the ${#SRCLIST} sources still have the sha256 printed above, the fresh directory's ${#csrc} copies too, and every one of the manifest's ${#mfe} entries its mode, blob id and sha256 (digest $mdig)"
# version 22 (rule 1): THE END RE-CHECK. Every name resolves to the file printed at the start, every pinned file is the file
# printed at the start (zstat record and sha256), and every PATH directory has the start's listing: a program that replaced
# or deleted itself while the build ran, or a file added to a PATH directory, is refused here (review 21's selfdel)
pinchk "at the end"
print -r -- "pin: at the end every name resolves to the file printed at the start (a fresh search of the start's PATH, whence -p and zsh's table), every one of the ${#pinf} pinned files has its start's zstat record and sha256, every one of the ${#pdl} directories on their paths its start's device and inode and no change time moved together with its parent's (K37), every directory of the start's PATH its start's listing (sha256 $snaps) and no csdp (by lookup and by listing), and PATH is still the one empty directory"
if (( ${#exc} )); then print -r -- "ALL OK EXCEPT ${(j:; :)exc}"; else print -r -- "ALL OK"; fi
} 2>&1 | {
  # THE FILTER (version 25, rule 1: the derivation at the group's start): the top-level zsh, one line at a time, one line late
  vn=0; vbad=0; vheld=
  while IFS= read -r vl || [[ -n $vl ]]; do
    vo=${vl//\\x/\\x5cx}; vr=
    while [[ $vo == *[^\ -~]* ]]; do
      vp=${vo%%[^\ -~]*}; vc=${vo[${#vp}+1]}
      vh=$(print -rn -- $vc | /sbin/sha256 -q 2>/dev/null)
      vv=${BYTE[$vh]:-}
      if [[ -n $vv ]]; then vr+="$vp\\x${HEX[vv/16+1]}${HEX[vv%16+1]}"; else vr+="$vp(a byte the table does not name)"; (( vbad += 1 )); fi
      vo=${vo[${#vp}+2,-1]}
    done
    vr+=$vo
    [[ $vr == *[^\ -~]* ]] && { vr="(a line the filter could not render to printable ASCII: not printed)"; (( vbad += 1 )); }
    if (( vn )); then
      if [[ $vheld == "ALL OK" || $vheld == "ALL OK EXCEPT "* ]]; then print -r -- "not the build's verdict (a line before its last): $vheld"; else print -r -- $vheld; fi
    fi
    vheld=$vr; (( vn += 1 )); vl=
  done
}
# version 23 (rule 1): the group's status, and the filter's (pipestatus: the integers zsh sets for the pipeline just run, read in
# this one fixed form); version 25 (rule 1): the verdict printed only when the build exits 0, every other line before it
bps=("${pipestatus[@]}")
vok=0; [[ $vheld == "ALL OK" || $vheld == "ALL OK EXCEPT "* ]] && vok=1
if (( ${#bps} == 2 && bps[1] == 0 && bps[2] == 0 && vbad == 0 && vok == 1 )); then print -r -- $vheld; exit 0; fi
if (( vok == 1 )); then print -r -- "not the build's verdict (withheld: the build fails below): $vheld"; elif (( vn > 0 )); then print -r -- $vheld; fi
(( vbad == 0 )) || print -r -- "FAIL: the filter met $vbad bytes or lines it could not render to printable ASCII (each named in its line above): the log is not checked printable ASCII (version 25, rule 1)"
(( ${#bps} == 2 && bps[2] == 0 )) || print -r -- "FAIL: the filter exited ${bps[2]:-?}: the lines above may be incomplete (version 25, rule 1)"
(( ${#bps} == 2 && bps[1] != 0 )) || (( vok == 1 )) || print -r -- "FAIL: the build's group exited ${bps[1]:-?} and its last line is not its verdict: a line was written after the verdict, or none was printed (version 25, rule 1)"
(( ${#bps} == 2 && bps[1] != 0 )) && exit ${bps[1]}
exit 1
