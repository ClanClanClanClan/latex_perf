#!/bin/zsh -f
# Do the protocol-loop tests discriminate? Every refusal below must be the RIGHT failure:
# a compile error at the expected place with the expected message, never just "it did not
# compile" (review 5, A5-5).
#
# LoopRel (review 3, F4: two wrong LoopRels passed all of version 3's tests). Each mutant
# changes one rule of LoopRel in a scratch copy of AI0c.v. For each, Refute<M>.v must PROVE
# loop_rel_agrees_stmt false under the mutant, and must fail INSIDE its proof against the
# real AI0c.v. m1 must also be caught by one of AI0c.v's relational tests (an Example
# *_rel).
#   m1: lr_confirm keeps the first rc-0 pass's verdict, not the confirming pass's
#   m2: lr_fail_last fires at any pass, not only the 3rd
#   m3: lr_retry allows a 4th pass
# retry itself (review 4, A3; review 5, R5C-4, A5-2). Each mutant must leave AI0c.v
# well-typed once its own tests are removed, and LoopTable.v's table, generated from
# _oracle.py's run_to_fixpoint, must refuse it at loop_table_ok with eq_refl's
# unification error; the number of table rows it gets wrong is printed.
#   j1: the loop stops on "a PDF was written", not on rc 0
#   j2: no confirming pass when the first rc 0 is on the 3rd pass
#   j3: the cause beside a failing confirming pass is the first rc-0 pass's
#   j4: the loop stops only on a pass that compiles (rc 0 and a PDF)
#   j5: a confirming pass that does not compile goes back into the loop
#   j6: the confirming pass's PDF is and-ed with the first rc-0 pass's
#   j7: on the budget's last pass, an rc 0 without a PDF is final
#   j8: an Outside confirming pass loses its reason (KOutside WNoSummary); LoopTable.v's
#       toy says WUndecided past the sequence and its EOut rows expect it (review 6, A6-5)
# Version 12 (review 11, R11F-1): retry has a second branch, for a PEndedRc pass, and every
# confirming-pass match a PEndedRc case; each mutant changes the PEnded branch, which is the
# one the oracle's table exercises (j2's pattern holds the new case), and RefuteM1-3 give
# loop_rel_agrees_stmt's new premise (every pass's triple stated) for their toys.
# Version 13 (review 12, R12K-1): retry is loop_dec's decision, which reads every END of a pass
# (over_alts: the one end of a PEnded or PEndedRc pass, each alternative of a PEndedAlt set);
# each mutant changes the exact end's branch (AExact), which is the one the oracle's table
# exercises, and j8 the confirming pass's Outside reason there (over_alts handles Outside for
# every pass, so j8 rewrites that pass's result to Outside WNoSummary); RefuteM1-3 give
# loop_rel_agrees_stmt's premise, now StatesTriple, for their toys.
# Version 15 (review 14, R14T-1): PS is the directory build.sh passes as $1, its fresh copy of
# h2.sha256's three files compiled alone (build.sh stage 0), never h2/coq itself.
# Version 17 (review 16, R16T-1's sweep; R16T-3): build.sh passes its decl.pl as $2, and every test
# below that reads Coq source reads decl.pl's comment-blanked text, matched anywhere: whether a
# mutation changed the CODE (version 16 compared the raw files, so a mutation that hit a comment
# copy of its pattern "applied"), which Example or Theorem holds a refusal's line (version 16 took
# the last `^Example|^Theorem` line, raw), whether a test was left after the removal (`^Example`,
# raw) and where RefuteM*.v's proof begins (its first `^Proof.` line, raw, so a comment line
# "Proof." early in the file made a refusal in the statement count as one inside the proof). The
# mutations and the test removals themselves are raw edits, checked so afterwards. Every coqc call
# passes -q (no rc file; build.sh's header).
# Version 18 (review 17, R17C-3; R17T-1): build.sh's token check reads this file too (cq's coqc must
# pass -q first). Every compile here is of a copy in a fresh directory under $tmp, loading AI0c from
# that directory alone; and wherever a later step loads the compiled AI0c.v (a Refute*.v, LoopTable.v),
# cqv requires that the compile wrote ./AI0c.vo, newer than a stamp taken just before it (a Cd, or any
# command moving coqc's output, fails there instead of at the later step's Require).
# Version 20 (brief §3.1): build.sh runs this file by its first line, which starts zsh with -f, so zsh reads no
# startup file before it (version 19's `#!/bin/zsh` ran ~/.zshenv here, which could define a function coqc); a
# zsh that read its startup files is refused where it left rcs set (a belt: a startup file that ran can unset it;
# version 20, fix part, the design check's R20D-4); the environment is build.sh's (env -i).
# Version 21 (brief §0.1; review 20, R20T-1 MEDIUM): every lookup path's elements absolute, as build.sh requires (a
# belt: build.sh runs this file with its own PATH, refused there if one element is not absolute): PATH, fpath and
# module_path before any program PATH finds runs, and cdpath emptied; every coqc call names its directories by
# absolute paths (-Q $PSD PS -Q $PWD AI0c; version 20 passed -Q . AI0c), and coqc's working directory, which coqc puts
# on its load path too, is always a directory made under mktemp -d's
# Version 22 (brief §0 rule 1; review 21, R21T-1 MEDIUM): PRINT BEFORE RUN, RUN WHAT WAS PRINTED. build.sh resolves, prints
# and pins every program it and this file run before the first one runs (its pin lines), and passes its table as $3 (one line
# "<name> <resolved file>" per name). Before this file runs any program, each of its nine names (cp cut grep mkdir mktemp perl
# rm sed coqc: its literal command words that are no builtin or function, and rm, which its EXIT trap runs; VERSION 24, RULE 2,
# review 23's R23C-2 = R23T-1 and the evidence's O1: versions 22 and 23 said so while four lines ran head, a tenth word that no
# line here hashed and that version 23's empty PATH could not find, "command not found" wherever a mutant's output was to be
# shown; those lines use sed -n '1,Np' now, and build.sh's token check compares THIS file's command words with THIS file's list,
# the literal words of the `for w in` loop below, which is what the hash line pins) must be in that
# table and (version 22; not since version 23, below) a fresh search of PATH's elements here must find a file that resolves to the pinned one; zsh's command table is
# then pinned to those files (hash), so every program here runs by build.sh's printed file, and build.sh's end re-check
# refuses a pinned file or a PATH directory changed while this file ran. This file no longer prepends the switch's bin/ to
# PATH (version 21 did, a second PATH assignment): build.sh's PATH holds it first. zsh's here-document files are under its
# mktemp -d directory (TMPPREFIX), though this file writes none.
# Version 23 (brief §0 rules 1 and 2; review 22's verification, VCSDP-1 LOW): build.sh runs this file with PATH ONE EMPTY DIRECTORY,
# /private/var/empty (rule 2: a failed exec, or a child's lookup by name, finds no program), so this file no longer searches PATH
# for its nine names: each runs by the file build.sh's table ($3) names, which must be an absolute path to a regular executable
# file, printable ASCII (rule 1), and PATH here must be that one empty directory (a belt: this file is build code, run by build.sh
# alone). Its lines reach the log through build.sh's escape filter (rule 1; version 25: build.sh's filter, run by build.sh's own
# zsh, which renders and checks every line; every line here is written by print -r --, which writes its arguments verbatim, K35).
[[ -o rcs ]] && { print -r -- "FAIL: zsh read its startup files before mutants.sh's first line: run it from build.sh"; exit 1; }
# version 23 (rule 3, READS-BY-NAME; review 22's verification, R22V-1 LOW): zsh sets $_ to the last argument of the last command, an
# external program's literal $ among them, and arithmetic reads _ by name wherever a value names it (u=_; (( z = u ))): unset, _
# loses its special meaning and stays unset [M: ~/.cache/lp-ai0c/v23/build/exp/zsh/t3.zsh], before the first program runs
unset _
# version 24 (rule 2; review 23's verification, R23VT-3 LOW): the process state inherited besides the environment (build.sh's
# header has the list): the file-creation mask set, standard input /dev/null, every descriptor above 2 closed. Belts here:
# build.sh, which alone runs this file, has set each, and its trusted line prints the limits, the signals and the nice value
umask 022
exec < /dev/null
for e in /dev/fd/*(N); do fd=${e:t}; [[ $fd == <3-> ]] && { exec {fd}>&- } 2>/dev/null; done
# version 23 (rule 3): each lookup path named literally (no (P), which the token check refuses)
for e in "${path[@]}" "${fpath[@]}" "${module_path[@]}"; do [[ $e == /* ]] || { print -r -- "FAIL: mutants.sh: an element of PATH, fpath or module_path is not an absolute path: every element of a lookup path must begin with /"; exit 1; }; done
cdpath=()
set -u
here=${0:a:h}
PSD=${1:-}
DECL=${2:-}
PINS=${3:-}
[[ -n $PSD && $PSD == /* && -f $PSD/Syntax.vo && -f $PSD/Values.vo && -f $PSD/Interp.vo ]] \
  || { print -r -- "FAIL: mutants.sh takes the PS directory build.sh compiled (an absolute path holding Syntax.vo, Values.vo and Interp.vo)"; exit 1; }
[[ -n $DECL && $DECL == /* && -f $DECL ]] \
  || { print -r -- "FAIL: mutants.sh takes build.sh's decl.pl as its second argument (an absolute path)"; exit 1; }
[[ -n $PINS && $PINS == /* && -f $PINS ]] \
  || { print -r -- "FAIL: mutants.sh takes build.sh's table of pinned programs as its third argument (an absolute path)"; exit 1; }
cd $here/..
[[ $HOME == /* ]] || { print -r -- "FAIL: mutants.sh: HOME is not an absolute path"; exit 1; }
typeset -A pin
for l in ${(f)"$(<$PINS)"}; do pin[${l%% *}]=${l#* }; done
[[ ${(j: :)path} == /private/var/empty ]] \
  || { print -r -- "FAIL: mutants.sh: PATH is not build.sh's one empty directory /private/var/empty (version 23, rule 2: run it from build.sh)"; exit 1; }
mh=()
for w in "coqc" cp cut grep mkdir mktemp perl rm sed; do
  r=${pin[$w]:-}
  [[ $r == /* && $r != *[^\ -~]* && -f $r && -x $r ]] \
    || { print -r -- "FAIL: mutants.sh: build.sh's table names no absolute, printable-ASCII path to an executable file for $w"; exit 1; }
  mh+=("$w=$r")
done
hash -- "${mh[@]}"
tmp=$(mktemp -d) || exit 1
trap 'rm -rf $tmp' EXIT
[[ $tmp == /* && -d $tmp && ! -L $tmp ]] || { print -r -- "FAIL: mutants.sh: mktemp -d's directory $tmp is not an absolute path to a directory (not a link)"; exit 1; }
TMPPREFIX=$tmp/zsh
print -r -- "ok mutants.sh: its ${#mh} programs are build.sh's pinned files, run by those files (zsh's table), with PATH build.sh's one empty directory"
fail=0
cq() { coqc -q -Q $PSD PS -Q $PWD AI0c "$@"; }
cqv() {  # version 18 (R17T-1): compile ./AI0c.v and require that this compile wrote ./AI0c.vo
  : > $tmp/before || return 1
  cq AI0c.v || return 1
  [[ -f AI0c.vo && ! -L AI0c.vo ]] \
    && perl -MTime::HiRes=stat -e 'my @a = stat $ARGV[0] or exit 2; my @b = stat $ARGV[1] or exit 2; exit($a[9] > $b[9] ? 0 : 1)' -- AI0c.vo $tmp/before \
    || { print -r -- "FAIL: AI0c.v compiled in ${PWD:t}, but this compile wrote no ./AI0c.vo"; return 1; }
}
errline() { print -r -- "$1" | grep -m1 -oE 'line [0-9]+' | grep -oE '[0-9]+'; }
blank() {  # $1 = a .v file; prints the path of its comment-blanked text (decl.pl's), or fails
  local d=${1:h} f=${1:t} rc
  mkdir -p $d/.blank || return 1
  ( cd $d && perl $DECL $d/.blank $f >/dev/null ); rc=$?
  (( rc == 0 || rc == 1 )) && [[ -f $d/.blank/$f ]] || return 1
  print -r -- $d/.blank/$f
}
example_at() {  # the Example (or Theorem) whose text contains line $2 of file $1, on its blanked text
  local b; b=$(blank $1) || return 1
  perl -e 'my ($f, $n) = @ARGV; open my $h, "<", $f or exit 2; local $/; my $t = <$h>; close $h; my $last = "";
    while ($t =~ /(?<![A-Za-z0-9_\x27.])(?:Example|Theorem)\s+([A-Za-z0-9_]+)/g) {
      my ($nm, $at) = ($1, $-[0]); my $ln = 1 + (() = substr($t, 0, $at) =~ /\n/g); last if $ln > $n; $last = $nm }
    print $last' -- $b $2
}
same_code() {  # $1, $2 = .v files: their blanked texts, every run of white space one space, are the same
  local a b; a=$(blank $1) && b=$(blank $2) || return 2
  perl -e 'my @t = map { open my $h, "<", $_ or exit 2; local $/; my $x = <$h>; close $h; $x =~ s/\s+/ /g; $x } @ARGV;
    exit($t[0] eq $t[1] ? 0 : 1)' -- $a $b
}
mutate() {  # $1 = mutant, $2 = directory
  case $1 in
    m1) perl -0pi -e 's/LoopRel P k s \(verdict_of rc2 pdf2\) err2\./LoopRel P k s (verdict_of 0 pdf) err./' $2/AI0c.v ;;
    m2) perl -0pi -e 's/rc <> 0 -> S k = max_passes ->/rc <> 0 -> (S k <= max_passes)%nat ->/' $2/AI0c.v ;;
    m3) perl -0pi -e 's/rc <> 0 -> \(S k < max_passes\)%nat ->/rc <> 0 -> (S k <= max_passes)%nat ->/' $2/AI0c.v ;;
  esac
}
for m in m1 m2 m3; do
  M=${(U)m}
  d=$tmp/$m; mkdir -p $d; cp AI0c.v mutants/Refute$M.v $d/
  mutate $m $d
  mkdir -p $d/.orig && cp AI0c.v $d/.orig/AI0c.v
  if same_code $d/.orig/AI0c.v $d/AI0c.v; then print -r -- "FAIL $m: the mutation did not apply (the comment-blanked text is unchanged up to white space)"; fail=1; continue; fi
  if [[ $m == m1 ]]; then
    if out=$(cd $d && cq AI0c.v 2>&1); then
      print -r -- "FAIL m1: AI0c.v's own tests did not catch it"; fail=1
    else
      ex=$(example_at $d/AI0c.v $(errline "$out"))
      if [[ $ex == *_rel ]]; then print -r -- "ok m1: AI0c.v's relational test $ex refuses it"
      else print -r -- "$out" | sed -n '1,3p'; print -r -- "FAIL m1: refused outside a relational test ($ex)"; fail=1; fi
    fi
  fi
  # the refutation needs the mutant's definitions, not its (now failing) relational tests
  perl -0pi -e 's/\nExample [a-z0-9_]+_rel\b.*?\nQed\.\n/\n/gs' $d/AI0c.v
  if ( cd $d && cqv >/dev/null 2>&1 && cq Refute$M.v >/dev/null 2>&1 ); then
    print -r -- "ok $m: Refute$M.v proves loop_rel_agrees_stmt false under it"
  else
    print -r -- "FAIL $m: Refute$M.v does not compile against the mutant"; fail=1
  fi
done
jmutate() {  # $1 = mutant, $2 = directory
  case $1 in
    j1) perl -0pi -e 's/        if rc =\? 0 then\n          over_alts \(pass f\x27\)/        if pdf then\n          over_alts (pass f\x27)/' $2/AI0c.v ;;
    j2) perl -0pi -e 's/(        if rc =\? 0 then\n)(          over_alts \(pass f\x27\) \(fun al2 =>\n            match al2 with\n            \| AExact rc2 pdf2 err2 _ => DDecided \(verdict_of rc2 pdf2\) err2\n            \| ARc _ _ => DOutside WUngraded\n            end\)\n)/$1          match left\x27 with\n          | O => DDecided (verdict_of rc pdf) err\n          | S _ =>\n$2          end\n/' $2/AI0c.v ;;
    j3) perl -0pi -e 's/AExact rc2 pdf2 err2 _ => DDecided \(verdict_of rc2 pdf2\) err2/AExact rc2 pdf2 err2 _ => DDecided (verdict_of rc2 pdf2) err/' $2/AI0c.v ;;
    j4) perl -0pi -e 's/        if rc =\? 0 then\n          over_alts \(pass f\x27\)/        if (rc =? 0) && pdf then\n          over_alts (pass f\x27)/' $2/AI0c.v ;;
    j5) perl -0pi -e 's/\| AExact rc2 pdf2 err2 _ => DDecided \(verdict_of rc2 pdf2\) err2/| AExact rc2 pdf2 err2 f2 => if (rc2 =? 0) && pdf2 then DDecided (verdict_of rc2 pdf2) err2 else match left\x27 with O => DDecided (verdict_of rc2 pdf2) err2 | S _ => loop_dec pass left\x27 f2 end/' $2/AI0c.v ;;
    j6) perl -0pi -e 's/AExact rc2 pdf2 err2 _ => DDecided \(verdict_of rc2 pdf2\) err2/AExact rc2 pdf2 err2 _ => DDecided (verdict_of rc2 (pdf && pdf2)) err2/' $2/AI0c.v ;;
    j7) perl -0pi -e 's/        if rc =\? 0 then\n          over_alts \(pass f\x27\)/        if (rc =? 0) && (pdf || negb (Nat.eqb left\x27 O)) then\n          over_alts (pass f\x27)/' $2/AI0c.v ;;
    j8) perl -0pi -e 's/(        if rc =\? 0 then\n          )over_alts \(pass f\x27\) \(fun al2 =>/$1over_alts (match pass f\x27 with POutside _ => POutside WNoSummary | r2 => r2 end) (fun al2 =>/' $2/AI0c.v ;;
  esac
}
tabline=$(grep -n '^Example loop_table_ok ' LoopTable.v | cut -d: -f1)
[[ -n $tabline ]] || { print -r -- "FAIL: LoopTable.v has no loop_table_ok"; exit 1; }
for m in j1 j2 j3 j4 j5 j6 j7 j8; do
  d=$tmp/$m; mkdir -p $d; cp AI0c.v LoopTable.v $d/
  jmutate $m $d
  mkdir -p $d/.orig && cp AI0c.v $d/.orig/AI0c.v
  if same_code $d/.orig/AI0c.v $d/AI0c.v; then print -r -- "FAIL $m: the mutation did not apply (the comment-blanked text is unchanged up to white space)"; fail=1; continue; fi
  # the mutant must be well-typed: AI0c.v without its own tests compiles
  perl -0pi -e 's/\nExample [A-Za-z0-9_]+\b[^.]*?:= eq_refl\.\n/\n/gs; s/\nExample [a-z0-9_]+_rel\b.*?\nQed\.\n/\n/gs' $d/AI0c.v
  bl=$(blank $d/AI0c.v) || { print -r -- "FAIL $m: the mutant could not be blanked"; fail=1; continue; }
  if perl -0ne 'exit(/(?<![A-Za-z0-9_\x27.])Example(?![A-Za-z0-9_\x27])/ ? 0 : 1)' $bl; then print -r -- "FAIL $m: a test was not removed"; fail=1; continue; fi
  if ! out=$(cd $d && cqv 2>&1); then
    print -r -- "$out" | sed -n '1,3p'; print -r -- "FAIL $m: the mutant is not well-typed"; fail=1; continue
  fi
  if out=$(cd $d && cq LoopTable.v 2>&1); then
    print -r -- "FAIL $m: the loop table did not catch it"; fail=1; continue
  fi
  ln=$(errline "$out")
  if [[ $ln != $tabline || $out != *'The term "eq_refl" has type'* || \
        $out != *'(cannot unify "table_failures" and "[]")'* ]]; then
    print -r -- "$out" | sed -n '1,4p'; print -r -- "FAIL $m: LoopTable.v failed for another reason"; fail=1; continue
  fi
  { sed -n "1,$((tabline - 1))p" $d/LoopTable.v
    print -r -- "Eval vm_compute in List.length table_failures." } > $d/Count.v
  cnt=$(cd $d && cq Count.v 2>&1 | grep -oE '= [0-9]+%nat' | grep -oE '[0-9]+')
  print -r -- "ok $m: the loop table refuses it at loop_table_ok (${cnt:-?} of 340 rows wrong)"
  [[ -n $cnt && $cnt -gt 0 ]] || { print -r -- "FAIL $m: could not count the rows it gets wrong"; fail=1; }
done
r=$tmp/real; mkdir -p $r; cp AI0c.v mutants/Refute*.v $r/
( cd $r && cqv >/dev/null 2>&1 ) || { print -r -- "FAIL: real AI0c.v (or its compile wrote no ./AI0c.vo)"; exit 1; }
for M in M1 M2 M3; do
  if out=$(cd $r && cq Refute$M.v 2>&1); then
    print -r -- "FAIL: Refute$M.v compiles against the REAL AI0c.v"; fail=1
  else
    ln=$(errline "$out"); rb=$(blank $r/Refute$M.v) || { print -r -- "FAIL: Refute$M.v could not be blanked"; fail=1; continue; }
    pf=$(perl -e 'open my $h, "<", $ARGV[0] or exit 2; local $/; my $t = <$h>; close $h;
      print 1 + (() = substr($t, 0, $-[0]) =~ /\n/g) if $t =~ /(?<![A-Za-z0-9_\x27.])Proof\s*\./' -- $rb)
    if [[ -n $ln && -n $pf ]] && (( ln > pf )) && [[ $out != *"Syntax error"* && $out != *"was not found"* && $out != *"Cannot find"* ]]; then
      print -r -- "ok: Refute$M.v fails inside its proof against the real AI0c.v (line $ln)"
    else
      print -r -- "$out" | sed -n '1,3p'; print -r -- "FAIL: Refute$M.v fails for another reason"; fail=1
    fi
  fi
done
exit $fail
