#!/bin/zsh
# Build AI-0c part 1 with the spike's pinned Coq (8.18.0, opam switch l0-testing) against
# h2/coq's Syntax.v, Values.v and Interp.v, then audit it. No generated program (Prog*.v)
# is needed: the statements take the program as a parameter.
#   AI0c.v    the statements and the protocol tests
#   Proofs.v  §10's theorems proved from the Obligations; the loop agreement; treatments
#   Holes.v   the scoping's holes, stated, in LaTeX's measured order
#   Toy.v     every Obligation, DesignRequirement and the Treatment hold together
#   Check.v   the types, for a reader
set -u
cd ${0:a:h}
export PATH=$HOME/.opam/l0-testing/bin:$PATH
H2=../../h2/coq
ver=$(coqc --version | head -1); echo $ver
[[ $ver == *"version 8.18.0"* ]] || { echo "FAIL: Coq 8.18.0 required"; exit 1; }
for f in Syntax Values Interp; do
  ( cd $H2 && coqc -Q . PS $f.v ) || { echo "FAIL $f.v"; exit 1; }
  echo "ok $H2/$f.v"
done
FILES=(AI0c Proofs Holes Toy)
for f in $FILES Check; do
  coqc -Q $H2 PS -Q . AI0c $f.v >/dev/null || { echo "FAIL $f.v"; exit 1; }
  echo "ok $f.v"
done

# 1. A belt: no assumption or checker-weakening command in any file, comments included.
#    Section variables (Variable, Hypothesis) become premises when their Section closes;
#    AI0c.v uses no Hypothesis or Context at all. grep's exit status is checked: 0 = a
#    match (fail), 1 = none (ok), anything else fails. Stages 2 and 3 are the guard.
SRCS=(${^FILES}.v Check.v mutants/*.v)
for g in "Admitted|admit|Admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures|Module|Unset|bypass_check:${SRCS[*]}" \
         "Hypothesis|Hypotheses|Context:AI0c.v"; do
  words=${g%%:*}; files=(${=g#*:})
  grep -nE "(^|[^A-Za-z_])($words)([^A-Za-z_]|\$)" $files; rc=$?
  if (( rc == 0 )); then echo "FAIL: a forbidden command ($words)"; exit 1; fi
  if (( rc != 1 )); then echo "FAIL: the grep could not run (rc $rc)"; exit 1; fi
done
echo "grep: ${#SRCS} files, no assumption or checker-weakening command"

# 2. coqchk, Coq's independent kernel checker, re-checks every library and lists every
#    axiom they rest on, FULLY QUALIFIED: none may be declared outside Coq's own standard
#    library (no module name can disguise one), and nothing may rely on type-in-type,
#    unsafe fixpoints or assumed positivity (review 4, A1).
chk=$(coqchk -silent -o -Q $H2 PS -Q . AI0c AI0c.AI0c AI0c.Proofs AI0c.Holes AI0c.Toy 2>&1) \
  || { print -r -- "$chk" | tail -5; echo "FAIL: coqchk"; exit 1; }
axl=$(print -r -- "$chk" | awk '/^\* Axioms:/{on=1; next} /^\* /{on=0} on && NF' | sed 's/^ *//')
foreign=$(print -r -- "$axl" | grep -v '^Coq\.')
nax=$(print -r -- "$axl" | grep -c .)
for need in "Set is predicative" "type-in-type: <none>" "unsafe (co)fixpoints: <none>" \
            "positivity is assumed: <none>"; do
  [[ $chk == *"$need"* ]] || { echo "FAIL: coqchk does not report \"$need\""; exit 1; }
done
if [[ -n $foreign ]]; then print -r -- "$foreign"; echo "FAIL: an axiom outside Coq's library"; exit 1; fi
echo "coqchk: libraries re-checked; $nax axioms in their closure, all in Coq's standard library"

# 3. Print Assumptions of EVERY constant Coq lists in the four modules (Search ... inside,
#    so no declaration form escapes; review 4, A2). Every assumption they use must
#    resolve, by Locate, to one of Coq's three primitive modules (Values.v uses PArray
#    and primitive integers and floats); anything else, or any other header, fails.
audit=_audit.v
print "From AI0c Require Import ${FILES[*]}." > $audit
for f in $FILES; do print "Search _ inside AI0c.$f." >> $audit; done
names=$(coqc -Q $H2 PS -Q . AI0c $audit 2>&1 | grep -oE "^[A-Za-z_][A-Za-z0-9_']*:( |$)" | sed 's/:.*//' | sort -u)
print "From AI0c Require Import ${FILES[*]}." > $audit
n=0
for name in ${(f)names}; do print "Print Assumptions $name." >> $audit; n=$((n+1)); done
out=$(coqc -Q $H2 PS -Q . AI0c $audit 2>&1) || { print -r -- "$out" | tail -5; echo "FAIL: audit did not compile"; exit 1; }
blocks=$(print -r -- "$out" | grep -cE '^(Closed under the global context|Axioms:)$')
closed=$(print -r -- "$out" | grep -c '^Closed under the global context$')
odd=$(print -r -- "$out" | grep -vE "^( |Closed under the global context$|Axioms:$|[A-Za-z_][A-Za-z0-9_.']*( :.*)?$)")
if [[ -n $odd ]]; then print -r -- "$odd"; echo "FAIL: unexpected Print Assumptions output"; exit 1; fi
used=$(print -r -- "$out" | grep -E "^[A-Za-z_][A-Za-z0-9_.']*( :.*)?$" | grep -v '^Closed under' | sed 's/ :.*//' | sort -u)
print "From AI0c Require Import ${FILES[*]}." > $audit
for a in ${(f)used}; do print "Locate $a." >> $audit; done
loc=$(coqc -Q $H2 PS -Q . AI0c $audit 2>&1)
rm -f _audit.* ._audit.aux
res=$(print -r -- "$loc" | grep -E '^(Constant|Inductive|Constructor|Notation|Ltac|Module)')
badloc=$(print -r -- "$res" | grep -vE '^(Constant|Inductive) Coq\.(Numbers\.Cyclic\.Int63\.PrimInt63|Floats\.PrimFloat|Array\.PArray)\.')
nused=$(print -r -- "$used" | grep -c .); nres=$(print -r -- "$res" | grep -c .)
if [[ -n $badloc ]]; then print -r -- "$badloc"; echo "FAIL: an assumption outside the primitive modules"; exit 1; fi
if (( nres < nused )); then echo "FAIL: $nused assumptions, $nres resolved"; exit 1; fi
if (( blocks != n || n < 300 )); then echo "FAIL: audit covered $blocks of $n constants"; exit 1; fi
echo "audit: $n constants, $blocks blocks, $closed closed; $nused assumptions used, all in PrimInt63, PrimFloat, PArray"

# 4. The protocol tests discriminate: three wrong LoopRels and three wrong retries refused.
mutants/mutants.sh || { echo "FAIL: mutants"; exit 1; }
echo "ALL OK"
