#!/bin/zsh
# Build AI-0c part 1 with the spike's pinned Coq (8.18.0, opam switch l0-testing) against
# h2/coq's Syntax.v, Values.v and Interp.v, then audit it. No generated program (Prog*.v)
# is needed: the statements take the program as a parameter.
#   AI0c.v    the statements and the protocol tests
#   Proofs.v  §10's theorems proved from the Obligations; the loop agreement
#   Holes.v   the scoping's holes, stated (what version 3 could not)
#   Toy.v     every Obligation, DesignRequirement and the Treatment hold together
#   Check.v   the types, for a reader
set -u
cd ${0:a:h}
export PATH=$HOME/.opam/l0-testing/bin:$PATH
H2=../../h2/coq
coqc --version | head -1
for f in Syntax Values Interp; do
  ( cd $H2 && coqc -Q . PS $f.v ) || { echo "FAIL $f.v"; exit 1; }
  echo "ok $H2/$f.v"
done
FILES=(AI0c Proofs Holes Toy)
for f in $FILES Check; do
  coqc -Q $H2 PS -Q . AI0c $f.v >/dev/null || { echo "FAIL $f.v"; exit 1; }
  echo "ok $f.v"
done

# 1. No assumption command, comments included. Section variables (Variable, Hypothesis)
#    become premises when their Section closes; AI0c.v uses no Hypothesis at all.
#    grep's exit status is checked: 0 = a match (fail), 1 = none (ok), anything else fails.
SRCS=(${^FILES}.v Check.v mutants/*.v)
for g in "Admitted|admit|Admit|Axiom|Axioms|Parameter|Parameters|Conjecture:${SRCS[*]}" \
         "Hypothesis|Hypotheses|Context:AI0c.v"; do
  words=${g%%:*}; files=(${=g#*:})
  grep -nE "(^|[^A-Za-z_])($words)([^A-Za-z_]|\$)" $files; rc=$?
  if (( rc == 0 )); then echo "FAIL: an assumption is declared ($words)"; exit 1; fi
  if (( rc != 1 )); then echo "FAIL: the assumption grep could not run (rc $rc)"; exit 1; fi
done
echo "assumption grep: ${#SRCS} files, no match"

# 2. Print Assumptions of EVERY declared constant: only Coq's primitive modules may appear
#    (Values.v uses PArray and primitive integers and floats). Fails closed on anything
#    else, including "assumed positive" or "unsafe" headers.
audit=_audit.v
print "From AI0c Require Import ${FILES[*]}." > $audit
n=0
for f in $FILES; do
  for name in $(perl -0777 -ne 's/\(\*.*?\*\)//gs; while (/^\s*(?:Local\s+)?(?:Definition|Fixpoint|Example|Lemma|Theorem|Corollary|Fact|Remark|Proposition|Inductive|Record)\s+([A-Za-z_][A-Za-z0-9_\x27]*)/mg) { print "$1\n" } while (/^with\s+([A-Za-z_][A-Za-z0-9_\x27]*)/mg) { print "$1\n" }' $f.v); do
    print "Print Assumptions AI0c.$f.$name." >> $audit; n=$((n+1))
  done
done
out=$(coqc -Q $H2 PS -Q . AI0c $audit 2>&1) || { print -r -- "$out" | tail -5; echo "FAIL: audit did not compile"; exit 1; }
rm -f _audit.*
blocks=$(print -r -- "$out" | grep -cE '^(Closed under the global context|Axioms:)$')
closed=$(print -r -- "$out" | grep -c '^Closed under the global context$')
bad=$(print -r -- "$out" | grep -vE '^( |Closed under the global context$|Axioms:$|(PrimInt63|PrimFloat|PArray)\.[A-Za-z0-9_]+( :.*)?$)')
echo "audit: $n constants, $blocks Print Assumptions blocks, $closed closed, the rest primitives only"
if [[ -n $bad ]]; then print -r -- "$bad"; echo "FAIL: a non-primitive assumption"; exit 1; fi
if (( blocks != n || n < 100 )); then echo "FAIL: audit covered $blocks of $n constants"; exit 1; fi

# 3. The protocol tests discriminate: three wrong LoopRels are refused.
mutants/mutants.sh || { echo "FAIL: mutants"; exit 1; }
echo "ALL OK"
