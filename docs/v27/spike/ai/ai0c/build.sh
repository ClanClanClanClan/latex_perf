#!/bin/zsh
# Typecheck AI-0c's statements with the spike's pinned Coq (8.18.0, opam switch
# l0-testing), against h2/coq's Syntax.v, Values.v and Interp.v. No generated program
# (Prog*.v) is needed: the statements take the program as a parameter.
set -u
cd ${0:a:h}
export PATH=$HOME/.opam/l0-testing/bin:$PATH
H2=../../h2/coq
coqc --version
for f in Syntax Values Interp; do
  ( cd $H2 && coqc -Q . PS $f.v ) || { echo "FAIL $f.v"; exit 1; }
  echo "ok $H2/$f.v"
done
coqc -Q $H2 PS -Q . AI0c AI0c.v || { echo "FAIL AI0c.v"; exit 1; }
echo "ok AI0c.v"
coqc -Q $H2 PS -Q . AI0c Check.v || { echo "FAIL Check.v"; exit 1; }
echo "ok Check.v"
# No proof is admitted, no axiom or parameter is declared, nothing is assumed in a section.
if grep -nE '(^|[^A-Za-z_])(Admitted|admit|Axiom|Axioms|Parameter|Parameters|Hypothesis|Hypotheses|Conjecture)([^A-Za-z_]|$)' AI0c.v; then
  echo "FAIL: an assumption is declared"; exit 1
fi
n=$(grep -c '_stmt' AI0c.v); echo "statement mentions: $n"
echo "ALL OK"
