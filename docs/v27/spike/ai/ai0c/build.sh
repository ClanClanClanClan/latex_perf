#!/bin/zsh
# Build AI-0c part 1 with the spike's pinned Coq (8.18.0, opam switch l0-testing) against
# h2/coq's Syntax.v, Values.v and Interp.v, then audit it. No generated program (Prog*.v)
# is needed: the statements take the program as a parameter.
#   AI0c.v       the statements and the named protocol tests
#   Proofs.v     §10's theorems proved from the Obligations; the loop agreement; treatments
#   Holes.v      the scoping's holes, stated, in LaTeX's measured order
#   Toy.v        every Obligation, DesignRequirement and the Treatment hold together
#   Split.v      the KILL fires where what the observer equivalence forgets decides
#   LoopTable.v  the loop on all 340 pass sequences, expected values from _oracle.py
#   Check.v      every headline theorem's type, by its fully qualified name
# Every stage fails closed: a parser that sees output it does not expect fails.
set -u
cd ${0:a:h}
export PATH=$HOME/.opam/l0-testing/bin:$PATH
H2=../../h2/coq
FILES=(AI0c Proofs Holes Toy Split LoopTable)
for tool in coqc coqchk; do
  ver=$($tool --version | head -1); echo $ver
  [[ $ver == *"version 8.18.0"* ]] || { echo "FAIL: $tool 8.18.0 required"; exit 1; }
done
for f in Syntax Values Interp; do
  ( cd $H2 && coqc -Q . PS $f.v ) || { echo "FAIL $f.v"; exit 1; }
  echo "ok $H2/$f.v"
done
# LoopTable.v must be what the generator makes from the vendored oracle excerpt, and the
# excerpt must be the oracle's code at 15c59737 wherever git can see that revision (in a
# copy outside the repository it cannot, and the last line says so).
tmpd=$(mktemp -d) || exit 1
trap 'rm -rf $tmpd' EXIT
python3 -I gen_loop_table.py $tmpd/LoopTable.v >/dev/null \
  || { echo "FAIL: gen_loop_table.py"; exit 1; }
cmp -s $tmpd/LoopTable.v LoopTable.v || { echo "FAIL: LoopTable.v is not the generator's output"; exit 1; }
if git cat-file -e '15c59737^{commit}' 2>/dev/null; then
  python3 -I gen_loop_table.py --extract 15c59737 $tmpd/oracle_excerpt.py \
    || { echo "FAIL: could not extract the oracle's code at 15c59737"; exit 1; }
  cmp -s $tmpd/oracle_excerpt.py oracle_excerpt.py \
    || { echo "FAIL: oracle_excerpt.py is not the oracle's code at 15c59737"; exit 1; }
  prov=""
  echo "ok LoopTable.v is gen_loop_table.py's output; oracle_excerpt.py is 15c59737:scripts/tools/_oracle.py's code"
else
  prov=" EXCEPT the oracle excerpt's provenance: git cannot see 15c59737 here"
  echo "ok LoopTable.v is gen_loop_table.py's output; NOT CHECKED here: that oracle_excerpt.py is the oracle's code"
fi
for f in $FILES Check; do
  coqc -Q $H2 PS -Q . AI0c $f.v >/dev/null || { echo "FAIL $f.v"; exit 1; }
  echo "ok $f.v"
done

# 1. A belt: no assumption, checker-weakening, search-hiding or locality command in any
#    file, comments included. Section variables (Variable, Hypothesis) become premises
#    when their Section closes; AI0c.v uses no Hypothesis or Context at all. grep's exit
#    status is checked: 0 = a match (fail), 1 = none (ok), anything else fails.
SRCS=(${^FILES}.v Check.v mutants/*.v)
belt() {  # $1 = extended regex, $2 = what it forbids, the rest = files
  local re=$1 what=$2; shift 2
  grep -nE "$re" "$@"; local rc=$?
  if (( rc == 0 )); then echo "FAIL: a forbidden command ($what)"; exit 1; fi
  if (( rc != 1 )); then echo "FAIL: the grep could not run (rc $rc)"; exit 1; fi
}
W='([^A-Za-z_]|$)'
belt "(^|[^A-Za-z_])(Admitted|admit|Admit|Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures|Module|Unset|bypass_check|Blacklist|Strategy|Opaque|Transparent)$W" \
     "assumption, module, flag, search blacklist or reduction strategy" $SRCS
belt '#\[' "an attribute" $SRCS
belt "(^|[^A-Za-z_])Local[[:space:]]+(Definition|Theorem|Lemma|Fixpoint|CoFixpoint|Inductive|CoInductive|Variant|Record|Structure|Class|Instance|Example|Corollary|Remark|Fact|Proposition|Let|Notation|Ltac|Canonical|Coercion|Arguments|Hint|Existing|Set)$W" \
     "a Local declaration" $SRCS
belt "(^|[^A-Za-z_])(Hypothesis|Hypotheses|Context)$W" "a hypothesis in AI0c.v" AI0c.v
echo "grep: ${#SRCS} files, no assumption, checker-weakening, hiding or local command"

# 2. coqchk, Coq's independent kernel checker, re-checks every library and lists every
#    axiom they rest on, FULLY QUALIFIED: none may be declared outside Coq's own standard
#    library, and nothing may rely on type-in-type, unsafe fixpoints or assumed
#    positivity. Its summary is parsed by a strict grammar: any other line fails.
chk=$(coqchk -silent -o -Q $H2 PS -Q . AI0c ${(@)FILES/#/AI0c.} 2>&1) \
  || { print -r -- "$chk" | tail -5; echo "FAIL: coqchk"; exit 1; }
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
print -r -- "$gram" | grep '^unexpected' && { echo "FAIL: coqchk's summary has lines it should not"; exit 1; }
[[ $gram == *"headers 1 axioms "*" bad 0" ]] || { print -r -- "$gram"; echo "FAIL: coqchk's summary"; exit 1; }
nax=${${gram#*axioms }%% *}
for need in "* Theory: Set is predicative" "relying on type-in-type: <none>" \
            "relying on unsafe (co)fixpoints: <none>" "positivity is assumed: <none>"; do
  [[ $chk == *"$need"* ]] || { echo "FAIL: coqchk does not report \"$need\""; exit 1; }
done
(( nax >= 100 )) || { echo "FAIL: only $nax axioms listed; the parser missed the block"; exit 1; }
foreign=$(print -r -- "$chk" | awk '/^\* Axioms:$/{on=1; next} on && /^    /{print substr($0,5); next} {on=0}' | grep -v '^Coq\.')
if [[ -n $foreign ]]; then print -r -- "$foreign"; echo "FAIL: an axiom outside Coq's library"; exit 1; fi
echo "coqchk: libraries re-checked; $nax axioms in their closure, all in Coq's standard library"

# 3. Print Assumptions of EVERY constant Coq lists in each module, by its FULLY QUALIFIED
#    name (AI0c.<File>.<name>), with Coq's search blacklist emptied first, so neither a
#    shadowing name, a non-ASCII or local one, nor a Private_/_subproof one escapes
#    (review 5, A5-1). Every assumption used must be, by About's "Expands to", one of the
#    names Coq's three primitive files declare with `Primitive`: the whitelist is read
#    from the installed files, so an Axiom of PArray (array_ext, ...) fails (A5-3).
TH=$(coqc -where)/theories
wl=$(for spec in Numbers/Cyclic/Int63/PrimInt63:Coq.Numbers.Cyclic.Int63.PrimInt63 \
                 Floats/PrimFloat:Coq.Floats.PrimFloat Array/PArray:Coq.Array.PArray; do
  awk -v base=${spec#*:} '
    /^Module (Import |Export )?[A-Za-z0-9_]+\.$/ { m[++d] = $NF; sub(/\.$/, "", m[d]); next }
    /^End [A-Za-z0-9_]+\.$/ { d--; next }
    /^Primitive [A-Za-z0-9_'"'"']+/ { q = base; for (i = 1; i <= d; i++) q = q "." m[i];
                                     print q "." $2 }' $TH/${spec%%:*}.v
done | sort -u)
nwl=$(print -r -- "$wl" | grep -c .)
(( nwl >= 50 )) || { echo "FAIL: the primitive whitelist has $nwl names"; exit 1; }
audit=_audit.v
names=()
for f in $FILES; do
  { print "From AI0c Require Import ${FILES[*]}."
    print 'Remove Search Blacklist "Private_" "_subproof" "_subterm".'
    print "Print Table Search Blacklist."
    print "Search _ inside AI0c.$f." } > $audit
  so=$(coqc -Q $H2 PS -Q . AI0c $audit 2>&1) || { print -r -- "$so" | tail -3; echo "FAIL: Search $f"; exit 1; }
  bl=$(print -r -- "$so" | head -1)
  [[ $bl == "Current search blacklist :  is empty." ]] || { print -r -- "$bl"; echo "FAIL: the search blacklist is not empty"; exit 1; }
  entries=$(print -r -- "$so" | tail -n +2 | grep -v '^ ' | grep -v '^$')
  nent=$(print -r -- "$entries" | grep -c .)
  ok=$(print -r -- "$entries" | grep -cE '^[^ :]+:( |$)')
  (( nent == ok && nent > 0 )) || { echo "FAIL: $f: $nent Search entries, $ok parsed"; exit 1; }
  for e in ${(f)entries}; do b=${e%%:*}; names+=("AI0c.$f.${b##*.}"); done
done
n=${#names}
print "From AI0c Require Import ${FILES[*]}.\nSet Printing Width 1000." > $audit
for name in $names; do print "Print Assumptions $name." >> $audit; done
out=$(coqc -Q $H2 PS -Q . AI0c $audit 2>&1) || { print -r -- "$out" | tail -5; echo "FAIL: audit did not compile"; exit 1; }
blocks=$(print -r -- "$out" | grep -cE '^(Closed under the global context|Axioms:)$')
closed=$(print -r -- "$out" | grep -c '^Closed under the global context$')
heads=$(print -r -- "$out" | grep -v '^ ' | grep -vE '^(Closed under the global context|Axioms:)$')
odd=$(print -r -- "$heads" | grep -vE "^[^ ]+( : .*| :)?$" | grep .)
if [[ -n $odd ]]; then print -r -- "$odd"; echo "FAIL: unexpected Print Assumptions output"; exit 1; fi
used=$(print -r -- "$heads" | sed 's/ :.*//' | grep . | sort -u)
nused=$(print -r -- "$used" | grep -c .)
print "From AI0c Require Import ${FILES[*]}.\nSet Printing Width 1000." > $audit
for a in ${(f)used}; do print "About $a." >> $audit; done
loc=$(coqc -Q $H2 PS -Q . AI0c $audit 2>&1)
rm -f _audit.* ._audit.aux
res=$(print -r -- "$loc" | grep '^Expands to: ' | sed 's/^Expands to: //')
nres=$(print -r -- "$res" | grep -c .)
badloc=$(print -r -- "$res" | while read -r kind q; do
  [[ $kind == Constant ]] && print -r -- "$wl" | grep -qxF -- "$q" || print -r -- "$kind $q"; done)
if [[ -n $badloc ]]; then print -r -- "$badloc"; echo "FAIL: an assumption that is not one of Coq's primitives"; exit 1; fi
(( nres == nused )) || { echo "FAIL: $nused assumptions, $nres resolved"; exit 1; }
(( blocks == n && n >= 300 )) || { echo "FAIL: audit covered $blocks of $n constants"; exit 1; }
echo "audit: $n constants, $blocks blocks, $closed closed; $nused assumptions used, all among the $nwl Primitive declarations"

# 4. The protocol tests discriminate: three wrong LoopRels proved wrong, seven wrong
#    retries refused by the loop table, each at the table's own check.
mutants/mutants.sh || { echo "FAIL: mutants"; exit 1; }
echo "ALL OK$prov"
