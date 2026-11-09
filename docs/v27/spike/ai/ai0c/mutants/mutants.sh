#!/bin/zsh
# Do the protocol-loop tests discriminate? (review 3, F4: two wrong LoopRels passed all of
# version 3's tests.) Each mutant below changes one rule of LoopRel in a scratch copy of
# AI0c.v. For each, Refute<M>.v must PROVE that loop_rel_agrees_stmt is false under the
# mutant, and must FAIL to compile against the real AI0c.v. m1 must also be caught by
# AI0c.v's own oscillating_rel test.
#   m1: lr_confirm keeps the first rc-0 pass's verdict, not the confirming pass's
#   m2: lr_fail_last fires at any pass, not only the 3rd
#   m3: lr_retry allows a 4th pass
# And retry itself (review 4, A3: these passed every test of version 4), each of which
# AI0c.v's own functional tests must refuse:
#   j1: the loop stops on "a PDF was written", not on rc 0
#   j2: no confirming pass when the first rc 0 is on the 3rd pass
#   j3: the cause beside a failing confirming pass is the first rc-0 pass's
set -u
here=${0:a:h}
cd $here/..
H2=${0:a:h}/../../../h2/coq
H2=${H2:a}
export PATH=$HOME/.opam/l0-testing/bin:$PATH
tmp=$(mktemp -d) || exit 1
trap 'rm -rf $tmp' EXIT
fail=0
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
  if cmp -s AI0c.v $d/AI0c.v; then echo "FAIL $m: the mutation did not apply"; fail=1; continue; fi
  if [[ $m == m1 ]]; then
    if ( cd $d && coqc -Q $H2 PS -Q . AI0c AI0c.v >/dev/null 2>&1 ); then
      echo "FAIL m1: AI0c.v's own tests did not catch it"; fail=1
    else
      echo "ok m1: AI0c.v's relational tests refuse it"
    fi
  fi
  # the refutation needs the mutant's definitions, not its (now failing) relational tests
  perl -0pi -e 's/\nExample [a-z0-9_]+_rel\b.*?\nQed\.\n/\n/gs' $d/AI0c.v
  if ( cd $d && coqc -Q $H2 PS -Q . AI0c AI0c.v >/dev/null 2>&1 && coqc -Q $H2 PS -Q . AI0c Refute$M.v >/dev/null 2>&1 ); then
    echo "ok $m: Refute$M.v proves loop_rel_agrees_stmt false under it"
  else
    echo "FAIL $m: Refute$M.v does not compile against the mutant"; fail=1
  fi
done
jmutate() {  # $1 = mutant, $2 = directory
  case $1 in
    j1) perl -0pi -e 's/      if rc =\? 0 then\n        match pass f\x27 with/      if pdf then\n        match pass f\x27 with/' $2/AI0c.v ;;
    j2) perl -0pi -e 's/(      if rc =\? 0 then\n)(        match pass f\x27 with\n        \| POutside w => KOutside w\n        \| PEnded rc2 pdf2 err2 _ => kverdict_of rc2 pdf2 err2\n        end\n)/$1        match left\x27 with\n        | O => kverdict_of rc pdf err\n        | S _ =>\n$2        end\n/' $2/AI0c.v ;;
    j3) perl -0pi -e 's/PEnded rc2 pdf2 err2 _ => kverdict_of rc2 pdf2 err2/PEnded rc2 pdf2 err2 _ => kverdict_of rc2 pdf2 err/' $2/AI0c.v ;;
  esac
}
for m in j1 j2 j3; do
  d=$tmp/$m; mkdir -p $d; cp AI0c.v $d/
  jmutate $m $d
  if cmp -s AI0c.v $d/AI0c.v; then echo "FAIL $m: the mutation did not apply"; fail=1; continue; fi
  if out=$(cd $d && coqc -Q $H2 PS -Q . AI0c AI0c.v 2>&1); then
    echo "FAIL $m: AI0c.v's tests did not catch it"; fail=1
  else
    ln=$(print -r -- "$out" | grep -m1 -oE 'line [0-9]+' | grep -oE '[0-9]+')
    ex=$(sed -n "1,${ln}p" $d/AI0c.v | grep -oE '^Example [A-Za-z0-9_]+' | tail -1)
    echo "ok $m: AI0c.v's tests refuse it (${ex#Example }, line $ln)"
  fi
done
r=$tmp/real; mkdir -p $r; cp AI0c.v mutants/Refute*.v $r/
( cd $r && coqc -Q $H2 PS -Q . AI0c AI0c.v >/dev/null 2>&1 ) || { echo "FAIL: real AI0c.v"; exit 1; }
for M in M1 M2 M3; do
  if ( cd $r && coqc -Q $H2 PS -Q . AI0c Refute$M.v >/dev/null 2>&1 ); then
    echo "FAIL: Refute$M.v compiles against the REAL AI0c.v"; fail=1
  else
    echo "ok: Refute$M.v fails against the real AI0c.v"
  fi
done
exit $fail
