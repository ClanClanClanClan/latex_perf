#!/bin/zsh
# The direct tests of the new externals: the original C against the extracted Coq functions.
# usage: SRC=<pinned texlive source tree> OUT=<the pipeline's OUT, built> WORK=<empty directory> run.sh
# Needs a C compiler and the pipeline's opam switch in PATH. Prints the counts; exit 1 on a difference.
set -eu
U=${0:A:h}; W=$WORK
mkdir -p $W
P=$SRC/texk/web2c/pdftexdir
cp $U/ref.c $U/ptexlib.h $U/lib.h $P/avl.c $P/avl.h $P/avlstuff.c $SRC/texk/web2c/lib/zround.c $W/
mkdir -p $W/w2c; cp $U/w2c/config.h $W/w2c/
sed -n '/^scaled extxnoverd(/,/^}/p' $P/utils.c > $W/extxnoverd.inc
[ $(wc -l < $W/extxnoverd.inc) -eq 11 ]
( cd $W && cc -O1 -w -I . -o ref ref.c avl.c )
python3 -B $U/cases.py > $W/cases.txt
cp $U/model.ml $W/unit_model.ml
mods=($(cd $OUT/build/ml && ocamlfind ocamldep -sort *.ml))
cmx=(); for m in $mods; do [ $m = driver.ml ] || cmx+=$OUT/build/ml/${m%.ml}.cmx; done
( cd $W && ocamlfind ocamlopt -package zarith,coq-core.kernel,unix -linkpkg -I $OUT/build/ml $cmx unit_model.ml -o model )
$W/ref < $W/cases.txt > $W/ref.txt
$W/model < $W/cases.txt > $W/model.txt
n=$(wc -l < $W/cases.txt)
[ $n -gt 400000 ] && [ $(wc -l < $W/ref.txt) -eq $n ]
for k in S P F D X Z; do print "$k $(grep -c "^$k " $W/cases.txt) commands"; done
print "warn: $(grep -c '^warn' $W/ref.txt), stuck: $(grep -c '^stuck' $W/model.txt || true)"
if cmp -s $W/ref.txt $W/model.txt; then print "SAME: $n answers"; else print "DIFFERENT"; diff $W/ref.txt $W/model.txt | head -20; exit 1; fi
