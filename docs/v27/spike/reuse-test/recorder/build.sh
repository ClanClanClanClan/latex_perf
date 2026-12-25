#!/bin/sh
# build.sh BUILD OUT: the extracted program of BUILD with the recorder added, compiled in the new
# folder OUT; the result is OUT/rec.exe. Needs the opam switch of h2/pipeline.sh on PATH.
set -e
here=$(cd "$(dirname "$0")" && pwd)
python3 -I "$here/patch.py" "$1" "$2"
cd "$2"
order=$(ocamlfind ocamldep -sort *.ml *.mli)
for f in $order; do ocamlfind ocamlopt -package zarith,coq-core.kernel,unix -c "$f" 2>> compile.log; done
objs=
for f in $order; do
  case $f in (*.ml) objs="$objs ${f%.ml}.cmx";; esac
done
ocamlfind ocamlopt -package zarith,coq-core.kernel,unix -linkpkg $objs -o rec.exe
shasum -a 256 rec.exe
