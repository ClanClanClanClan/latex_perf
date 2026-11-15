#!/bin/zsh
# Build AI-0c part 1 with the spike's pinned Coq (8.18.0, opam switch l0-testing) against
# h2/coq's Syntax.v, Values.v and Interp.v, then audit it. No generated program (Prog*.v)
# is needed: the statements take the program as a parameter.
#   AI0c.v       the statements and the named protocol tests
#   Proofs.v     §10's theorems proved from the Obligations; the loop agreement; treatments
#   Holes.v      the scoping's holes, stated, in LaTeX's measured order
#   Toy.v        every Obligation, DesignRequirement and the Treatment hold together
#   Split.v      the KILL fires where what the observer equivalence forgets decides
#   Sentinels.v  the member conditions and the upper bounds refute what they were added
#                to refute: review 7's Stuck-twin PASS, a PASS whose second pass misses
#                the body start, Kill68's no-layout KILL (version 9); a PASS with a
#                non-trivial halting twin, a Stuck twin on the second pass only, and a
#                KILL that only adm_obs_upper refutes where twin is not equality (version 10)
#   LoopTable.v  the loop on all 340 pass sequences, expected values from _oracle.py
#   Check.v      every cited theorem bound to its full statement, by its fully qualified name;
#                every definition the statements reach by a definitional equation, and every
#                inductive and record they reach by its eliminator's binding (version 10)
#   Check.heads  the sorted list of Check.v's heads, which stage 3 compares exactly
#   Check.defs   the sorted list of the names Check.v's equations and eliminator bindings pin
#                (version 9; eliminators since version 10)
#   h2.sha256    the sha256 of h2/coq's three files, pinned before they are compiled (stage 0)
# Generated in a temporary directory (version 9): Stand.v, each Check.v statement elaborated
# alone and then bound (stage 3), and Reach.v, the Ltac2 search that computes what the
# statements reach (stage 4a). The log opens with the sha256 of every source file read here.
# Every stage fails closed: a parser that sees output it does not expect fails.
set -u
cd ${0:a:h}
here=$PWD
export PATH=$HOME/.opam/l0-testing/bin:$PATH
H2=../../h2/coq
FILES=(AI0c Proofs Holes Toy Split Sentinels LoopTable)
AUD=($FILES Check)   # the libraries coqchk and the audit cover: Check.v's bindings included
for tool in coqc coqchk; do
  ver=$($tool --version | head -1); echo $ver
  [[ $ver == *"version 8.18.0"* ]] || { echo "FAIL: $tool 8.18.0 required"; exit 1; }
done
tmpd=$(mktemp -d) || exit 1
trap 'rm -rf $tmpd' EXIT
exc=()   # what this copy cannot check; the last line names each
# 0. h2/coq's Syntax.v, Values.v and Interp.v are part of what AI0c.v's statements mean (a
#    helper defined there shadows a standard one inside AI0c.v, which Imports PS after
#    Coq's List: review 7, R7F-3), and stages 1-4 read only the ai0c files. So each is
#    pinned, BEFORE it is compiled, by its sha256 in the committed h2.sha256, which must be
#    byte for byte the three lines `<sha256>  <File>.v` built here. Wherever git can see
#    f4f50725 (the commit whose h2/coq AI0c.v was written against), h2.sha256 must also be
#    the hashes of f4f50725's three blobs, and in this repository's own checkout of the
#    ai0c directory `git diff f4f50725 -- h2/coq` must be empty, over tracked files that
#    include the three (a pathspec that matched nothing would pass vacuously).
H2REV=f4f50725
sha256() {  # $1 = a file, or - for stdin
  perl -MDigest::SHA -e 'my $d = Digest::SHA->new(256);
    if ($ARGV[0] eq "-") { binmode STDIN; $d->addfile(*STDIN) } else { $d->addfile($ARGV[0], "b") }
    print $d->hexdigest, "\n"' -- "$1"
}
# Since version 9 (review 8, R8C-2, R8F-4): the sha256 of every source file the build reads
# in this directory, the generator and the vendored oracle excerpt included, so that no
# change to a source leaves the log byte for byte the same (h2/coq's three files are the
# `pin` lines below). A listed file that is missing fails.
SRCLIST=(build.sh ${^FILES}.v Check.v Check.heads Check.defs h2.sha256 gen_loop_table.py
         oracle_excerpt.py mutants/mutants.sh mutants/RefuteM1.v mutants/RefuteM2.v mutants/RefuteM3.v)
for f in $SRCLIST; do
  [[ -f $f ]] || { echo "FAIL: the source $f is missing"; exit 1; }
  echo "sha256 $f $(sha256 $f)"
done
for f in Syntax Values Interp; do
  [[ -f $H2/$f.v ]] || { echo "FAIL: $H2/$f.v is missing"; exit 1; }
  print -r -- "$(sha256 $H2/$f.v)  $f.v"
done > $tmpd/h2.sha256
if ! cmp -s $tmpd/h2.sha256 h2.sha256; then
  diff h2.sha256 $tmpd/h2.sha256 | sed 's/^/  /'
  echo "FAIL: h2/coq's Syntax.v, Values.v and Interp.v are not the files h2.sha256 pins"; exit 1
fi
for l in ${(f)"$(<h2.sha256)"}; do echo "pin ${l#*  } ${l%%  *}"; done
if git cat-file -e "$H2REV^{commit}" 2>/dev/null; then
  for f in Syntax Values Interp; do
    git show "$H2REV:docs/v27/spike/h2/coq/$f.v" > $tmpd/$f.git \
      || { echo "FAIL: no docs/v27/spike/h2/coq/$f.v at $H2REV"; exit 1; }
    print -r -- "$(sha256 $tmpd/$f.git)  $f.v"
  done > $tmpd/h2.git
  cmp -s $tmpd/h2.git h2.sha256 \
    || { diff h2.sha256 $tmpd/h2.git | sed 's/^/  /'; echo "FAIL: h2.sha256 is not $H2REV's h2/coq"; exit 1; }
  if [[ $(git rev-parse --show-prefix 2>/dev/null) == docs/v27/spike/ai/ai0c/ ]]; then
    git ls-files --error-unmatch -- $H2/Syntax.v $H2/Values.v $H2/Interp.v >/dev/null 2>&1 \
      || { echo "FAIL: git does not track the three h2/coq files here"; exit 1; }
    ntr=$(git ls-files -- $H2 | grep -c .)
    git diff --quiet $H2REV -- $H2; rc=$?
    if (( rc != 0 )); then
      git diff --stat $H2REV -- $H2 | tail -5
      echo "FAIL: h2/coq is not $H2REV's (git diff rc $rc)"; exit 1
    fi
    echo "ok h2.sha256 is $H2REV's; git diff $H2REV -- h2/coq is empty over its $ntr tracked files"
  else
    exc+=("h2/coq's git diff: git's checkout here is not docs/v27/spike/ai/ai0c")
    echo "ok h2.sha256 is $H2REV's; NOT CHECKED here: git diff $H2REV -- h2/coq (not git's docs/v27/spike/ai/ai0c)"
  fi
else
  exc+=("h2.sha256's provenance: git cannot see $H2REV here")
  echo "ok h2/coq's three files are h2.sha256's; NOT CHECKED here: that h2.sha256 is $H2REV's h2/coq"
fi
for f in Syntax Values Interp; do
  ( cd $H2 && coqc -Q . PS $f.v ) || { echo "FAIL $f.v"; exit 1; }
  echo "ok $H2/$f.v"
done
# LoopTable.v must be what the generator makes from the vendored oracle excerpt, and the
# excerpt must be the oracle's code at 15c59737 wherever git can see that revision (in a
# copy outside the repository it cannot, and the last line says so).
python3 -I gen_loop_table.py $tmpd/LoopTable.v >/dev/null \
  || { echo "FAIL: gen_loop_table.py"; exit 1; }
cmp -s $tmpd/LoopTable.v LoopTable.v || { echo "FAIL: LoopTable.v is not the generator's output"; exit 1; }
if git cat-file -e '15c59737^{commit}' 2>/dev/null; then
  python3 -I gen_loop_table.py --extract 15c59737 $tmpd/oracle_excerpt.py \
    || { echo "FAIL: could not extract the oracle's code at 15c59737"; exit 1; }
  cmp -s $tmpd/oracle_excerpt.py oracle_excerpt.py \
    || { echo "FAIL: oracle_excerpt.py is not the oracle's code at 15c59737"; exit 1; }
  echo "ok LoopTable.v is gen_loop_table.py's output; oracle_excerpt.py is 15c59737:scripts/tools/_oracle.py's code"
else
  exc+=("the oracle excerpt's provenance: git cannot see 15c59737 here")
  echo "ok LoopTable.v is gen_loop_table.py's output; NOT CHECKED here: that oracle_excerpt.py is the oracle's code"
fi
for f in $FILES Check; do
  coqc -Q $H2 PS -Q . AI0c $f.v >/dev/null || { echo "FAIL $f.v"; exit 1; }
  echo "ok $f.v"
done

# 1. A belt: no assumption, checker-weakening, search-hiding, locality, file-loading,
#    module-including, notation, hint, class, instance or coercion command in any file,
#    comments included (`Import ListNotations` stays legal: the word is not Notation).
#    Section variables (Variable, Hypothesis) become premises when their Section closes,
#    which Check.v's bindings catch; AI0c.v uses no Hypothesis or Context at all. grep's
#    exit status is checked: 0 = a match (fail), 1 = none (ok), anything else fails.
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
belt "(^|[^A-Za-z_])(Load|Include|Declare|Notation|Infix|Hint|Class|Instance|Existing|Canonical|Coercion)$W" \
     "a loaded file, an included or declared module, a notation, a hint, a class, an instance or a coercion" $SRCS
belt '#\[' "an attribute" $SRCS
# version 10: Check.v pins every inductive and record by its eliminator <I>_ind, whose type
# Coq computes from the declaration; so no declaration in an AI0c library of a name ending
# in _ind, _rect, _rec or _sind may be written by hand, and no Scheme command may name one
# (Check.v's own bindings <File>_<I>_ind live in Check, which no head may name)
belt "(^|[^A-Za-z_])(Definition|Fixpoint|CoFixpoint|Let|Lemma|Theorem|Example|Corollary|Remark|Fact|Proposition|Property|Program|Function|Instance|Record|Structure|Inductive|CoInductive|Variant|Class)[[:space:]]+[A-Za-z0-9_']*_(ind|rect|rec|sind)([^A-Za-z0-9_']|$)" \
     "a hand-written declaration of an eliminator's name" ${^FILES}.v mutants/*.v
belt "(^|[^A-Za-z_])Scheme$W" "a Scheme command" $SRCS
belt "(^|[^A-Za-z_])Local[[:space:]]+(Definition|Theorem|Lemma|Fixpoint|CoFixpoint|Inductive|CoInductive|Variant|Record|Structure|Class|Instance|Example|Corollary|Remark|Fact|Proposition|Let|Notation|Ltac|Canonical|Coercion|Arguments|Hint|Existing|Set)$W" \
     "a Local declaration" $SRCS
belt "(^|[^A-Za-z_])(Hypothesis|Hypotheses|Context)$W" "a hypothesis in AI0c.v" AI0c.v
echo "grep: ${#SRCS} files, no assumption, checker-weakening, hiding, local, loading, notation, hint, class or coercion command"

# 2. coqchk, Coq's independent kernel checker, re-checks every library and lists every
#    axiom they rest on, FULLY QUALIFIED: none may be declared outside Coq's own standard
#    library, and nothing may rely on type-in-type, unsafe fixpoints or assumed
#    positivity. Its summary is parsed by a strict grammar: any other line fails.
chk=$(coqchk -silent -o -Q $H2 PS -Q . AI0c ${(@)AUD/#/AI0c.} 2>&1) \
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
cat > $tmpd/checkv.pl <<'PERL'
use strict; use warnings; use Digest::SHA;
my ($file, $man, $dman, $stand, @files) = @ARGV; my %F = map { $_ => 1 } @files;
open my $fh, '<', $file or die "cannot read $file\n"; local $/; my $s = <$fh>; close $fh;
open my $mh, '<', $man or die "cannot read the manifest $man\n"; my $m = <$mh> // ''; close $mh;
open my $dh, '<', $dman or die "cannot read the manifest $dman\n"; my $dm = <$dh> // ''; close $dh;
my ($t, $d) = ('', 0);                     # strip comments; Coq's nest
for (my $i = 0; $i < length $s; $i++) {
  my $two = substr($s, $i, 2);
  if ($two eq '(*') { $d++; $i++; next }
  if ($d && $two eq '*)') { $d--; $i++; next }
  $t .= substr($s, $i, 1) unless $d;
}
$d == 0 or die "an unclosed comment\n";
$t =~ /"/ and die "a string literal\n";
$t =~ /ltac/ and die "a tactic in a statement\n";
my $pre = "From Coq Require Import ZArith List Uint63.\nFrom AI0c Require " . join(' ', @files)
          . ".\nImport ListNotations.";
$t =~ s/\A\s*\Q$pre\E(?=\s)//s or die "the preamble is not the three expected lines\n";
my (%seen, @heads, @body, @eqs, %eqn, @bind, @inds);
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
    push @inds, "AI0c.$hf.$1" if $hn =~ /\A($id)_ind\z/;
  } elsif ($t =~ /\G\s*(?:fun((?:\s+$id)+)\s*=>\s*)?eq_refl\.(?=\s|\z)/gc) {
    my @args = defined $1 ? split(' ', $1) : ();
    my ($lf, $ln, $la);
    if (@args) {
      $ty =~ /\A\s*forall\s.*?,\s*\@?AI0c\.([A-Za-z0-9]+)\.($id)((?:\s+$id)*)\s*=\s*\(.*\)\s*\z/s
        or die "equation $b: not forall <binders>, AI0c.<File>.<name> <args> = (<body>)\n";
      ($lf, $ln, $la) = ($1, $2, $3);
    } else {
      $ty =~ /\A\s*\@?AI0c\.([A-Za-z0-9]+)\.($id)\s*=\s*\(.*\)\s*\z/s
        or die "equation $b: not AI0c.<File>.<name> = (<body>)\n";
      ($lf, $ln, $la) = ($1, $2, '');
    }
    $F{$lf} or die "equation $b: AI0c.$lf is not one of the libraries\n";
    my $want = $lf eq 'AI0c' ? "${ln}_eq" : "${lf}_${ln}_eq";
    $b eq $want or die "equation $b is not named $want\n";
    my @lhs = split ' ', $la;
    "@lhs" eq "@args" or die "equation $b: AI0c.$lf.$ln is applied to (@lhs), its fun binds (@args)\n";
    $eqn{"AI0c.$lf.$ln"}++ and die "two equations for AI0c.$lf.$ln\n";
    push @eqs, "AI0c.$lf.$ln"; push @body, $ty;
    push @bind, [$b, $ty, @args ? "fun @args => eq_refl" : "eq_refl"];
  } else {
    die "binding $b: neither := \@<head>. nor := fun <args> => eq_refl. nor := eq_refl.\n";
  }
}
my $rest = substr($t, pos($t) // 0); $rest =~ s/\A\s+//;
length $rest and die "not a binding: " . substr($rest, 0, 70) . "\n";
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
print "N $_\n" for grep { my $x = $_; !grep { $_ eq $x } @heads } @names;
PERL
cv=$(perl $tmpd/checkv.pl Check.v Check.heads Check.defs $tmpd/Stand.v $FILES 2>&1) || { print -r -- "$cv"; echo "FAIL: Check.v's form"; exit 1; }
sl=$(print -r -- "$cv" | sed -n 's/^S //p'); csha=(${=sl})
(( ${#csha} == 2 )) || { print -r -- "$cv" | head -3; echo "FAIL: Check.v's form: no sha256 line"; exit 1; }
cheads=(${(f)"$(print -r -- "$cv" | sed -n 's/^H //p')"})
cnames=(${(f)"$(print -r -- "$cv" | sed -n 's/^N //p')"})
neq=$(print -r -- "$cv" | sed -n 's/^E //p')
[[ $neq == <1-> ]] || { echo "FAIL: Check.v's form: no equation count"; exit 1; }
nind=$(print -r -- "$cv" | sed -n 's/^I //p')
[[ $nind == <1-> ]] || { echo "FAIL: Check.v's form: no eliminator count"; exit 1; }
lv=$tmpd/Loc.v
print "From AI0c Require ${FILES[*]}.\nSet Printing Width 1000." > $lv
for q in $cheads $cnames; do print "Locate $q." >> $lv; done
lo=$(cd $tmpd && coqc -Q $here/$H2 PS -Q $here AI0c Loc.v 2>&1) \
  || { print -r -- "$lo" | tail -3; echo "FAIL: Check.v's Locate did not compile"; exit 1; }
lol=(${(f)lo})
(( ${#lol} == ${#cheads} + ${#cnames} )) \
  || { print -r -- "$lo" | grep -vE '^(Constant|Inductive|Constructor) AI0c\.'; echo "FAIL: Locate printed ${#lol} lines for $(( ${#cheads} + ${#cnames} )) names"; exit 1; }
i=0
for q in $cheads $cnames; do
  i=$(( i + 1 )); l=${lol[$i]}; kind=${l%% *}; rest=${${l#* }%% *}
  if (( i <= ${#cheads} )); then okk=(Constant); else okk=(Constant Inductive Constructor); fi
  if [[ $rest != $q || ${okk[(Ie)$kind]} == 0 || ( $l != "$kind $q" && $l != "$kind $q (shorter name to refer to it in current context is "*")" ) ]]; then
    print -r -- "$l"; echo "FAIL: Check.v's $q is not a $okk[*] of that name"; exit 1
  fi
done
# each statement elaborated alone (Stand.v); a failure names the binding at Coq's error line
st=$(cd $tmpd && coqc -Q $here/$H2 PS -Q $here AI0c Stand.v 2>&1); rc=$?
if (( rc != 0 )); then
  eln=$(print -r -- "$st" | sed -n 's/^File "[^"]*Stand\.v", line \([0-9][0-9]*\),.*/\1/p' | head -1)
  who=$(print -r -- "$cv" | awk -v l="$eln" '$1 == "M" && l != "" && $2 <= l+0 && l+0 <= $3 { print $4 " " $5; exit }')
  print -r -- "$st" | grep -v '^Warning' | head -8
  case $who in
    statement\ *) echo "FAIL: Check.v's statement of ${who#* } does not elaborate alone" ;;
    binding\ *) echo "FAIL: Check.v's ${who#* } is not bound by the statement it elaborates to alone" ;;
    *) echo "FAIL: Check.v's statements do not elaborate alone (Stand.v line ${eln:-?})" ;;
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
  || { echo "FAIL: Stand.v: $nsort sorts for $nbind bindings (${#cheads} heads, $neq equations)"; exit 1; }
for x in ${(f)"$(print -r -- "$sorts" | grep -v '^Prop ')"}; do
  [[ ${x%% *} == Type ]] || { echo "FAIL: Stand.v: S_${x#* }'s sort is ${x%% *}, neither Prop nor Type"; exit 1; }
done
echo "Check.v: each of the $nbind statements elaborates alone (Stand.v sha256 $(sha256 $tmpd/Stand.v)): $nprop Props, ${#ntype} Types (${ntype[*]})"
echo "Check.v: sha256 ${csha[1]}; Check.heads: sha256 ${csha[2]}, ${#cheads} heads, exactly Check.v's"
echo "Check.v: ${#cheads} bindings, each head a Constant, $nind of them eliminators; $neq definitional equations; the $(( neq + nind )) names they pin are exactly Check.defs's; ${#cnames} more AI0c names in their statements, each a Constant, Inductive or Constructor"

# 4a. Check.defs is closed under what the statements reach (version 9; review 8, R8C-2,
#    R8F-4), COMPUTED BY COQ: an Ltac2 search starts from the PASS, KILL and ready_iff
#    statements (ai0c_pass_stmt, ai0c_kill_stmt, static_ready_iff_pdflatex_stmt) and from
#    every name in Check.defs, and follows each constant of an AI0c library whose type ends
#    in Prop (after full reduction) into its body (Coq's own unfolding), never through a
#    computational definition, a record or an inductive predicate. Every Prop-valued AI0c
#    constant it reaches must be in Check.defs, or be a record field (Coq's Search
#    is:Field) that Check.v binds with its type written out; an opaque one fails. Check.defs's
#    names that are not Prop-valued (computational ones, pinned by their equation all the
#    same) are named. The same search, also followed through the constructors' types of the
#    AI0c inductives reached (the Obligations, DesignRequirements, ObsAdmissible records and
#    the like), names what a record field's statement reaches that nothing here pins: a LIMIT
#    (NOTE §7), printed so that a change to it shows in the log.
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
Ltac2 rec ends_in_prop (t : constr) : bool :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Prod _ b => ends_in_prop b
  | Constr.Unsafe.Sort _ => Constr.equal t 'Prop
  | _ => false
  end.
Ltac2 full := {Std.rBeta := true; Std.rMatch := true; Std.rFix := true; Std.rCofix := true;
               Std.rZeta := true; Std.rDelta := true; Std.rConst := []}.
Ltac2 prop_valued (r : Std.reference) : bool :=
  ends_in_prop (Std.eval_cbv full (Constr.type (Env.instantiate r))).
Ltac2 body (r : Std.reference) : constr option :=
  let t := Env.instantiate r in
  Control.plus (fun () => let b := Std.eval_unfold [(r, Std.AllOccurrences)] t in
                          if Constr.equal b t then None else Some b)
               (fun _ => None).
Ltac2 say (tag : string) (r : Std.reference) : unit :=
  Message.print (Message.of_string (String.concat "" [tag; name r])).
Ltac2 rec bfs (tag : string) (ind : bool) (todo : Std.reference list) (seen : Std.reference list) : unit :=
  match todo with
  | [] => Message.print (Message.of_string (String.concat "" [tag; "END"]))
  | r :: rest =>
    if mem r seen then bfs tag ind rest seen else
    if Bool.neg (is_ai0c r) then bfs tag ind rest (r :: seen) else
    match r with
    | Std.ConstRef _ =>
        if prop_valued r then
          match body r with
          | Some b => say (String.concat "" [tag; "def "]) r; bfs tag ind (refs b rest) (r :: seen)
          | None => say (String.concat "" [tag; "opaque "]) r; bfs tag ind rest (r :: seen)
          end
        else bfs tag ind rest (r :: seen)
    | Std.IndRef i =>
        if ind then
          let d := Ind.data i in
          let n := Ind.nconstructors d in
          let rec cs k acc := if Int.equal k n then acc else
            cs (Int.add k 1) (refs (Constr.type (Env.instantiate (Std.ConstructRef (Ind.get_constructor d k)))) acc) in
          bfs tag ind (cs 0 (refs (Constr.type (Env.instantiate r)) rest)) (r :: seen)
        else bfs tag ind rest (r :: seen)
    | _ => bfs tag ind rest (r :: seen)
    end
  end.
Ltac2 root (p : ident list) : Std.reference :=
  match Env.get p with
  | Some r => r
  | None => Control.throw (Invalid_argument (Some (Message.of_string "a root does not resolve")))
  end.
LTAC
{ print "From AI0c Require ${FILES[*]}."
  print -n "Ltac2 roots () := [root [@AI0c; @AI0c; @ai0c_pass_stmt]; root [@AI0c; @AI0c; @ai0c_kill_stmt];\n  root [@AI0c; @AI0c; @static_ready_iff_pdflatex_stmt]"
  # version 10: Check.defs's AI0c.v names only, as in version 9 (whose Check.defs held no
  # other): prop_valued's full cbv of a toy kernel's type (Sentinels.K2's, over Toy.Rdeep's
  # interpreter) did not end in 240 s [M: ~/.cache/lp-ai0c/v10/reachdbg/pv.out], and this
  # stage's coqc grew past 2 GB resident before it was stopped [M]. Part 2 of version 10
  # replaces this stage by a search from every Check.v statement.
  for q in ${(M)${(f)"$(<Check.defs)"}:#AI0c.AI0c.*}; do print -n "; root [@${q//./; @}]"; done
  print "]."
  print 'Ltac2 Eval Message.print (Message.of_string (String.concat "" ["ROOTS "; Message.to_string (Message.of_int (List.length (roots ())))])).'
  print 'Ltac2 Eval bfs "A " false (roots ()) [].'
  print 'Ltac2 Eval bfs "B " true (roots ()) [].'
  for f in $FILES; do print "Search is:Field inside AI0c.$f."; done } >> $rv
ro=$(cd $tmpd && coqc -Q $here/$H2 PS -Q $here AI0c Reach.v 2>&1) \
  || { print -r -- "$ro" | grep -v '^Warning' | tail -5; echo "FAIL: the reachability search did not compile"; exit 1; }
nroot=$(print -r -- "$ro" | sed -n 's/^ROOTS //p')
ndefs=$(grep -c '^AI0c\.AI0c\.' Check.defs)
[[ $nroot == $(( ndefs + 3 )) ]] && print -r -- "$ro" | grep -qx 'A END' && print -r -- "$ro" | grep -qx 'B END' \
  || { print -r -- "$ro" | grep -vE '^(A|B) ' | head -5; echo "FAIL: the reachability search did not run to its end over $(( ndefs + 3 )) roots"; exit 1; }
opq=$(print -r -- "$ro" | sed -n 's/^[AB] opaque //p')
[[ -z $opq ]] || { print -r -- "$opq"; echo "FAIL: an opaque Prop-valued constant is reached (no equation can pin it)"; exit 1; }
ra=(${(f)"$(print -r -- "$ro" | sed -n 's/^A def //p' | sort -u)"})
rb=(${(f)"$(print -r -- "$ro" | sed -n 's/^B def //p' | sort -u)"})
fld=(${(f)"$(print -r -- "$ro" | grep -E '^[A-Za-z0-9_]+\.[^ :]+:( |$)' | sed 's/:.*//' | sed 's/^/AI0c./' | sort -u)"})
(( ${#ra} >= 20 && ${#fld} >= 20 )) || { echo "FAIL: the search reached ${#ra} definitions and found ${#fld} fields"; exit 1; }
cdefs=(${(f)"$(<Check.defs)"})
miss=() byfld=() resid=()
for q in $ra; do
  if (( ${cdefs[(Ie)$q]} )); then continue
  elif (( ${fld[(Ie)$q]} && ${cheads[(Ie)$q]} )); then byfld+=($q)
  else miss+=($q); fi
done
if (( ${#miss} )); then
  for q in $miss; do echo "not in Check.defs: $q"; done
  echo "FAIL: a Prop-valued definition the statements reach is neither in Check.defs nor a field Check.v binds"; exit 1
fi
comp=(${cdefs:|ra})
for q in $rb; do (( ${ra[(Ie)$q]} || ${cdefs[(Ie)$q]} || ( ${fld[(Ie)$q]} && ${cheads[(Ie)$q]} ) )) || resid+=($q); done
echo "reach: from the PASS, KILL and ready_iff statements and Check.defs's $ndefs AI0c.v names, through Prop-valued definitions, Coq reaches ${#ra} Prop-valued AI0c constants: $(( ${#ra} - ${#byfld} )) in Check.defs, ${#byfld} record fields Check.v binds with their types (${byfld[*]}); Check.defs's ${#comp} other names (computational definitions, and inductives and records) are pinned by their equations or eliminator bindings alone (version 10: part 2 replaces this stage by a search from every Check.v statement)"
echo "reach: LIMIT, through the records and inductive predicates these name, ${#resid} more Prop-valued AI0c constants that no equation or field binding pins: ${resid[*]}"

# 4. Print Assumptions of EVERY constant Coq lists in each module, Check.v's bindings
#    included, and of every name Check.v mentions, by its FULLY QUALIFIED name, with Coq's
#    search blacklist emptied first, so neither a shadowing name, a non-ASCII or local one,
#    nor a Private_/_subproof one escapes (review 5, A5-1). The modules are Required, not
#    Imported, so Search prints each entry as <File>.<name>; an entry under a nested module
#    (<File>.<M>.<name>) fails, it is never truncated to a namesake (review 6, A6-4). Every
#    assumption used must be, by About's "Expands to", one of the names Coq's three
#    primitive files declare with `Primitive`: the whitelist is read from the installed
#    files, so an Axiom of PArray (array_ext, ...) fails (A5-3).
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
for f in $AUD; do
  { print "From AI0c Require ${AUD[*]}."
    print 'Remove Search Blacklist "Private_" "_subproof" "_subterm".'
    print "Print Table Search Blacklist."
    print "Search _ inside AI0c.$f." } > $audit
  so=$(coqc -Q $H2 PS -Q . AI0c $audit 2>&1) || { print -r -- "$so" | tail -3; echo "FAIL: Search $f"; exit 1; }
  bl=$(print -r -- "$so" | head -1)
  [[ $bl == "Current search blacklist :  is empty." ]] || { print -r -- "$bl"; echo "FAIL: the search blacklist is not empty"; exit 1; }
  entries=$(print -r -- "$so" | tail -n +2 | grep -v '^ ' | grep -v '^$')
  nent=$(print -r -- "$entries" | grep -c .)
  ok=$(print -r -- "$entries" | grep -cE "^$f\.[^.: ]+:( |\$)")
  if (( nent != ok || nent == 0 )); then
    print -r -- "$entries" | grep -vE "^$f\.[^.: ]+:( |\$)" | head -5
    echo "FAIL: $f: $nent Search entries, $ok of the form $f.<name> (a nested module's name is refused)"; exit 1
  fi
  for e in ${(f)entries}; do names+=("AI0c.${e%%:*}"); done
done
nsearch=${#names}
names+=($cheads $cnames)
n=${#names}
print "From AI0c Require Import ${AUD[*]}.\nSet Printing Width 1000." > $audit
for name in $names; do print "Print Assumptions $name." >> $audit; done
out=$(coqc -Q $H2 PS -Q . AI0c $audit 2>&1) || { print -r -- "$out" | tail -5; echo "FAIL: audit did not compile"; exit 1; }
blocks=$(print -r -- "$out" | grep -cE '^(Closed under the global context|Axioms:)$')
closed=$(print -r -- "$out" | grep -c '^Closed under the global context$')
heads=$(print -r -- "$out" | grep -v '^ ' | grep -vE '^(Closed under the global context|Axioms:)$')
odd=$(print -r -- "$heads" | grep -vE "^[^ ]+( : .*| :)?$" | grep .)
if [[ -n $odd ]]; then print -r -- "$odd"; echo "FAIL: unexpected Print Assumptions output"; exit 1; fi
used=$(print -r -- "$heads" | sed 's/ :.*//' | grep . | sort -u)
nused=$(print -r -- "$used" | grep -c .)
print "From AI0c Require Import ${AUD[*]}.\nSet Printing Width 1000." > $audit
for a in ${(f)used}; do print "About $a." >> $audit; done
loc=$(coqc -Q $H2 PS -Q . AI0c $audit 2>&1)
rm -f _audit.* ._audit.aux
res=$(print -r -- "$loc" | grep '^Expands to: ' | sed 's/^Expands to: //')
nres=$(print -r -- "$res" | grep -c .)
badloc=$(print -r -- "$res" | while read -r kind q; do
  [[ $kind == Constant ]] && print -r -- "$wl" | grep -qxF -- "$q" || print -r -- "$kind $q"; done)
if [[ -n $badloc ]]; then print -r -- "$badloc"; echo "FAIL: an assumption that is not one of Coq's primitives"; exit 1; fi
(( nres == nused )) || { echo "FAIL: $nused assumptions, $nres resolved"; exit 1; }
(( blocks == n && nsearch >= 300 )) || { echo "FAIL: audit covered $blocks of $n names"; exit 1; }
echo "audit: $nsearch constants in the ${#AUD} libraries and Check.v's $(( n - nsearch )) names, $blocks blocks, $closed closed; $nused assumptions used, all among the $nwl Primitive declarations"

# 5. The protocol tests discriminate: three wrong LoopRels proved wrong, eight wrong
#    retries refused by the loop table, each at the table's own check.
mutants/mutants.sh || { echo "FAIL: mutants"; exit 1; }
if (( ${#exc} )); then echo "ALL OK EXCEPT ${(j:; :)exc}"; else echo "ALL OK"; fi
