#!/usr/bin/env python3
"""Writes the test documents of AI-0c part 2 into ./battery/ and the list battery.tsv.
Six documents are the existing ones (copied unchanged from witnesses6/); the others are
written here. Each generated file starts with a comment line saying what it probes."""
import os, shutil, sys
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, 'battery'); os.makedirs(out, exist_ok=True)
FILL = ("The quick brown fox jumps over the lazy dog while the five boxing wizards jump "
        "quickly and a mad boxer shot a quick gloved jab to the jaw of his dizzy opponent "
        "before the sphinx of black quartz could judge my vow in the quiet evening air.")
def doc(pre, body):
    return "\\documentclass{article}\n" + pre + "\\begin{document}\n" + body + "\\end{document}\n"
def fill(n):
    return "".join("\\filler\\par\n" for _ in range(n))
FILLDEF = "\\newcommand\\filler{" + FILL + "}\n"
AT = "\\makeatletter\n"
D = []   # (id, class, simplest?, what it probes, text)
def add(i, c, what, text, simplest=False): D.append((i, c, simplest, what, "% " + what + "\n" + text))
# ---------------- class A: settles through \immediate\write to the .aux
add('a01-one-run', 'A', "writes a flag to the .aux at once and never reads it: settles after one run",
    doc(AT, "\\immediate\\write\\@auxout{\\gdef\\string\\zzflag{1}}\nok\n"), simplest=True)
LEVEL = ("\\ifx\\zzlevel\\undefined \\def\\zzlevel{0}\\fi\n"
         "\\immediate\\write\\@auxout{\\gdef\\string\\zzlevel{\\the\\numexpr\\zzlevel+1\\relax}}\n")
add('a02-three-runs', 'A', "a counter in the .aux; an error while it is below 2: two failing runs, then success",
    doc(AT, LEVEL + "\\ifnum\\zzlevel<2 \\GenericError{}{A2 witness: level \\zzlevel}{}{}\\fi\nok\n"))
add('a03-fails-at-third', 'A', "the same counter, error while below 3: the third run still fails, a fourth would not",
    doc(AT, LEVEL + "\\ifnum\\zzlevel<3 \\GenericError{}{A3 witness: level \\zzlevel}{}{}\\fi\nok\n"))
add('a04-confirm-fails', 'A', "the first run compiles and writes a flag; the confirming run reads it and fails",
    doc(AT, "\\immediate\\write\\@auxout{\\gdef\\string\\zzflag{1}}\n"
            "\\ifx\\zzflag\\undefined\\else \\GenericError{}{A4 witness: flag set}{}{}\\fi\nok\n"))
add('a05-write-after-error', 'A', "the error comes before the write, so a failed run leaves no flag",
    doc(AT, "\\ifx\\zzflag\\undefined \\GenericError{}{A5 witness: flag missing}{}{}\\fi\n"
            "\\immediate\\write\\@auxout{\\gdef\\string\\zzflag{1}}\nok\n"))
add('a06-deferred-not-shipped', 'A', "a write that is NOT immediate, and an error before any page is finished",
    doc(AT, "\\write\\@auxout{\\gdef\\string\\zzflag{1}}\n"
            "\\ifx\\zzflag\\undefined \\GenericError{}{A6 witness: flag missing}{}{}\\fi\nok\n"))
add('a07-deferred-shipped', 'A', "a write that is NOT immediate, a finished page, then the error",
    doc(AT, "\\write\\@auxout{\\gdef\\string\\zzflag{1}}\nok\\clearpage\n"
            "\\ifx\\zzflag\\undefined \\GenericError{}{A7 witness: flag missing}{}{}\\fi\nok\n"))
add('a08-three-runs-long', 'A', "a02 after forty paragraphs of text (several pages)",
    doc(AT + FILLDEF, fill(40) + LEVEL + "\\ifnum\\zzlevel<2 \\GenericError{}{A8 witness: level \\zzlevel}{}{}\\fi\nok\n"))
# ---------------- class B: the .aux never settles
add('b01-q1', 'B', "the oscillating document of the project's records: text only when the label is unknown",
    doc("", "\\expandafter\\ifx\\csname r@a\\endcsname\\relax x\\fi\\label{a}\n"), simplest=True)
add('b02-toggle', 'B', "a flag written only when it is absent: the .aux alternates, every run compiles",
    doc(AT, "\\ifx\\zzflag\\undefined \\immediate\\write\\@auxout{\\gdef\\string\\zzflag{1}}\\fi\nok\n"))
add('b03-toggle-error-when-set', 'B', "the same flag, and an error when it is present",
    doc(AT, "\\ifx\\zzflag\\undefined \\immediate\\write\\@auxout{\\gdef\\string\\zzflag{1}}"
            "\\else \\GenericError{}{B3 witness: flag set}{}{}\\fi\nok\n"))
add('b04-toggle-error-when-unset', 'B', "the same flag, and an error when it is absent",
    doc(AT, "\\ifx\\zzflag\\undefined \\immediate\\write\\@auxout{\\gdef\\string\\zzflag{1}}"
            "\\GenericError{}{B4 witness: flag missing}{}{}\\fi\nok\n"))
add('b05-period-three', 'B', "a counter that cycles 0, 1, 2, 0 and an error at 0 only",
    doc(AT, "\\ifx\\zzlevel\\undefined \\def\\zzlevel{0}\\fi\n"
            "\\ifnum\\zzlevel<2 \\immediate\\write\\@auxout{\\gdef\\string\\zzlevel{\\the\\numexpr\\zzlevel+1\\relax}}\\fi\n"
            "\\ifnum\\zzlevel=0 \\GenericError{}{B5 witness: level 0}{}{}\\fi\nok\n"))
add('b06-growing', 'B', "each run writes a longer line than the one it read",
    doc(AT, "\\ifx\\zzgrow\\undefined \\def\\zzgrow{}\\fi\n"
            "\\immediate\\write\\@auxout{\\gdef\\string\\zzgrow{\\zzgrow x}}\nok\n"))
OSC = ("\\@ifundefined{r@a}{\\def\\zzp{1}}{\\edef\\zzp{\\expandafter\\zzsecond\\r@a}}\n")
OSCPRE = AT + "\\def\\zzsecond#1#2#3#4#5{#2}\n"
add('b07-page-oscillation', 'B', "a label that moves between page 1 and page 2 from one run to the next; every run compiles",
    doc(OSCPRE, OSC + "\\ifnum\\zzp=1 \\vspace*{\\textheight}\\fi\nline one\\par\nline two\\label{a}\n"))
add('b08-page-oscillation-error', 'B', "the same moving label, and an error when the .aux says page 2",
    doc(OSCPRE, OSC + "\\ifnum\\zzp=1 \\vspace*{\\textheight}\\fi\n"
                      "\\ifnum\\zzp=2 \\GenericError{}{B8 witness: label on page 2}{}{}\\fi\nline one\\par\nline two\\label{a}\n"))
# ---------------- class C: \thepage, the footer, \markboth redefined in the body
add('c01-thepage-harmless', 'C', "\\thepage redefined in the body to plain text",
    doc("", "ok\\renewcommand\\thepage{x}\n"))
add('c02-oddfoot-undefined', 'C', "the page footer redefined in the body to an undefined command",
    doc(AT, "ok\\def\\@oddfoot{\\zzz}\n"))
add('c03-oddfoot-harmless', 'C', "the page footer redefined in the body to plain text",
    doc(AT, "ok\\def\\@oddfoot{\\hfil foot\\hfil}\n"))
add('c04-thepage-group-one-par', 'C', "\\thepage made undefined inside a group that closes within the only paragraph",
    doc("", "{\\renewcommand\\thepage{\\zzz}ok}\n"))
add('c05-thepage-group-two-pars', 'C', "\\thepage made undefined inside a group that holds two paragraphs",
    doc("", "{\\renewcommand\\thepage{\\zzz}a\\par\nb\\par}\n"))
add('c06-thepage-long-fail', 'C', "\\thepage made undefined, then forty paragraphs (several pages)",
    doc(FILLDEF, "\\renewcommand\\thepage{\\zzz}\n" + fill(40)))
add('c07-thepage-long-harmless', 'C', "\\thepage redefined to roman numerals, then forty paragraphs",
    doc(FILLDEF, "\\renewcommand\\thepage{\\roman{page}}\n" + fill(40)))
P2 = "\\renewcommand\\thepage{\\ifnum\\value{page}>1 \\zzz\\fi\\arabic{page}}\n"
add('c08-fails-on-page-two-one-line', 'C', "\\thepage fails from page 2 on; the document has one line",
    doc("", P2 + "ok\n"))
add('c09-fails-on-page-two-two-pars', 'C', "\\thepage fails from page 2 on; the document has two short paragraphs",
    doc("", P2 + "a\\par\nb\n"))
add('c10-mark-protected-undefined', 'C', "a running head, set in the body, that holds a protected undefined command",
    doc("\\pagestyle{myheadings}\n", "\\markboth{\\protect\\zzz}{\\protect\\zzz}ok\n"))
add('c11-mark-undefined', 'C', "a running head, set in the body, that holds an undefined command without \\protect",
    doc("\\pagestyle{myheadings}\n", "\\markboth{\\zzz}{\\zzz}ok\n"))
add('c12-mark-harmless', 'C', "a running head, set in the body, with plain text",
    doc("\\pagestyle{myheadings}\n", "\\markboth{left}{right}ok\n"))
add('c13-mark-long', 'C', "forty paragraphs; the 30th sets a running head with a protected undefined command",
    doc("\\pagestyle{myheadings}\n" + FILLDEF, fill(29) + "\\markright{\\protect\\zzz}\\filler\\par\n" + fill(10)))
# ---------------- class D: \label, \ref, \pageref with protected undefined commands
add('d01-label-ref-plain', 'D', "an ordinary label and reference",
    doc("", "\\label{a}ok \\ref{a}\n"))
add('d02-label-undefined', 'D', "a label whose key holds an undefined command without \\protect",
    doc("", "\\label{a\\zzz}ok\n"))
add('d03-ref-protected-undefined', 'D', "a reference whose key holds a protected undefined command",
    doc("", "ok \\ref{a\\protect\\zzz}\n"))
add('d04-pageref-protected-undefined', 'D', "a page reference whose key holds a protected undefined command",
    doc("", "ok \\pageref{a\\protect\\zzz}\n"))
CL = AT + "\\def\\@currentlabel{\\protect\\zzz}\n"
add('d05-labeltext-protected-ref', 'D', "the text a label stores is a protected undefined command, and \\ref prints it",
    doc(CL, "\\label{a}ok \\ref{a}\n"))
add('d06-labeltext-protected-pageref', 'D', "the same stored text, but only \\pageref is used",
    doc(CL, "\\label{a}ok \\pageref{a}\n"))
add('d07-label-protected-long', 'D', "forty paragraphs; the 35th holds the label of the existing document h2-label",
    doc(FILLDEF, fill(34) + "\\label{a\\protect\\zzz}\\filler\\par\n" + fill(5)))
add('d08-pageref-long', 'D', "forty paragraphs; an ordinary label in the 35th and a page reference to it at the start",
    doc(FILLDEF, "See page \\pageref{a}.\\par\n" + fill(34) + "\\label{a}\\filler\\par\n" + fill(5)))
add('d09-ref-unknown', 'D', "a reference to a label that does not exist",
    doc("", "ok \\ref{nolabel}\n"))
add('d10-label-twice', 'D', "the same label twice",
    doc("", "\\label{a}\\label{a}ok\n"))
add('d11-error-if-label-on-page-two', 'D', "two lines, a label in the second, and an error when the .aux says the label is on page 2",
    doc(OSCPRE, OSC + "\\ifnum\\zzp=2 \\GenericError{}{D11 witness: label on page 2}{}{}\\fi\nline one\\par\nline two\\label{a}\n"))
# ---------------- class E: \catcode changes inside the argument of \emph, \textbf, \label
add('e01-textbf-catcode', 'E', "the existing document m2-catcode with \\textbf",
    doc("", "\\textbf{\\catcode`\\e=12 \\relaxe}\n"))
add('e02-textbf-recut', 'E', "the existing document m2-recut with \\textbf",
    doc("", "\\textbf{\\catcode`\\e=12 \\relax e}\n"))
add('e03-label-catcode', 'E', "the existing document m2-catcode with \\label",
    doc("", "\\label{\\catcode`\\e=12 \\relaxe}ok\n"))
add('e04-label-recut', 'E', "the existing document m2-recut with \\label",
    doc("", "\\label{\\catcode`\\e=12 \\relax e}ok\n"))
add('e05-emph-percent', 'E', "the argument makes % an ordinary character; a % follows inside the argument",
    doc("", "\\emph{\\catcode`\\%=12 %}\nx}\n"))
add('e06-emph-global-dollar', 'E', "the argument makes $ an ordinary character for good; a $ follows the argument",
    doc("", "\\emph{\\global\\catcode`\\$=12 }$\n"))
add('e07-emph-local-dollar', 'E', "the argument makes $ an ordinary character inside the group only; math follows",
    doc("", "\\emph{\\catcode`\\$=12 }$x$\n"))
add('e08-textbf-local-then-word', 'E', "the argument changes the letter q inside the group only; \\relaxq follows",
    doc("", "\\textbf{\\catcode`\\q=12 }\\relaxq\n"))
add('e09-textbf-global-then-word', 'E', "the argument changes the letter q for good; \\relaxq follows",
    doc("", "\\textbf{\\global\\catcode`\\q=12 }\\relaxq\n"))
add('e10-emph-catcode-long', 'E', "the existing document m2-catcode after forty paragraphs",
    doc(FILLDEF, fill(40) + "\\emph{\\catcode`\\e=12 \\relaxe}\n"))
GIVEN = [('h1-multipass','A',False,"existing: a flag in the .aux; the first run fails, the second compiles"),
         ('h2-thepage','C',False,"existing: \\thepage made undefined in the preamble"),
         ('h2-thepage-body','C',True,"existing: \\thepage made undefined in the body"),
         ('h2-label','D',True,"existing: a label whose key holds a protected undefined command"),
         ('m2-catcode','E',True,"existing: \\catcode change inside the argument of \\emph, then \\relaxe"),
         ('m2-recut','E',False,"existing: the same argument as a wrong re-reading would cut it")]
rows = []
for i, c, s, what in GIVEN:
    shutil.copyfile(os.path.join(here, 'witnesses6', i + '.tex'), os.path.join(out, i + '.tex'))
    rows.append((i, c, 'existing', 'simplest' if s else '', what))
for i, c, s, what, text in D:
    open(os.path.join(out, i + '.tex'), 'w').write(text)
    rows.append((i, c, 'new', 'simplest' if s else '', what))
rows.sort(key=lambda r: (r[1], r[2] != 'existing', r[0]))
with open(os.path.join(here, 'battery.tsv'), 'w') as f:
    f.write("id\tsituation\torigin\tsimplest of its situation\twhat it probes\n")
    for r in rows: f.write("\t".join(r) + "\n")
print(len(rows), "documents;", sum(1 for r in rows if r[2] == 'new'), "new;",
      {c: sum(1 for r in rows if r[1] == c) for c in 'ABCDE'})
