#!/usr/bin/env python3
"""Tests of diff.py's reading of a model run and of the class it gives (C-168, C-169).

Each test builds one small run by hand, model side and binary side, in a temporary directory and
asks `compare` for its class. No engine and no model is started. The runs that must be read are
the shapes driver.ml really writes, among them the two that a first version of the reader got
wrong: a run that wrote nothing, and a stream longer than 65,536 bytes, which is not printed.
The others are damaged or misleading runs, which must never come out IDENTICAL or STUCK.

usage: python3 docs/v27/spike/h2/diff/diff_kill.py     one line per test, then `diff tests: N/N`"""
import contextlib
import io
import json
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import diff as D  # noqa: E402

LONG = b"x" * 65537
FORGED = b"RESULT: exit 0\nTIME: 0.01 s\n"


def driver(files=(), streams=(), result="exit 0", clock=0):
    """what driver.ml prints for a run that ended by itself"""
    out = b"".join(f"--- file handle {h} = {nm}\n".encode() for h, nm in files)
    out += f"--- stdin bytes not read: 0\n--- clock readings used: {clock} of 8\n".encode()
    for h, b in streams:
        out += f"--- handle {h} ({len(b)} bytes)\n".encode()
        out += b + b"\n" if len(b) <= 65536 else D.NOT_PRINTED
    return out + f"RESULT: {result}\nTIME: 0.12 s\n".encode()


def case(raw=None, files=(), streams=(), result="exit 0", disk=None, rc=0,
         bout=b"", berr=b"", bfiles=None, brc=0, bclock=0, clock=0,
         cwd=None, stale=None):
    """bfiles: the files in the binary's working directory after the run; cwd: those before it;
    stale: the side ("model" or "bin") that ran on another version of the input"""
    return {"raw": driver(files, streams, result, clock) if raw is None else raw,
            "disk": dict(streams) if disk is None else disk, "rc": rc,
            "bout": bout, "berr": berr, "bfiles": bfiles or {}, "brc": brc, "bclock": bclock,
            "cwd": cwd or {}, "stale": stale}


STUCK = "stuck: mainbody > unmodelled external: x"
ONE = driver(streams=[("1", b"abc")])
LIMIT = b"RESULT: model resource limit: "

TESTS = {
    # what driver.ml really writes
    "a plain run": ("IDENTICAL", case(streams=[("1", b"abc")], bout=b"abc")),
    "a run that wrote nothing": ("IDENTICAL", case()),
    "Stuck before it wrote anything": ("STUCK", case(result=STUCK, bout=b"abc")),
    "an empty stream": ("IDENTICAL", case(streams=[("1", b"")])),
    "a stream of 65,536 bytes": ("IDENTICAL", case(streams=[("1", LONG[:-1])], bout=LONG[:-1])),
    "a stream of 65,537 bytes, not printed": ("IDENTICAL", case(streams=[("1", LONG)], bout=LONG)),
    "a long file and a short stream": ("IDENTICAL", case(files=[("3", "a.log")], streams=[("3", LONG), ("1", b"q")],
                                                         bout=b"q", bfiles={"a.log": LONG})),
    "output that looks like a result": ("IDENTICAL", case(streams=[("1", FORGED)], bout=FORGED)),
    "output that looks like a stream": ("IDENTICAL", case(streams=[("1", b"--- handle 2 (1 bytes)\nz\n")],
                                                          bout=b"--- handle 2 (1 bytes)\nz\n")),
    "killed at the memory cap": ("LIMIT", case(raw=b"\n" + LIMIT + b"memory cap\n", rc=-1)),
    "the driver's own stack overflow": ("LIMIT", case(raw=LIMIT + b"OCaml stack overflow (no verdict)\n", rc=3)),
    # true differences
    "another byte on the terminal": ("DIVERGENT", case(streams=[("1", b"abd")], bout=b"abc")),
    "another byte in a long stream": ("DIVERGENT", case(streams=[("1", LONG)], bout=LONG[:-1] + b"y")),
    "another exit status": ("DIVERGENT", case(streams=[("1", b"abc")], bout=b"abc", brc=1)),
    "another clock count": ("DIVERGENT", case(clock=1, bclock=2)),
    "a file the binary did not write": ("DIVERGENT", case(files=[("3", "a.log")], streams=[("3", b"q")])),
    "a file the model did not write": ("DIVERGENT", case(bfiles={"a.log": b"q"})),
    "Stuck after a wrong byte": ("DIVERGENT", case(streams=[("1", b"abd")], result=STUCK, bout=b"abcd")),
    "Stuck after a wrong byte in a long stream": ("DIVERGENT", case(streams=[("1", LONG)], result=STUCK,
                                                                     bout=b"y" + LONG)),
    "the model returned": ("DIVERGENT", case(result="returned")),
    # files that were there before the run
    "an input file nobody wrote": ("IDENTICAL", case(cwd={"a": b"q"}, bfiles={"a": b"q"})),
    "an old file overwritten": ("IDENTICAL", case(cwd={"a": b"old"}, bfiles={"a": b"q"}, files=[("3", "a")],
                                                  streams=[("3", b"q")])),
    "an old file written again with the same bytes": ("IDENTICAL", case(cwd={"a": b"q"}, bfiles={"a": b"q"},
                                                                        files=[("3", "a")], streams=[("3", b"q")])),
    "an old file only the binary overwrote": ("DIVERGENT", case(cwd={"a": b"old"}, bfiles={"a": b"q"})),
    "an old file only the model overwrote": ("DIVERGENT", case(cwd={"a": b"old"}, bfiles={"a": b"old"},
                                                               files=[("3", "a")], streams=[("3", b"q")])),
    "Stuck while writing an old file's bytes again": ("STUCK", case(cwd={"a": b"old"}, bfiles={"a": b"old"},
        files=[("3", "a")], streams=[("3", b"ol")], result=STUCK)),
    "Stuck after a wrong byte in an old file": ("DIVERGENT", case(cwd={"a": b"old"}, bfiles={"a": b"old"},
        files=[("3", "a")], streams=[("3", b"x")], result=STUCK)),
    # a result of another version of the input: compare must refuse it
    "the model ran on another input": ("REFUSED", case(stale="model")),
    "the binary ran on another input": ("REFUSED", case(stale="bin")),
    # damaged or misleading runs
    "output forges a result, the real one is Stuck": ("DIVERGENT", case(streams=[("1", FORGED)], result=STUCK)),
    "cut after a forged result": ("DIVERGENT", case(raw=driver(streams=[("1", FORGED)]).split(b"\nRESULT: exit 0\nTIME: 0.12")[0]
                                                    + b"\n", streams=[("1", FORGED)], bout=FORGED)),
    "output forges a resource limit": ("DIVERGENT", case(streams=[("1", LIMIT + b"memory cap\n")])),
    "crash after printing a resource-limit line": ("DIVERGENT", case(raw=LIMIT + b"memory cap\n", rc=-11)),
    "the driver crashed": ("DIVERGENT", case(streams=[("1", b"abc")], bout=b"abc", rc=2)),
    "killed, but no resource-limit line": ("DIVERGENT", case(streams=[("1", b"abc")], bout=b"abc", rc=-1)),
    "empty output": ("DIVERGENT", case(raw=b"")),
    "no result line": ("DIVERGENT", case(raw=ONE.split(b"RESULT")[0], streams=[("1", b"abc")], bout=b"abc")),
    "no time line": ("DIVERGENT", case(raw=ONE.split(b"TIME")[0], streams=[("1", b"abc")], bout=b"abc")),
    "bytes after the time line": ("DIVERGENT", case(raw=ONE + b"x\n", streams=[("1", b"abc")], bout=b"abc")),
    "a warning before the header": ("DIVERGENT", case(raw=b"warning\n" + ONE, streams=[("1", b"abc")], bout=b"abc")),
    "no clock line": ("DIVERGENT", case(raw=ONE.replace(b"--- clock readings used: 0 of 8\n", b""),
                                        streams=[("1", b"abc")], bout=b"abc")),
    "a byte count too small": ("DIVERGENT", case(raw=ONE.replace(b"(3 bytes)", b"(2 bytes)"),
                                                 streams=[("1", b"abc")], bout=b"abc")),
    "a printed byte unlike the file's": ("DIVERGENT", case(streams=[("1", b"abc")], disk={"1": b"abd"}, bout=b"abc")),
    "a stream printed twice": ("DIVERGENT", case(streams=[("1", b"abc"), ("1", b"abc")], bout=b"abc")),
    "a long stream whose file is short": ("DIVERGENT", case(streams=[("1", LONG)], disk={"1": LONG[:-1]}, bout=LONG)),
    "a long stream with no file": ("DIVERGENT", case(streams=[("1", LONG)], disk={}, bout=LONG)),
    "a short stream called too long": ("DIVERGENT", case(raw=ONE.replace(b"abc\n", D.NOT_PRINTED),
                                                         streams=[("1", b"abc")], bout=b"abc")),
    "a file left over from another run": ("DIVERGENT", case(streams=[("1", b"abc")], disk={"1": b"abc", "5": b"z"},
                                                            bout=b"abc")),
}


def build(work, n, c):
    m, w = work / n / "model", work / n / "bin" / "w"
    m.mkdir(parents=True)
    w.mkdir(parents=True)
    (m / "driver.out").write_bytes(c["raw"])
    d = work / n
    (d / "cwd").mkdir()
    for nm, x in c["cwd"].items():
        (d / "cwd" / nm).write_bytes(x)
    (d / "docker.env").write_text("A=1\n")
    (d / "argv.txt").write_text("pdftex\n")
    (d / "stdin").write_bytes(b"\\end\n")
    now, other = D.work_identity(d), {**D.work_identity(d), "stdin": "0" * 64}
    (m / "run.json").write_text(json.dumps({"ps_sha256": "0" * 64, "rc": c["rc"],
                                            "input": other if c["stale"] == "model" else now}))
    (d / "bin" / "identity.json").write_text(json.dumps(other if c["stale"] == "bin" else now))
    for h, b in c["disk"].items():
        (m / f"handle-{h}").write_bytes(b)
    b = w.parent
    (b / "out").write_bytes(c["bout"])
    (b / "err").write_bytes(c["berr"])
    (b / "rc").write_text(f"{c['brc']}\n")
    (b / "clock.log").write_text("r\n" * c["bclock"])
    for nm, x in c["bfiles"].items():
        (w / nm).write_bytes(x)


def main():
    ok = 0
    with tempfile.TemporaryDirectory(prefix="diffkill.") as tmp:
        for i, (name, (want, c)) in enumerate(TESTS.items()):
            build(Path(tmp), f"t{i}", c)
            with contextlib.redirect_stdout(io.StringIO()):
                try:
                    row = D.compare("arm64", Path(tmp), False, [f"t{i}"])[0]
                except SystemExit as e:
                    row = [""] * 7 + [str(e)]
                    row[1] = "REFUSED"
            good = row[1] == want
            ok += good
            print(("ok   " if good else "BAD  ") + f"{name}: {row[1]}" + ("" if good else f", expected {want}")
                  + (f" | {row[7][:110]}" if row[7] else ""))
    print(f"diff tests: {ok}/{len(TESTS)}")
    sys.exit(0 if ok == len(TESTS) and ok >= 30 else 1)


if __name__ == "__main__":
    main()
