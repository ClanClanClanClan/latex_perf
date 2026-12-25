#!/usr/bin/env python3
"""The H.2 differential: the extracted model against the pinned binary, input by input.

Review A of H.2 (2026-09-30) ran 153 INITEX inputs through both; this is that harness,
committed and re-runnable, and the seed of H.4's. Each input is a file of terminal bytes
(inputs/NAME.tex, given to `pdftex -ini` on standard input) with an optional
inputs/NAME.spec that changes the run's environment, kpathsea values or clock (below).

usage:
  diff.py prepare --arch {arm64,amd64} --work DIR
      for every input, DIR/NAME/model.spec (the model's run identity, driver.ml's SPEC)
      and DIR/NAME/docker.env (the same environment for the binary, one NAME=VALUE per
      line, plus LP_CLOCK for the clock shim); DIR/inputs.txt lists the names
  diff.py model --arch A --work DIR --ps PS.EXE [--jobs N] [--timeout S] [--cap-mb M] [--only NAME...]
      runs the model on every prepared input: DIR/NAME/model/{driver.out,handle-*}; with
      --cap-mb, a run whose physical footprint (macOS: ri_phys_footprint, resident +
      compressed + swapped; Linux: VmRSS + VmSwap) exceeds M MB is killed and recorded as a resource
      limit (LIMIT), like the time-out
  (the binary side is the recipe in README.md: it starts the engine, which this
   repository's check_oracle_pin.py allows only inside _oracle.py)
  diff.py compare --arch A --work DIR [--write | --only NAME...]
      classifies every input, prints the totals, and with --write records
      results-A.tsv beside this file (the committed per-input results)

The run's identity. base.spec holds what every input shares: the command line, the
environment variables the modelled externals read, the kpathsea values
setupboundvariable reads (evidence/inirun/kpsevars.txt, the pdftex column), and eight
clock readings. NAME.spec lines change it: `env N=V` sets, `unenv N` removes, `kpse N=V`
sets, and any `clock` line replaces all of base.spec's readings. An `env` line naming a
kpathsea variable must come with the `kpse` line for it (kpathsea reads the environment
first), or prepare refuses. `charsigned` is the architecture's: 0 for arm64, 1 for amd64.

  diff.py binid --arch A --work DIR --name NAME
      the sha256 of what the binary side of NAME is given (stdin, docker.env, argv.txt, cwd/):
      the binary-side recipe records it as bin/identity.json before it starts the engine

Classes (compare; driver.out is read by its framing, parse_driver):
  IDENTICAL  the model exited with the binary's status, and its terminal output, its
             standard error, every file it wrote and its clock readings are the binary's
  STUCK      the model is Stuck (outside the tier); its reason is recorded, and everything it
             wrote before is a byte prefix of the binary's (stuck_prefix)
  LIMIT      the model hit a resource limit or the time-out: no result
  DIVERGENT  anything else: something differs (before a Stuck point too), the model returned
             instead of exiting, or driver.out is malformed: a fidelity failure
"""
import ctypes
import hashlib
import json
import os
import struct
import subprocess
import sys
import time
import re
import zlib
import shutil
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

H = Path(__file__).resolve().parent
INPUTS = H / "inputs"
IMAGE = "texlive/texlive@sha256:4984977ccf5afe883cb382d0163f267de0d029d140bb7a9e8f4c19f0b781d57b"


def opt(name, default=None):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def parse_spec(text: str):
    items = []
    for line in text.splitlines():
        if not line or line.startswith("#"):
            continue
        k, _, rest = line.partition(" ")
        items.append((k, rest))
    return items


FS_KEYS = ("fsfile", "fsexists", "fslist", "fsdir", "fsabsent")
ARCH = [None]     # the architecture being prepared


def resolve_blob(k, r, work):
    """fsfile PATH=@sha256:HEX: the bytes measured in the image (snapshot.py), kept in
    WORK/blobs/HEX; fetched from the image again (and checked) when missing. gzfile
    PATH=@sha256:HEX: the decompressed stream of the image's PATH (decompression is outside
    the model, TB-7), which must already be in WORK/blobs/HEX (h3/README.md: gunzip of the
    file kpsewhich names)"""
    if k == "gzfile" and "=@sha256:" in r:
        pth, h = r.split("=@sha256:", 1)
        b = work / "blobs" / h
        if not b.exists() or sha(b.read_bytes()) != h:
            sys.exit(f"{b}: the decompressed stream of {pth} is missing or not the recorded bytes")
        return (k, f"{pth}={b}")
    if k != "fsfile" or "=@sha256:" not in r:
        return (k, r)
    pth, h = r.split("=@sha256:", 1)
    b = work / "blobs" / h
    if not b.exists():
        subprocess.run([sys.executable, str(H / "snapshot.py"), "fetch", "--blobs", str(work / "blobs"),
                        "--arch", ARCH[0], f"{pth}={h}"], check=True)
    if sha(b.read_bytes()) != h:
        sys.exit(f"{b}: not the bytes the snapshot recorded")
    return (k, f"{pth}={b}")


def names():
    return sorted(p.stem for p in INPUTS.glob("*.tex"))


def _base(arch):
    # a line "ARCH:key rest" applies to that architecture's runs only (the two images' file
    # systems differ: texmf-var/ls-R lists the same names in another order)
    base = [(k.split(":", 1)[1], r) if ":" in k else (k, r) for k, r in parse_spec((H / "base.spec").read_text())
            if ":" not in k or k.split(":", 1)[0] == arch]
    kpse_names = {r.split("=", 1)[0] for k, r in base if k == "kpse"} | \
        {l.split("=", 1)[0] for l in (H.parent / "evidence/inirun/kpsevars.txt").read_text().splitlines()}
    return base, kpse_names


def _spec(n, base, kpse_names):
    """the run identity of input n before its working directory and blobs are added"""
    spec = list(base)
    extra = INPUTS / f"{n}.spec"
    if extra.exists():
        ex = parse_spec(extra.read_text())
        if any(k == "clock" for k, _ in ex):
            spec = [(k, r) for k, r in spec if k != "clock"]
        # checkpoint 3: a command line of its own (argv0 and every argv line replace base's)
        for key in ("argv0", "argv"):
            if any(k == key for k, _ in ex):
                spec = [(k, r) for k, r in spec if k != key]
        for k, r in ex:
            if k in ("env", "kpse"):
                nm = r.split("=", 1)[0]
                spec = [(k2, r2) for k2, r2 in spec if not (k2 == k and r2.split("=", 1)[0] == nm)]
                if k == "env" and nm in kpse_names and not any(
                        k3 == "kpse" and r3.split("=", 1)[0] == nm for k3, r3 in ex):
                    sys.exit(f"{n}.spec: env {nm} is a kpathsea variable; give its kpse line too")
                spec.append((k, r))
            elif k == "unenv":
                spec = [(k2, r2) for k2, r2 in spec if not (k2 == "env" and r2.split("=", 1)[0] == r)]
            elif k in ("clock", "argv0", "argv", "gzfile"):
                spec.append((k, r))
            elif k == "kfmt":
                f = r.split(" ", 1)[0]
                spec = [(k2, r2) for k2, r2 in spec if not (k2 == "kfmt" and r2.split(" ", 1)[0] == f)]
                spec.append((k, r))
            elif k in FS_KEYS:
                pth = r.split("=", 1)[0]
                spec = [(k2, r2) for k2, r2 in spec if not (k2 in FS_KEYS and r2.split("=", 1)[0] == pth)]
                spec.append((k, r))
            else:
                sys.exit(f"{n}.spec: unknown key {k}")
    return spec


def _cwd_files(n):
    fdir = INPUTS / f"{n}.files"
    return sorted(f.name for f in fdir.iterdir() if f.is_file()) if fdir.is_dir() else []


def _bin_texts(n, spec):
    """what the binary side is given: (docker.env text, argv.txt text, stdin bytes)"""
    clock = ",".join(r.replace(" ", ".", 1) for k, r in spec if k == "clock")
    for k, r in spec:   # the shim reads SEC.USEC: USEC must be the 6-digit fraction
        if k == "clock":
            s, u = r.split(" ")
            if not (u.isdigit() and len(u) == 6):
                sys.exit(f"{n}: clock {r}: write tv_usec with exactly 6 digits")
    env = [r for k, r in spec if k == "env"] + ([f"LP_CLOCK={clock}"] if clock else [])
    argv = "".join(r + "\n" for k, r in spec if k == "argv0") + "".join(r + "\n" for k, r in spec if k == "argv")
    return "".join(e + "\n" for e in env), argv, (INPUTS / f"{n}.tex").read_bytes()


def identity(env_text, argv_text, stdin, cwd):
    """the binary side's inputs, by sha256: cwd is [(name, bytes)] of the working directory's files"""
    return {"stdin": sha(stdin), "env": sha(env_text.encode()), "argv": sha(argv_text.encode()),
            "cwd": sha(b"".join(nm.encode() + b"\0" + sha(b).encode() + b"\n" for nm, b in sorted(cwd)))}


def expected_identity(arch, n):
    """what identity() must be for input n as `prepare --arch arch` writes it today (no blobs needed)"""
    base, kpse_names = _base(arch)
    env, argv, stdin = _bin_texts(n, _spec(n, base, kpse_names))
    return identity(env, argv, stdin, [(f, (INPUTS / f"{n}.files" / f).read_bytes()) for f in _cwd_files(n)])


def work_identity(d):
    """identity() of the files in WORK/NAME that a binary run is given"""
    cwd = [(p.name, p.read_bytes()) for p in (d / "cwd").iterdir() if p.is_file()] if (d / "cwd").is_dir() else []
    return identity((d / "docker.env").read_text(), (d / "argv.txt").read_text(), (d / "stdin").read_bytes(), cwd)


def prepare(arch, work):
    base, kpse_names = _base(arch)
    work.mkdir(parents=True, exist_ok=True)
    for n in names():
        spec = _spec(n, base, kpse_names)
        # the working directory's files: inputs/NAME.files/ (none: an empty directory)
        cwd = next(r for k, r in spec if k == "cwd")
        fdir = INPUTS / f"{n}.files"
        files = _cwd_files(n)
        spec.append(("fslist", f"{cwd}=" + "/".join(files)))
        d0 = work / n / "cwd"
        if d0.exists():
            shutil.rmtree(d0)
        d0.mkdir(parents=True)
        for f in files:
            (d0 / f).write_bytes((fdir / f).read_bytes())
            spec.append(("fsfile", f"{cwd}/{f}={d0 / f}"))
        spec = [resolve_blob(k, r, work) for k, r in spec]
        # the command line for the binary side (run_bin_argv.zsh): argv0, then each argument
        (work / n).mkdir(parents=True, exist_ok=True)
        env_text, argv_text, stdin = _bin_texts(n, spec)
        (work / n / "argv.txt").write_text(argv_text)
        spec.append(("charsigned", "1" if arch == "amd64" else "0"))
        d = work / n
        d.mkdir(exist_ok=True)
        (d / "model.spec").write_text("".join(f"{k} {r}\n" for k, r in spec))
        (d / "docker.env").write_text(env_text)
        (d / "stdin").write_bytes(stdin)
    (work / "inputs.txt").write_text("".join(n + "\n" for n in names()))
    (work / "prepared.json").write_text(json.dumps({"arch": arch, "image": IMAGE}) + "\n")
    print(f"prepared {len(names())} inputs for {arch} in {work}")


def footprint_mb(pid):
    """The process's physical footprint in MB, or None when it is gone."""
    if sys.platform == "darwin":
        # sys/resource.h rusage_info_v0: a 16-byte uuid, then 64-bit fields; ri_phys_footprint is the 8th
        buf = ctypes.create_string_buffer(256)
        if ctypes.CDLL("/usr/lib/libproc.dylib").proc_pid_rusage(pid, 0, buf) != 0:
            return None
        return struct.unpack_from("<Q", buf, 72)[0] / 1048576
    try:
        st = Path(f"/proc/{pid}/status").read_text()
    except OSError:
        return None
    kb = sum(int(x) for x in re.findall(r"^(?:VmRSS|VmSwap):\s+(\d+) kB", st, re.M))
    return kb / 1024


def run_capped(cmd, env, timeout, cap_mb, outf):
    """Run cmd with stdout+stderr to outf; kill it past timeout s or cap_mb MB.
    Returns (rc, peak_mb, why) where why is None, 'time-out' or 'memory cap'."""
    with open(outf, "wb") as fo:
        p = subprocess.Popen(cmd, stdout=fo, stderr=subprocess.STDOUT, env=env)
        t0, peak, why = time.time(), 0.0, None
        while p.poll() is None:
            if cap_mb:
                mb = footprint_mb(p.pid)
                if mb is not None:
                    peak = max(peak, mb)
                    if mb > cap_mb:
                        why = "memory cap"
            if why is None and time.time() - t0 > timeout:
                why = "time-out"
            if why:
                p.kill()
                p.wait()
                break
            time.sleep(1.0)
        return p.returncode, peak, why


def run_model(arch, work, ps, jobs, timeout, only, cap_mb=None):
    todo = only or (work / "inputs.txt").read_text().split()
    ps_sha = sha(Path(ps).read_bytes())

    def one(n):
        d = work / n
        m = d / "model"
        m.mkdir(exist_ok=True)
        for f in m.glob("handle-*"):
            f.unlink()
        env = dict(os.environ, PS_DUMPDIR=str(m), PS_PROCNAMES=str(Path(ps).parent.parent / "procnames.txt"))
        t0 = time.time()
        rc, peak, why = run_capped([ps, "4000000000", str(d / "model.spec"), str(d / "stdin")], env, timeout,
                                   cap_mb, m / "driver.out")
        wall = time.time() - t0
        if why:
            with open(m / "driver.out", "ab") as fo:
                fo.write(b"\nRESULT: model resource limit: " + why.encode() + b"\n")
            rc = -1
        (m / "run.json").write_text(json.dumps({"ps_sha256": ps_sha, "input": work_identity(d), "rc": rc,
                                                "wall_s": round(wall, 2),
                                                "load1": os.getloadavg()[0], "cap_mb": cap_mb,
                                                "peak_footprint_mb": round(peak) if cap_mb else None}) + "\n")
        return n, wall

    with ThreadPoolExecutor(jobs) as ex:
        for n, w in ex.map(one, todo):
            print(f"{n} {w:.1f}s", flush=True)


PRINT_MAX = 65536    # driver.ml prints a longer stream as NOT_PRINTED; its bytes are only in handle-H
NOT_PRINTED = b"(longer than 65536 bytes: not printed; see PS_DUMPDIR)\n"
LIMIT_LINE = b"RESULT: model resource limit: "


def parse_driver(raw: bytes, disk: dict, rc: int):
    """driver.out, read by its own framing (C-168), exactly as driver.ml writes it:
      `--- file handle H = NAME` for each file, `--- stdin bytes not read: N`,
      `--- clock readings used: X of Y`;
      for each stream, none when the model wrote nothing, `--- handle H (K bytes)` and then
      exactly K bytes and a newline, or the line NOT_PRINTED when K > 65536;
      `RESULT: ...` and `TIME: ...`, the last two lines.
    disk is {H: bytes}, the handle-H files of the same run: they must be the same streams, and
    they hold the long ones' bytes. rc is the run's exit status (run.json).
    Returns (result, handles {H: NAME}, streams {H: bytes}, clock_used); a run that stopped at a
    resource limit (killed by diff.py: rc -1; the driver's own: rc 3) returns its last line and
    None three times. Anything else raises ValueError."""
    if rc in (-1, 3):
        last = raw.rstrip(b"\n").rsplit(b"\n", 1)[-1]
        if not last.startswith(LIMIT_LINE):
            raise ValueError(f"exit status {rc} without a resource-limit line")
        return last[len(b"RESULT: "):].decode("latin-1"), None, None, None
    if rc != 0:
        raise ValueError(f"the driver ended with status {rc}")

    pos = 0

    def line(what):
        nonlocal pos
        j = raw.find(b"\n", pos)
        if j < 0:
            raise ValueError(f"{what}: no line")
        t, pos = raw[pos:j].decode("latin-1"), j + 1
        return t

    handles = {}
    t = line("header")
    while t.startswith("--- file handle "):
        h, sep, nm = t[len("--- file handle "):].partition(" = ")
        if not sep or not h.isdigit() or h in handles:
            raise ValueError(f"header: {t!r}")
        handles[h] = nm
        t = line("header")
    if not re.fullmatch(r"--- stdin bytes not read: \d+", t):
        raise ValueError(f"header: unexpected line {t!r}")
    t = line("header")
    m = re.fullmatch(r"--- clock readings used: (\d+) of \d+", t)
    if not m:
        raise ValueError(f"header: unexpected line {t!r}")
    clock = m.group(1)

    streams = {}
    while raw.startswith(b"--- handle ", pos):
        t = line("handle")
        m = re.fullmatch(r"--- handle (\d+) \((\d+) bytes\)", t)
        if not m:
            raise ValueError(f"handle line {t[:60]!r}")
        h, k = m.group(1), int(m.group(2))
        if h in streams:
            raise ValueError(f"handle {h} printed twice")
        if h not in disk:
            raise ValueError(f"handle {h}: no handle-{h} file")
        if len(disk[h]) != k:
            raise ValueError(f"handle {h}: {k} bytes stated, {len(disk[h])} in handle-{h}")
        shown = NOT_PRINTED if k > PRINT_MAX else disk[h] + b"\n"
        if not raw.startswith(shown, pos):
            raise ValueError(f"handle {h}: what follows is not its {k} bytes")
        streams[h], pos = disk[h], pos + len(shown)
    if set(disk) != set(streams):
        raise ValueError(f"handle files not printed: {sorted(set(disk) - set(streams))}")

    res, tm = line("result"), line("time")
    if not res.startswith("RESULT: ") or not re.fullmatch(r"TIME: [0-9.]+ s", tm) or pos != len(raw):
        raise ValueError(f"tail: {res[:60]!r}, {tm[:60]!r}, {len(raw) - pos} bytes after")
    return res[len("RESULT: "):], handles, streams, clock


SIGNAL_RC = (134, 136, 137, 139)   # the binary killed by SIGABRT, SIGFPE, SIGKILL, SIGSEGV (128 + n)


def stuck_prefix(mstreams, bstreams, brc):
    """C-169: every stream the model wrote before it was Stuck must be a byte prefix of the
    binary's. mstreams/bstreams: {label: bytes}; a model file the binary did not write fails.
    Returns (ok, note)."""
    notes, vac = [], True
    for lab, mb in sorted(mstreams.items()):
        if mb:
            vac = False
        bb = bstreams.get(lab)
        if bb is None:
            if mb:
                return False, f"{lab}: written by the model only"
            continue
        if bb.startswith(mb):
            continue
        if brc in SIGNAL_RC and mb.startswith(bb):
            notes.append(f"{lab}: the binary's (cut by signal {brc - 128}) is a prefix of the model's")
            continue
        if lab.endswith(".fmt") and bb[:2] == b"\x1f\x8b":
            d = zlib.decompressobj(31)
            try:
                u = d.decompress(bb)
            except zlib.error:
                u = b""
            if u.startswith(mb):
                notes.append(f"{lab}: a prefix of the binary's decompressed stream")
                continue
        return False, f"{lab}: model {len(mb)} B is not a prefix of the binary's {len(bb)} B"
    if vac:
        return True, "prefix (vacuous: the model wrote nothing)"
    return True, "prefix" + (" (" + "; ".join(notes) + ")" if notes else "")


def files_col(files):
    return ",".join(f"{k}={sha(v)[:16]}" for k, v in sorted(files.items())) or "-"


HDR = ["input", "class", "binary_rc", "model_result", "binary_stdout_sha256_16", "binary_files_sha256_16",
       "binary_clock_readings", "reason", "ps_exe_sha256_16", "model_stdout_sha256_16", "model_files_sha256_16",
       "stuck_prefix", "bin_stdin_sha256_16", "bin_env_sha256_16", "bin_argv_sha256_16", "bin_cwd_sha256_16",
       "bin_exe_sha256_16", "bin_run_date"]


def compare(arch, work, write, only=None):
    rows = []
    for n in only or (work / "inputs.txt").read_text().split():
        d = work / n
        m, b = d / "model", d / "bin"
        raw = (m / "driver.out").read_bytes()
        run = json.loads((m / "run.json").read_text())
        ps_sha = run["ps_sha256"]
        disk = {p.name[len("handle-"):]: p.read_bytes() for p in m.glob("handle-*")}
        brc = int((b / "rc").read_text().strip())
        # the binary's working directory after the run (after), and that less the files that are as they
        # were before it (bfiles); the same rule drops a file the model wrote again with the same bytes
        cwdf = {p.name: p.read_bytes() for p in (d / "cwd").iterdir()} if (d / "cwd").is_dir() else {}
        changed = lambda fs: {nm: v for nm, v in fs.items() if cwdf.get(nm) != v}
        after = {p.name: p.read_bytes() for p in (b / "w").iterdir() if p.is_file()}
        bfiles = changed(after)
        if any(p.is_dir() for p in (b / "w").iterdir()):
            sys.exit(f"{n}: the binary's working directory has a subdirectory, which compare does not read")
        bclock = len((b / "clock.log").read_text().splitlines()) if (b / "clock.log").exists() else 0
        bout, berr = (b / "out").read_bytes(), (b / "err").read_bytes()
        ident = json.loads((b / "identity.json").read_text()) if (b / "identity.json").exists() else {}
        # both sides must have read the input that is there now
        if not ident == run.get("input") == work_identity(d):
            sys.exit(f"{n}: the binary or the model ran on another version of this input: run it again")
        bexe = (b / "exe.sha256").read_text().strip() if (b / "exe.sha256").exists() else "-"
        bdate = (b / "date").read_text().strip() if (b / "date").exists() else "-"
        mout = mfiles = None
        try:
            res, hnames, streams, mclock = parse_driver(raw, disk, run["rc"])
            if hnames is not None:
                rd = lambda h: streams.get(h, b"")
                mfiles = {nm: rd(h) for h, nm in hnames.items()}
                mout = rd("1")
        except ValueError as e:
            res, hnames, mclock = f"no result (driver.out malformed: {e})", None, "?"
        why, pre = "", "-"
        if res.startswith("exit ") and hnames is not None:
            same = (int(res.split()[1]) == brc and rd("1") == bout and rd("2") == berr and changed(mfiles) == bfiles)
            cls = "IDENTICAL" if same else "DIVERGENT"
            why = "" if same else ";".join(
                x for x, bad in (("rc", int(res.split()[1]) != brc), ("stdout", rd("1") != bout),
                                 ("stderr", rd("2") != berr), ("files", changed(mfiles) != bfiles)) if bad)
            if cls == "IDENTICAL" and mclock != str(bclock):
                cls, why = "DIVERGENT", f"clock readings used: model {mclock}, binary {bclock}"
        elif res.startswith("stuck") and hnames is not None:
            names = json.loads((H.parent / "evidence" / "manifest.json").read_text())["proc_names"]
            parts = res[len("stuck: "):].split(" > ")
            why = " > ".join(names[int(x)] if x.isdigit() else x for x in parts)
            ms = {"stdout": rd("1"), "stderr": rd("2"), **{f"file {nm}": v for nm, v in mfiles.items()}}
            bs = {"stdout": bout, "stderr": berr, **{f"file {nm}": v for nm, v in after.items()}}
            ok, pre = stuck_prefix(ms, bs, brc)
            cls = "STUCK" if ok else "DIVERGENT"
            if not ok:
                why = f"before it was Stuck ({why}): {pre}"
                pre = "NOT A PREFIX"
        elif res.startswith("model resource limit"):
            cls, why = "LIMIT", res
        else:
            # `RESULT: returned` (the binary never returns from main), or no parseable result
            cls, why = "DIVERGENT", res
        rows.append([n, cls, str(brc), res.split(":")[0] if cls != "IDENTICAL" else res, sha(bout)[:16],
                     files_col(bfiles), f"{bclock}", why.replace("\t", " "), ps_sha[:16],
                     sha(mout)[:16] if mout is not None else "-", files_col(changed(mfiles)) if mfiles is not None else "-",
                     pre, *(ident.get(k, "-")[:16] for k in ("stdin", "env", "argv", "cwd")), bexe[:16], bdate])
    tot = {}
    for r in rows:
        tot[r[1]] = tot.get(r[1], 0) + 1
    print(arch, len(rows), "inputs:", ", ".join(f"{k} {v}" for k, v in sorted(tot.items())))
    for r in rows:
        if r[1] in ("DIVERGENT", "LIMIT"):
            print("  ", r[1], r[0], r[7])
    if write:
        (H / f"results-{arch}.tsv").write_text("\t".join(HDR) + "\n" + "".join("\t".join(r) + "\n" for r in rows))
        print("wrote", H / f"results-{arch}.tsv")
    return rows


def main():
    cmd, arch, work = sys.argv[1], opt("--arch"), Path(opt("--work", ""))
    if arch not in ("arm64", "amd64") or not str(work):
        sys.exit(__doc__)
    if cmd == "prepare":
        ARCH[0] = arch
        prepare(arch, work)
    elif cmd == "model":
        only = sys.argv[sys.argv.index("--only") + 1:] if "--only" in sys.argv else None
        cap = opt("--cap-mb")
        run_model(arch, work, opt("--ps"), int(opt("--jobs", "4")), int(opt("--timeout", "900")), only,
                  int(cap) if cap else None)
    elif cmd == "binid":
        # what the binary-side recipe records before it starts the engine (bin/identity.json)
        print(json.dumps(work_identity(work / opt("--name")), sort_keys=True))
    elif cmd == "compare":
        only = sys.argv[sys.argv.index("--only") + 1:] if "--only" in sys.argv else None
        if only and "--write" in sys.argv:
            sys.exit("--write records every input: no --only with it")
        compare(arch, work, "--write" in sys.argv, only)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
