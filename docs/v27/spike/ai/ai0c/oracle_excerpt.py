# VERBATIM from 15c59737:scripts/tools/_oracle.py by gen_loop_table.py --extract; do not edit.
# sha256 of the text below this line: 5f90c52ba16fa73cc5a72a53570ccd1644e04f6013f8cd771ba8424579b7eb54
MAX_PASSES = 3
PROTOCOL_CLOCK = "real"

@dataclass
class OracleRun:
    rc: int            # -1 on timeout
    passes: int
    pdf: bool
    timed_out: bool

    @property
    def compiles(self) -> bool:
        return self.rc == 0 and self.pdf

def run_to_fixpoint(self, work: Path, toplevel: str, env: dict | None,
                        timeout: int, max_passes: int = MAX_PASSES,
                        clock: str = PROTOCOL_CLOCK) -> OracleRun:
        """The recorded protocol; see diff_real_roots.run_to_fixpoint's
        docstring for why each step exists."""
        work = Path(work)
        # Each pass's PDF/log is its own: run_pdflatex clears them (C-95).

        # The PDF verdict is the LAST pass's (the authoritative one), from
        # its own terminal output and log (pdf_written, C-99); a timed-out
        # pass has none.
        passes = 0
        r = None
        for _ in range(max_passes):
            r = self.run_pass(work, toplevel, env, timeout, clock=clock)
            passes += 1
            if r.timed_out:
                return OracleRun(-1, passes, False, True)
            if r.rc == 0:
                break
        if r.rc != 0:
            return OracleRun(r.rc, passes, r.pdf, False)
        r = self.run_pass(work, toplevel, env, timeout, clock=clock)
        passes += 1
        if r.timed_out:
            return OracleRun(-1, passes, False, True)
        return OracleRun(r.rc, passes, r.pdf, False)
