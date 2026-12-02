#!/usr/bin/env python3
"""Real Lean protocol/behavior controls; timings are not the U01 baseline.

Run under the repository writer lock after building U01Telemetry (and TacticSyntax
for --common). No builds are performed here; each control is a fresh -j1 process.
"""
import argparse
import io
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time
from u01_events import EventError, validate_worker

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = Path(__file__).parent / "fixtures/u01-telemetry.lean"
COVERAGE = "u01-lean-hooks-v1-partial-command"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--common", action="store_true", help="also measure the common kernelLemma hook")
    args = parser.parse_args()
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env.pop("SOLKEY_U01_TELEMETRY", None)
    with tempfile.TemporaryDirectory(prefix="u01-lean-control-") as temp:
        scratch = Path(temp)
        context = dict(schemaVersion=1, runId="control", selectionId="proof(True)", mode="certified", parentSpanId="supervisor")
        serial = 0

        def run(source, enabled=False, config=None):
            nonlocal serial
            serial += 1
            channel = scratch / str(serial)
            channel.mkdir()
            path = scratch / "Control.lean"
            path.write_text(source)
            current = dict(env)
            if enabled:
                current["SOLKEY_U01_TELEMETRY"] = config if config is not None else json.dumps(dict(context, directory=str(channel)))
            start = time.perf_counter_ns()
            process = subprocess.run(["lake", "--quiet", "--no-build", "lean", str(path), "--", "-j1", "-M8192", "--tstack=131072"],
                                     cwd=ROOT, env=current, capture_output=True, timeout=120)
            elapsed = (time.perf_counter_ns() - start) / 1e6
            return process, list(channel.glob("*.jsonl")), elapsed

        def events(paths):
            assert len(paths) == 1, paths
            raw = paths[0].read_bytes()
            first = json.loads(raw.splitlines()[0])
            # Protocol control only: real supervisor must independently register workers.
            identity = {key:first[key] for key in ("runId", "workerId", "clockId", "selectionId", "mode")}
            assert identity == dict(runId="control", workerId=paths[0].stem, clockId="lean-mono-nanos", selectionId="proof(True)", mode="certified")
            return validate_worker(io.BytesIO(raw), identity=identity, parent_span_id="supervisor", coverage_id=COVERAGE)

        source = FIXTURE.read_text()
        off, paths, _ = run(source)
        assert off.returncode == 0 and not paths, off.stderr.decode()
        on, paths, _ = run(source, True)
        assert (on.returncode, on.stdout, on.stderr) == (off.returncode, off.stdout, off.stderr)
        stream = events(paths)
        assert [e["phase"] for e in stream if e["event"] == "begin"] == ["prepare", "walk", "kernel", "close"]
        assert [e["outcome"] for e in stream if e["event"] == "end"] == ["ok", "ok", "ok", "error"]
        # Both asynchronous and synchronous declaration checking retain the same theorem.
        sync = source.replace("u01_control\n#print", "set_option Elab.async false in u01_control\n#print")
        sync_result, paths, _ = run(sync, True)
        assert (sync_result.returncode, sync_result.stdout, sync_result.stderr) == (off.returncode, off.stdout, off.stderr)
        events(paths)
        for config in ("{broken", json.dumps(dict(context, directory=str(scratch / "missing")))):
            bad, _, _ = run(source, True, config)
            assert (bad.returncode, bad.stdout) == (off.returncode, off.stdout)
            assert b"U01_TELEMETRY_ERROR:" in bad.stderr
        for tail in ("#u01_telemetry_finish\n", "u01_control\n"):
            late, paths, _ = run(source + tail, True)
            assert b"U01_TELEMETRY_ERROR:" in late.stderr
            try:
                events(paths)
            except EventError:
                pass
            else:
                raise AssertionError("post-finish use accepted")
        missing, paths, _ = run(source.replace("#u01_telemetry_finish", ""), True)
        assert missing.returncode == 0
        try:
            events(paths)
        except EventError:
            pass
        else:
            raise AssertionError("missing finish accepted")
        # Kernel rejection must remain rejection with either async policy.
        for asynchronous in ("true", "false"):
            invalid = source.replace("value := mkConst ``True.intro", "value := mkConst ``False.elim").replace("u01_control\n#print", f"set_option Elab.async {asynchronous} in u01_control\n#print")
            bad_off, _, _ = run(invalid)
            bad_on, _, _ = run(invalid, True)
            assert bad_off.returncode != 0 and bad_on.returncode == bad_off.returncode
            assert bad_on.stdout == bad_off.stdout and bad_on.stderr == bad_off.stderr
        measurements = {}
        if args.common:
            source = """import Solidity.Calculus.TacticSyntax
open Lean Meta Elab Command
-- Original kernelLemma body, retained only as a timing control.
def u01OriginalKernelLemma (type value : Expr) : MetaM Expr := do
  let n ← withOptions (Elab.async.set · false) <| mkAuxLemma [] type value
  return mkConst n
run_meta do
  for n in [:100] do
    let value := mkNatLit n
    discard <| Solidity.Derive.kernelLemma (← mkEq value value) (← mkEqRefl value)
#u01_telemetry_finish
"""
            observed = None
            for label, enabled in (("original-body", False), ("off", False), ("on", True)):
                values = []
                for _ in range(3):
                    result, paths, ms = run(source.replace("Solidity.Derive.kernelLemma", "u01OriginalKernelLemma") if label == "original-body" else source, enabled)
                    assert result.returncode == 0, (result.stdout + result.stderr).decode()
                    assert b"U01_TELEMETRY_ERROR:" not in result.stderr
                    output = (result.stdout, result.stderr)
                    if observed is None:
                        observed = output
                    else:
                        assert output == observed, "common-hook output changed"
                    if enabled:
                        stream = events(paths)
                        assert sum(e["event"] == "begin" and e["phase"] == "kernel" for e in stream) == 100
                    else:
                        assert not paths
                    values.append(ms)
                measurements[label] = dict(wallMs=values, medianWallMs=statistics.median(values))
        print(json.dumps(dict(status="PASS", boundary="protocol controls, not U01 acceptance or phase/process RSS", commonHook=measurements)))


if __name__ == "__main__":
    main()
