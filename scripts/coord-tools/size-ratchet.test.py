#!/usr/bin/env python3
"""size-ratchet.py and its gate.sh step on a small repository, with a stub Lake that records
the change it is given; then size-ratchet.lean itself, when Lake is installed."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TOOL = "scripts/coord-tools/size-ratchet.py"
TABLE = "scripts/coord-tools/size-ratchet.tsv"
LAKE = """#!/usr/bin/env bash
[ "$1" = lean ] || { echo build >> "$STUB/events"; exit 0; }
cp "${@: -1}" "$STUB/change"; echo "$VERDICT"
"""
PINS = """/--
info: open Solidity.Goals.a ← Solidity.a plan p
proved Solidity.Goals.b ← Solidity.b plan p
-/
"""


class Fixture(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root, self.stub = Path(tmp.name) / "repo", Path(tmp.name) / "stub"
        (self.stub / "bin").mkdir(parents=True)
        for name, text in (("lake", LAKE), ("node", "#!/bin/sh\n")):
            (self.stub / "bin" / name).write_text(text)
            (self.stub / "bin" / name).chmod(0o755)
        for name in ("gate.sh", "gate-process-receipt.py", "size-ratchet.py", "size-ratchet.lean"):
            self.write(f"scripts/coord-tools/{name}", (HERE / name).read_text())
        self.write("scripts/lean-budget/check.py", (ROOT / "scripts/lean-budget/check.py").read_text())
        for name in ("check-private-paths.sh", "check-evidence-files.sh", "ci/checks-fast.sh",
                     "coord-tools/controls-classify.py"):
            self.write(f"scripts/{name}", "")
        self.write("Solidity/Yul.lean", "1\n2\n")
        self.write("Solidity/Yul/A.lean", "1\n2\n3\n")
        self.write("Solidity/Examples/Goals/G.lean", PINS)
        self.env = {k: v for k, v in os.environ.items() if not k.startswith(("GATE_", "GIT_", "LAKE_"))}
        self.env.update(PATH=f"{self.stub}/bin{os.pathsep}{self.env['PATH']}", STUB=str(self.stub),
                        VERDICT="admitted", GATE_BASE="base", GATE_LOGS=str(self.stub / "logs"))
        self.git("init", "-q", "-b", "work")
        self.commit("start")
        self.run_ok("python3", "-B", TOOL, "update", "--decision", "first")
        self.commit("table")
        self.git("branch", "base")

    def write(self, name, text):
        (self.root / name).parent.mkdir(parents=True, exist_ok=True)
        (self.root / name).write_text(text)

    def run_in(self, *command, **env):
        return subprocess.run(command, cwd=self.root, env={**self.env, **env}, text=True, capture_output=True)

    def run_ok(self, *command):
        done = self.run_in(*command)
        self.assertEqual(done.returncode, 0, done.stderr)

    def git(self, *args):
        self.run_ok("git", "-c", "user.name=fixture", "-c", "user.email=fixture@example.invalid",
                    "-c", "commit.gpgsign=false", *args)

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)

    def check(self, code, said="", **env):
        done = self.run_in("python3", "-B", TOOL, "check", **env)
        self.assertEqual(done.returncode, code, done.stdout + done.stderr)
        self.assertIn(said, done.stdout + done.stderr)
        return (self.stub / "change").read_text().splitlines() if (self.stub / "change").exists() else []


class Check(Fixture):
    def test_records(self):
        """Both trees, the pinned open goals and the named goals reach the verdict."""
        self.write("Solidity/Yul/A.lean", "1\n")
        self.write("Solidity/Hash/New.lean", "1\n2\n")  # untracked
        self.write("Solidity/Scratch/S.lean", "1\n")
        self.git("commit", "-q", "--allow-empty", "-m", "x\n\nLean-Goal: a")
        records = self.check(0, "Hash: +2 lines (0 at the merge base, 2 now, 0 in the baseline)",
                             GATE_TASK_GOAL="Solidity.Goals.b")
        self.assertEqual([r.split("\t") for r in records if ".Examples." not in r], [
            ["base", "Solidity.Yul", "2"], ["base", "Solidity.Yul.A", "3"],
            ["head", "Solidity.Hash.New", "2"], ["head", "Solidity.Yul", "2"], ["head", "Solidity.Yul.A", "1"],
            ["open", "Solidity.Goals.a"], ["advances", "Solidity.Goals.a"], ["advances", "Solidity.Goals.b"]])

    def test_goal_opened_by_the_change_does_not_count(self):
        self.write("Solidity/Examples/Goals/G.lean", PINS.replace("proved", "open"))
        self.assertNotIn("open\tSolidity.Goals.b", self.check(0))

    def test_uncommitted_merge_names_its_goal(self):
        self.git("checkout", "-q", "-b", "lane")
        self.write("Solidity/Yul/A.lean", "1\n2\n3\n4\n")
        self.commit("lane\n\nLean-Goal: Solidity.Goals.a")
        self.git("checkout", "-q", "base")
        self.git("merge", "-q", "--no-ff", "--no-commit", "lane")
        self.assertIn("advances\tSolidity.Goals.a", self.check(0))

    def test_uncommitted_merge_of_master_adds_no_growth_or_goal(self):
        self.git("checkout", "-q", "-b", "lane")
        self.commit("lane")
        self.git("checkout", "-q", "base")
        self.write("Solidity/Yul/A.lean", "1\n2\n3\n4\n")
        self.commit("master\n\nLean-Goal: a")
        self.git("checkout", "-q", "lane")
        self.git("merge", "-q", "--no-ff", "--no-commit", "base")
        records = self.check(0)
        self.assertIn("base\tSolidity.Yul.A\t4", records)
        self.assertNotIn("advances\tSolidity.Goals.a", records)

    def test_verdict_is_the_exit_status(self):
        self.check(1, "names no open goal", VERDICT="refused")
        self.check(2, "printed ''", VERDICT="")

    def test_table_changes_only_by_a_decision(self):
        update = lambda decision: self.run_ok("python3", "-B", TOOL, "update", "--decision", decision)
        table = self.root / TABLE
        self.write("Solidity/Yul/A.lean", "1\n")
        self.commit("cut")
        self.check(0)
        for decision in ("first", "because"):
            update(decision)
            self.check(1, "without a new decision")
        update("H1")
        self.check(0)
        table.write_text(table.read_text().replace("Yul\t3", "Yul\t9"))
        self.check(1, "does not state the line counts")
        table.unlink()
        self.check(1, "is missing")

    def test_gate_refuses_before_the_build(self):
        self.write("Solidity/Yul/A.lean", "1\n2\n3\n4\n")
        for verdict, code, status in (("refused", 1, "FAIL"), ("admitted", 0, "PASS")):
            done = self.run_in("bash", "scripts/coord-tools/gate.sh", "touched", VERDICT=verdict,
                               GATE_SIZE_RATCHET="1")
            self.assertEqual(done.returncode, code, done.stdout + done.stderr)
            rows = [r.split("\t")[:2] for r in (self.stub / "logs/gates.tsv").read_text().splitlines()]
            self.assertIn([status, "size-ratchet"], rows)
            self.assertEqual((self.stub / "events").exists(), verdict == "admitted")

    def test_gate_fails_without_the_script(self):
        (self.root / TOOL).unlink()
        done = self.run_in("bash", "scripts/coord-tools/gate.sh", "touched", GATE_SIZE_RATCHET="1")
        self.assertEqual(done.returncode, 1)

    def test_gate_step_is_opt_in(self):
        self.write("Solidity/Yul/A.lean", "1\n2\n3\n4\n")
        done = self.run_in("bash", "scripts/coord-tools/gate.sh", "touched", VERDICT="refused")
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assertNotIn("size-ratchet", (self.stub / "logs/gates.tsv").read_text())


@unittest.skipUnless(shutil.which("lake"), "Lake is not installed")
class Verdict(unittest.TestCase):
    def verdict(self, *records):
        with tempfile.TemporaryDirectory() as tmp:
            change = Path(tmp) / "change"
            change.write_text("".join(r.replace(" ", "\t") + "\n" for r in records))
            checker = str(HERE / "size-ratchet.lean")
            return subprocess.run(["lake", "lean", checker, "--", "--run", checker, str(change)], cwd=ROOT, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout.strip()

    def test_lean_verdict(self):
        base, grown = "base Solidity.Yul.A 3", "head Solidity.Yul.B 4"
        cleanup = "Solidity.Goals.sizeRatchetGated"
        self.assertEqual(self.verdict(base, "head Solidity.Yul 1", "head Solidity.Yul.B 2"), "admitted")
        self.assertEqual(self.verdict(base, grown), "refused")
        self.assertEqual(self.verdict(base, "head Solidity.Hash.A 1"), "refused")
        self.assertEqual(self.verdict(base, grown, "open g", "advances g"), "admitted")
        self.assertEqual(self.verdict(base, grown, "open g", "advances h"), "refused")
        self.assertEqual(self.verdict(base, grown, f"open {cleanup}", f"advances {cleanup}"), "refused")


if __name__ == "__main__":
    unittest.main()
