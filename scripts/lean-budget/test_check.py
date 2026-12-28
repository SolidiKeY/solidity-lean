#!/usr/bin/env python3
"""Self-test of check.py on throwaway fixture repositories (run: python3 -B scripts/lean-budget/test_check.py)."""
import importlib.util, json, os, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("lb_check", os.path.join(HERE, "check.py"))
check = importlib.util.module_from_spec(spec); spec.loader.exec_module(check)
FULL = dict(check.load_allow(os.path.join(HERE, "allow.json")), cap=50)  # small cap so the fixtures stay small
# The frozen-area and cap fixtures predate the import-closure budget; they run without it.
CFG = {k: v for k, v in FULL.items() if k != "closure"}
# The closure fixtures enforce the area rule; REPORT is the committed report-only setting.
ON = dict(FULL, closure=dict(FULL["closure"], require_goal=True))
REPORT = dict(FULL, closure=dict(FULL["closure"], require_goal=False))

REGISTER = 'ROOTS=[\n    ("Solidity.lean",".","Solidity",[],[]),\n]\n'


def g(*a, cwd):
    return subprocess.run(["git", *a], cwd=cwd, check=True, capture_output=True, text=True,
                          env=dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
                                   GIT_COMMITTER_EMAIL="t@t")).stdout.strip()


class Fixture(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.d = self.tmp.name
        g("init", "-q", "-b", "master", cwd=self.d)
        self.write("scripts/coord-tools/register.sh", REGISTER)
        self.write("Solidity/Backend/Old.lean", 100)
        self.write("Solidity/Lowering/L.lean", 40)
        self.write("Solidity/Core.lean", 10)
        self.base = self.commit("base")
        self.old = os.getcwd(); os.chdir(self.d)

    def tearDown(self): os.chdir(self.old); self.tmp.cleanup()

    def write(self, path, n):
        p = os.path.join(self.d, path); os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w") as f: f.write(n if isinstance(n, str) else "".join(f"-- {i}\n" for i in range(n)))

    def mv(self, a, b):
        os.makedirs(os.path.dirname(os.path.join(self.d, b)), exist_ok=True); g("mv", a, b, cwd=self.d)

    def commit(self, msg):
        g("add", "-A", cwd=self.d); g("commit", "-q", "--allow-empty", "-m", msg, cwd=self.d)
        return g("rev-parse", "HEAD", cwd=self.d)

    def run_check(self):
        ok, rep = check.evaluate(self.base, "HEAD", CFG)
        return ok, "\n".join(rep)

    def test_frozen_growth_fails(self):
        self.write("Solidity/Backend/Old.lean", 110); self.commit("grow")
        ok, rep = self.run_check()
        self.assertFalse(ok); self.assertIn("frozen area Backend", rep); self.assertIn("grew by 10", rep)
        self.assertIn("Lean-Budget: <step-id>", rep)

    def test_trailer_passes(self):
        self.write("Solidity/Backend/Passes/P.lean", 30); self.write("Solidity/Backend/Passes/XControls.lean", 30)
        self.commit("grow passes\n\nLean-Budget: b1-backend-endpoint")
        self.commit("later")
        ok, rep = self.run_check(); self.assertTrue(ok, rep)

    def test_trailer_only_exempts_its_globs(self):
        self.write("Solidity/Lowering/L.lean", 41); self.commit("x\n\nLean-Budget: b1-backend-endpoint")
        ok, rep = self.run_check(); self.assertFalse(ok); self.assertIn("frozen area Lowering", rep)

    def test_trailer_on_merge_commit_counts(self):
        g("checkout", "-q", "-b", "lane", cwd=self.d)
        self.write("Solidity/Semantics/S.lean", 80); self.commit("lane work")
        g("checkout", "-q", "master", cwd=self.d)
        g("merge", "-q", "--no-ff", "lane", "-m", "Merge lane\n\nLean-Budget: w3-panic-codes", cwd=self.d)
        ok, rep = self.run_check(); self.assertTrue(ok, rep)

    def test_unknown_step_fails(self):
        self.commit("x\n\nLean-Budget: no-such-step")
        ok, rep = self.run_check(); self.assertFalse(ok); self.assertIn("unknown Lean-Budget", rep)

    def test_cap_enforced(self):
        self.write("Solidity/Theory/T.lean", 51); self.commit("big")
        ok, rep = self.run_check(); self.assertFalse(ok); self.assertIn("exceed the per-merge cap 50 by 1", rep)

    def test_cap_at_limit_passes(self):
        self.write("Solidity/Theory/T.lean", 50); self.commit("ok")
        ok, rep = self.run_check(); self.assertTrue(ok, rep)

    def test_shrink_passes(self):
        self.write("Solidity/Backend/Old.lean", 20); self.write("Solidity/Theory/T.lean", 80); self.commit("shrink")
        ok, rep = self.run_check(); self.assertTrue(ok, rep)  # net -80 + 80 = 0

    def test_rename_into_frozen_grows_it(self):
        self.mv("Solidity/Core.lean", "Solidity/Lowering/Core.lean"); self.commit("mv in")
        ok, rep = self.run_check(); self.assertFalse(ok); self.assertIn("Lowering", rep)

    def test_move_out_of_frozen_passes(self):
        self.mv("Solidity/Lowering/L.lean", "Solidity/Shared/L.lean"); self.commit("mv out")
        ok, rep = self.run_check(); self.assertTrue(ok, rep)

    def test_generated_root_not_counted(self):
        self.write("Solidity.lean", 500); self.commit("root")
        ok, rep = self.run_check(); self.assertTrue(ok, rep)

    def test_controls_frozen_anywhere(self):
        self.write("Solidity/Theory/FooControls.lean", 5); self.commit("c")
        ok, rep = self.run_check(); self.assertFalse(ok); self.assertIn("Controls", rep)

    def test_cli_exit_codes(self):
        self.write("Solidity/Lowering/L.lean", 45); self.commit("grow")
        allow = os.path.join(self.d, "allow.json")
        with open(allow, "w") as f: json.dump(CFG, f)
        r = subprocess.run([sys.executable, "-B", os.path.join(HERE, "check.py"), "--base", self.base, "--allow", allow],
                           capture_output=True, text=True, cwd=self.d)
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr); self.assertIn("lean-budget: FAIL", r.stdout)


    def test_per_merge_not_aggregated(self):
        allow = os.path.join(self.d, "allow.json")
        with open(allow, "w") as f: json.dump(CFG, f)
        for i, n in ((1, 30), (2, 30)):  # two merges of +30 each: each under cap 50, sum 60 over it
            g("checkout", "-q", "-b", f"l{i}", cwd=self.d); self.write(f"Solidity/T{i}.lean", n); self.commit(f"l{i}")
            g("checkout", "-q", "master", cwd=self.d); g("merge", "-q", "--no-ff", f"l{i}", "-m", f"m{i}", cwd=self.d)
        run = lambda *x: subprocess.run([sys.executable, "-B", os.path.join(HERE, "check.py"), "--base", self.base,
                                         "--allow", allow, *x], capture_output=True, text=True, cwd=self.d)
        self.assertEqual(run("--per-merge").returncode, 0)
        self.assertEqual(run().returncode, 1)
        # an oversized merge is not hidden by a later shrink in the same push
        g("checkout", "-q", "-b", "l3", cwd=self.d); self.write("Solidity/Big.lean", 80); self.commit("l3")
        g("checkout", "-q", "master", cwd=self.d); g("merge", "-q", "--no-ff", "l3", "-m", "m3", cwd=self.d)
        g("rm", "-q", "Solidity/Big.lean", "Solidity/T1.lean", "Solidity/T2.lean", cwd=self.d); self.commit("shrink")
        self.assertEqual(run().returncode, 0); self.assertEqual(run("--per-merge").returncode, 1)

    def test_strict_aggregate_boundaries(self):
        path = "Solidity/Backend/CompilerOptimizerDomain/Controls.lean"
        for n, expected in ((50, True), (51, False)):
            self.write(path, n); self.commit("O1\n\nLean-Budget: o1-optimizer-domain")
            ok, rep = self.run_check(); self.assertEqual(ok, expected, rep)
            self.assertIn(f"strict aggregate non-generated Lean lines +{n}", rep)

    def test_strict_mixed_paths(self):
        self.write("Solidity/Backend/CompilerOptimizerDomain/P.lean", 30)
        self.write("Solidity/Theory/T.lean", 21)
        self.commit("O1\n\nLean-Budget: o1-optimizer-domain")
        ok, rep = self.run_check(); self.assertFalse(ok, rep)
        self.assertIn("FAIL strict aggregate non-generated Lean lines +51", rep)

    def test_strict_generated_growth(self):
        self.write("Solidity/Backend/CompilerOptimizerDomain/P.lean", 50)
        self.write("Solidity.lean", 1)
        self.commit("O1\n\nLean-Budget: o1-optimizer-domain")
        ok, rep = self.run_check(); self.assertFalse(ok, rep)
        self.assertIn("FAIL strict aggregate including generated Lean lines +51", rep)

    def test_strict_generated_shrink_cannot_offset(self):
        self.write("Solidity.lean", 1); self.base = self.commit("root baseline")
        self.write("Solidity.lean", 0)
        self.write("Solidity/Backend/CompilerOptimizerDomain/P.lean", 51)
        self.commit("O1\n\nLean-Budget: o1-optimizer-domain")
        ok, rep = self.run_check(); self.assertFalse(ok, rep)
        self.assertIn("FAIL strict aggregate non-generated Lean lines +51", rep)
        self.assertIn("ok strict aggregate including generated Lean lines +50", rep)

    def test_strict_keeps_other_frozen_areas(self):
        self.write("Solidity/Lowering/L.lean", 41)
        self.commit("O1\n\nLean-Budget: o1-optimizer-domain")
        ok, rep = self.run_check(); self.assertFalse(ok, rep)
        self.assertIn("FAIL frozen area Lowering", rep)

    def test_strict_opt_in_absent_retains_legacy(self):
        self.write("Solidity/Backend/CompilerOptimizerDomain/P.lean", 51)
        self.commit("O1\n\nLean-Budget: o1-optimizer-domain")
        cfg = dict(CFG); del cfg["strict_aggregate_steps"]
        ok, rep = check.evaluate(self.base, "HEAD", cfg); self.assertTrue(ok, rep)

    def test_strict_merge_and_per_merge(self):
        path = "Solidity/Backend/CompilerOptimizerDomain/P.lean"
        g("checkout", "-q", "-b", "lane", cwd=self.d)
        self.write(path, 51); self.commit("work")
        g("checkout", "-q", "master", cwd=self.d)
        g("merge", "-q", "--no-ff", "lane", "-m",
          "Merge O1\n\nLean-Budget: o1-optimizer-domain", cwd=self.d)
        ok, rep = self.run_check(); self.assertFalse(ok, rep)
        self.assertIn("FAIL strict aggregate", rep)
        self.write(path, 0); self.commit("shrink")
        ok, rep = self.run_check(); self.assertTrue(ok, rep)
        allow = os.path.join(self.d, "allow.json")
        with open(allow, "w") as f: json.dump(CFG, f)
        r = subprocess.run([sys.executable, "-B", os.path.join(HERE, "check.py"),
                            "--base", self.base, "--allow", allow, "--per-merge"],
                           capture_output=True, text=True)
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        self.assertIn("FAIL strict aggregate", r.stdout)

    def test_invalid_strict_selector(self):
        allow = os.path.join(self.d, "allow.json")
        for selector in ("o1-optimizer-domain", [42], ["unknown"], None):
            with self.subTest(selector=selector):
                with open(allow, "w") as f:
                    json.dump(dict(CFG, strict_aggregate_steps=selector), f)
                with self.assertRaisesRegex(ValueError, "strict_aggregate_steps"):
                    check.load_allow(allow)


    def test_yul_stateful_exact_registration_and_cap(self):
        self.write("Solidity/Yul/StatefulRun.lean", 25)
        self.write("Solidity/Yul/StatefulImport.lean", 25)
        self.commit("H2237\n\nLean-Budget: yul-stateful-run")
        ok, rep = self.run_check(); self.assertTrue(ok, rep)
        self.write("Solidity/Yul/StatefulImport.lean", 26)
        self.commit("one line over cap")
        ok, rep = self.run_check(); self.assertFalse(ok, rep)
        self.assertIn("FAIL strict aggregate non-generated Lean lines +51", rep)

    def test_yul_stateful_keeps_other_yul_frozen(self):
        self.write("Solidity/Yul/Unrelated.lean", 1)
        self.commit("H2237\n\nLean-Budget: yul-stateful-run")
        ok, rep = self.run_check(); self.assertFalse(ok, rep)
        self.assertIn("FAIL frozen area Yul", rep)


    def test_frozen_controls_registration_keeps_aggregate_cap(self):
        # Exact-file registration for the one-line frozen proof restoration.
        path = "Solidity/Backend/FailurePaths/Controls.lean"
        self.write(path, 1)
        self.commit("restore frozen proof\n\nLean-Budget: x1ae-h62-native-checks-entrypoint-rest")
        ok, rep = self.run_check(); self.assertTrue(ok, rep)
        self.assertIn("strict aggregate non-generated Lean lines +1", rep)
        self.write(path, 51); self.commit("exceeds aggregate cap")
        ok, rep = self.run_check(); self.assertFalse(ok, rep)
        self.assertIn("FAIL strict aggregate non-generated Lean lines +51", rep)

    def test_frozen_controls_registration_keeps_neighbors_frozen(self):
        self.write("Solidity/Backend/FailurePaths/OtherControls.lean", 1)
        self.commit("outside registered Controls path\n\nLean-Budget: x1ae-h62-native-checks-entrypoint-rest")
        ok, rep = self.run_check(); self.assertFalse(ok, rep)
        self.assertIn("FAIL frozen area Backend", rep)
        self.assertIn("FAIL frozen area Controls", rep)


    def test_power_relational_registration_keeps_aggregate_cap(self):
        path = "Solidity/Examples/Lowering/Sim/UncheckedV2/PowerCaptureRelationalControls.lean"
        self.write(path, 50)
        self.commit("exact-path admission\n\nLean-Budget: ls3u-power-capture-relational-controls")
        ok, rep = self.run_check(); self.assertTrue(ok, rep)
        self.assertIn("strict aggregate non-generated Lean lines +50", rep)
        self.write("Solidity/Theory/Companion.lean", 1); self.commit("one additional line")
        ok, rep = self.run_check(); self.assertFalse(ok, rep)
        self.assertIn("FAIL strict aggregate non-generated Lean lines +51", rep)

    def test_power_relational_registration_keeps_neighbors_frozen(self):
        self.write("Solidity/Examples/Lowering/Sim/UncheckedV2/OtherControls.lean", 1)
        self.commit("unrelated control\n\nLean-Budget: ls3u-power-capture-relational-controls")
        ok, rep = self.run_check(); self.assertFalse(ok, rep)
        self.assertIn("FAIL frozen area Controls", rep)


GOALS = """import Solidity.Tools.Goal
namespace Solidity.Goals
open Solidity.Goal
/-- doc -/
@[goal Solidity.Bench.corpus "bc-step"]
def benchGoal : Prop := Unstated
@[goal Solidity.Finish.project_finished "fl" ← benchGoal
    otherGoal]
def projectFinished : Prop := benchGoal
@[goal Solidity.Correctness.Lowering.lowerLoops_correct "e1-loops"]
def lowerLoopsCorrect : Prop := Unstated
end Solidity.Goals
"""


class ClosureFixture(unittest.TestCase):
    """The import-closure budget (allow.json `closure`) on a fixture repository."""
    write, commit, tearDown = Fixture.write, Fixture.commit, Fixture.tearDown

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.d = self.tmp.name
        g("init", "-q", "-b", "master", cwd=self.d)
        self.write("scripts/coord-tools/register.sh", REGISTER)
        self.write("Solidity/Finish/Verifier.lean", "import Solidity.Calc.Core\n-- proof\n")
        self.write("Solidity/Calc/Core.lean", "/- doc /- nested -/ -/\nimport Init\ntheorem x : True := trivial\n")
        self.write("SolkeyTestSuite.lean", "import Solidity.TestSuite.R\n")
        self.write("Solidity/TestSuite/R.lean", 10)
        self.write("Solidity/Goals/Bench.lean", GOALS)
        self.write("Solidity/Correctness/Lowering/A.lean", 40)
        self.write("Solidity/Examples/E.lean", 40)
        self.write("Solidity/Lowering/L.lean", 40)
        self.base = self.commit("base")
        self.old = os.getcwd(); os.chdir(self.d)

    def run_check(self, cfg=None):
        ok, rep = check.evaluate(self.base, "HEAD", cfg or ON)
        return ok, "\n".join(rep)

    def grow(self, path, extra, msg="grow"):
        with open(os.path.join(self.d, path), "a") as f: f.write("".join(f"-- {i}\n" for i in range(extra)))
        self.commit(msg)

    def test_closure_module_free(self):
        self.grow("Solidity/Calc/Core.lean", 20)
        ok, rep = self.run_check(); self.assertTrue(ok, rep); self.assertIn("free net +20 over 1", rep)

    def test_testsuite_closure_free(self):
        self.grow("Solidity/TestSuite/R.lean", 20)
        ok, rep = self.run_check(); self.assertTrue(ok, rep)

    def test_correctness_growth_needs_goal(self):
        self.grow("Solidity/Correctness/Lowering/A.lean", 5)
        ok, rep = self.run_check(); self.assertFalse(ok)
        self.assertIn("FAIL budgeted area Solidity/Correctness grew by 5 line(s) over its merge-base size 40", rep)
        self.assertIn("Lean-Goal: <goal>", rep)

    def test_examples_growth_needs_goal(self):
        self.grow("Solidity/Examples/E.lean", 1)
        ok, rep = self.run_check(); self.assertFalse(ok); self.assertIn("budgeted area Solidity/Examples", rep)

    def test_named_goal_allows_growth(self):
        for name in ("benchGoal", "Solidity.Goals.benchGoal"):
            with self.subTest(name=name):
                self.grow("Solidity/Correctness/Lowering/A.lean", 5, f"work\n\nLean-Goal: {name}")
                ok, rep = self.run_check(); self.assertTrue(ok, rep)
                self.assertIn("advances Solidity.Goals.benchGoal", rep)

    def test_goal_trailer_on_merge_commit_counts(self):
        g("checkout", "-q", "-b", "lane", cwd=self.d)
        self.grow("Solidity/Examples/E.lean", 5, "lane work")
        g("checkout", "-q", "master", cwd=self.d)
        g("merge", "-q", "--no-ff", "lane", "-m", "Merge lane\n\nLean-Goal: benchGoal", cwd=self.d)
        ok, rep = self.run_check(); self.assertTrue(ok, rep)

    def test_parked_goal_refused(self):
        self.grow("Solidity/Correctness/Lowering/A.lean", 5, "work\n\nLean-Goal: projectFinished")
        ok, rep = self.run_check(); self.assertFalse(ok); self.assertIn("is parked", rep)
        self.assertIn("FAIL budgeted area Solidity/Correctness", rep)

    def test_lowering_goal_refused(self):
        self.grow("Solidity/Correctness/Lowering/A.lean", 5, "work\n\nLean-Goal: lowerLoopsCorrect")
        ok, rep = self.run_check(); self.assertFalse(ok); self.assertIn("lowerLoopsCorrect (Solidity.Goals.lowerLoopsCorrect) is parked", rep)
        self.assertIn("FAIL budgeted area Solidity/Correctness", rep)

    def test_unknown_goal_refused(self):
        self.commit("x\n\nLean-Goal: noSuchGoal")
        ok, rep = self.run_check(); self.assertFalse(ok); self.assertIn("names no @[goal]", rep)

    def test_goal_does_not_lift_frozen_or_cap(self):
        self.grow("Solidity/Lowering/L.lean", 1, "x\n\nLean-Goal: benchGoal")
        ok, rep = self.run_check(); self.assertFalse(ok); self.assertIn("FAIL frozen area Lowering", rep)
        self.grow("Solidity/Examples/E.lean", 60, "y\n\nLean-Goal: benchGoal")
        ok, rep = self.run_check(); self.assertIn("exceed the per-merge cap", rep)

    def test_areas_do_not_offset(self):
        self.write("Solidity/Examples/E.lean", 20); self.grow("Solidity/Correctness/Lowering/A.lean", 5)
        ok, rep = self.run_check(); self.assertFalse(ok)
        self.assertIn("ok budgeted area Solidity/Examples: net -20", rep)
        self.assertIn("FAIL budgeted area Solidity/Correctness grew by 5", rep)

    def test_shrink_passes(self):
        self.write("Solidity/Correctness/Lowering/A.lean", 10); self.commit("shrink")
        ok, rep = self.run_check(); self.assertTrue(ok, rep)

    def test_new_closure_module_free(self):
        self.write("Solidity/Calc/New.lean", 30)
        self.write("Solidity/Finish/Verifier.lean", "import Solidity.Calc.Core\nimport Solidity.Calc.New\n-- proof\n")
        self.commit("new verifier module")
        ok, rep = self.run_check(); self.assertTrue(ok, rep)

    def test_existing_module_pulled_in_stays_budgeted(self):
        self.write("Solidity/Finish/Verifier.lean", "import Solidity.Calc.Core\nimport Solidity.Examples.E\n-- proof\n")
        self.grow("Solidity/Examples/E.lean", 5, "pull in")
        ok, rep = self.run_check(); self.assertFalse(ok)
        self.assertIn("joins the closure in this change", rep); self.assertIn("budgeted area Solidity/Examples", rep)

    def test_new_module_elsewhere_stays_budgeted(self):
        self.write("Solidity/Examples/Foo.lean", 30)
        self.write("SolkeyTestSuite.lean", "import Solidity.TestSuite.R\nimport Solidity.Examples.Foo\n")
        self.commit("new module pulled into the closure")
        ok, rep = self.run_check(); self.assertFalse(ok)
        self.assertIn("Solidity/Examples/Foo.lean joins the closure", rep)
        self.assertIn("FAIL budgeted area Solidity/Examples grew by 30", rep)

    def test_goal_created_by_change_refused(self):
        self.write("Solidity/Goals/Mine.lean", "namespace Solidity.Goals\n@[goal True.intro \"x\"]\ndef myGoal : Prop := True\nend Solidity.Goals\n")
        self.grow("Solidity/Examples/E.lean", 5, "x\n\nLean-Goal: myGoal")
        ok, rep = self.run_check(); self.assertFalse(ok); self.assertIn("names no @[goal] declaration", rep)

    def test_missing_root_fails(self):
        g("rm", "-q", "SolkeyTestSuite.lean", cwd=self.d); self.commit("drop root")
        ok, rep = self.run_check(); self.assertFalse(ok); self.assertIn("free root(s) missing at head: SolkeyTestSuite", rep)

    def test_closure_absent_is_legacy(self):
        self.grow("Solidity/Correctness/Lowering/A.lean", 5)
        ok, rep = self.run_check(CFG); self.assertTrue(ok, rep)

    def test_cli_fails_on_area_growth(self):
        self.grow("Solidity/Examples/E.lean", 3)
        allow = os.path.join(self.d, "allow.json")
        for cfg, code in ((ON, 1), (REPORT, 0)):
            with open(allow, "w") as f: json.dump(cfg, f)
            r = subprocess.run([sys.executable, "-B", os.path.join(HERE, "check.py"), "--base", self.base, "--allow", allow],
                               capture_output=True, text=True, cwd=self.d)
            self.assertEqual(r.returncode, code, r.stdout + r.stderr); self.assertIn("budgeted area Solidity/Examples", r.stdout)

    def test_require_goal_false_warns(self):
        self.grow("Solidity/Correctness/Lowering/A.lean", 5)
        ok, rep = self.run_check(REPORT); self.assertTrue(ok, rep)
        self.assertIn("WARN budgeted area Solidity/Correctness grew by 5", rep); self.assertIn("report-only", rep)
        ok, rep = self.run_check(ON); self.assertFalse(ok); self.assertIn("FAIL budgeted area Solidity/Correctness", rep)

    def test_require_goal_false_still_refuses_names(self):
        for name, msg in (("lowerLoopsCorrect", "is parked"), ("noSuchGoal", "names no @[goal]")):
            with self.subTest(name=name):
                self.commit(f"x\n\nLean-Goal: {name}")
                ok, rep = self.run_check(REPORT); self.assertFalse(ok); self.assertIn(msg, rep)

    def test_require_goal_false_keeps_frozen_and_cap(self):
        self.grow("Solidity/Lowering/L.lean", 1)
        ok, rep = self.run_check(REPORT); self.assertFalse(ok); self.assertIn("FAIL frozen area Lowering", rep)
        self.write("Solidity/Lowering/L.lean", 40); self.grow("Solidity/Examples/E.lean", 51)
        ok, rep = self.run_check(REPORT); self.assertFalse(ok); self.assertIn("exceed the per-merge cap 50", rep)


def re_goals(text):
    return {m.group(1) for m in check._GOAL.finditer(check.strip_comments(text))}


class Header(unittest.TestCase):
    def test_header_imports(self):
        h = check.header_imports
        self.assertEqual(h("module\n-- c\n/- a /- b -/ c -/\npublic import A.B\nimport all C\nmeta import D\n"
                           "import E\nnamespace X\nimport F\n"), ["A.B", "C", "D", "E"])
        self.assertEqual(h("prelude\nimport Init.Core\ndef x := 1"), ["Init.Core"])
        self.assertEqual(h("/-! doc import Fake -/\ntheorem t : True := trivial\n"), [])

    def test_goal_in_comment_ignored(self):
        self.assertNotIn("x", re_goals("/- @[goal A.b \"s\"] def x : Prop := True -/\n-- @[goal A.b] def x\n"))

    def test_goals_parse(self):
        with tempfile.TemporaryDirectory() as d:
            g("init", "-q", cwd=d)
            os.makedirs(os.path.join(d, "Solidity/Goals"))
            with open(os.path.join(d, "Solidity/Goals/B.lean"), "w") as f: f.write(GOALS)
            g("add", "-A", cwd=d); g("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "x", cwd=d)
            old = os.getcwd(); os.chdir(d)
            try: goals = check.goals_at("HEAD")
            finally: os.chdir(old)
        self.assertEqual(goals["benchGoal"], "Solidity.Goals.benchGoal")
        self.assertEqual(goals["projectFinished"], "Solidity.Goals.projectFinished")

    def test_allow_json_closure(self):
        self.assertIs(FULL["closure"]["require_goal"], False)  # report-only until the user answers Q-TRAILER
        self.assertEqual(FULL["closure"]["free_roots"], ["Solidity.Finish.Verifier", "SolkeyTestSuite"])
        self.assertEqual(FULL["closure"]["parked_goals"], [
            "projectFinished", "Solidity.Finish.project_finished", "headlineIsNoPaymentRevert", "compilerEndpointCorrect",
            "lowerLoopsCorrect", "compilerCorrectCollisionFree", "runCarriesPanicCodes", "compilerTotal",
            "loweringBySimulation", "loweringBySimulationV3", "elabKernelTotal", "compilerCorrectNoPaymentRevert",
            "yulLayoutView", "yulAcceptedCompilesWithArtifact", "hoistElabStmtTraceExists", "differentialAgreement",
            "certificateCheckSound"])
        for open_goal in ("benchmarkCorpus", "verifierFinished", "soundnessRedTeam", "oracleRatchetGated"):
            self.assertNotIn(open_goal, FULL["closure"]["parked_goals"])

    def test_invalid_closure(self):
        with tempfile.TemporaryDirectory() as d:
            allow = os.path.join(d, "allow.json")
            for bad in ({"free_roots": ["A"], "parked_goals": [], "require_goal": "no"},
                        {"free_roots": ["A"], "parked_goals": []},
                        {"free_roots": [], "parked_goals": [], "require_goal": True}, {"free_roots": ["A"]}, {"free_roots": "A", "parked_goals": []},
                        {"free_roots": ["A"], "parked_goals": [1]}):
                with self.subTest(bad=bad):
                    with open(allow, "w") as f: json.dump(dict(FULL, closure=bad), f)
                    with self.assertRaisesRegex(ValueError, "closure"): check.load_allow(allow)


class Globs(unittest.TestCase):
    def test_globs(self):
        m = check.matches
        self.assertTrue(m("Solidity/Backend/A/B.lean", ["Solidity/Backend/**"]))
        self.assertTrue(m("Solidity/Backend/CompilerTotal.lean", ["Solidity/Backend/Compiler*.lean"]))
        self.assertFalse(m("Solidity/Backend/X/Compiler.lean", ["Solidity/Backend/Compiler*.lean"]))
        self.assertTrue(m("AControls.lean", ["**/*Controls*.lean"]))
        self.assertFalse(m("Solidity/Yulx/A.lean", ["Solidity/Yul/**"]))

    def test_allow_json_steps(self):
        self.assertEqual(set(CFG["steps"]), {"b1-backend-endpoint", "e1-loops", "va2-honest-theorems", "w3-panic-codes",
                                             "h14366-side-batch-a",
                                             "e4-hash-bridge", "t0-endpoint-total", "e2a-lower-total",
                                             "h14366-side-batch-b",
                                             "h14366-side-batch-f",
                                             "h14366-side-batch-g",
                                             "e2b-loops-producer", "yv1-yul-layout-view",
                                             "h14366-side-batch-c",
                                             "finish-intrinsic-session", "finish-lowering-sim", "finish-panic",
                                             "h14366-side-batch-h",
                                             "h14366-side-batch-d",
                                             "finish-line", "finish-yul-layout", "calls-program-bridge",
                                             "h14366-side-batch-e",
                                             "h14366-side-batch-i",
                                             "o1-optimizer-domain", "yul-stateful-run", "x1ae-h62-native-checks-entrypoint-rest", "ls3u-power-capture-relational-controls"})
        self.assertEqual(CFG["steps"]["ls3u-power-capture-relational-controls"], ["Solidity/Examples/Lowering/Sim/UncheckedV2/PowerCaptureRelationalControls.lean"])
        self.assertEqual(CFG["steps"]["h14366-side-batch-a"], ["Solidity/Examples/MutationKills/CalcMemRead.lean", "Solidity/Examples/MutationKills/CalcRuleSyntax.lean", "Solidity/Examples/MutationKills/CallPatterns.lean", "Solidity/Examples/MutationKills/CallerModel.lean", "Solidity/Examples/MutationKills/CertificateCheck.lean", "Solidity/Examples/MutationKills/CoreSyntax.lean", "Solidity/Examples/MutationKills/FrontendStatic.lean", "Solidity/Examples/MutationKills/GhostState.lean", "Solidity/Examples/MutationKills/GoalTables.lean", "Solidity/Examples/MutationKills/LabelledOld.lean", "Solidity/Examples/MutationKills/MachineSpec.lean", "Solidity/Examples/MutationKills/MappingSums.lean", "Solidity/Examples/MutationKills/OverrideValidation.lean", "Solidity/Examples/MutationKills/SpecPredicates.lean", "Solidity/Examples/MutationKills/StorageLayout.lean", "Solidity/Examples/MutationKills/WordLevel.lean", "Solidity/Examples/RedTeam/Hunt/CalculusArithmetic.lean", "Solidity/Examples/RedTeam/Hunt/CalculusCalls.lean", "Solidity/Examples/RedTeam/Hunt/CalculusStorage.lean", "Solidity/Examples/RedTeam/Hunt/CallSummaries.lean", "Solidity/Examples/RedTeam/Hunt/ContractLifetime.lean", "Solidity/Examples/RedTeam/Hunt/FrontendImport.lean", "Solidity/Examples/RedTeam/Hunt/InheritanceOverrides.lean", "Solidity/Examples/RedTeam/Hunt/InvariantFilter.lean", "Solidity/Examples/RedTeam/Hunt/ReentrancyGuards.lean", "Solidity/Examples/RedTeam/Hunt/RefutationReplay.lean", "Solidity/Examples/RedTeam/Hunt/StorageLayout.lean", "Solidity/Examples/RedTeam/Hunt/SumInvariants.lean", "Solidity/Examples/RedTeam/Hunt/SurfaceSyntax.lean", "Solidity/Examples/RedTeam/Hunt/WordLevel.lean"])
        self.assertEqual(CFG["steps"]["yv1-yul-layout-view"], ["Solidity/Yul/Layout/**"])
        self.assertEqual(CFG["steps"]["h14366-side-batch-b"], ["Solidity/Examples/MutationKills/BackendScalar.lean", "Solidity/Examples/MutationKills/BackendSelection.lean", "Solidity/Examples/MutationKills/BackendWorldCalls.lean", "Solidity/Examples/MutationKills/CallSummaries.lean", "Solidity/Examples/MutationKills/CheckedFrontend.lean", "Solidity/Examples/MutationKills/FastMode.lean", "Solidity/Examples/MutationKills/FixedPoint.lean", "Solidity/Examples/MutationKills/FrontendConstants.lean", "Solidity/Examples/MutationKills/GoalPinChecker.lean", "Solidity/Examples/MutationKills/ProgressFragment.lean", "Solidity/Examples/MutationKills/SemNondeterminism.lean", "Solidity/Examples/MutationKills/YulJsonChecks.lean", "Solidity/Examples/MutationKills/YulWorld.lean", "Solidity/Examples/RedTeam/Hunt/Mutability.lean", "Solidity/Examples/RedTeam/Hunt/RecursiveMeasures.lean"])
        self.assertEqual(CFG["steps"]["h14366-side-batch-f"], ["Solidity/Examples/MutationKills/FrontendAdmission.lean", "Solidity/Examples/MutationKills/FrontendDeclarations.lean", "Solidity/Examples/MutationKills/IrEvaluator.lean", "Solidity/Examples/MutationKills/IrReader.lean", "Solidity/Examples/MutationKills/MutabilityReachable.lean", "Solidity/Examples/MutationKills/SmtRefute.lean", "Solidity/Examples/RedTeam/Hunt/Certificates.lean"])
        self.assertEqual(CFG["steps"]["h14366-side-batch-g"], ["Solidity/Examples/MutationKills/BackendCreation.lean", "Solidity/Examples/MutationKills/BackendFailurePackets.lean", "Solidity/Examples/MutationKills/BackendInternalDispatch.lean", "Solidity/Examples/MutationKills/BackendTransient.lean", "Solidity/Examples/MutationKills/ElabAbiGenerators.lean", "Solidity/Examples/MutationKills/ElabModifiersReturns.lean", "Solidity/Examples/MutationKills/FrontendCallMetadata.lean", "Solidity/Examples/MutationKills/FrontendExprStmt.lean", "Solidity/Examples/RedTeam/Hunt/CleanTailFlow.lean", "Solidity/Examples/RedTeam/Hunt/CompiledMemory.lean", "Solidity/Examples/RedTeam/Hunt/ConstantsImmutables.lean", "Solidity/Examples/RedTeam/Hunt/DifferentialObservation.lean", "Solidity/Examples/RedTeam/Hunt/ExecutableAst.lean", "Solidity/Examples/RedTeam/Hunt/IrReader.lean", "Solidity/Examples/RedTeam/Hunt/NumericLiterals.lean", "Solidity/Examples/RedTeam/Hunt/PlaygroundVerdicts.lean", "Solidity/Examples/RedTeam/Hunt/RecursiveStorage.lean", "Solidity/Examples/RedTeam/Hunt/TryCatch.lean"])
        self.assertEqual(CFG["steps"]["finish-intrinsic-session"], ["Solidity/Correctness/IntrinsicSession/**", "Solidity/Semantics/IntrinsicSession/**"])
        self.assertEqual(CFG["steps"]["h14366-side-batch-c"], ["Solidity/Examples/MutationKills/BackendAggregates.lean", "Solidity/Examples/MutationKills/BackendCalldataPackets.lean", "Solidity/Examples/MutationKills/BackendFlowEnvironment.lean", "Solidity/Examples/MutationKills/BackendInternalFlow.lean", "Solidity/Examples/MutationKills/BackendMemory.lean", "Solidity/Examples/MutationKills/BackendPrimitivePackets.lean", "Solidity/Examples/MutationKills/BackendSmallAreas.lean", "Solidity/Examples/MutationKills/BackendStorageOps.lean", "Solidity/Examples/MutationKills/DifferentialObservation.lean", "Solidity/Examples/MutationKills/ElabNumericTyping.lean", "Solidity/Examples/MutationKills/ExecutableAst.lean", "Solidity/Examples/MutationKills/FrontendYulParsers.lean", "Solidity/Examples/MutationKills/IrHelpers.lean", "Solidity/Examples/MutationKills/SemRecursiveStorage.lean", "Solidity/Examples/MutationKills/StipendRule.lean", "Solidity/Examples/MutationKills/StorageRepresentation.lean", "Solidity/Examples/MutationKills/YulLayout.lean", "Solidity/Examples/RedTeam/Hunt/AbiEntry.lean", "Solidity/Examples/RedTeam/Hunt/CompiledCalls.lean", "Solidity/Examples/RedTeam/Hunt/CompiledStorage.lean", "Solidity/Examples/RedTeam/Hunt/EvaluationOrder.lean", "Solidity/Examples/RedTeam/Hunt/FunctionValues.lean", "Solidity/Examples/RedTeam/Hunt/Modifiers.lean", "Solidity/Examples/RedTeam/Hunt/UncheckedScope.lean"])
        self.assertEqual(CFG["steps"]["finish-lowering-sim"], ["Solidity/Correctness/Lowering/Sim/**"])
        self.assertEqual(CFG["steps"]["h14366-side-batch-h"], ["Solidity/Examples/RedTeam/Hunt/CompiledControlFlow.lean", "Solidity/Examples/RedTeam/Hunt/Creation.lean", "Solidity/Examples/RedTeam/Hunt/EntryPoints.lean", "Solidity/Examples/RedTeam/Hunt/EventsErrors.lean", "Solidity/Examples/RedTeam/Hunt/UserValueTypes.lean"])
        self.assertEqual(CFG["steps"]["h14366-side-batch-d"], ["Solidity/Examples/MutationKills/BackendPasses.lean", "Solidity/Examples/MutationKills/CallFrames.lean", "Solidity/Examples/MutationKills/CleanTailFlow.lean", "Solidity/Examples/MutationKills/ElabHoisting.lean", "Solidity/Examples/MutationKills/LoopFrames.lean", "Solidity/Examples/MutationKills/QualifiedUnits.lean", "Solidity/Examples/MutationKills/TokenSpec.lean", "Solidity/Examples/MutationKills/YulAdapters.lean", "Solidity/Examples/MutationKills/YulCompilation.lean", "Solidity/Examples/MutationKills/YulComposition.lean", "Solidity/Examples/RedTeam/Hunt/BytesStrings.lean", "Solidity/Examples/RedTeam/Hunt/CompiledArithmetic.lean", "Solidity/Examples/RedTeam/Hunt/CompiledEvents.lean", "Solidity/Examples/RedTeam/Hunt/DeleteCopies.lean", "Solidity/Examples/RedTeam/Hunt/ElabSurface.lean", "Solidity/Examples/RedTeam/Hunt/FixedPoint.lean", "Solidity/Examples/RedTeam/Hunt/Getters.lean", "Solidity/Examples/RedTeam/Hunt/InlineAssembly.lean", "Solidity/Examples/RedTeam/Hunt/LibraryCalls.lean", "Solidity/Examples/RedTeam/Hunt/Nondeterminism.lean", "Solidity/Examples/RedTeam/Hunt/Precompiles.lean", "Solidity/Examples/RedTeam/Hunt/SpecCollections.lean", "Solidity/Examples/RedTeam/Hunt/Stipend.lean", "Solidity/Examples/RedTeam/Hunt/Tuples.lean", "Solidity/Examples/RedTeam/Hunt/YulWorld.lean"])
        self.assertEqual(CFG["steps"]["finish-panic"], ["Solidity/Correctness/Panic/**"])
        self.assertEqual(CFG["steps"]["h14366-side-batch-e"], ["Solidity/Examples/MutationKills/AgentServer.lean", "Solidity/Examples/MutationKills/FailureReports.lean", "Solidity/Examples/MutationKills/SourceTyping.lean", "Solidity/Examples/MutationKills/SpecCollections.lean", "Solidity/Examples/MutationKills/SpecStrength.lean", "Solidity/Examples/MutationKills/TypeGrammar.lean", "Solidity/Examples/RedTeam/Hunt/C3Linearization.lean", "Solidity/Examples/RedTeam/Hunt/CallFrames.lean", "Solidity/Examples/RedTeam/Hunt/LoopFrames.lean", "Solidity/Examples/RedTeam/Hunt/LowLevelCalls.lean", "Solidity/Examples/RedTeam/Hunt/MachineSpec.lean", "Solidity/Examples/RedTeam/Hunt/TokenSpec.lean"])
        self.assertEqual(CFG["steps"]["h14366-side-batch-i"], ["Solidity/Examples/MutationKills/C3Linearization.lean", "Solidity/Examples/MutationKills/ConstantDepth.lean", "Solidity/Examples/MutationKills/DirectRuntime.lean", "Solidity/Examples/MutationKills/LiteralGrammar.lean", "Solidity/Examples/MutationKills/StatementGrammar.lean", "Solidity/Examples/MutationKills/TacletShapes.lean", "Solidity/Examples/RedTeam/Hunt/Conversions.lean", "Solidity/Examples/RedTeam/Hunt/GhostState.lean", "Solidity/Examples/RedTeam/Hunt/Grammars.lean", "Solidity/Examples/RedTeam/Hunt/InternalDispatch.lean", "Solidity/Examples/RedTeam/Hunt/LabelsPredicates.lean", "Solidity/Examples/RedTeam/Hunt/ProgressTheorems.lean", "Solidity/Examples/RedTeam/Hunt/Scoping.lean", "Solidity/Examples/RedTeam/Hunt/TransactionEnvironment.lean"])
        self.assertEqual(CFG["steps"]["finish-line"], ["Solidity/Finish/**"])
        self.assertEqual(CFG["steps"]["finish-yul-layout"], ["Solidity/Yul/Layout/**"])
        self.assertEqual(CFG["steps"]["calls-program-bridge"], ["Solidity/Backend/InternalFlow/CallsProgramBridge*.lean"])
        self.assertEqual(CFG["strict_aggregate_steps"], ["o1-optimizer-domain", "yul-stateful-run", "x1ae-h62-native-checks-entrypoint-rest", "ls3u-power-capture-relational-controls"])
        self.assertEqual(CFG["steps"]["x1ae-h62-native-checks-entrypoint-rest"], ["Solidity/Backend/FailurePaths/Controls.lean"])
        self.assertEqual(CFG["steps"]["yul-stateful-run"], ["Solidity/Yul/StatefulRun.lean", "Solidity/Yul/StatefulImport.lean"])
        self.assertEqual(CFG["steps"]["o1-optimizer-domain"], ["Solidity/Backend/CompilerOptimizerDomain.lean", "Solidity/Backend/CompilerOptimizerDomain/**"])



if __name__ == "__main__":
    unittest.main()
