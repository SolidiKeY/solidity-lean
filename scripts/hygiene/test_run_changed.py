#!/usr/bin/env python3
"""Unit tests for run_changed.py (stdlib only; builds throwaway git repositories)."""
import contextlib, io, json, os, subprocess, sys, tempfile, unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run_changed as rc

EXACT_PYTHON = ".".join(map(str, sys.version_info[:3]))
WRONG_PYTHON = ".".join(map(str, (*sys.version_info[:2], sys.version_info[2] + 1)))


def python_workflow(version, command):
    return ("on: push\njobs:\n  a:\n    steps:\n"
            "      - uses: actions/setup-python@v5\n        with:\n"
            "          python-version: '%s'\n      - run: %s\n" % (version, command))


WF = """name: demo
on: [push, pull_request]
jobs:
  quick:
    runs-on: ubuntu-latest
    env:
      MODE: strict
    steps:
      - uses: actions/checkout@v4
      - name: Self-test
        run: python3 -B scripts/tool.py
      - run: |
          test "$MODE" = strict
          echo ok
  heavy:
    runs-on: ubuntu-latest
    steps:
      - uses: leanprover/lean-action@v1
      - run: LAKE build Foo
      - name: After build
        run: node scripts/reads-build.mjs
      - name: Download
        run: curl -O https://example.invalid/x
      - name: Nightly
        if: ${{ github.event_name == 'schedule' }}
        run: echo nightly
""".replace("LAKE", "la" + "ke")


def sh(cwd, *args):
    subprocess.run(args, cwd=cwd, check=True, capture_output=True)


class Yaml(unittest.TestCase):
    def test_workflow_shapes(self):
        wf = rc.yaml_load(WF)
        self.assertEqual(wf["on"], ["push", "pull_request"])
        steps = wf["jobs"]["quick"]["steps"]
        self.assertEqual(steps[0], {"uses": "actions/checkout@v4"})
        self.assertEqual(steps[2]["run"], 'test "$MODE" = strict\necho ok\n')
        self.assertEqual(wf["jobs"]["quick"]["env"], {"MODE": "strict"})

    def test_step_classification(self):
        got = {s["name"]: s["skip"] for s in rc.workflow_steps("demo.yml", WF)}
        self.assertIsNone(got["Self-test"])
        self.assertEqual(got["la" + "ke build Foo"], "needs Lean")
        self.assertTrue(got["After build"].startswith("after skipped setup step"))
        self.assertEqual(got["Download"], "needs network")
        self.assertEqual(got["Nightly"], "schedule/dispatch-only step")

    def test_dispatch_only_workflow_is_skipped(self):
        steps = list(rc.workflow_steps("d.yml", "on:\n  workflow_dispatch:\njobs:\n  a:\n    steps:\n      - run: echo hi\n"))
        self.assertEqual(steps[0]["skip"], "workflow not run on push/pull_request")

    def test_path_in_run_globs(self):
        self.assertTrue(rc.path_in_run("scripts/trust/trust-x.test.mjs", "node --test scripts/trust/trust-*.test.mjs"))
        self.assertFalse(rc.path_in_run("scripts/other.mjs", "node scripts/tool.mjs"))


class PythonRuntime(unittest.TestCase):
    def test_requirements_are_sequential_and_job_local(self):
        text = ("on: push\njobs:\n  a:\n    steps:\n      - run: echo before\n"
                "      - uses: actions/setup-python@v5\n        with:\n"
                "          python-version: '3.12.14'\n      - run: echo first\n"
                "      - uses: actions/setup-python@v5\n        with:\n"
                "          python-version: '3.13.5'\n      - run: echo second\n"
                "  b:\n    steps:\n      - run: echo other\n")
        steps = list(rc.workflow_steps("p.yml", text))
        self.assertEqual([s["python_version"] for s in steps], [None, "3.12.14", "3.13.5", None])
        self.assertTrue(all(s["skip"] is None for s in steps))
        floating = list(rc.workflow_steps("p.yml", python_workflow("3.12", "echo existing")))
        self.assertIsNone(floating[0]["python_version"])

    def test_selects_verified_interpreter_for_all_python_aliases(self):
        with tempfile.TemporaryDirectory() as root:
            candidate = os.path.join(root, "python3")
            os.symlink(sys.executable, candidate)
            with mock.patch.object(rc, "python_candidates", return_value=[candidate]):
                result = rc.run_cmd("python -c 'import sys; print(sys.version_info[:3])'; "
                                    "python3 -c 'import sys; print(sys.version_info[:3])'",
                                    root, {}, 10, python_version=EXACT_PYTHON)
            self.assertEqual(result["status"], "pass", result)
            self.assertEqual(result["tail"].count(str(tuple(sys.version_info[:3]))), 2)
            self.assertIn(candidate, result["tail"])

    def test_wrong_version_and_missing_runtime_do_not_execute_step(self):
        with tempfile.TemporaryDirectory() as root:
            for candidates in ([sys.executable], []):
                with self.subTest(candidates=candidates), mock.patch.object(rc, "python_candidates", return_value=candidates):
                    result = rc.run_cmd("touch executed", root, {}, 10, python_version=WRONG_PYTHON)
                self.assertEqual(result["status"], "fail", result)
                self.assertTrue(result["setup_failure"])
                self.assertIn("exact CPython " + WRONG_PYTHON + " unavailable", result["tail"])
                self.assertFalse(os.path.exists(os.path.join(root, "executed")))

    def test_bad_candidate_does_not_hide_later_installed_runtime(self):
        with tempfile.TemporaryDirectory() as root:
            bad = os.path.join(root, "python3")
            with open(bad, "w") as f:
                f.write("#!/bin/sh\nexit 1\n")
            os.chmod(bad, 0o755)
            with mock.patch.object(rc, "python_candidates", return_value=[bad, sys.executable]):
                self.assertEqual(rc.select_python(EXACT_PYTHON, os.environ), os.path.abspath(sys.executable))

    def test_toolcache_candidate_is_probed_not_trusted_by_directory_name(self):
        with tempfile.TemporaryDirectory() as root:
            directory = os.path.join(root, "Python", WRONG_PYTHON, "x64", "bin")
            os.makedirs(directory)
            candidate = os.path.join(directory, "python3")
            os.symlink(sys.executable, candidate)
            self.assertIn(candidate, list(rc.python_candidates(WRONG_PYTHON, {"PATH": "", "RUNNER_TOOL_CACHE": root})))
            with mock.patch.object(rc, "python_candidates", return_value=[candidate]):
                with self.assertRaisesRegex(rc.SetupError, "unavailable"):
                    rc.select_python(WRONG_PYTHON, os.environ)

    def test_multiple_slow_candidates_share_selection_budget(self):
        with mock.patch.object(rc, "python_candidates", return_value=[sys.executable, "/bin/sh"]), \
                mock.patch.object(rc.time, "monotonic", side_effect=[0, 0, 6]), \
                mock.patch.object(rc.subprocess, "run", side_effect=subprocess.TimeoutExpired("probe", 5)) as probe:
            with self.assertRaisesRegex(rc.SetupError, "unavailable"):
                rc.select_python(EXACT_PYTHON, os.environ, timeout=5)
        self.assertEqual(probe.call_count, 1)
        self.assertEqual(probe.call_args.kwargs["timeout"], 5)

    def test_prerelease_identity_does_not_match_exact_release(self):
        # A probe-result test double only; no runtime or census identity is changed.
        prerelease = json.dumps(["cpython", [*sys.version_info[:3], "alpha", 1]])
        with mock.patch.object(rc, "python_candidates", return_value=[sys.executable]), \
                mock.patch.object(rc.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, prerelease, "")):
            with self.assertRaisesRegex(rc.SetupError, "unavailable"):
                rc.select_python(EXACT_PYTHON, os.environ)

    def test_setup_time_is_subtracted_from_command_budget(self):
        with tempfile.TemporaryDirectory() as root:
            with mock.patch.object(rc, "select_python", return_value=sys.executable), \
                    mock.patch.object(rc.time, "monotonic", side_effect=[0, 1, 3, 4]), \
                    mock.patch.object(rc.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, "ok", "")) as command:
                result = rc.run_cmd("echo ok", root, {}, 10, python_version=EXACT_PYTHON)
            self.assertEqual(result["status"], "pass")
            self.assertEqual(command.call_args.kwargs["timeout"], 6)

    def test_probe_timeout_is_a_blocking_setup_failure(self):
        with tempfile.TemporaryDirectory() as root:
            with mock.patch.object(rc, "python_candidates", return_value=[sys.executable]), \
                    mock.patch.object(rc.subprocess, "run", side_effect=subprocess.TimeoutExpired("probe", 1)):
                result = rc.run_cmd("touch executed", root, {}, 1, python_version=EXACT_PYTHON)
            self.assertEqual(result["status"], "fail", result)
            self.assertTrue(result["setup_failure"])
            self.assertFalse(os.path.exists(os.path.join(root, "executed")))

    def test_unsupported_exact_setup_options_fail_explicitly(self):
        for extra in ("        if: false\n", "        with:\n          architecture: arm64\n"):
            text = python_workflow(EXACT_PYTHON, "echo must-not-run")
            if "architecture" in extra:
                text = text.replace("        with:\n", extra)
            else:
                text = text.replace("        with:\n", extra + "        with:\n")
            [step] = list(rc.workflow_steps("p.yml", text))
            self.assertIsNone(step["skip"])
            with tempfile.TemporaryDirectory() as root:
                result = rc.run_cmd(step["run"], root, {}, 10,
                                    python_version=step["python_version"],
                                    python_setup_error=step["python_setup_error"])
            self.assertTrue(result["setup_failure"], result)
            self.assertEqual(result["status"], "fail")

    def test_runtime_selection_preserves_lean_shims(self):
        with tempfile.TemporaryDirectory() as root:
            shims = rc.make_shims(root)
            with mock.patch.object(rc, "python_candidates", return_value=[sys.executable]):
                # As in test_lean_is_never_run, construct the shim probe so the
                # collector runs this test instead of classifying it as a Lean build.
                result = rc.run_cmd("la" + "ke build", root, {}, 10, shims=shims, python_version=EXACT_PYTHON)
            self.assertEqual(result["status"], "needs-lean", result)


class EndToEnd(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.r = self.tmp.name
        sh(self.r, "git", "init", "-q", "-b", "master")
        sh(self.r, "git", "config", "user.email", "t@t")
        sh(self.r, "git", "config", "user.name", "t")
        self.write("scripts/tool.py", "print('ok')\n")
        self.write("scripts/ci/checks-fast.sh", "checks=$(cat <<'EOF'\nfast\tpython3 -B scripts/covered_test.py\nEOF\n)\n")
        self.base = self.commit("base")

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, rel, text):
        p = os.path.join(self.r, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w") as f:
            f.write(text)

    def commit(self, msg):
        sh(self.r, "git", "add", "-A")
        sh(self.r, "git", "commit", "-q", "-m", msg)
        return subprocess.run(["git", "rev-parse", "HEAD"], cwd=self.r, capture_output=True, text=True).stdout.strip()

    def run_rc(self, head, *extra):
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            code = rc.main(["--base", self.base, "--head", head, "--repo", self.r, "--json", "--workdir", self.r + "/..", *extra])
        try:
            return code, json.loads(out.getvalue())
        except ValueError:
            return code, None

    def test_exact_python_workflow_executes(self):
        self.write(".github/workflows/python.yml", python_workflow(EXACT_PYTHON, "python3 -c 'import sys; print(sys.version_info[:3])'"))
        code, result = self.run_rc(self.commit("exact Python"), "--jobs", "1")
        self.assertEqual(code, 0, result)
        [step] = result["items"]
        self.assertEqual(step["status"], "pass")
        self.assertIn("runtime: CPython " + EXACT_PYTHON, step["tail"])
        self.assertIn(str(tuple(sys.version_info[:3])), step["tail"])

    def test_missing_python_cannot_be_reclassified_as_preexisting(self):
        self.write(".github/workflows/python.yml", python_workflow(WRONG_PYTHON, "exit 7"))
        self.base = self.commit("existing command")
        self.write(".github/workflows/python.yml", python_workflow(WRONG_PYTHON, "exit 8"))
        with mock.patch.object(rc, "python_candidates", return_value=[]):
            code, result = self.run_rc(self.commit("changed command"), "--jobs", "1")
        self.assertEqual(code, 1, result)
        [step] = result["items"]
        self.assertEqual(step["status"], "fail")
        self.assertTrue(step["setup_failure"])
        self.assertNotIn("base", step)

    def test_base_setup_failure_does_not_excuse_head_command_failure(self):
        self.write(".github/workflows/python.yml", python_workflow(EXACT_PYTHON, "exit 7"))
        self.base = self.commit("base failure")
        self.write(".github/workflows/python.yml", python_workflow(EXACT_PYTHON, "exit 8"))
        with mock.patch.object(rc, "select_python", side_effect=[sys.executable, rc.SetupError("unavailable")]):
            code, result = self.run_rc(self.commit("head failure"), "--jobs", "1")
        self.assertEqual(code, 1, result)
        self.assertEqual(result["items"][0]["status"], "fail")

    def test_failing_new_test_fails_run(self):
        self.write("scripts/test_new.py", "import sys\nif __name__ == '__main__':\n    sys.exit(3)\n")
        code, res = self.run_rc(self.commit("bad test"))
        self.assertEqual(code, 1)
        [item] = [i for i in res["items"] if i["name"] == "scripts/test_new.py"]
        self.assertEqual((item["status"], item["base"]), ("fail", "absent"))

    def test_unblocked_kind_is_advisory(self):
        self.write("scripts/test_new.py", "import sys\nif __name__ == '__main__':\n    sys.exit(3)\n")
        code, res = self.run_rc(self.commit("bad test"), "--block", "workflow")
        self.assertEqual(code, 0)
        [item] = [i for i in res["items"] if i["name"] == "scripts/test_new.py"]
        self.assertEqual(item["status"], "advisory")

    def test_passing_test_and_workflow(self):
        self.write("scripts/test_new.py", "if __name__ == '__main__':\n    pass\n")
        self.write(".github/workflows/demo.yml", WF)
        code, res = self.run_rc(self.commit("ok"))
        self.assertEqual(code, 0)
        ran = {i["name"]: i["status"] for i in res["items"] if not i["skip"]}
        self.assertEqual(ran["Self-test"], "pass")
        self.assertEqual(ran["scripts/test_new.py"], "pass")

    def test_preexisting_failure_does_not_fail(self):
        self.write("scripts/tool.py", "raise SystemExit(1)\n")
        self.write(".github/workflows/demo.yml", "on: push\njobs:\n  a:\n    steps:\n      - run: python3 -B scripts/tool.py\n")
        self.base = self.commit("broken on base")
        self.write("scripts/tool.py", "raise SystemExit(2)\n")
        code, res = self.run_rc(self.commit("still broken"))
        self.assertEqual(code, 0)
        self.assertEqual(res["items"][0]["status"], "pre-existing")

    def test_lean_is_never_run(self):
        self.write("scripts/test_lean.py", "import subprocess, sys\nif __name__ == '__main__':\n"
                   "    sys.exit(subprocess.run(['la' + 'ke', 'build']).returncode)\n")
        code, res = self.run_rc(self.commit("lean"))
        self.assertEqual(code, 0)
        self.assertEqual(res["items"][0]["status"], "needs-lean")

    def test_covered_by_checks_fast(self):
        self.write("scripts/covered_test.py", "if __name__ == '__main__':\n    raise SystemExit(1)\n")
        code, res = self.run_rc(self.commit("covered"))
        self.assertEqual(code, 0)
        self.assertTrue(res["items"][0]["skip"].startswith("covered"))

    def test_bad_revision_is_usage_error(self):
        code, _ = self.run_rc("no-such-rev")
        self.assertEqual(code, 2)


if __name__ == "__main__":
    unittest.main()
