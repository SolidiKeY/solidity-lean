#!/usr/bin/env python3
"""Self-test of scripts/heartbeats/collect.sh: kernel work is counted, repeated
runs agree, the ratchet fails only on growth beyond its tolerance, and `--lake`
makes the counted elaboration the module's Lake build."""
import hashlib, json, os, shutil, subprocess, tempfile, unittest

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
COLLECT = os.path.join(ROOT, "scripts", "heartbeats", "collect.sh")
RATCHET = os.path.join(ROOT, "scripts", "heartbeats", "collect.d", "ratchet.py")
# The fixture is written to a temporary directory (tests/ takes no new Lean lines).
# The `decide +kernel` proofs are checked by the kernel alone, so they are counted
# only when elaboration is synchronous (`Elab.async=false`).
FIXTURE_SOURCE = """\
-- heartbeat collector fixture

def sumTo (n : Nat) : Nat := (List.range n).foldl (· + ·) 0

theorem heavy : sumTo 400 = 79800 := by decide +kernel

theorem light : sumTo 4 = 6 := by decide +kernel

example : True := trivial
"""


def collect(*args, script=COLLECT, cwd=ROOT, env=None):
    p = subprocess.run(["bash", script, *args], cwd=cwd, capture_output=True, text=True, env=env)
    return p.returncode, [json.loads(l) for l in p.stdout.splitlines() if l.strip()], p.stderr


def cmds(row):
    return {c["name"] or c["kind"]: c["heartbeats"] for c in row["commands"]}


class Collector(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.fixture = os.path.join(cls.tmp.name, "Fixture.lean")
        with open(cls.fixture, "w") as f:
            f.write(FIXTURE_SOURCE)
        cls.runs = [collect(cls.fixture) for _ in range(2)]

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_kernel_counted(self):
        rc, rows, err = self.runs[0]
        self.assertEqual(rc, 0, err)
        row, = rows
        c = cmds(row)
        self.assertEqual(list(c), ["sumTo", "heavy", "light", "example"])
        self.assertEqual([x["line"] for x in row["commands"]], [3, 5, 7, 9])
        # `heavy` is mostly kernel work: far above `light`, which has the same shape.
        self.assertGreater(c["heavy"], 5 * c["light"])
        self.assertAlmostEqual(row["heartbeats"], sum(c.values()), places=2)
        # The asynchronous elaborator moves the proof off the counting thread.
        exe = os.path.join(ROOT, ".lake", "build", "bin", "hbcollect")
        env = {k: v for k, v in os.environ.items() if k != "LEAN_NUM_THREADS"}
        p = subprocess.run(["lake", "env", exe, "--async", self.fixture, "Fixture"],
                           cwd=ROOT, capture_output=True, text=True, env=env, timeout=300)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertLess(cmds(json.loads(p.stdout))["heavy"], c["heavy"] / 5)

    def test_deterministic(self):
        (_, a, _), (_, b, _) = self.runs
        self.assertTrue(a)
        self.assertEqual([(r["heartbeats"], r["commands"]) for r in a],
                         [(r["heartbeats"], r["commands"]) for r in b])

    def test_ratchet_roundtrip(self):
        with tempfile.TemporaryDirectory() as d:
            base = os.path.join(d, "base.json")
            rc, _, err = collect("--write", base, self.fixture)
            self.assertEqual(rc, 0, err)
            with open(base) as f:
                modules = json.load(f)["modules"]
            self.assertIn("heavy", modules["Fixture"]["commands"])
            rc, _, err = collect("--check", base, self.fixture)
            self.assertEqual(rc, 0, err)


# A Lake project of its own for `--lake` (written to a temporary directory): the
# checkout's collector and driver by link, a library whose `Fix.B` imports `Fix.A`, and
# the artifact cache switched on as in the checkout's lakefile.
LAKEFILE = """\
name = "fix"
enableArtifactCache = true

[[lean_lib]]
name = "Fix"
weakLeanArgs = ["--tstack=131072"]

[[lean_exe]]
name = "hbcollect"
root = "Tools.Heartbeats.Main"
supportInterpreter = true
"""
DEPENDENT_SOURCE = """\
import Fix.A

theorem uses : sumTo 4 + 0 = 6 := light

def twice (n : Nat) : Nat := 2 * sumTo n
"""
BAD_SOURCE = "theorem bad : 1 = 2 := rfl\n"


def digest(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


class LakeBuild(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.proj = proj = os.path.join(cls.tmp.name, "proj")
        os.makedirs(os.path.join(proj, "Fix"))
        os.makedirs(os.path.join(proj, "Tools", "Heartbeats"))
        os.makedirs(os.path.join(proj, "scripts"))
        os.symlink(os.path.join(ROOT, "scripts", "heartbeats"), os.path.join(proj, "scripts", "heartbeats"))
        os.symlink(os.path.join(ROOT, "Tools", "Heartbeats", "Main.lean"),
                   os.path.join(proj, "Tools", "Heartbeats", "Main.lean"))
        shutil.copy(os.path.join(ROOT, "lean-toolchain"), proj)
        for name, text in [("lakefile.toml", LAKEFILE), ("Fix/A.lean", FIXTURE_SOURCE),
                           ("Fix/B.lean", DEPENDENT_SOURCE), ("Fix/Bad.lean", BAD_SOURCE)]:
            with open(os.path.join(proj, name), "w") as f:
                f.write(text)
        # A cache of its own: the fixture's artifacts stay out of the checkout's Lake cache.
        cls.env = dict(os.environ, LAKE_CACHE_DIR=os.path.join(cls.tmp.name, "cache"))
        cls.script = os.path.join(proj, "scripts", "heartbeats", "collect.sh")

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def collect(self, *args):
        return collect(*args, script=self.script, cwd=self.proj, env=self.env)

    def lake(self, *args):
        return subprocess.run(["lake", *args], cwd=self.proj, capture_output=True, text=True,
                              env=self.env, timeout=600)

    def test_one_elaboration_is_the_lake_build(self):
        lib = os.path.join(self.proj, ".lake", "build", "lib", "lean", "Fix")
        olean = os.path.join(lib, "A.olean")
        rc, plain, err = self.collect("Fix/A.lean")
        self.assertEqual(rc, 0, err)
        self.assertFalse(os.path.exists(olean))  # the plain collector writes no artifact
        self.assertNotEqual(self.lake("build", "--no-build", "Fix.A").returncode, 0)

        # One run: the same counts as the plain collector, and Lake's artifacts.
        rc, rows, err = self.collect("--lake", "Fix.A")
        self.assertEqual(rc, 0, err)
        row, = rows
        self.assertEqual((row["module"], row["file"], row["errors"]), ("Fix.A", "Fix/A.lean", 0))
        self.assertEqual((row["heartbeats"], row["commands"]), (plain[0]["heartbeats"], plain[0]["commands"]))

        # Lake, with the real `lean`, takes the module as current ...
        p = self.lake("build", "--no-build", "Fix.A")
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        # ... and the .olean is byte for byte what `lean` writes when it elaborates synchronously.
        ref = os.path.join(self.tmp.name, "ref.olean")
        p = subprocess.run(["lean", "--tstack=131072", "-DElab.async=false", "Fix/A.lean", "-o", ref],
                           cwd=self.proj, capture_output=True, text=True, env=self.env, timeout=300)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        before = (digest(olean), os.stat(olean).st_mtime_ns)
        self.assertEqual(before[0], digest(ref))

        # A dependent module builds against it without elaborating it again.
        p = self.lake("build", "Fix.B")
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("Built Fix.B", p.stdout)
        self.assertNotIn("Built Fix.A", p.stdout)
        self.assertEqual((digest(olean), os.stat(olean).st_mtime_ns), before)
        self.assertTrue(os.path.exists(os.path.join(lib, "B.olean")))

        # The collector itself reads the imports Lake resolved: count a changed `Fix.B`.
        with open(os.path.join(self.proj, "Fix", "B.lean"), "a") as f:
            f.write("\ntheorem again : twice 2 = 2 := by decide\n")
        rc, rows, err = self.collect("--lake", "Fix.B")
        self.assertEqual(rc, 0, err)
        row, = rows
        self.assertEqual([c["name"] for c in row["commands"]], ["uses", "twice", "again"])
        self.assertEqual((digest(olean), os.stat(olean).st_mtime_ns), before)
        self.assertEqual(self.lake("build", "--no-build", "Fix.B").returncode, 0)

        # Up to date: Lake runs nothing, so there is no line, and that is not a failure.
        rc, rows, err = self.collect("--lake", "Fix.A")
        self.assertEqual((rc, rows), (0, []), err)
        self.assertIn("not elaborated", err)

    def test_errors_leave_no_artifact(self):
        rc, rows, err = self.collect("--lake", "Fix.Bad")
        self.assertEqual(rc, 1, err)
        row, = rows
        self.assertGreater(row["errors"], 0)
        self.assertIn("Fix/Bad.lean:1", err)  # Lake prints the driver's messages
        self.assertFalse(os.path.exists(os.path.join(self.proj, ".lake", "build", "lib", "lean", "Fix", "Bad.olean")))
        self.assertNotEqual(self.lake("build", "--no-build", "Fix.Bad").returncode, 0)


# Exercise the exact --lean/--setup interface Lake uses, with actual native
# libraries rather than a path that merely passes argument validation.
class SetupLibraries(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        p = subprocess.run(["lake", "build", "hbcollect"], cwd=ROOT,
                           capture_output=True, text=True, timeout=600)
        if p.returncode:
            raise RuntimeError(p.stdout + p.stderr)
        cls.exe = os.path.join(ROOT, ".lake", "build", "bin", "hbcollect")

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.proj = self.tmp.name
        self.marker = os.path.join(self.proj, "loaded")
        self.env = dict(os.environ, LEAN_PATH=self.proj, LEAN_NUM_THREADS="1")
        self.env.pop("HBCOLLECT_NATIVE_MARKER", None)
        # The initializer runs when imported, before any counted source command.
        self.write("NativeImport.lean", '''initialize checkNative : Unit ← do
  if let some path ← IO.getEnv "HBCOLLECT_NATIVE_MARKER" then
    unless (← IO.FS.readFile path) == "12" do
      throw (IO.userError "setup libraries not loaded in order before imports")
''')
        self.run_ok(["lean", "NativeImport.lean", "-o", "NativeImport.olean"])
        self.env["HBCOLLECT_NATIVE_MARKER"] = self.marker
        self.write("Native.lean", "import NativeImport\n" + FIXTURE_SOURCE)
        self.libs = []
        for n in (1, 2):
            self.write(f"native{n}.c", '''#include <stdio.h>
#include <stdlib.h>
__attribute__((constructor)) static void loaded(void) {
    const char *path = getenv("HBCOLLECT_NATIVE_MARKER");
    if (path) {
        FILE *f = fopen(path, "a");
        if (!f) abort();
        fputc(''' + str(n) + ''' + '0', f);
        fclose(f);
    }
}
''')
            lib = os.path.join(self.proj, f"native{n}.so")
            self.run_ok(["cc", "-shared", "-fPIC", f"native{n}.c", "-o", lib])
            self.libs.append(lib)

    def write(self, name, text):
        with open(os.path.join(self.proj, name), "w") as f:
            f.write(text)

    def run_process(self, args):
        return subprocess.run(args, cwd=self.proj, env=self.env,
                              capture_output=True, text=True, timeout=300)

    def run_ok(self, args):
        p = self.run_process(args)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        return p

    def build(self, label, *, vanilla=False, setup=None, extra=(), source="Native.lean"):
        self.write("setup.json", json.dumps({"name": "Native", "isModule": False, "imports?": None,
            "importArts": {}, "dynlibs": self.libs, "plugins": [], "options": {}, **(setup or {})}))
        outputs = [os.path.join(self.proj, label + ext) for ext in (".olean", ".ilean", ".c")]
        report = os.path.join(self.proj, label + ".jsonl")
        args = (["lean", "-DElab.async=false"] if vanilla else [self.exe, "--lean", report])
        args += [source, "--setup", "setup.json", "-o", outputs[0], "-i", outputs[1], "-c", outputs[2], *extra]
        return self.run_process(args), outputs, report

    def assert_no_output(self, outputs, report):
        self.assertTrue(all(not os.path.exists(p) for p in [*outputs, report]))

    def test_native_libraries_loaded_before_imports_in_setup_order(self):
        p, reference, _ = self.build("vanilla", vanilla=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        with open(self.marker) as f:
            self.assertEqual(f.read(), "12")
        os.unlink(self.marker)
        p, outputs, report = self.build("counted")
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        with open(self.marker) as f:
            self.assertEqual(f.read(), "12")
        self.assertTrue(all(os.path.getsize(p) > 0 for p in [*reference, *outputs]))
        self.assertEqual(digest(reference[0]), digest(outputs[0]))
        with open(report) as f:
            row, = [json.loads(line) for line in f]
        self.assertEqual((row["module"], row["errors"]), ("Native", 0))
        counts = cmds(row)
        self.assertGreater(counts["heavy"], 5 * counts["light"])
        self.assertAlmostEqual(row["heartbeats"], sum(counts.values()), places=2)

    def test_lake_generated_setup_loads_libraries_and_caches_build(self):
        shutil.copy(os.path.join(ROOT, "lean-toolchain"), self.proj)
        os.makedirs(os.path.join(self.proj, "Tools", "Heartbeats"))
        os.symlink(os.path.join(ROOT, "Tools", "Heartbeats", "Main.lean"),
                   os.path.join(self.proj, "Tools", "Heartbeats", "Main.lean"))
        os.makedirs(os.path.join(self.proj, "scripts"))
        os.symlink(os.path.join(ROOT, "scripts", "heartbeats"),
                   os.path.join(self.proj, "scripts", "heartbeats"))
        self.write("lakefile.lean", '''import Lake
open Lake DSL
package nativeFixture where
  enableArtifactCache := true
target first : Dynlib :=
  return Job.pure { name := "native1", path := "./native1.so" }
target second : Dynlib :=
  return Job.pure { name := "native2", path := "./native2.so" }
lean_lib NativeImport
lean_lib Native where
  dynlibs := #[first, second]
lean_exe hbcollect where
  root := `Tools.Heartbeats.Main
  supportInterpreter := true
''')
        self.env["LAKE_CACHE_DIR"] = os.path.join(self.proj, "cache")
        self.env.pop("HBCOLLECT_NATIVE_MARKER")
        self.run_ok(["lake", "build", "NativeImport"])
        self.env["HBCOLLECT_NATIVE_MARKER"] = self.marker
        script = os.path.join(self.proj, "scripts", "heartbeats", "collect.sh")
        rc, rows, err = collect("--lake", "Native", script=script, cwd=self.proj, env=self.env)
        self.assertEqual(rc, 0, err)
        row, = rows
        self.assertEqual(row["errors"], 0)
        self.assertGreater(cmds(row)["heavy"], 5 * cmds(row)["light"])
        with open(self.marker) as f:
            self.assertEqual(f.read(), "12")
        build = os.path.join(self.proj, ".lake", "build")
        for path in ("lib/lean/Native.olean", "lib/lean/Native.ilean", "ir/Native.c"):
            self.assertGreater(os.path.getsize(os.path.join(build, path)), 0)
        self.run_ok(["lake", "build", "--no-build", "Native"])
        rc, rows, err = collect("--lake", "Native", script=script, cwd=self.proj, env=self.env)
        self.assertEqual((rc, rows), (0, []), err)
        with open(self.marker) as f:
            self.assertEqual(f.read(), "12")  # cached build did not load again

    def test_loader_failures_leave_no_artifacts_or_partial_report(self):
        self.write("invalid.so", "not a dynamic library")
        for bad in ("missing.so", "invalid.so"):
            for vanilla in (True, False):
                with self.subTest(bad=bad, vanilla=vanilla):
                    if os.path.exists(self.marker):
                        os.unlink(self.marker)
                    p, outputs, report = self.build("failure", vanilla=vanilla,
                        setup={"dynlibs": [self.libs[0], os.path.join(self.proj, bad), self.libs[1]]})
                    self.assertNotEqual(p.returncode, 0)
                    self.assertIn(bad, p.stdout + p.stderr)
                    self.assertNotIn("does not support", p.stdout + p.stderr)
                    self.assert_no_output(outputs, report)
                    with open(self.marker) as f:
                        self.assertEqual(f.read(), "1")  # failed before library 2
        # A failed load must not append a partial record to an existing report.
        self.write("failure.jsonl", "prior report\n")
        p, outputs, report = self.build("failure", setup={"dynlibs": ["missing.so"]})
        self.assertNotEqual(p.returncode, 0)
        self.assertTrue(all(not os.path.exists(p) for p in outputs))
        with open(report) as f:
            self.assertEqual(f.read(), "prior report\n")

    def test_unsupported_setup_and_cli_still_refused(self):
        for setup in ({"plugins": ["missing-plugin.so"]}, {"options": {"maxRecDepth": 100}},
                      {"isModule": True}):
            with self.subTest(setup=setup):
                p, outputs, report = self.build("refused", setup=setup)
                self.assertEqual(p.returncode, 2, p.stdout + p.stderr)
                self.assertIn("does not support", p.stderr)
                self.assert_no_output(outputs, report)
                self.assertFalse(os.path.exists(self.marker))
        for args in (("--plugin=missing.so",), ("-DmaxRecDepth=100",),
                     ("--unknown",), ("Native.lean",)):
            with self.subTest(args=args):
                p, outputs, report = self.build("refused", extra=args)
                self.assertEqual(p.returncode, 2, p.stdout + p.stderr)
                self.assert_no_output(outputs, report)
                self.assertFalse(os.path.exists(self.marker))
        self.write("Module.lean", "module\npublic def value := 1\n")
        p, outputs, report = self.build("module", source="Module.lean", setup={"dynlibs": []})
        self.assertEqual(p.returncode, 2, p.stdout + p.stderr)
        self.assertIn("module-system", p.stderr)
        self.assert_no_output(outputs, report)


def ratchet(mode, base, rows, *extra):
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl", delete=False) as f:
        f.write("".join(json.dumps(r) + "\n" for r in rows))
    try:
        return subprocess.run(["python3", RATCHET, mode, base, f.name, *extra], capture_output=True, text=True)
    finally:
        os.unlink(f.name)


def row(total, **decls):
    return {"module": "M", "errors": 0, "heartbeats": total,
            "commands": [{"line": i, "kind": "theorem", "name": n, "heartbeats": h}
                         for i, (n, h) in enumerate(decls.items(), 1)]}


class Ratchet(unittest.TestCase):
    def check(self, base_row, new_row, *extra):
        with tempfile.TemporaryDirectory() as d:
            base = os.path.join(d, "b.json")
            self.assertEqual(ratchet("write", base, [base_row]).returncode, 0)
            return ratchet("check", base, [new_row], *extra)

    def test_within_tolerance(self):
        self.assertEqual(self.check(row(1000, a=500, b=500), row(1005, a=505, b=500)).returncode, 0)

    def test_module_growth_fails(self):
        p = self.check(row(1000, a=500), row(1100, a=500))
        self.assertEqual(p.returncode, 1)
        self.assertIn("FAIL M:", p.stdout)

    def test_declaration_growth_fails(self):
        p = self.check(row(10000, a=500, b=9500), row(10000, a=600, b=9400))
        self.assertEqual(p.returncode, 1)
        self.assertIn("FAIL M a", p.stdout)
        self.assertIn("decrease M b", p.stdout)

    def test_tolerance_flag(self):
        self.assertEqual(self.check(row(1000, a=500), row(1100, a=500), "--tolerance", "20").returncode, 0)

    def test_new_removed_and_decrease_only_print(self):
        p = self.check(row(1000, a=500, b=400), row(900, a=500, c=300))
        self.assertEqual(p.returncode, 0, p.stdout)
        self.assertIn("removed M b", p.stdout)
        self.assertIn("new M c", p.stdout)
        self.assertIn("decrease M:", p.stdout)

    def test_errors_fail(self):
        bad = dict(row(1000, a=500), errors=1)
        self.assertEqual(self.check(row(1000, a=500), bad).returncode, 1)


if __name__ == "__main__":
    unittest.main()
