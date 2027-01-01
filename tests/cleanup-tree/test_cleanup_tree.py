#!/usr/bin/env python3
"""scripts/coord-tools/cleanup-tree.py on a small Lake package.

    python3 -B tests/cleanup-tree/test_cleanup_tree.py

Needs `lake`, not a build of this repository: the package holds the repository's
Solidity/Tools/Goal.lean, the structures and `area` of Solidity/Goals/EndCleanup.lean, and
the modules below. Every snapshot goes through Lean, in about a second per query.
"""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock

REPO = Path(__file__).resolve().parents[2]
SCRIPT = REPO / "scripts/coord-tools/cleanup-tree.py"
spec = importlib.util.spec_from_file_location("cleanup_tree", SCRIPT)
tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tool)

FILES = {
    # An area made of a file and a directory of the same name.
    "Solidity/Ledger.lean": "import Solidity.Ledger.Sum\n\n-- the area's own file\n",
    "Solidity/Ledger/Sum.lean": (
        "import Solidity.Goals.Balance\nimport Solidity.Leaf\n\n/- import Solidity.NotAnImport -/\n"
        "namespace Solidity.Ledger\n\ntheorem balanced : Goals.balanced := fun _ => rfl\n\n"
        "axiom oracle : False\n\ntheorem assumed : Goals.assumed := oracle\n\n"
        "theorem quoted : \"a\\\"b\\\\\" = \"a\\\"b\\\\\" ∧ leaf = 3 := ⟨rfl, rfl⟩\n\nend Solidity.Ledger\n"),
    # No imports, and no newline at the end: two newlines, so two lines.
    "Solidity/Leaf.lean": "/-- A module without imports. -/\ndef Solidity.leaf : Nat := 3\n-- end",
    "Solidity/Dead.lean": "import Solidity.Leaf\n",
    "Solidity/Goals/Balance.lean": (
        "import Solidity.Tools.Goal\n\nnamespace Solidity.Goals\n\n"
        "@[goal Solidity.Ledger.balanced \"s1\"]\ndef balanced : Prop := ∀ n : Nat, n + 0 = n\n\n"
        "@[goal Solidity.Ledger.missing]\ndef unproved : Prop := True\n\n"
        "@[goal Solidity.Ledger.assumed]\ndef assumed : Prop := False\n\nend Solidity.Goals\n"),
    "Solidity/Goals.lean": "import Solidity.Goals.Balance\nimport Solidity.Goals.EndCleanup\n",
    "Solidity/Examples/Shop/Top.lean": "import Solidity.Examples.Shop.Base\n",
    "Solidity/Examples/Shop/Base.lean": "import Solidity.Dead\n",
    # Enough modules for a second batch of rows, and a file git ignores.
    **{f"Solidity/Many/M{i}.lean": "" for i in range(70)},
    "Solidity/Scratch/Ignored.lean": "import Solidity.Leaf\n",
    "lakefile.toml": 'name = "fixture"\n[[lean_lib]]\nname = "Solidity"\n',
}
PINS = {"statements": [{"decl": "Solidity.Ledger.quoted", "module": "Solidity.Ledger.Sum"},
                       {"decl": "Solidity.Ledger.balanced", "module": "Solidity.Ledger.Sum"},
                       {"decl": "Solidity.Ledger.assumed", "module": "Solidity.Ledger.Sum"}],
        "keptExamples": []}


def write_package(root, cone_check=False):
    types = (REPO / "Solidity/Goals/EndCleanup.lean").read_text()
    end = "/-- The declarations the pins must include" if cone_check else "/-- A goal module, its checks"
    types = types[types.index("namespace Solidity.EndCleanup"):types.index(end)]
    files = {**FILES, "Solidity/Goals/EndCleanup.lean": types + "\nend Solidity.EndCleanup\n",
             "Solidity/Tools/Goal.lean": (REPO / "Solidity/Tools/Goal.lean").read_text(),
             "lean-toolchain": (REPO / "lean-toolchain").read_text(), ".gitignore": ".lake\nSolidity/Scratch/\nlake-manifest.json\n"}
    if cone_check:
        closure = (REPO / "Solidity/Controls/ImportClosure.lean").read_text()
        files.update({
            "Solidity/Controls/ImportClosure.lean": closure[closure.index("namespace Solidity.Controls"):
                closure.index("structure ImportCertificate")] + "end Solidity.Controls\n",
            "Solidity/Goals/EndCleanup.lean": ("import Solidity.Tools.Goal\nimport Solidity.Controls.ImportClosure\n\n"
                                              + files["Solidity/Goals/EndCleanup.lean"]),
            "Solidity/EndCleanup/ConeCheck.lean": (REPO / "Solidity/EndCleanup/ConeCheck.lean").read_text(),
            "Solidity/Goals.lean": (FILES["Solidity/Goals.lean"]
                + "import Solidity.Scratch.Ignored\nimport Solidity.Scratch.Hidden\n"),
            # This import cannot keep Top in the cone because Hidden has no module row.
            "Solidity/Scratch/Hidden.lean": "import Solidity.Examples.Shop.Top\n",
            "Solidity/Dead.lean": FILES["Solidity/Dead.lean"] + "\ntheorem Solidity.Dead.marker : True := trivial\n",
            # Bundle keeps Ledger, but Ledger.Sum is reachable only by the proof pin.
            "Solidity/Ledger.lean": "-- The area's own file.\n",
            "Solidity/Examples/Shop/Bundle.lean": (
                "import Solidity.EndCleanup.ConeCheck\nimport Solidity.Ledger\n"
                + "".join(f"import Solidity.Many.M{i}\n" for i in range(70))),
        })
    for path, text in files.items():
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(text)
    subprocess.run(["git", "init", "-q", str(root)], check=True)


class CleanupTree(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.scratch = Path(tempfile.mkdtemp(prefix="cleanup-tree-test-"))
        cls.addClassCleanup(shutil.rmtree, cls.scratch)
        # The package has its own Lake cache, so a run leaves nothing in the shared one.
        env = mock.patch.dict(os.environ, {"LAKE_CACHE_DIR": str(cls.scratch / "cache")})
        env.start()
        cls.addClassCleanup(env.stop)
        cls.package = cls.scratch / "package"
        write_package(cls.package)
        cls.pins = cls.scratch / "pins.json"
        cls.pins.write_text(json.dumps(PINS))
        cls.copy = cls.scratch / "Snapshot.lean"
        done = cls.run_tool("--out", cls.copy)
        if done.returncode:
            raise AssertionError(done.stderr)

    @classmethod
    def run_tool(cls, *args, root=None, pins=None):
        return subprocess.run(["python3", "-B", str(SCRIPT), "--root", str(root or cls.package),
                               "--pins", str(pins or cls.pins), *map(str, args)], capture_output=True, text=True)

    def changed(self, path, text):
        """A copy of the built package with one file changed."""
        root = Path(tempfile.mkdtemp(dir=self.scratch)) / "package"
        shutil.copytree(self.package, root, symlinks=True)
        (root / path).write_text(text)
        return root

    def with_pins(self, **change):
        path = Path(tempfile.mkdtemp(dir=self.scratch)) / "pins.json"
        path.write_text(json.dumps({**PINS, **change}))
        return path

    def test_normal(self):
        text = self.copy.read_text()
        self.assertIn('⟨"Solidity.Ledger.Sum", ["Solidity.Goals.Balance", "Solidity.Leaf"], 15⟩', text)
        self.assertIn('def openGoals : List String := [\n  "Solidity.Goals.assumed",\n  "Solidity.Goals.unproved"]', text)
        self.assertIn('def goalProofs : List String := [\n  "Solidity.Ledger.assumed",\n'
                      '  "Solidity.Ledger.balanced",\n  "Solidity.Ledger.missing"]', text)
        self.assertIn('"Solidity.Goals.balanced", "\'Solidity.Ledger.balanced\' does not depend on any axioms"⟩', text)
        self.assertIn('"Solidity.Goals.assumed", "\'Solidity.Ledger.assumed\' depends on axioms: '
                      '[Solidity.Ledger.oracle]"⟩', text)

    def test_lean_reads_the_data_back(self):
        check = self.scratch / "Check.lean"
        check.write_text(self.copy.read_text() + f"""
open Solidity.EndCleanup {tool.SPACE}
#guard tree.modules.length == {sum(p.startswith("Solidity") for p in FILES) + 1}
#guard (tree.modules.filter (area ·.name == "Ledger")).map (·.lines) == [3, 15]
#guard tree.statements.map (·.decl) == ["Solidity.Ledger.assumed", "Solidity.Ledger.balanced", "Solidity.Ledger.quoted"]
#guard (tree.statements.map (·.type))[2]! == "\\"a\\\\\\"b\\\\\\\\\\" = \\"a\\\\\\"b\\\\\\\\\\" ∧ Solidity.leaf = 3"
""")
        done = subprocess.run(["lake", "lean", str(check)], cwd=self.package, capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)

    def test_same_tree_same_bytes(self):
        again = self.run_tool()
        self.assertEqual((again.returncode, again.stdout), (0, self.copy.read_text()))
        self.assertEqual(self.run_tool("--check", self.copy).returncode, 0)

    def test_statement_text_does_not_depend_on_other_pins(self):
        alone = self.run_tool(pins=self.with_pins(statements=PINS["statements"][:1])).stdout
        row = next(l for l in alone.splitlines() if l.startswith('  ⟨"Solidity.Ledger.quoted"'))
        self.assertIn(row, self.copy.read_text().splitlines())

    def test_module_without_imports(self):
        self.assertIn('  ⟨"Solidity.Leaf", [], 2⟩', self.copy.read_text())

    def test_changed_import_is_stale(self):
        root = self.changed("Solidity/Dead.lean", "import Solidity.Ledger\n")
        done = self.run_tool("--check", self.copy, root=root)
        self.assertEqual(done.returncode, 1, done.stderr)
        self.assertIn('committed:   ⟨"Solidity.Dead", ["Solidity.Leaf"], 1⟩', done.stderr)
        self.assertIn('now:         ⟨"Solidity.Dead", ["Solidity.Ledger"], 1⟩', done.stderr)

    def test_changed_statement_is_stale(self):
        source = FILES["Solidity/Ledger/Sum.lean"].replace("leaf = 3", "leaf = 1 + 2")
        done = self.run_tool("--check", self.copy, root=self.changed("Solidity/Ledger/Sum.lean", source))
        self.assertEqual(done.returncode, 1, done.stderr)
        self.assertIn("Solidity.leaf = 1 + 2", done.stderr)

    def test_edited_copy_is_stale(self):
        edited = self.scratch / "Edited.lean"
        for old, new in [('"Solidity.Leaf", [], 2', '"Solidity.Leaf", [], 1'), ("end Solidity.EndCleanup.Snapshot\n", "")]:
            edited.write_text(self.copy.read_text().replace(old, new))
            done = self.run_tool("--check", edited)
            self.assertEqual(done.returncode, 1, done.stderr)
            self.assertIn("is stale at line", done.stderr)
        self.assertEqual(self.run_tool("--check", self.scratch / "Absent.lean").returncode, 2)

    def test_missing_declaration(self):
        for decl, module, why in [
                ("Solidity.Ledger.absent", "Solidity.Ledger.Sum", "is not declared in Solidity.Ledger.Sum"),
                ("Solidity.leaf", "Solidity.Ledger.Sum", "is declared in Solidity.Leaf, not in Solidity.Ledger.Sum"),
                ("Solidity.leaf", "Solidity.Gone", "no module Solidity.Gone")]:
            done = self.run_tool(pins=self.with_pins(statements=[{"decl": decl, "module": module}]))
            self.assertEqual((done.returncode, done.stdout), (2, ""))
            self.assertIn(why, done.stderr)

    def test_refused_pins(self):
        for change, why in [({"keptExamples": ["Solidity.Dead"]}, "not under Solidity/Examples/"),
                            ({"keptExamples": ["Solidity.Examples.Gone"]}, "no module"),
                            ({"statements": PINS["statements"][:1] * 2}, "listed 2 times"),
                            ({"extra": []}, "expected statements")]:
            done = self.run_tool("--cone", pins=self.with_pins(**change))
            self.assertEqual(done.returncode, 2)
            self.assertIn(why, done.stderr)
        self.assertEqual(self.run_tool("--check", self.copy, pins=self.with_pins(keptExamples=None)).returncode, 2)

    def test_broken_build_is_an_error(self):
        done = self.run_tool(root=self.changed("Solidity/Leaf.lean", "def Solidity.leaf : Nat := \"three\"\n"))
        self.assertEqual((done.returncode, done.stdout), (2, ""))
        self.assertIn("failed", done.stderr)

    def test_unread_proof_is_an_error(self):
        # A declaration only the source lookup sees: the goal must not turn open in silence.
        source = FILES["Solidity/Ledger/Sum.lean"].replace("theorem balanced", "private theorem balanced")
        done = self.run_tool(root=self.changed("Solidity/Ledger/Sum.lean", source))
        self.assertEqual(done.returncode, 2)
        self.assertIn("does not declare Solidity.Ledger.balanced", done.stderr)

    def test_goals_must_be_the_registered_ones(self):
        source = FILES["Solidity/Goals/Balance.lean"] + "\nattribute [goal Solidity.Ledger.extra] Solidity.Goals.unproved\n"
        done = self.run_tool(root=self.changed("Solidity/Goals/Balance.lean", source))
        self.assertEqual(done.returncode, 2)
        self.assertIn("Solidity.Ledger.extra", done.stderr)

    def test_long_types_are_printed_whole(self):
        deep = "leaf" + " + 1)" * 80
        source = FILES["Solidity/Ledger/Sum.lean"].replace("end Solidity.Ledger\n", (
            f"def P (_ : Nat) : Prop := True\n\ntheorem withOUT : P ({'(' * 80}{deep}) := trivial\n\nend Solidity.Ledger\n"))
        pins = self.with_pins(statements=[{"decl": "Solidity.Ledger.withOUT", "module": "Solidity.Ledger.Sum"}])
        done = self.run_tool(root=self.changed("Solidity/Ledger/Sum.lean", source), pins=pins)
        self.assertIn(f'"Solidity.Ledger.P (Solidity.leaf{" + 1" * 80})"', done.stdout, done.stderr)

    def test_quote(self):
        self.assertEqual(tool.quote('a"\\\n\t\x01⟨é'), r'"a\"\\\n\t\x01⟨é"')

    def test_proofs_with_unusual_declarations(self):
        # Names a word boundary does not end, and a name only a macro declares.
        goals = "".join(f"@[goal Solidity.Odd.{p}]\ndef odd{i} : Prop := True\n\n" for i, p in enumerate(["a'", "b?", "c!", "made", "char"]))
        root = self.changed("Solidity/Goals/Balance.lean", FILES["Solidity/Goals/Balance.lean"].replace(
            "end Solidity.Goals\n", goals + "end Solidity.Goals\n"))
        (root / "Solidity/Odd.lean").write_text(
            "import Solidity.Goals.Balance\n\nnamespace Solidity.Odd\n\n"
            "theorem a' : Goals.odd0 := trivial\ntheorem b? : Goals.odd1 := trivial\ntheorem c! : Goals.odd2 := trivial\n\n"
            "def quote : Char := '\"'\ntheorem char : Goals.odd4 := trivial\n\n"
            "end Solidity.Odd\n")
        (root / "Solidity/Made.lean").write_text(
            "import Solidity.Goals.Balance\n\nmacro \"make \" n:ident : command => `(theorem $n : Solidity.Goals.odd3 := trivial)\n\n"
            "namespace Solidity.Odd\nmake made\nend Solidity.Odd\n")
        done = self.run_tool(root=root)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertIn('def openGoals : List String := [\n  "Solidity.Goals.assumed",\n  "Solidity.Goals.unproved"]', done.stdout)
        self.assertIn("1 goals have no declared proof: Solidity.Goals.unproved\n", done.stderr)

    def test_goal_about_the_copy_is_observed_with_it(self):
        root = self.changed("Solidity/Goals/Copy.lean", (
            "import Solidity.Snapshot\nimport Solidity.Tools.Goal\n\nnamespace Solidity.Goals\n\n"
            "@[goal Solidity.Copy.small]\ndef small : Prop :=\n"
            "  (EndCleanup.Snapshot.modules.any (·.name == \"Solidity.Bad\")) = false\n\nend Solidity.Goals\n"))
        (root / "Solidity/Copy.lean").write_text(
            "import Solidity.Goals.Copy\n\ntheorem Solidity.Copy.small : Goals.small := by unfold Goals.small; decide\n")
        with (root / "Solidity/Goals.lean").open("a") as index:
            index.write("import Solidity.Goals.Copy\n")
        copy, bad = root / "Solidity/Snapshot.lean", root / "Solidity/Bad.lean"
        copy.write_text(self.copy.read_text())
        pins = self.with_pins(statements=[{"decl": "Solidity.Copy.small", "module": "Solidity.Copy"}])
        # With Bad the proof fails. No copy is written that calls the goal open.
        bad.write_text("")
        for extra in [], ["--pins", pins]:
            done = self.run_tool("--out", copy, *extra, root=root)
            self.assertEqual(done.returncode, 2, done.stderr)
            self.assertIn("Solidity.Copy does not build", done.stderr)
            self.assertEqual(copy.read_text(), self.copy.read_text())
        # A copy that holds with Bad, as a tree without the proof gives it.
        (root / "Solidity/Copy.lean").rename(root / "Copy.away")
        self.assertEqual(self.run_tool("--out", copy, root=root).returncode, 0)
        open_goals = lambda: copy.read_text().split("def openGoals")[1].split("]")[0]
        self.assertIn('"Solidity.Goals.small"', open_goals())
        (root / "Copy.away").rename(root / "Solidity/Copy.lean")
        # Without it the proof holds of the new copy, though it fails on the old one.
        bad.unlink()
        self.assertEqual(self.run_tool("--check", copy, root=root).returncode, 1)
        done = self.run_tool("--out", copy, root=root, pins=pins)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertNotIn('"Solidity.Goals.small"', open_goals(), done.stderr)
        self.assertIn('⟨"Solidity.Copy.small", "Solidity.Copy", "Solidity.Goals.small", ', copy.read_text())
        self.assertEqual(self.run_tool("--check", copy, root=root, pins=pins).returncode, 0)

    def test_copy_inside_the_tree_lists_itself(self):
        root = self.changed("Solidity/Dead.lean", FILES["Solidity/Dead.lean"])
        copy = root / "Solidity/Snapshot.lean"
        self.assertEqual(self.run_tool("--out", copy, root=root).returncode, 0)
        text = copy.read_text()
        self.assertIn(f'⟨"Solidity.Snapshot", ["Solidity.Goals.EndCleanup"], {text.count(chr(10))}⟩', text)
        self.assertEqual(self.run_tool("--check", copy, root=root).returncode, 0)

    def test_cone(self):
        figures = json.loads(self.run_tool("--cone").stdout)
        self.assertEqual(figures["areas"]["Ledger"], {"modules": 2, "lines": 18, "outside": {"modules": 1, "lines": 3}})
        self.assertEqual(figures["outside_library"]["names"][:2], ["Solidity.Dead", "Solidity.Ledger"])
        self.assertEqual(figures["library_outside_with_every_example"], {"modules": 71, "lines": 3})
        shop = figures["example_options"]["Solidity.Examples.Shop"]
        self.assertEqual(shop, {"modules": 2, "lines": 2, "pins_needed": ["Solidity.Examples.Shop.Top"],
                                "library_gained": {"modules": 1, "lines": 1}, "other_examples_gained": {"modules": 0, "lines": 0}})
        kept = json.loads(self.run_tool("--cone", pins=self.with_pins(keptExamples=["Solidity.Examples.Shop.Top"])).stdout)
        self.assertEqual((kept["outside_library"]["names"][0], kept["outside_examples"]["names"]), ("Solidity.Ledger", []))
        # Without the pinned statement, its home is no root.
        bare = json.loads(self.run_tool("--cone", pins=self.with_pins(statements=[])).stdout)
        self.assertIn("Solidity.Ledger.Sum", bare["outside_library"]["names"])
        # A pinned statement that proves no registered goal makes its home no root.
        other = self.with_pins(statements=[{"decl": "Solidity.anything", "module": "Solidity.Dead"}])
        self.assertIn("Solidity.Dead", json.loads(self.run_tool("--cone", pins=other).stdout)["outside_library"]["names"])

    def test_certificate(self):
        root = self.scratch / "certificate-package"
        write_package(root, cone_check=True)
        pins = self.with_pins(
            statements=[PINS["statements"][1], {"decl": "Solidity.Dead.marker", "module": "Solidity.Dead"}],
            keptExamples=["Solidity.Examples.Shop.Top", "Solidity.Examples.Shop.Bundle"])
        snapshot = self.run_tool(root=root, pins=pins)
        self.assertEqual(snapshot.returncode, 0, snapshot.stderr)
        self.assertIn('"Solidity.Scratch.Ignored", "Solidity.Scratch.Hidden"', snapshot.stdout)
        self.assertNotIn('⟨"Solidity.Scratch.Ignored",', snapshot.stdout)
        self.assertNotIn('⟨"Solidity.Scratch.Hidden",', snapshot.stdout)
        first = self.run_tool("--certificate", root=root, pins=pins)
        self.assertEqual(first.returncode, 0, first.stderr)
        again = self.run_tool("--certificate", root=root, pins=pins)
        self.assertEqual((again.returncode, again.stdout), (0, first.stdout))
        check = self.scratch / "Certificate.lean"
        check.write_text(first.stdout + snapshot.stdout.split("\n", 1)[1] + f"""
open Solidity.EndCleanup {tool.SPACE} Solidity.EndCleanup.GeneratedCone Solidity.EndCleanup.ConeCheck
def pins : Pins := ⟨tree.statements, ["Solidity.Examples.Shop.Top", "Solidity.Examples.Shop.Bundle"], []⟩

example : (certificate.table.get certificate.size).name = "Solidity.Scratch.Hidden" := rfl
example : (certificate.table.get (certificate.size + 1)).name = "Solidity.Scratch.Ignored" := rfl
example : accepts tree pins certificate = true := by decide +kernel
example : tree.HeadlineCone pins :=
  have first : run tree pins certificate 0 entries0 = some mask0 := by decide +kernel
  have second : run tree pins certificate mask0 entries1 = some mask1 := by decide +kernel
  have firstRows : modules0 = certificate.slice 0 {tool.BATCH} := by decide +kernel
  have restRows : modules1 = certificate.slice {tool.BATCH} (certificate.size - {tool.BATCH}) := rfl
  have same : tree.modules = certificate.modules :=
    Certificate.modules_of_slice (Certificate.slice_append firstRows restRows)
  run_sound same (run_append first second) (by decide +kernel)
""")
        done = subprocess.run(["lake", "lean", str(check), "--", "--tstack=131072"],
                              cwd=root, capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        # A statement outside the goal registry does not keep its home.
        unpinned = self.with_pins(statements=json.loads(pins.read_text())["statements"],
                                  keptExamples=["Solidity.Examples.Shop.Bundle"])
        done = self.run_tool("--certificate", root=root, pins=unpinned)
        self.assertEqual((done.returncode, done.stdout, done.stderr), (2, "",
            "cleanup-tree: unreachable modules:\nSolidity.Dead\n"
            "Solidity.Examples.Shop.Base\nSolidity.Examples.Shop.Top\n"))

    def test_ambiguous_home(self):
        texts = {f"Solidity/{m}.lean": "theorem Solidity.twice : True := trivial\n" for m in "AB"}
        with self.assertRaisesRegex(tool.Failure, "Solidity.A and Solidity.B"):
            tool.proof_sources(texts, [{"proof": "Solidity.twice"}])


if __name__ == "__main__":
    unittest.main()
