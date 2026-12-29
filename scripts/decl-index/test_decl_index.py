#!/usr/bin/env python3
"""Declaration-index tests. The Lean-free CI job runs the Python cases.

With the pinned Lean and Lake on PATH, this also elaborates a tiny Lake project
to check query, stale artifacts, and incremental publication end to end.
"""
import contextlib, io, json, os, pathlib, shutil, subprocess, sys, tempfile, unittest
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import decl_index as d  # noqa: E402

ENV = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
           GIT_COMMITTER_EMAIL="t@t", GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")


def row(name, h, module="Solidity.A", kind="theorem", cls=None, **kw):
    r = {"name": name, "module": module, "kind": kind, "typeHash": str(h), "shapeHash": "s" + str(h),
         "typeConsts": 1, "typeClass": cls or f"{h}.0", "aliasOf": None, "deprecated": False, "proj": False}
    r.update(kw)
    return r


class Duplicates(unittest.TestCase):
    def test_groups_skip_aliases_deprecated_projections_and_defs(self):
        rows = [row("a", 1), row("b", 1), row("c", 1, aliasOf="a"), row("e", 1, deprecated=True),
                row("f", 1, proj=True), row("g", 1, kind="def"), row("h", 2), row("i", 3), row("j", 3), row("k", 3)]
        g = d.duplicate_groups(rows)
        self.assertEqual([[r["name"] for r in x] for x in g], [["i", "j", "k"], ["a", "b"]])
        self.assertEqual(d.redundant(g), 3)

    def test_ratchet(self):
        with tempfile.TemporaryDirectory() as t:
            idx, base = pathlib.Path(t) / "i.jsonl", pathlib.Path(t) / "b.json"
            idx.write_text("".join(json.dumps(r) + "\n" for r in [row("a", 1), row("b", 1), row("c", 1)]))
            saved = d.BASELINE; d.BASELINE = base
            try:
                base.write_text('{"duplicate_theorems": 2}'); self.assertEqual(d.ratchet(idx), 0)
                base.write_text('{"duplicate_theorems": 1}'); self.assertEqual(d.ratchet(idx), 1)
                base.write_text('{"duplicate_theorems": 5}'); d.ratchet(idx, update=True)
                self.assertEqual(json.loads(base.read_text())["duplicate_theorems"], 2)
                base.write_text('{"duplicate_theorems": -1}')
                with self.assertRaises(d.SetupError): d.ratchet(idx)
            finally:
                d.BASELINE = saved

    def test_empty_index_is_a_setup_error(self):
        with tempfile.NamedTemporaryFile("w", suffix=".jsonl", delete=False) as f: pass
        try:
            with self.assertRaises(d.SetupError): d.load(f.name)
        finally:
            os.unlink(f.name)


class Compare(unittest.TestCase):
    base = [row("Old.a", 1, "Solidity.X"), row("Lib.b", 2, "Solidity.Y"), row("Lib.c", 3, "Solidity.Y")]

    def run_cmp(self, head, sp=False, waived=frozenset(), touched=("Solidity.X",)):
        return d.compare(self.base, head, list(touched), sp, waived)

    def test_renamed_copy_fails_and_alias_passes(self):
        ok, rep = self.run_cmp(self.base[:1] + [row("New.copy", 2, "Solidity.X")])
        self.assertFalse(ok); self.assertIn("New.copy (Solidity.X) = Lib.b", "\n".join(rep))
        ok, rep = self.run_cmp(self.base[:1] + [row("New.copy", 2, "Solidity.X", aliasOf="Lib.b")])
        self.assertTrue(ok, rep)

    def test_two_new_copies_of_a_new_statement_fail(self):
        ok, rep = self.run_cmp([row("Old.a", 1, "Solidity.X"), row("n1", 9, "Solidity.X", cls="9.0"),
                                row("n2", 9, "Solidity.X", cls="9.0")])
        self.assertFalse(ok); self.assertIn("n2 (Solidity.X) = n1", "\n".join(rep))

    def test_rename_passes(self):
        ok, rep = self.run_cmp([row("Old.renamed", 1, "Solidity.X")])
        self.assertTrue(ok, rep); self.assertIn("rename Old.a -> Old.renamed", "\n".join(rep))

    def test_statement_change_fails_only_when_preserving(self):
        head = [row("Old.a", 7, "Solidity.X")]
        ok, rep = self.run_cmp(head); self.assertTrue(ok, rep); self.assertIn("statement changed: Old.a", "\n".join(rep))
        ok, rep = self.run_cmp(head, sp=True); self.assertFalse(ok)
        ok, rep = self.run_cmp(head, sp=True, waived={"statements"}); self.assertTrue(ok, rep)

    def test_removal_fails_only_when_preserving(self):
        ok, _ = self.run_cmp([]); self.assertTrue(ok)
        ok, rep = self.run_cmp([], sp=True); self.assertFalse(ok); self.assertIn("removed: Old.a", "\n".join(rep))

    def test_duplicate_waiver(self):
        ok, rep = self.run_cmp(self.base[:1] + [row("New.copy", 2, "Solidity.X")], waived={"duplicates"})
        self.assertTrue(ok, rep); self.assertIn("waived", "\n".join(rep))

    def test_untouched_modules_are_not_compared(self):
        ok, rep = self.run_cmp([row("Lib.b", 99, "Solidity.Y"), row("Old.a", 1, "Solidity.X")], sp=True)
        self.assertTrue(ok, rep)

    def test_key_needs_shape_and_constants_too(self):
        other = row("New.same_hash", 2, "Solidity.X"); other["shapeHash"] = "different"
        ok, rep = self.run_cmp(self.base[:1] + [other]); self.assertTrue(ok, rep)


class PrivateIdentity(unittest.TestCase):
    modules = ("Solidity.FixedBooleanSequence", "Solidity.FixedBooleanFailure")

    def rows(self):
        return [row("FixedBooleanSequence.selected", h, m, private=True)
                for h, m in enumerate(self.modules, 1)]

    def compare(self, base, head):
        return d.compare(base, head, self.modules, statement_preserving=True)

    def test_unchanged_collisions_in_either_order(self):
        rows = self.rows()
        for base in (rows, rows[::-1]):
            for head in (rows, rows[::-1]):
                with self.subTest(base=base, head=head):
                    ok, rep = self.compare(base, head)
                    self.assertTrue(ok, rep)
                    self.assertEqual(rep, ["ok decl-index: 2 touched module(s), 0 new duplicate(s), "
                                           "0 changed, 0 removed, 0 renamed"])

    def test_changed_private_collision_fails(self):
        rows = self.rows()
        for i in range(2):
            head = [dict(r) for r in rows]
            head[i]["typeHash"] = "changed"
            ok, rep = self.compare(rows, head)
            self.assertFalse(ok, rep)
            self.assertIn(f"statement changed: {rows[i]['name']} ({self.modules[i]})", rep)
            self.assertIn("1 changed, 0 removed", rep[-1])

    def test_removing_either_private_collision_fails(self):
        rows = self.rows()
        for i in range(2):
            ok, rep = self.compare(rows, [rows[1 - i]])
            self.assertFalse(ok, rep)
            self.assertIn(f"removed: {rows[i]['name']} ({self.modules[i]})", rep)
            self.assertIn("0 changed, 1 removed", rep[-1])

    def test_private_definitions_are_not_skipped(self):
        rows = [dict(r, kind="def") for r in self.rows()]
        for base in (rows, rows[::-1]):
            for head in (rows, rows[::-1]):
                ok, rep = self.compare(base, head)
                self.assertTrue(ok, rep)
            for i in range(2):
                head = [dict(r) for r in base]
                head[i]["typeHash"] = "changed"
                ok, rep = self.compare(base, head)
                self.assertFalse(ok, rep)
                self.assertIn("1 changed, 0 removed", rep[-1])
                ok, rep = self.compare(base, [base[i]])
                self.assertFalse(ok, rep)
                self.assertIn("0 changed, 1 removed", rep[-1])

    def test_public_module_move_passes(self):
        for private_field in ({}, {"private": False}):
            base = [row("Public.selected", 1, self.modules[0], **private_field)]
            head = [dict(base[0], module=self.modules[1])]
            ok, rep = self.compare(base, head)
            self.assertTrue(ok, rep)
            self.assertIn("0 changed, 0 removed, 0 renamed", rep[-1])

    def test_live_private_collision_is_still_a_duplicate(self):
        rows = self.rows()
        rows[1].update(typeHash=rows[0]["typeHash"], shapeHash=rows[0]["shapeHash"],
                       typeClass=rows[0]["typeClass"])
        head = [rows[1], row("Renamed.selected", 1, self.modules[0], private=True)]
        ok, rep = self.compare(rows, head)
        self.assertFalse(ok, rep)
        self.assertIn("1 new duplicate(s)", rep[-1])

    def test_private_rename_is_detected(self):
        rows = self.rows()
        head = [dict(rows[0], name="Renamed.selected"), rows[1]]
        ok, rep = self.compare(rows, head)
        self.assertFalse(ok, rep)  # strict preservation still reports the removed name
        self.assertIn("rename FixedBooleanSequence.selected -> Renamed.selected "
                      "(Solidity.FixedBooleanSequence)", rep)
        self.assertIn("1 renamed", rep[-1])


class Git(unittest.TestCase):
    def test_library_boundary_for_changed_and_touched_modules(self):
        with tempfile.TemporaryDirectory() as t:
            g = lambda *a: subprocess.run(["git", *a], cwd=t, env=ENV, check=True, capture_output=True, text=True).stdout.strip()
            g("init", "-q", "-b", "main")
            paths = ["Solidity/A.lean", "Solidity/Deleted.lean", "Solidity/Examples/E.lean",
                     "Solidity/Corpus/C.lean", "Solidity/TestSuite/T.lean",
                     "Solidity/Solkey/TestSuite.lean", "Solidity/Scratch/S.lean",
                     "Solidity/ExamplesExtra.lean"]
            for p in paths:
                f = pathlib.Path(t, p); f.parent.mkdir(parents=True, exist_ok=True); f.write_text("old\n")
            g("add", "-A"); g("commit", "-qm", "base"); g("branch", "base")
            for p in paths: pathlib.Path(t, p).write_text("new\n")
            pathlib.Path(t, "Solidity/Deleted.lean").unlink()
            g("add", "-A"); g("commit", "-qm", "change")
            cwd = os.getcwd(); os.chdir(t)
            try:
                self.assertEqual(d.touched_modules("base")[1], ["Solidity.A", "Solidity.ExamplesExtra"])
                self.assertEqual(d.changed_modules("base", "HEAD"),
                                 (["Solidity.A", "Solidity.ExamplesExtra"],
                                  {"Solidity.A", "Solidity.Deleted", "Solidity.ExamplesExtra"}))
            finally:
                os.chdir(cwd)

    def test_touched_modules_and_waivers(self):
        with tempfile.TemporaryDirectory() as t:
            g = lambda *a: subprocess.run(["git", *a], cwd=t, env=ENV, check=True, capture_output=True, text=True).stdout
            g("init", "-q", "-b", "main")
            os.makedirs(f"{t}/Solidity/Scratch")
            for p in ("Solidity/A.lean", "Solidity/B.lean", "Solidity/Scratch/S.lean"):
                pathlib.Path(t, p).write_text("x\n")
            g("add", "-A"); g("commit", "-qm", "base"); g("branch", "base")
            for p in ("Solidity/A.lean", "Solidity/Scratch/S.lean", "Solidity/C.lean", "notes.md"):
                pathlib.Path(t, p).write_text("y\n")
            os.unlink(f"{t}/Solidity/B.lean")
            g("add", "-A"); g("commit", "-qm", "change\n\nReview-Check: duplicates frozen statement copy")
            cwd = os.getcwd(); os.chdir(t)
            try:
                merge, mods = d.touched_modules("base")
                self.assertEqual(mods, ["Solidity.A", "Solidity.C"])
                self.assertEqual(d.waivers(merge), {"duplicates"})
            finally:
                os.chdir(cwd)


class LakeImports(unittest.TestCase):
    """dump builds the touched modules with Lake before linking oleans, so a declaration new on
    the lane is indexed even when .lake/build still holds an older olean (b2 pre-gate,
    MemoryStructDefaultPlan). Lake and Lean are faked: lean sees what the linked olean holds."""

    def dump_stale(self, build=True, replace_artifact=False):
        with tempfile.TemporaryDirectory() as t:
            top = pathlib.Path(t); lib = top / ".lake/build/lib/lean/Solidity"; lib.mkdir(parents=True)
            (lib / "M.olean").write_text("Old\n"); (lib / "M.trace").write_text('{"outputs": {"o": "abc123"}}')
            calls = []

            def run(cmd, cwd=None, env=None, **kw):
                calls.append(cmd[:2])
                if cmd[:2] == ["lake", "build"]:
                    (lib / "M.olean").write_text("Old\nMemoryStructDefaultPlan\n")
                elif cmd[:2] == ["lake", "setup-file"]:
                    return subprocess.CompletedProcess(cmd, 0,
                        json.dumps({"importArts": {"Solidity.M": [str(lib / "M.olean")]}}), "")
                elif cmd[:2] == ["lake", "env"]:
                    names = (lib / "M.olean").read_text().split()
                    if replace_artifact:
                        replacement = lib / "new.olean"
                        replacement.write_bytes((lib / "M.olean").read_bytes())
                        replacement.replace(lib / "M.olean")
                    pathlib.Path(env["DECLINDEX_OUT"]).write_text(
                        "".join(json.dumps(row(n, i, "Solidity.M")) + "\n" for i, n in enumerate(names)))
                    return subprocess.CompletedProcess(cmd, 0, f"decls={len(names)}\n", "")
                return subprocess.CompletedProcess(cmd, 0, "", "")

            saved = d.root, d.artifacts, d.subprocess.run, d.lake_build
            d.root, d.artifacts, d.subprocess.run = (lambda: top), (lambda: None), run
            if not build: d.lake_build = lambda top, modules: None
            try:
                out = top / "i.jsonl"
                if replace_artifact:
                    with self.assertRaisesRegex(d.SetupError, "Solidity.M: build artifact changed"):
                        d.dump(out, ["Solidity.M"])
                    self.assertFalse(out.exists())
                    return
                d.dump(out, ["Solidity.M"])
                return calls, [r["name"] for r in d.load(out)]
            finally:
                d.root, d.artifacts, d.subprocess.run, d.lake_build = saved

    def test_lake_build_runs_first(self):
        calls, names = self.dump_stale()
        self.assertEqual(calls, [["lake", "build"], ["lake", "setup-file"], ["lake", "env"]])
        self.assertIn("MemoryStructDefaultPlan", names)

    def test_old_invocation_misses_the_declaration(self):
        _, names = self.dump_stale(build=False)
        self.assertNotIn("MemoryStructDefaultPlan", names)

    def test_artifact_replaced_during_extraction_cannot_publish(self):
        self.dump_stale(replace_artifact=True)


class HostCache(unittest.TestCase):
    """Coordinator host (dc3): Lake built MemoryStructDefaultPlan into a cache other than the
    one decl_index guessed (no LAKE_CACHE_DIR, elan toolchain cache absent), .lake/build held
    only its trace, nothing was linked and Lean reported the olean missing."""

    def setUp(self):
        self.t = tempfile.TemporaryDirectory(); t = pathlib.Path(self.t.name)
        self.top, self.lib = t / "top", t / "lib"
        self.build = self.top / ".lake/build/lib/lean/Solidity/Evm"; self.build.mkdir(parents=True)
        (self.build / "MemoryStructDefaultPlan.trace").write_text(json.dumps({"outputs": {"o": "abc123"}}))
        self.xdg = t / "xdg"; (self.xdg / "lake/artifacts").mkdir(parents=True)
        self.env = {k: os.environ.get(k) for k in ("LAKE_CACHE_DIR", "XDG_CACHE_HOME", "HOME")}
        os.environ.pop("LAKE_CACHE_DIR", None); os.environ["XDG_CACHE_HOME"] = str(self.xdg)
        os.environ["HOME"] = str(t / "home")
        self.run_saved = d.subprocess.run
        d.subprocess.run = lambda cmd, **kw: subprocess.CompletedProcess(cmd, 1, "", "")  # no elan

    def tearDown(self):
        d.subprocess.run = self.run_saved
        for k, v in self.env.items():
            if v is None: os.environ.pop(k, None)
            else: os.environ[k] = v
        self.t.cleanup()

    M = "Solidity.Evm.MemoryStructDefaultPlan"

    def test_olean_in_xdg_cache_is_linked(self):
        (self.xdg / "lake/artifacts/abc123.olean").write_text("MemoryStructDefaultPlan")
        d.link_build(self.top, self.lib, [self.M])
        self.assertEqual((self.lib / "Solidity/Evm/MemoryStructDefaultPlan.olean").read_text(),
                         "MemoryStructDefaultPlan")

    def test_unresolved_needed_module_is_a_setup_error(self):
        (self.build / "Other.olean").write_text("x"); (self.build / "Other.trace").write_text('{"outputs": {"o": "abc123"}}')
        os.symlink(self.top / "gone.olean", self.build / "MemoryStructDefaultPlan.olean")
        with self.assertRaises(d.SetupError) as e: d.link_build(self.top, self.lib, [self.M])
        self.assertIn(self.M, str(e.exception))
        self.assertFalse(os.path.lexists(self.lib / "Solidity/Evm/MemoryStructDefaultPlan.olean"))

    def touched_importer(self):
        """Touched Solidity.Evm.User (olean in .lake/build) imports
        MemoryStructDefaultPlan, whose olean is only in a Lake artifact cache."""
        src = self.top / "Solidity/Evm"; src.mkdir(parents=True)
        (src / "User.lean").write_text("import Solidity.Evm.MemoryStructDefaultPlan\n\ndef u := 1\n")
        (src / "MemoryStructDefaultPlan.lean").write_text("def m := 0\n")
        (self.build / "User.olean").write_text("User"); (self.build / "User.trace").write_text('{"outputs": {"o": "bcd234"}}')
        return "Solidity.Evm.User"

    def test_transitive_import_olean_from_cache_is_linked(self):
        u = self.touched_importer()
        (self.xdg / "lake/artifacts/abc123.olean").write_text("MemoryStructDefaultPlan")
        d.link_build(self.top, self.lib, [u])
        self.assertEqual((self.lib / "Solidity/Evm/MemoryStructDefaultPlan.olean").read_text(),
                         "MemoryStructDefaultPlan")
        self.assertEqual((self.lib / "Solidity/Evm/User.olean").read_text(), "User")

    def test_unlinked_transitive_import_is_a_setup_error(self):
        u = self.touched_importer()
        with self.assertRaises(d.SetupError) as e: d.link_build(self.top, self.lib, [u])
        self.assertIn(self.M, str(e.exception))

    def test_header_imports_skip_comments(self):
        text = "/- header\n /- nested -/ -/\n-- line\nimport A.B -- why\n/-- doc -/\nimport C\n\ndef import_x := 1\nimport D\n"
        self.assertEqual(d.header_imports(text), ["A.B", "C"])
        self.assertEqual(d.header_imports("module\npublic import X\nimport all Y\n"), ["X", "Y"])

    def test_closure_follows_import_after_header_comment(self):
        src = self.top / "Solidity/Backend"; src.mkdir(parents=True)
        (src / "EvmVectors.lean").write_text("/-\nVectors.\n-/\nimport Solidity.Backend.Assembler\n")
        (src / "Assembler.lean").write_text("def a := 0\n")
        self.assertEqual(d.import_closure(self.top, ["Solidity.Backend.EvmVectors"]),
                         {"Solidity.Backend.EvmVectors", "Solidity.Backend.Assembler"})

    def test_trace_output_shapes(self):
        self.assertEqual(d.trace_hashes({"o": ["a.olean", "b"], "i": "c.ilean"}), ["a", "b", "c"])
        (self.build / "MemoryStructDefaultPlan.trace").write_text(json.dumps({"outputs": {"o": ["abc123.olean"]}}))
        (self.xdg / "lake/artifacts/abc123.olean").write_text("MemoryStructDefaultPlan")
        d.link_build(self.top, self.lib, [self.M])
        self.assertTrue((self.lib / "Solidity/Evm/MemoryStructDefaultPlan.olean").is_file())

    def test_olean_where_lake_fetched_it_is_linked(self):
        """H1071: Lake fetched the module into a cache only `lake env` names; the trace has no
        outputs and the hash is in the `.olean.hash` file Lake wrote next to the build path."""
        u = self.touched_importer()
        (self.build / "MemoryStructDefaultPlan.trace").write_text("{}")
        (self.build / "MemoryStructDefaultPlan.olean.hash").write_text("feedface00000001")
        fetched = self.top.parent / "fetched"; (fetched / "artifacts").mkdir(parents=True)
        (fetched / "artifacts/feedface00000001.olean").write_text("MemoryStructDefaultPlan")
        def run(cmd, **kw):
            if cmd[:2] == ["lake", "env"]:
                return subprocess.CompletedProcess(cmd, 0, "LAKE_CACHE_DIR=%s\nPATH=/x\n" % fetched, "")
            return subprocess.CompletedProcess(cmd, 1, "", "")
        d.subprocess.run = run
        d.link_build(self.top, self.lib, [u])
        self.assertEqual((self.lib / "Solidity/Evm/MemoryStructDefaultPlan.olean").read_text(),
                         "MemoryStructDefaultPlan")
        d.subprocess.run = lambda cmd, **kw: subprocess.CompletedProcess(cmd, 1, "", "")
        with self.assertRaises(d.SetupError): d.link_build(self.top, self.top.parent / "lib2", [u])

    def test_trace_output_absent_everywhere_names_module_and_hash(self):
        """H1086 (1): a synthetic trace names o=7035471506278441810, absent from the build dir
        and every cache: a setup error naming the module and hash, not Lean's missing object."""
        u = self.touched_importer()
        (self.build / "MemoryStructDefaultPlan.trace").write_text(json.dumps({"outputs": {"o": 7035471506278441810}}))
        with self.assertRaises(d.SetupError) as e: d.link_build(self.top, self.lib, [u])
        msg = str(e.exception)
        self.assertIn(self.M, msg); self.assertIn("%016x" % 7035471506278441810, msg)
        self.assertIn("setup", msg)

    def test_decimal_sidecar_matches_decimal_and_hex_traces(self):
        stem = self.build / "MemoryStructDefaultPlan"
        value = "15415156912065155277"
        stem.with_suffix(".olean").write_text("current")
        stem.with_suffix(".olean.hash").write_text(value)
        for h in (value, d.hex_hash(value)):
            stem.with_suffix(".trace").write_text(json.dumps({"outputs": {"o": [h]}}))
            d.link_build(self.top, self.lib / h, [self.M])
            self.assertEqual((self.lib / h / "Solidity/Evm/MemoryStructDefaultPlan.olean").read_text(), "current")
        stem.with_suffix(".olean.hash").write_text(str(int(value) + 1))
        with self.assertRaises(d.SetupError): d.link_build(self.top, self.lib / "stale", [self.M])

    def test_stale_build_olean_is_not_linked(self):
        """H1086 (2): .lake/build holds an old real olean while the trace names a newer one."""
        u = self.touched_importer()
        stale = self.build / "MemoryStructDefaultPlan.olean"; stale.write_text("old")
        (self.build / "MemoryStructDefaultPlan.olean.hash").write_text("0000000000000old")
        with self.assertRaises(d.SetupError) as e: d.link_build(self.top, self.lib, [u])
        self.assertIn(self.M, str(e.exception))
        self.assertFalse(os.path.lexists(self.lib / "Solidity/Evm/MemoryStructDefaultPlan.olean"))
        (self.xdg / "lake/artifacts/abc123.olean").write_text("current")
        d.link_build(self.top, self.top.parent / "lib2", [u])
        self.assertEqual((self.top.parent / "lib2/Solidity/Evm/MemoryStructDefaultPlan.olean").read_text(), "current")

    def test_local_build_olean_without_hash_file_is_linked(self):
        """Lake writes the trace after the olean and clears .olean.hash on a local build:
        such an olean is current whatever the mtimes say."""
        u = self.touched_importer()
        olean = self.build / "MemoryStructDefaultPlan.olean"; olean.write_text("local")
        os.utime(olean, (1, 1))
        d.link_build(self.top, self.lib, [u])
        self.assertEqual((self.lib / "Solidity/Evm/MemoryStructDefaultPlan.olean").read_text(), "local")

    def test_stale_output_beside_current_trace_is_not_linked(self):
        """H1165: Shrink's trace in the tree under test names the current olean, while a
        `.olean.hash` left by an older build and Lake's inputs jsonl (from the shared checkout's
        pre-split build) name the stale one, which is also in the cache."""
        u = self.touched_importer()
        cur, old = "%016x" % 596291098603368863, "%016x" % 16904971609354165623
        (self.build / "MemoryStructDefaultPlan.trace").write_text(
            json.dumps({"depHash": "15601523054474717107", "outputs": {"o": 596291098603368863}}))
        (self.build / "MemoryStructDefaultPlan.olean.hash").write_text(old)
        arts = self.xdg / "lake/artifacts"; (self.xdg / "lake/inputs").mkdir()
        (self.xdg / "lake/inputs/solidity.jsonl").write_text(
            json.dumps({"i": "15601523054474717107", "o": {"o": 16904971609354165623}}) + "\n")
        (arts / (old + ".olean")).write_text("stale")
        with self.assertRaises(d.SetupError) as e: d.link_build(self.top, self.lib, [u])
        self.assertIn(self.M, str(e.exception)); self.assertIn(cur, str(e.exception))
        self.assertFalse(os.path.lexists(self.lib / "Solidity/Evm/MemoryStructDefaultPlan.olean"))
        (arts / (cur + ".olean")).write_text("current")
        d.link_build(self.top, self.top.parent / "lib2", [u])
        self.assertEqual((self.top.parent / "lib2/Solidity/Evm/MemoryStructDefaultPlan.olean").read_text(), "current")

    def test_inputs_jsonl_with_two_outputs_is_stale(self):
        """A trace without outputs whose input hash Lake's jsonl maps to two oleans is refused;
        a single mapping is followed."""
        u = self.touched_importer()
        (self.build / "MemoryStructDefaultPlan.trace").write_text(json.dumps({"depHash": 7}))
        arts = self.xdg / "lake/artifacts"; (self.xdg / "lake/inputs").mkdir()
        (arts / "00000000000000aa.olean").write_text("current")
        (arts / "00000000000000bb.olean").write_text("stale")
        jl = self.xdg / "lake/inputs/solidity.jsonl"
        jl.write_text(json.dumps({"i": 7, "o": "00000000000000aa"}) + "\n")
        d.link_build(self.top, self.lib, [u])
        self.assertEqual((self.lib / "Solidity/Evm/MemoryStructDefaultPlan.olean").read_text(), "current")
        jl.write_text(jl.read_text() + json.dumps({"i": 7, "o": "00000000000000bb"}) + "\n")
        with self.assertRaises(d.SetupError) as e: d.link_build(self.top, self.top.parent / "lib2", [u])
        self.assertIn(self.M, str(e.exception))

    def test_whole_library_closure_is_checked(self):
        """The `import Solidity` run checks the root's closure too (failure 1 was reached there)."""
        self.touched_importer()
        (self.top / "Solidity.lean").write_text("import Solidity.Evm.User\n")
        (self.build.parent.parent / "Solidity.olean").write_text("root")
        (self.build.parent.parent / "Solidity.trace").write_text('{"outputs": {"o": "abc123"}}')
        with self.assertRaises(d.SetupError) as e: d.link_build(self.top, self.lib, ["Solidity"])
        self.assertIn(self.M, str(e.exception))


    def test_real_lake_decimal_files_and_split_outputs(self):
        stem = self.build / "MemoryStructDefaultPlan"
        parts = ("1000000000000011", "2000000000000011", "3000000000000011")
        stem.with_suffix(".trace").write_text(json.dumps({"outputs": {"o": parts, "r": "11"}}))
        arts = self.xdg / "lake/artifacts"
        for digest, ext in zip((*parts, "11"), (*d.OLEAN_PARTS, "ir")):
            (arts / f"{digest}.{ext}").write_text(ext)
        manifest = d.link_build(self.top, self.lib, [self.M])
        self.assertEqual([digest for _, (_, digest) in manifest], [*parts, "11"])
        (arts / f"{parts[2]}.olean.private").unlink()
        with self.assertRaisesRegex(d.SetupError, self.M):
            d.link_build(self.top, self.lib / "broken", [self.M])


class LakeResolution(unittest.TestCase):
    def test_selected_cache_artifact_can_differ_from_replayed_local_trace(self):
        with tempfile.TemporaryDirectory() as t:
            top = pathlib.Path(t)
            cache = top / "artifacts"
            cache.mkdir()
            built = top / ".lake/build/lib/lean/Solidity"
            built.mkdir(parents=True)
            selected = cache / "12345.olean"
            selected.touch()
            (built / "Shard.olean").touch()
            (built / "Shard.trace").write_text(json.dumps({"outputs": {"o": ["67890"]}}))
            setup = {"importArts": {"Solidity.Shard": [str(selected)]}}
            self.assertEqual(d.resolved_artifacts(top, ["Solidity.Shard"], setup, tracked=False),
                             [("Solidity.Shard", (str(selected), "12345"))])
            selected.unlink()
            with self.assertRaisesRegex(d.SetupError, "Solidity.Shard.*missing artifact"):
                d.resolved_artifacts(top, ["Solidity.Shard"], setup, tracked=False)


class SetupFailures(unittest.TestCase):
    def test_invalid_lake_artifact_mapping_is_a_setup_error(self):
        with self.assertRaisesRegex(d.SetupError, "invalid importArts mapping"):
            d.resolved_artifacts(pathlib.Path.cwd(), ["Solidity"], {"importArts": None}, tracked=False)

    def test_build_failure_and_interruption_never_publish(self):
        for result in ("build failed", "interrupted", "partial output"):
            with self.subTest(result=result), tempfile.TemporaryDirectory() as t:
                top = pathlib.Path(t)
                out = top / "out.jsonl"

                def run(cmd, **kwargs):
                    if cmd[:2] == ["lake", "build"]:
                        if result == "interrupted":
                            raise KeyboardInterrupt
                        if result == "build failed":
                            return subprocess.CompletedProcess(cmd, 1, "✖ Solidity.Broken\n", "")
                        return subprocess.CompletedProcess(cmd, 0, "", "")
                    part = pathlib.Path(kwargs["env"]["DECLINDEX_OUT"])
                    part.write_text(json.dumps(row("partial", 1)) + "\n")
                    return subprocess.CompletedProcess(cmd, 0, "decls=2", "")

                msg = io.StringIO()
                with mock.patch.object(d, "root", return_value=top), \
                     mock.patch.object(d, "lake_setup", return_value={}), \
                     mock.patch.object(d, "resolved_artifacts", return_value=[]), \
                     mock.patch.object(d.subprocess, "run", side_effect=run), contextlib.redirect_stderr(msg):
                    self.assertEqual(d.main(["dump", "--out", str(out), "Solidity.Broken"]), 2)
                self.assertIn("Solidity.Broken", msg.getvalue())
                self.assertIn("setup error", msg.getvalue())
                self.assertEqual(list(top.iterdir()), [])

    def test_checkpoint_setup_skip_is_opt_in_and_policy_failure_still_fails(self):
        with mock.patch.dict(os.environ, {"GATE_DECL_INDEX": "1"}), \
             mock.patch.object(d, "gate", side_effect=d.SetupError("Solidity.Broken: inconsistent olean")), \
             contextlib.redirect_stderr(io.StringIO()) as msg:
            self.assertEqual(d.main(["gate", "checkpoint"]), 0)
            self.assertIn("SKIP decl-index checkpoint", msg.getvalue())
            self.assertIn("Solidity.Broken", msg.getvalue())
            self.assertEqual(d.main(["gate", "full"]), 2)
            self.assertEqual(d.main(["gate", "touched"]), 2)
            os.environ["GATE_DECL_INDEX"] = "0"
            self.assertEqual(d.main(["gate", "checkpoint"]), 2)

        with tempfile.TemporaryDirectory() as t:
            idx = pathlib.Path(t) / "index.jsonl"
            baseline = pathlib.Path(t) / "baseline.json"
            idx.write_text("".join(json.dumps(row(n, 1)) + "\n" for n in ("a", "b")))
            baseline.write_text('{"duplicate_theorems": 0}')
            with mock.patch.dict(os.environ, {"GATE_DECL_INDEX": "1"}), \
                 mock.patch.object(d, "BASELINE", baseline), mock.patch.object(d, "git", return_value="abc"), \
                 mock.patch.object(d, "cache_dir", return_value=idx.parent), \
                 mock.patch.object(d, "index_commit", return_value=idx), contextlib.redirect_stdout(io.StringIO()) as msg:
                self.assertEqual(d.main(["gate", "checkpoint"]), 1)
                self.assertIn("FAIL duplicate_theorems: 1", msg.getvalue())

    def test_trace_without_output_hash_does_not_certify_local_olean(self):
        with tempfile.TemporaryDirectory() as t:
            top = pathlib.Path(t)
            build = top / ".lake/build/lib/lean/Solidity"
            build.mkdir(parents=True)
            (build / "Missing.olean").write_text("stale")
            (build / "Missing.ir").write_text("also stale")
            for trace in ({}, {"outputs": {"r": "11"}}):
                (build / "Missing.trace").write_text(json.dumps(trace))
                with mock.patch.object(d, "artifacts", return_value=[]), \
                     mock.patch.object(d, "lake_cache_dirs", return_value=[]):
                    with self.assertRaisesRegex(d.SetupError, "Solidity.Missing.*no recorded olean hash"):
                        d.link_build(top, top / "lib", ["Solidity.Missing"])

    def test_missing_build_names_the_module(self):
        with tempfile.TemporaryDirectory() as t:
            top = pathlib.Path(t)
            with self.assertRaisesRegex(d.SetupError, "Solidity.Missing"):
                d.link_build(top, top / "lib", ["Solidity.Missing"])


class TouchedFallback(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.top = pathlib.Path(work.name)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(self.top)
        self.git("init", "-q", "-b", "main")
        self.git("commit", "--allow-empty", "-qm", "too old")
        self.old = self.git("rev-parse", "HEAD")
        self.git("commit", "--allow-empty", "-qm", "first parent")
        self.prev = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "-c", "side", self.old)
        self.git("commit", "--allow-empty", "-qm", "second parent")
        self.side = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "main")
        self.git("merge", "--no-ff", "-qm", "merge base", "side")
        self.git("branch", "base")
        self.base = self.git("rev-parse", "HEAD")
        pathlib.Path("Solidity").mkdir()
        pathlib.Path("Solidity/A.lean").write_text("-- changed")
        self.git("add", "Solidity")
        self.git("commit", "-qm", "lane")
        self.cache = self.top / "cache"
        self.cache.mkdir()
        self.write_rows(self.cache / f"{self.side}.jsonl", [row("second.parent", 2)])
        self.write_rows(self.cache / f"{self.old}.jsonl", [row("too.old", 2)])

    def git(self, *args):
        return subprocess.run(["git", *args], cwd=self.top, env=ENV, check=True,
                              capture_output=True, text=True).stdout.strip()

    def write_rows(self, path, rows):
        path.write_text("".join(json.dumps(r) + "\n" for r in rows))

    def gate(self, head_rows):
        def dump(path, _):
            self.write_rows(path, head_rows)
            return "indexed head"
        with mock.patch.object(d, "dump", side_effect=dump) as dumped, \
             mock.patch.object(d, "INCREMENTAL_DEPTH", 1), mock.patch.dict(os.environ, {
                 "DECL_INDEX_CACHE": str(self.cache), "GATE_BASE": "base", "GATE_STATEMENT_PRESERVING": "1"
             }), contextlib.redirect_stdout(io.StringIO()) as stdout:
            status = d.gate("touched")
        return status, stdout.getvalue(), dumped.call_count

    def test_only_first_parent_within_depth_and_no_statement_changes(self):
        self.write_rows(self.cache / f"{self.prev}.jsonl",
                        [row("original", 1), row("existing", 2, "Solidity.B")])
        status, output, _ = self.gate([row("original", 3), row("copy", 2)])
        self.assertEqual(status, 1)
        self.assertIn(self.prev, output)
        self.assertIn("SKIP decl-index statements", output)
        self.assertIn("copy (Solidity.A) = existing", output)
        self.assertNotIn("statement changed", output)
        self.assertNotIn("removed", output)

    def test_no_usable_ancestor_skips_before_build(self):
        status, output, calls = self.gate([row("copy", 2)])
        self.assertEqual((status, calls), (0, 0))
        self.assertIn("SKIP", output)

    def test_invalid_cached_statement_key_falls_back_to_first_parent(self):
        self.write_rows(self.cache / f"{self.base}.jsonl", [row("invalid", 2, typeHash=None)])
        self.write_rows(self.cache / f"{self.prev}.jsonl", [row("existing", 2, "Solidity.B")])
        with contextlib.redirect_stderr(io.StringIO()) as stderr:
            status, output, _ = self.gate([row("copy", 2)])
        self.assertIn("invalid statement key", stderr.getvalue())
        self.assertEqual(status, 1)
        self.assertIn(self.prev, output)

    def test_upstream_and_lane_edit_the_same_module(self):
        self.git("switch", "-q", "base")
        pathlib.Path("Solidity").mkdir(exist_ok=True)
        pathlib.Path("Solidity/A.lean").write_text("-- changed upstream")
        self.git("add", "Solidity")
        self.git("commit", "-qm", "upstream")
        ancestor = self.git("rev-parse", "base^")
        self.git("switch", "-q", "-c", "both", "base")
        pathlib.Path("Solidity/A.lean").write_text("-- changed on lane")
        self.git("commit", "-qam", "lane")
        self.write_rows(self.cache / f"{ancestor}.jsonl", [row("existing", 2, "Solidity.B")])
        def dump(path, modules, *, top=None):
            self.assertEqual(modules, ["Solidity.A"])
            if top is not None:
                self.assertEqual((top / "Solidity/A.lean").read_text(), "-- changed upstream")
                rows = [row("upstream", 2)]
            else:
                rows = [row("upstream", 2), row("copy", 2)]
            self.write_rows(path, rows)
            return "indexed"
        with mock.patch.object(d, "dump", side_effect=dump), mock.patch.dict(os.environ, {
            "DECL_INDEX_CACHE": str(self.cache), "GATE_BASE": "base"
        }), contextlib.redirect_stdout(io.StringIO()) as stdout:
            self.assertEqual(d.gate("touched"), 1)
        self.assertIn("copy (Solidity.A) = existing", stdout.getvalue())
        self.assertNotIn("upstream (Solidity.A) =", stdout.getvalue())

    def test_unstable_upstream_module_cannot_supply_a_stale_witness(self):
        self.write_rows(self.cache / f"{self.prev}.jsonl", [row("stale", 2, "Solidity.B")])
        self.git("switch", "-q", "base")
        pathlib.Path("Solidity").mkdir(exist_ok=True)
        pathlib.Path("Solidity/B.lean").write_text("-- changed upstream")
        self.git("add", "Solidity/B.lean")
        self.git("commit", "-qm", "upstream")
        self.git("switch", "-q", "main")
        self.git("merge", "--no-ff", "-qm", "merge upstream", "base")
        ancestor = self.git("rev-parse", "base^")
        self.write_rows(self.cache / f"{ancestor}.jsonl", [row("stale", 2, "Solidity.B")])
        status, output, _ = self.gate([row("copy", 2)])
        self.assertEqual(status, 0)
        self.assertIn(ancestor, output)
        self.assertNotIn("= stale", output)

    def test_untracked_lakefile_cannot_override_tracked_build(self):
        pathlib.Path("lakefile.lean").touch()
        with self.assertRaisesRegex(d.SetupError, "untracked build configuration: lakefile.lean"):
            d.check_index_inputs(self.git("rev-parse", "HEAD"))

    def test_exact_cache_alone_controls_statement_preservation(self):
        self.write_rows(self.cache / f"{self.prev}.jsonl", [row("original", 3)])
        self.write_rows(self.cache / f"{self.base}.jsonl", [row("original", 1)])
        status, output, _ = self.gate([row("original", 3)])
        self.assertEqual(status, 1)
        self.assertIn("statement changed: original", output)
        self.assertNotIn("cached ancestor", output)


@unittest.skipUnless(shutil.which("lake") and shutil.which("lean"), "Lean and Lake required")
class QueryIntegration(unittest.TestCase):
    def setUp(self):
        fixture = tempfile.TemporaryDirectory()
        self.addCleanup(fixture.cleanup)
        self.top = pathlib.Path(fixture.name)
        toolchain = d.HERE.parents[1] / "lean-toolchain"
        if toolchain.is_file():
            shutil.copyfile(toolchain, self.top / "lean-toolchain")
        (self.top / "lakefile.toml").write_text('name = "fixture"\n[[lean_lib]]\nname = "Solidity"\n')
        (self.top / "Solidity").mkdir()
        self.write("Solidity.lean", "import Solidity.Bridge\nimport Solidity.Other\n")
        self.write("Solidity/Bridge.lean", "import Solidity.Visible\n")
        self.write("Solidity/Visible.lean", "theorem visible (n : Nat) : n + 0 = n := rfl\n")
        self.write("Solidity/Other.lean", "theorem hidden (n : Nat) : n + 0 = n := rfl\n")
        self.run_cmd("git", "init", "-q")

    def write(self, name, source):
        (self.top / name).write_text(source)

    def run_cmd(self, *cmd):
        return subprocess.run(cmd, cwd=self.top, capture_output=True, text=True,
                              env=dict(ENV, LEAN_NUM_THREADS="1", LAKE_ARTIFACT_CACHE="false"))

    def query(self, *files):
        return self.run_cmd(sys.executable, "-B", str(d.HERE / "decl_index.py"), "query", *files)

    def test_multiple_files_match_imported_and_unimported_library_modules(self):
        self.write("Draft.lean", "import Solidity.Bridge\nnamespace Demo\n"
                   "theorem draft (m : Nat) : m + 0 = m := by sorry\nend Demo\n")
        self.write("OtherDraft.lean", "namespace Demo\n"
                   "theorem draft (m : Nat) : m + 0 = m := by sorry\nend Demo\n")
        res = self.query("Draft.lean", "OtherDraft.lean")
        self.assertEqual(res.returncode, 1, res.stderr)
        first, second = res.stdout.split("OtherDraft.lean:")
        self.assertIn("Demo.draft", first)
        self.assertIn("visible (Solidity.Visible, imported)", first)
        self.assertIn("hidden (Solidity.Other, not imported)", first)
        self.assertIn("Demo.draft", second)
        self.assertIn("visible (Solidity.Visible, not imported)", second)

    def test_explicit_theorem_names_that_resemble_generated_names(self):
        self.write("Solidity/Other.lean", "theorem below : True := True.intro\n")
        self.write("Draft.lean", "theorem inj : True := by sorry\n")
        res = self.query("Draft.lean")
        self.assertEqual(res.returncode, 1, res.stderr)
        self.assertIn("inj:", res.stdout)
        self.assertIn("below (Solidity.Other, not imported)", res.stdout)

    def test_same_constant_name_from_another_module_is_not_a_match(self):
        self.write("Solidity/Other.lean", "def marker := 0\ntheorem hidden : marker = 0 := rfl\n")
        self.write("Draft.lean", "def marker := 1\ntheorem draft : marker = 0 := by sorry\n")
        res = self.query("Draft.lean")
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("draft: no matching theorems", res.stdout)

    def test_overlap_names_come_from_the_detached_merge_base(self):
        self.write("Solidity/Visible.lean", "theorem before : True := True.intro\n")
        self.assertEqual(self.run_cmd("git", "add", "Solidity").returncode, 0)
        self.assertEqual(self.run_cmd("git", "add", "Solidity.lean", "lakefile.toml", "lean-toolchain").returncode, 0)
        self.assertEqual(self.run_cmd("git", "commit", "-qm", "base").returncode, 0)
        base = self.run_cmd("git", "rev-parse", "HEAD").stdout.strip()
        self.write("Solidity/Visible.lean", "theorem after : True := True.intro\n")
        work = self.top / "work"
        work.mkdir()
        with mock.patch.dict(os.environ, {"LAKE_ARTIFACT_CACHE": "false"}):
            names = d.merge_base_names(self.top, base, ["Solidity.Visible"], work)
        self.assertIn(("", "before"), names)
        self.assertNotIn(("", "after"), names)
        self.assertFalse((work / "merge-base").exists())

    def test_incremental_commit_reindexes_unchanged_importers(self):
        cache = self.top / "indexes"
        cache.mkdir()
        self.write("Solidity/Visible.lean", "def witness : Nat := 0\ntheorem visible : True := True.intro\n")
        self.write("Solidity/Bridge.lean", "import Solidity.Visible\n"
                   "theorem dependent : @Eq _ witness witness := rfl\n")
        ready = self.run_cmd("lake", "update")
        self.assertEqual(ready.returncode, 0, ready.stderr)
        self.assertEqual(self.run_cmd("git", "add", ".").returncode, 0)
        self.assertEqual(self.run_cmd("git", "commit", "-qm", "base").returncode, 0)
        base = self.run_cmd("git", "rev-parse", "HEAD").stdout.strip()
        with contextlib.chdir(self.top), mock.patch.dict(os.environ, {"LAKE_ARTIFACT_CACHE": "false"}):
            first = d.index_commit(cache, base)
            old_rows = {r["name"]: r for r in d.load(first)}
            self.assertIn("visible", old_rows)
            self.assertIn("hidden", old_rows)
            self.write("Solidity/Visible.lean", "def witness : Int := 0\n"
                       "theorem replaced : True := True.intro\n")
            self.assertEqual(self.run_cmd("git", "commit", "-qam", "delta").returncode, 0)
            head = self.run_cmd("git", "rev-parse", "HEAD").stdout.strip()
            with contextlib.redirect_stdout(io.StringIO()) as msg:
                updated = d.index_commit(cache, head)
            self.assertIn(f"incremental index from {base}: 2 module(s) re-indexed", msg.getvalue())
            self.assertEqual(updated.name, f"{head}.jsonl")
            rows = {r["name"]: r for r in d.load(updated)}
            self.assertEqual(rows.keys() & {"hidden", "visible", "replaced"}, {"hidden", "replaced"})
            self.assertNotEqual(d.key(rows["dependent"]), d.key(old_rows["dependent"]))

    def test_valid_but_wrong_olean_cannot_publish(self):
        build = self.run_cmd("lake", "build", "Solidity")
        self.assertEqual(build.returncode, 0, build.stderr)
        path = self.top / ".lake/build/lib/lean/Solidity/Other.olean"
        stale = path.read_bytes()
        self.write("Solidity/Other.lean", "theorem updated : True := True.intro\n")
        build = self.run_cmd("lake", "build", "Solidity")
        self.assertEqual(build.returncode, 0, build.stderr)
        self.assertNotEqual(path.read_bytes(), stale)
        path.write_bytes(stale)
        out = self.top / "index.jsonl"
        with mock.patch.object(d, "root", return_value=self.top), \
             mock.patch.object(d, "lake_build"), mock.patch.object(d, "artifacts", return_value=[]), \
             mock.patch.object(d, "lake_cache_dirs", return_value=[]):
            with self.assertRaisesRegex(d.SetupError, "Solidity.Other: .* disagrees with Lake"):
                d.dump(out, ["Solidity"])
        self.assertFalse(out.exists())

    def test_module_mode_query_with_a_private_transitive_import(self):
        self.write("lakefile.toml", 'name = "fixture"\nleanOptions = {experimental.module = true}\n'
                   '[[lean_lib]]\nname = "Solidity"\n')
        self.write("Solidity.lean", "import Solidity.Bridge\nimport Solidity.Other\n")
        self.write("Solidity/Visible.lean", "module\npublic theorem privateDependency : True := True.intro\n")
        self.write("Solidity/Bridge.lean", "module\nimport Solidity.Visible\n"
                   "public theorem visible (n : Nat) : n + 0 = n := rfl\n")
        self.write("Draft.lean", "module\nimport Solidity.Bridge\n"
                   "public theorem draft (n : Nat) : n + 0 = n := by sorry\n")
        res = self.query("Draft.lean")
        self.assertEqual(res.returncode, 1, res.stderr)
        self.assertIn("visible (Solidity.Bridge, imported)", res.stdout)
        self.assertIn("hidden (Solidity.Other, not imported)", res.stdout)

    def test_none_and_elaboration_failure_have_distinct_status(self):
        self.write("Draft.lean", "theorem different : True := by sorry\n")
        res = self.query("Draft.lean")
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("different: no matching theorems", res.stdout)
        self.write("Draft.lean", "theorem broken : missing := by sorry\n")
        res = self.query("Draft.lean")
        self.assertEqual(res.returncode, 2, res.stderr)
        self.assertIn("Draft.lean", res.stderr)
        self.assertIn("missing", res.stderr)


if __name__ == "__main__":
    unittest.main()
