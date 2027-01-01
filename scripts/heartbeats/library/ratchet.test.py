#!/usr/bin/env python3
"""Synthetic, anchored protected-command tests; never seed production evidence."""
import copy
import hashlib
import importlib.util
import json
import math
import os
import sys
import time
from pathlib import Path
import signal
import subprocess
import tempfile
import unittest
from unittest import mock

SPEC = importlib.util.spec_from_file_location("heartbeat_ratchet", Path(__file__).with_name("ratchet.py"))
ratchet = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ratchet)


def command_inputs(tools, module):
    argv, env = ratchet.replay_command(tools, module, "<records>")
    return {"argv": argv, "replay": {"env": ratchet.fingerprint(env)}}


class SerialBuildTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name)
        self.tools = mock.Mock(lean="/bin/lean", args=["-j1", "--plugin=fixture"])
        self.tools.environment = {"toolchain": "g", "binaries": {"bin/lean": "b"}}
        self.tools.weak = ["--tstack=131072"]
        self.tools.kept.return_value = {}
        self.tools.foreign.return_value = 0
        self.tools.env = {"LAKE_CACHE_DIR": str(self.directory / "cache")}
        self.tools.current_tables.return_value = {}
        patch = mock.patch.object(ratchet, "Tools", return_value=self.tools)
        self.plugin = patch.start()
        self.addCleanup(patch.stop)
        self.events = []
        self.active = False

    def invocation(self, kind, target, result):
        self.assertFalse(self.active, "target subprocesses overlap")
        self.active = True
        self.events.append((kind, target))
        self.active = False
        return result

    def run_build(self, instrumented, plain=(), targets=("First", "Second")):
        instrumented = iter(instrumented)
        plain = iter(plain)
        def lake(args, env):
            self.assertEqual(args, ["-f", str(self.directory / "lakefile.toml"), "build", args[-1]])
            self.assertEqual(env["HEARTBEATS_DIR"], str(self.directory / "build-records"))
            return self.invocation("instrumented", args[-1], next(instrumented))
        def call(args, **kwargs):
            self.assertEqual(args[:2], ["lake", "build"])
            self.assertEqual(len(args), 3)
            return self.invocation("plain", args[-1], next(plain))
        with mock.patch.object(ratchet, "lake", side_effect=lake), \
             mock.patch.object(ratchet.subprocess, "call", side_effect=call):
            return ratchet.build(self.directory, targets)

    def test_repeated_target_is_built_once(self):
        self.assertEqual(self.run_build([(0, [])], targets=["First", "First"]), 0)
        self.assertEqual((self.directory / "targets").read_text(), "First\n")
        self.assertEqual(self.events, [("instrumented", "First")])

    def test_multi_target_success_and_manifest(self):
        self.assertEqual(self.run_build([(0, []), (0, [])]), 0)
        self.assertEqual(self.events, [("instrumented", "First"), ("instrumented", "Second")])
        self.assertEqual((self.directory / "targets").read_text(), "First\nSecond\n")

    def test_unestablished_import_tables_fail_before_any_target_is_built(self):
        self.tools.current_tables.side_effect = ValueError("stale even after a rebuild")
        with mock.patch("builtins.print") as output:
            self.assertEqual(self.run_build([]), 1)
        self.assertEqual(self.events, [])
        self.assertIn("stale even after a rebuild", output.call_args.args[0])

    def test_every_lake_call_of_a_build_uses_the_measured_tree_tables(self):
        self.tools.current_tables.return_value = {"LAKE_CACHE_DIR": "/private"}
        seen = []
        def lake(args, env):
            seen.append(env["LAKE_CACHE_DIR"])
            return 1, []
        def plain(args, **kwargs):
            seen.append(kwargs["env"]["LAKE_CACHE_DIR"])
            return 0
        with mock.patch.object(ratchet, "lake", side_effect=lake), \
             mock.patch.object(ratchet.subprocess, "call", side_effect=plain):
            self.assertEqual(ratchet.build(self.directory, ["First"]), 0)
        self.assertEqual(seen, ["/private", "/private"])
        self.tools.current_tables.assert_called_once_with(["First"])

    def test_plugin_initialization_failure_builds_every_target(self):
        raw = self.directory / "build-records"
        raw.mkdir()
        (raw / "Stale.tsv").write_text("stale")
        self.plugin.side_effect = OSError("plugin unavailable")
        self.assertEqual(self.run_build([], [7, 0]), 7)
        self.assertFalse((raw / "Stale.tsv").exists())
        self.assertEqual(self.events, [("plain", "First"), ("plain", "Second")])
        self.assertEqual((self.directory / "targets").read_text(), "First\nSecond\n")

    def test_early_environment_failure_still_builds_every_target(self):
        self.tools.prepare_environment.side_effect = OSError("unavailable compiler")
        self.assertEqual(self.run_build([], [0, 7]), 7)
        self.assertEqual(self.events, [("plain", "First"), ("plain", "Second")])
        self.assertFalse((self.directory / "environment.json").exists())

    def test_recognized_failed_module_fallback(self):
        self.assertEqual(self.run_build([(1, ["Dependency"]), (0, []), (0, [])], [0]), 0)
        self.assertEqual(self.events, [("instrumented", "First"), ("plain", "Dependency"),
                                      ("instrumented", "First"), ("instrumented", "Second")])
        self.assertEqual((self.directory / "plain").read_text(), "Dependency\n")

    def test_plain_success_still_requires_canonical_measurement(self):
        module = "Solidity.KeySort"
        self.assertEqual(self.run_build([(1, [module]), (0, [])], [0], [module]), 0)
        def candidate(modules, records, *, snapshot):
            self.assertEqual(modules, [module])
            ratchet.write_inputs(records / f"{module}.inputs.json", {"route": ratchet.ROUTE})
            return {module: self.directory / "missing.tsv"}
        self.tools.inputs.return_value = {module: {"route": ratchet.ROUTE}}
        self.tools.kept.side_effect = candidate
        with mock.patch.object(ratchet, "measure", return_value=False) as measure:
            self.assertEqual(ratchet.check(self.directory), 1)
            measure.assert_called_once()
        with mock.patch.object(ratchet, "collect", return_value=ratchet.Measurements({}, (None, None))):
            self.assertEqual(ratchet.check(self.directory), 1)

    def test_missing_target_cannot_disappear_from_denominator(self):
        (self.directory / "targets").write_text("First\n")
        with mock.patch.object(ratchet, "collect", return_value=ratchet.Measurements({}, (None, None))):
            self.assertEqual(ratchet.check(self.directory), 1)

    def test_transient_replay_failure_is_retried_once(self):
        (self.directory / "targets").write_text("First\n")
        crash = ValueError("heartbeats: pinned measurement failed for M: killed by SIGBUS (exit status -7)")
        empty = ratchet.Measurements({}, (None, None))
        with mock.patch.object(ratchet, "collect", side_effect=[crash, empty]) as collect:
            self.assertEqual(ratchet.check(self.directory), 1)  # retried, then no measurement
            self.assertEqual(collect.call_count, 2)
        with mock.patch.object(ratchet, "collect", side_effect=[crash, crash]) as collect:
            self.assertEqual(ratchet.check(self.directory), 1)
            self.assertEqual(collect.call_count, 2)
        real = ValueError("heartbeats: pinned measurement failed for M: exit status 1")
        with mock.patch.object(ratchet, "collect", side_effect=[real]) as collect:
            self.assertEqual(ratchet.check(self.directory), 1)
            self.assertEqual(collect.call_count, 1)
        changed = ValueError("heartbeats: measurement input changed: /r/.git/worktrees/w/index")
        self.assertTrue(ratchet.transient_failure(changed))

    def test_unrecognized_failure_final_plain_retry(self):
        self.assertEqual(self.run_build([(1, []), (0, [])], [0]), 0)
        self.assertEqual(self.events, [("instrumented", "First"), ("plain", "First"),
                                      ("instrumented", "Second")])

    def test_retry_failure_not_masked_by_later_success(self):
        self.assertEqual(self.run_build([(1, []), (0, [])], [9]), 9)
        self.tools.kept.assert_not_called()

    def test_failed_module_fallback_and_retry_failures(self):
        self.assertEqual(self.run_build([(1, ["A", "B"]), (0, [])], [8, 0, 6]), 6)
        self.assertEqual(self.events, [("instrumented", "First"), ("plain", "A"),
                                      ("plain", "B"), ("plain", "First"),
                                      ("instrumented", "Second")])

    def test_repeated_failed_module_uses_final_retry(self):
        self.assertEqual(self.run_build([(1, ["A"]), (1, ["A"]), (0, [])], [0, 5]), 5)

    def test_failed_record_removed_before_fallback_with_prior_records_retained(self):
        records = self.directory / "build-records"
        calls = 0
        def lake(args, env):
            nonlocal calls
            calls += 1
            if calls == 1:
                (records / "First.tsv").write_text("good")
                return 0, []
            if calls == 2:
                (records / "Dependency.tsv").write_text("partial")
                return 1, ["Dependency"]
            self.assertFalse((records / "Dependency.tsv").exists())
            self.assertEqual((records / "First.tsv").read_text(), "good")
            return 0, []
        def plain(args, **kwargs):
            self.assertEqual(args, ["lake", "build", "Dependency"])
            self.assertFalse((records / "Dependency.tsv").exists())
            self.assertEqual((records / "First.tsv").read_text(), "good")
            return 0
        with mock.patch.object(ratchet, "lake", side_effect=lake), \
             mock.patch.object(ratchet, "collect", return_value={"First": []}) as collect, \
             mock.patch.object(ratchet.subprocess, "call", side_effect=plain):
            self.assertEqual(ratchet.build(self.directory, ["First", "Second"]), 0)
        self.assertEqual((records / "failed/2-Dependency.tsv").read_text(), "partial")
        collect.assert_called_once_with(self.directory, ["First"], provenance={})

    def test_records_accumulate_and_cache_identity_is_preserved(self):
        records = self.directory / "build-records"
        records.mkdir()
        (records / "Stale.tsv").write_text("stale")
        def lake(args, env):
            target = args[-1]
            self.assertFalse((records / "Stale.tsv").exists())
            if target == "Second":
                self.assertEqual((records / "First.tsv").read_text(), "first")
            (records / f"{target}.tsv").write_text(target.lower())
            return 0, []
        canonical = self.directory / "records"
        canonical.mkdir()
        (canonical / "First.tsv").write_text("stale")
        def measure(tools, module, dest, inputs):
            self.assertNotEqual(dest, canonical)
            (dest / f"{module}.tsv").write_text("1\t1\t8201109\tdefinition x\n2\t2\t1\teoi\n")
            return True
        kept = self.directory / "cached.tsv"
        def candidates(modules, records, *, snapshot):
            for m in modules:
                ratchet.write_inputs(records / f"{m}.inputs.json", {"module": m})
            return {"First": kept, "Second": self.directory / "second.tsv"}
        self.tools.inputs.return_value = {m: {"module": m} for m in ("First", "Second")}
        self.tools.kept.side_effect = candidates
        with mock.patch.object(ratchet, "lake", side_effect=lake), \
             mock.patch.object(ratchet, "source", return_value=__file__), \
             mock.patch.object(ratchet.subprocess, "run", return_value=mock.Mock(returncode=0)) as restore, \
             mock.patch.object(ratchet, "measure", side_effect=measure):
            self.assertEqual(ratchet.build(self.directory, ["First", "Second"]), 0)
        restore.assert_not_called()
        self.tools.kept.assert_called_once_with(["First", "Second"], mock.ANY, snapshot=self.tools.inputs.return_value)
        self.assertEqual(kept.read_text(), "1\t1\t8201109\tdefinition x\n2\t2\t1\teoi\n")
        self.assertEqual((canonical / "Second.tsv").read_text(), kept.read_text())

    def test_build_cache_hit_is_reported_as_kept_by_check(self):
        def lake(args, env):
            (Path(env["HEARTBEATS_DIR"]) / "First.tsv").write_text("1\t1\t8366000\tdefinition x\n")
            return 0, []
        record = self.directory / "cached.tsv"
        record.write_text("1\t1\t8201109\tdefinition x\n2\t2\t1\teoi\n")
        inputs = {"route": ratchet.ROUTE, "environment": ratchet.environment_fingerprint(self.tools.environment)}
        ratchet.seal(record, ratchet.fingerprint(inputs))
        self.tools.inputs.return_value = {"First": inputs}
        def kept(modules, records, *, snapshot):
            ratchet.write_inputs(records / "First.inputs.json", inputs)
            return {"First": record}
        self.tools.kept.side_effect = kept
        with mock.patch.object(ratchet, "lake", side_effect=lake), \
             mock.patch.object(ratchet, "source", return_value=__file__):
            self.assertEqual(ratchet.build(self.directory, ["First"]), 0)
        provenance = {}
        rows = ratchet.collect(self.directory, ["First"], provenance=provenance)
        self.assertEqual((rows["First"][0][2], provenance), (8201109, {"First": "kept"}))

    def test_unequal_cold_build_record_is_not_from_this_build(self):
        canonical = "1\t1\t8201109\tdefinition x\n2\t2\t1\teoi\n"
        for built, expected in ((canonical, "fresh"), ("1\t1\t8366000\tdefinition x\n2\t2\t1\teoi\n", "unequal"),
                                (None, "unequal")):
            with self.subTest(built=built):
                def lake(args, env):
                    if built is not None:
                        (Path(env["HEARTBEATS_DIR"]) / "First.tsv").write_text(built)
                    else:
                        (Path(env["HEARTBEATS_DIR"]) / "First.tsv").write_text(canonical)
                    return 0, []
                inputs = {"route": ratchet.ROUTE, "environment": ratchet.environment_fingerprint(self.tools.environment)}
                self.tools.inputs.return_value = {"First": inputs}
                self.tools.inputs.side_effect = None
                def kept(modules, records, *, snapshot):
                    ratchet.write_inputs(records / "First.inputs.json", inputs)
                    return {"First": self.directory / "store.tsv"}
                self.tools.kept.side_effect = kept
                def measure(tools, module, dest, inputs):
                    (dest / f"{module}.tsv").write_text(canonical)
                    return True
                with mock.patch.object(ratchet, "lake", side_effect=lake), \
                     mock.patch.object(ratchet, "measure", side_effect=measure), \
                     mock.patch.object(ratchet, "source", return_value=__file__):
                    self.assertEqual(ratchet.build(self.directory, ["First"]), 0)
                (self.directory / "store.tsv").unlink()
                if built is None:
                    (self.directory / "build-records/First.tsv").unlink()
                provenance = {}
                rows = ratchet.collect(self.directory, ["First"], provenance=provenance)
                self.assertEqual((rows["First"][0][2], provenance), (8201109, {"First": expected}))
                out = []
                with mock.patch.object(ratchet, "collect", return_value=rows) as collect, \
                     mock.patch.object(ratchet, "read_baselines", return_value={}), \
                     mock.patch.object(ratchet, "git", return_value="base\n"), \
                     mock.patch("builtins.print", side_effect=lambda *a, **k: out.append(" ".join(map(str, a)))):
                    collect.side_effect = lambda d, t, provenance: provenance.update({"First": expected}) or rows
                    self.assertEqual(ratchet.check(self.directory), 0)
                summary = out[-1]
                if expected == "fresh":
                    self.assertIn("records: 1 from this build, 0 kept for the same inputs, 0 compiled now;", summary)
                else:
                    self.assertIn("records: 0 from this build, 0 kept for the same inputs, 0 compiled now, "
                                  "1 unequal to their build record;", summary)
                    self.assertIn("not counted as from this build", "\n".join(out))

    def test_pin_transitive_artifacts_and_exclude_local_search(self):
        records = self.directory
        self.tools.lean = "/toolchain/bin/lean"
        self.tools.env = {"LEAN_PATH": "/stale"}
        self.tools.paths = {"D": Path("/cache/1.olean"), "T": Path("/cache/2.olean")}
        ratchet.write_inputs(records / "M.inputs.json", {"imports": {"D": "1", "T": "2"}})
        setup = {"name": "M", "isModule": False, "dynlibs": ["native.so"],
                 "importArts": {"D": ["/cache/1.olean"]}}
        self.tools.setups = {"M": setup}
        inputs = {"imports": {"D": "1", "T": "2"}}
        inputs["setup"] = ratchet.fingerprint(ratchet.measurement_setup(self.tools, "M", inputs))
        inputs.update(command_inputs(self.tools, "M"))
        with mock.patch.object(ratchet.subprocess, "run", return_value=mock.Mock(returncode=0)) as run:
            ratchet.measure(self.tools, "M", records, inputs)
        saved = json.loads((records / "M.setup.json").read_text())
        self.assertEqual(saved["importArts"]["T"], ["/cache/2.olean"])
        self.assertEqual(saved["dynlibs"], ["native.so"])
        self.assertEqual(run.call_args.kwargs["env"]["LEAN_PATH"], "/toolchain/lib/lean")
        setup["importArts"]["D"] = ["/stale/D.olean"]
        with self.assertRaisesRegex(ValueError, "setup disagrees"):
            ratchet.measure(self.tools, "M", records, inputs)

    def test_failed_replay_reports_exit_status_and_output_tail(self):
        records = self.directory
        self.tools.lean = "/toolchain/bin/lean"
        self.tools.env = {}
        self.tools.paths = {}
        self.tools.setups = {"M": {"name": "M", "isModule": False, "importArts": {}}}
        inputs = {"imports": {}}
        inputs["setup"] = ratchet.fingerprint(ratchet.measurement_setup(self.tools, "M", inputs))
        inputs.update(command_inputs(self.tools, "M"))
        lines = [f"line {i}" for i in range(500)]
        def failing(code):
            def run(argv, **kwargs):
                self.assertNotEqual(kwargs["stdout"], ratchet.subprocess.DEVNULL)
                kwargs["stdout"].write(b"info: replayed\n")
                kwargs["stderr"].write(("\n".join(lines) + "\nINTERNAL PANIC: out of memory\n").encode())
                return mock.Mock(returncode=code)
            return run
        for code, status in ((3, "exit status 3"), (-9, "killed by SIGKILL")):
            with self.subTest(code=code), \
                 mock.patch.object(ratchet.subprocess, "run", side_effect=failing(code)):
                with self.assertRaises(ValueError) as caught:
                    ratchet.compile_record(self.tools, "M", records, inputs)
                message = str(caught.exception)
                self.assertIn("pinned measurement failed for M: " + status, message)
                self.assertIn("info: replayed", message)
                self.assertIn("INTERNAL PANIC: out of memory", message)
                self.assertIn("tail only", message)
                self.assertNotIn("line 300\n", message)
                self.assertLessEqual(message.count("\n"), 2 * ratchet.REPLAY_TAIL_LINES + 10)
                self.tools.verify_files.assert_not_called()
                (records / "M.tsv").unlink()
        with mock.patch.object(ratchet.subprocess, "run", return_value=mock.Mock(returncode=0)):
            self.assertTrue(ratchet.measure(self.tools, "M", records, inputs))

    def test_local_and_missing_use_one_snapshot(self):
        records = self.directory / "records"
        records.mkdir()
        ratchet.write_environment(self.directory, self.tools.environment)
        inputs = {"route": ratchet.ROUTE, "environment": ratchet.environment_fingerprint(self.tools.environment)}
        ratchet.write_inputs(records / "First.inputs.json", inputs)
        path = records / "First.tsv"
        path.write_text("1\t1\t42\teoi\n")
        ratchet.seal(path, ratchet.fingerprint(inputs))
        snapshot = {"First": inputs, "Second": dict(inputs, module="Second")}
        self.tools.inputs.return_value = snapshot
        with mock.patch.object(ratchet, "source", return_value=__file__):
            with self.assertRaisesRegex(ValueError, "unresolved measurement"):
                ratchet.collect(self.directory, ["First", "Second"])
        self.tools.inputs.assert_called_once_with(["First", "Second"], mock.ANY)
        self.tools.kept.assert_called_once_with(["Second"], mock.ANY, snapshot=snapshot)

    def test_no_environment_fallback_for_local_record(self):
        records = self.directory / "records"
        records.mkdir()
        (records / "M.tsv").write_text("1\t1\t10\tdefinition x\n")
        ratchet.write_environment(self.directory, self.tools.environment)
        ratchet.write_inputs(records / "M.inputs.json", {"route": ratchet.ROUTE})
        with self.assertRaisesRegex(ValueError, "missing record environment"):
            ratchet.collect(self.directory, ["M"])

    def test_trace_first_divergent_command_and_missing_tail(self):
        built = self.directory / "build-records"
        built.mkdir()
        records = self.directory / "records"
        records.mkdir()
        ratchet.write_inputs(records / "M.inputs.json", {"environment": "abc"})
        path = built / "M.tsv"
        path.write_text("1\t1\t100\tnamespace\n2\t3\t8365900\tdefinition x\n")
        rows = ratchet.read_record(path)
        with mock.patch("builtins.print") as output:
            ratchet.trace_difference(self.directory, "M", rows, "compiled")
            output.assert_not_called()
            for other in (rows[:1], [rows[0], (2, 3, 8200900, "definition x")]):
                ratchet.trace_difference(self.directory, "M", other, "compiled")
                message = output.call_args.args[0]
                self.assertIn("first route difference at command 2", message)
                self.assertIn("environment abc", message)
                self.assertIn("pinned lean (compiled)", message)
            self.assertIn("raw totals 8366000 vs 8201000", message)

    def test_build_record_cannot_mask_failed_remeasurement(self):
        def lake(args, env):
            (Path(env["HEARTBEATS_DIR"]) / "First.tsv").write_text("1\t1\t8366000\tdefinition x\n")
            return 0, []
        with mock.patch.object(ratchet, "lake", side_effect=lake), \
             mock.patch.object(ratchet, "collect", return_value=ratchet.Measurements({}, (None, None))):
            self.assertEqual(ratchet.build(self.directory, ["First"]), 1)
        self.assertFalse((self.directory / "records/First.tsv").exists())

    def test_local_mixed_run_requires_rebuild(self):
        records = self.directory / "records"
        records.mkdir()
        (records / "First.tsv").write_text("1\t1\t8366000\tdefinition x\n")
        for fresh_only in (True, False):
            with self.assertRaisesRegex(ValueError, "unknown measurement route"):
                ratchet.collect(self.directory, ["First"], fresh_only=fresh_only)


class ProtectedHeartbeatTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.path = Path(self.temp.name) / "fixture.json"
        self.nonce = "ab" * 32
        self.fixtures = {}
        modules = {}
        for module, limit in ratchet.PROTECTED_LIMITS.items():
            old_count, added_count = (13, 5) if module.endswith("PrimitiveSlot") else (10, 1)
            source = b"import Lean\n"
            rows, counts, ids = [], [], []
            for i in range(old_count + added_count - 1):
                text = f"def item_{i} : Nat := {i}"
                start = len(source)
                source += text.encode() + b"\n"
                end = len(source) - 1
                label = f"definition Fixture.item_{i}"
                rows.append({"ordinal": i, "start": start, "end": end,
                             "first": i + 2, "last": i + 2, "label": label,
                             "terminal": False, "effective_options": "{}",
                             "parser_tree": {"kind": "definition", "text": text}})
                counts.append((i + 2, i + 2, 100, label))
                ids.append(ratchet.protected_identity(label, source, start, end))
            n = len(rows)
            rows.append({"ordinal": n, "start": len(source), "end": len(source),
                         "first": n + 2, "last": n + 2, "label": "eoi",
                         "terminal": True, "effective_options": "{}",
                         "parser_tree": {"kind": "eoi"}})
            counts.append((n + 2, n + 2, 100, "eoi"))
            ids.append(ratchet.protected_identity("eoi", source, len(source), len(source), True))
            old = ids[:old_count - 1] + ids[-1:]
            additions = ids[old_count - 1:-1]
            modules[module] = {"limit": limit,
                               "protected": [{"historical": x, "accepted": x} for x in old],
                               "additions": additions, "inventory": ids}
            boundaries = {"schema": 1, "module": module, "nonce": self.nonce, "rows": rows}
            self.fixtures[module] = (source, boundaries, counts)
        self.payload = {"schema": 1, "historical_commit": ratchet.HISTORICAL_COMMIT,
                        "accepted_commit": ratchet.ACCEPTED_COMMIT, "modules": modules}
        self.manifest = self.read_manifest(self.payload)
        self.module = next(m for m in modules if m.endswith("PrimitiveSlot"))

    def read_manifest(self, payload):
        data = json.dumps(payload, sort_keys=True).encode()
        self.path.write_bytes(data)
        return ratchet.protected_manifest(self.path, hashlib.sha256(data).hexdigest())

    def fixture(self):
        return copy.deepcopy(self.fixtures[self.module])

    def check_rows(self, source, boundaries, counts):
        return ratchet.protected_rows(self.module, source, boundaries, counts,
                                      self.manifest, self.nonce)

    def test_historical_limits_and_commits_are_fixed(self):
        self.assertEqual(ratchet.PROTECTED_LIMITS, {
            "Solidity.Source.Agreement.PrimitiveSlot": 3441,
            "Solidity.Source.Agreement.PrimitiveCopySequenceControls": 7337,
        })
        self.assertEqual(ratchet.HISTORICAL_COMMIT,
                         "3f052b9f9bb3c1ce85c13ae565c742657d575500")
        self.assertEqual(ratchet.ACCEPTED_COMMIT,
                         "d00e22b1c56067ce35ef613f036c50e3bfcb1c60")

    def test_complete_inventory_and_cost_accounting(self):
        for module, (source, boundaries, counts) in self.fixtures.items():
            with self.subTest(module=module):
                result = ratchet.protected_rows(module, source, boundaries, counts,
                                                self.manifest, self.nonce)
                self.assertEqual(result["total_raw"], len(counts) * 100)
                self.assertEqual(result["old_raw"],
                                 len(self.manifest["modules"][module]["protected"]) * 100)

    def test_missing_and_mismatched_anchor(self):
        for anchor in (None, "", "0" * 64, "not-a-sha"):
            with self.subTest(anchor=anchor), self.assertRaises(ratchet.ProtectedError):
                ratchet.protected_manifest(self.path, anchor)

    def test_manifest_inventory_and_limits_cannot_be_weakened(self):
        for mutation in ("module", "old", "addition", "inventory", "duplicate", "limit", "commit"):
            payload = copy.deepcopy(self.payload)
            entry = payload["modules"][self.module]
            if mutation == "module":
                del payload["modules"][self.module]
            elif mutation == "old":
                entry["protected"].pop()
            elif mutation == "addition":
                entry["additions"].pop()
            elif mutation == "inventory":
                entry["inventory"].pop()
            elif mutation == "duplicate":
                entry["inventory"][1] = entry["inventory"][0]
            elif mutation == "limit":
                entry["limit"] += 1
            else:
                payload["historical_commit"] = "0" * 40
            with self.subTest(mutation=mutation), self.assertRaises(ratchet.ProtectedError):
                self.read_manifest(payload)

    def test_manifest_tampering_cannot_use_original_anchor(self):
        data = self.path.read_bytes()
        anchor = hashlib.sha256(data).hexdigest()
        payload = copy.deepcopy(self.payload)
        entry = payload["modules"][self.module]
        entry["protected"][0]["accepted"], entry["additions"][0] = (
            entry["additions"][0], entry["protected"][0]["accepted"])
        self.path.write_text(json.dumps(payload))
        with self.assertRaises(ratchet.ProtectedError):
            ratchet.protected_manifest(self.path, anchor)

    def test_initializer_is_idempotent_but_never_reseeds(self):
        target = Path(self.temp.name) / "new-fixture.json"
        data = self.path.read_bytes()
        anchor = hashlib.sha256(data).hexdigest()
        ratchet.initialize_protected(target, data, anchor)
        ratchet.initialize_protected(target, data, anchor)
        self.assertEqual(target.read_bytes(), data)
        replacement = data + b"\n"
        with self.assertRaises(ratchet.ProtectedError):
            ratchet.initialize_protected(target, replacement, hashlib.sha256(replacement).hexdigest())
        self.assertEqual(target.read_bytes(), data)

    def test_initializer_refuses_production_path(self):
        target = Path(self.temp.name) / "production.json"
        data = self.path.read_bytes()
        with mock.patch.object(ratchet, "PROTECTED_MANIFEST", target):
            with self.assertRaises(ratchet.ProtectedError):
                ratchet.initialize_protected(target, data, hashlib.sha256(data).hexdigest())
        self.assertFalse(target.exists())

    def test_missing_duplicate_or_changed_command_rejected(self):
        for mutation in ("missing", "duplicate", "changed", "reordered", "partial-counts", "missing-eof"):
            source, boundaries, counts = self.fixture()
            if mutation == "missing":
                del boundaries["rows"][2]
                del counts[2]
                for i, row in enumerate(boundaries["rows"]):
                    row["ordinal"] = i
            elif mutation == "duplicate":
                boundaries["rows"][1] = copy.deepcopy(boundaries["rows"][0])
                boundaries["rows"][1]["ordinal"] = 1
                counts[1] = counts[0]
            elif mutation == "changed":
                source = source.replace(b"Nat := 0", b"Nat := 9", 1)
            elif mutation == "reordered":
                boundaries["rows"][0], boundaries["rows"][1] = boundaries["rows"][1], boundaries["rows"][0]
            elif mutation == "partial-counts":
                counts.pop()
            else:
                boundaries["rows"].pop()
                counts.pop()
            with self.subTest(mutation=mutation), self.assertRaises(ratchet.ProtectedError):
                self.check_rows(source, boundaries, counts)

    def test_nonce_and_boundary_metadata_rejected(self):
        for field, value in (("nonce", "cd" * 32), ("module", "Wrong.Module"),
                             ("schema", 99), ("effective_options", ""),
                             ("parser_tree", None), ("end", 999999), ("terminal", True)):
            source, boundaries, counts = self.fixture()
            if field in ("nonce", "module", "schema"):
                boundaries[field] = value
            else:
                boundaries["rows"][0][field] = value
            with self.subTest(field=field), self.assertRaises(ratchet.ProtectedError):
                self.check_rows(source, boundaries, counts)

    def test_same_line_commands_have_distinct_exact_identities(self):
        source = b"def x := 1; def x := 2"
        a = ratchet.protected_identity("definition x", source, 0, 10)
        b = ratchet.protected_identity("definition x", source, 12, len(source))
        self.assertNotEqual(a, b)

    def test_same_line_rows_remain_separately_accounted(self):
        source, boundaries, counts = self.fixture()
        separator = boundaries["rows"][0]["end"]
        source = source[:separator] + b";" + source[separator + 1:]
        for i, row in enumerate(boundaries["rows"]):
            row["first"] = 1 + source[:row["start"]].count(b"\n")
            row["last"] = 1 + source[:row["end"]].count(b"\n")
            counts[i] = (row["first"], row["last"], counts[i][2], row["label"])
        self.assertEqual(counts[0][:2], counts[1][:2])
        self.assertEqual(self.check_rows(source, boundaries, counts)["old_raw"], 1300)
        # Dropping one command on the shared line cannot be hidden by line spans.
        del boundaries["rows"][1]
        del counts[1]
        for i, row in enumerate(boundaries["rows"]):
            row["ordinal"] = i
        with self.assertRaises(ratchet.ProtectedError):
            self.check_rows(source, boundaries, counts)

    def test_utf8_identity_uses_bytes_and_rejects_split_character(self):
        source = "def α := 1".encode()
        ratchet.protected_identity("definition α", source, 0, len(source))
        for start, end in ((0, 5), (5, len(source)), (-1, 3), (0, len(source) + 1)):
            with self.subTest(start=start, end=end), self.assertRaises(ratchet.ProtectedError):
                ratchet.protected_identity("definition α", source, start, end)

    def test_line_shifts_preserve_command_identity(self):
        source, boundaries, counts = self.fixture()
        shifted = b"\n\n" + source
        for row in boundaries["rows"]:
            row["start"] += 2
            row["end"] += 2
            row["first"] += 2
            row["last"] += 2
        counts = [(first + 2, last + 2, raw, label) for first, last, raw, label in counts]
        result = self.check_rows(shifted, boundaries, counts)
        self.assertEqual(result["old_raw"], 1300)

    def test_added_cost_is_separate_and_labels_cannot_launder_old_cost(self):
        source, boundaries, counts = self.fixture()
        at = 12
        counts[at] = (*counts[at][:2], 1000000000, counts[at][3])
        result = self.check_rows(source, boundaries, counts)
        self.assertEqual(result["old_raw"], 1300)
        counts[0] = (*counts[0][:3], counts[at][3])
        with self.assertRaises(ratchet.ProtectedError):
            self.check_rows(source, boundaries, counts)

    def test_fixed_tolerance_ignores_environment(self):
        source, boundaries, counts = self.fixture()
        limit = ratchet.PROTECTED_LIMITS[self.module]
        # Above the 10-unit floor but below 2%: the conjunction must not fail.
        target = limit * 1000 + 10001
        counts[0] = (*counts[0][:2], target - 1200, counts[0][3])
        with mock.patch.dict(os.environ, {"GATE_HEARTBEATS_TOLERANCE": "0"}):
            self.assertEqual(self.check_rows(source, boundaries, counts)["old_raw"], target)
        target = math.ceil(limit * 1.02 * 1000) + 1000
        counts[0] = (*counts[0][:2], target - 1200, counts[0][3])
        with mock.patch.dict(os.environ, {"GATE_HEARTBEATS_TOLERANCE": "999999"}):
            with self.assertRaises(ratchet.ProtectedError):
                self.check_rows(source, boundaries, counts)

    def test_source_and_effective_inputs_must_match(self):
        before = {"source": "import A\n", "effective_options": {"maxHeartbeats": 200000},
                  "toolchain": "pinned"}
        self.assertTrue(ratchet.protected_inputs_equal(before, copy.deepcopy(before)))
        for field, value in (("source", "import B\n"),
                             ("effective_options", {"maxHeartbeats": 0}),
                             ("toolchain", "other")):
            after = copy.deepcopy(before)
            after[field] = value
            self.assertFalse(ratchet.protected_inputs_equal(before, after))

    def test_actual_repository_configuration_is_supported(self):
        import tomllib
        config = tomllib.loads((ratchet.ROOT / "lakefile.toml").read_text())
        ratchet.protected_configuration(config)

    def test_external_configuration_is_rejected(self):
        for field, value in (("srcDir", "/external"), ("srcDir", "../external"),
                             ("srcDir", "nested/../../external"),
                             ("weakLeanArgs", ["--plugin=/external/plugin.so"]),
                             ("weakLeanArgs", ["-R", "/external"]),
                             ("moreLeanArgs", ["--plugin=/external/plugin.so"]),
                             ("buildDir", "/external/build")):
            config = {"name": "fixture", "lean_lib": [{"name": "Solidity", field: value}]}
            with self.subTest(field=field, value=value), self.assertRaises(ratchet.ProtectedError):
                ratchet.protected_configuration(config)
        for field, value in (("require", [{"name": "External"}]),
                             ("buildDir", "/external/build"),
                             ("moreLeanArgs", ["--plugin=/external/plugin.so"])):
            with self.subTest(package_field=field), self.assertRaises(ratchet.ProtectedError):
                ratchet.protected_configuration({"name": "fixture", field: value})

    def test_tree_hashes_reject_escape_and_symlink(self):
        root = Path(self.temp.name) / "root"
        root.mkdir()
        outside = Path(self.temp.name) / "outside"
        outside.write_text("external input")
        (root / "linked").symlink_to(outside)
        (root / "parent-link").symlink_to(outside.parent, target_is_directory=True)
        for rel in (Path("../outside"), outside, Path("linked"), Path("parent-link/outside")):
            with self.subTest(path=rel), self.assertRaises(ratchet.ProtectedError):
                ratchet.protected_tree_hashes(root, [rel])
        (root / "inside").write_text("contained")
        self.assertEqual(set(ratchet.protected_tree_hashes(root, [Path("inside")])), {"inside"})

    @mock.patch.dict(os.environ, LAKE_CACHE_DIR="")  # no cache to copy, no toolchain needed
    def test_ordinary_check_dispatch_is_unchanged(self):
        with mock.patch.object(ratchet, "check", return_value=7) as ordinary:
            self.assertEqual(ratchet.main(["check", "fixture-directory"]), 7)
        ordinary.assert_called_once_with("fixture-directory")


class MeasurementInputsTests(unittest.TestCase):
    """A kept record is reused only for the same module, imports and options (H10183)."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name) / "root"
        self.store = Path(self.temp.name) / "store"
        self.store.mkdir()
        patch = mock.patch.object(ratchet, "ROOT", self.root)
        patch.start()
        self.addCleanup(patch.stop)
        for name, text in {"A/Top.lean": "/- c\n  import Not -/\n-- note\nimport A.Mid\npublic import Lean\n\n"
                                         "def x := 1\nimport A.Late\n",
                           "A/Mid.lean": "prelude\nimport A.Leaf\n/-! doc -/\nimport A.Late\n",
                           "A/Leaf.lean": "def leaf := 0\n", "A/Late.lean": ""}.items():
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name).write_text(text)

    def tools(self, hashes):
        tools = object.__new__(ratchet.Tools)
        tools.env = {"LEAN_GITHASH": "g"}
        tools.store, tools.graph, tools.others = self.store, {}, None
        tools.options = ["--tstack=131072", "-j1", "-DElab.async=false", "--plugin=HeartbeatLinter@k"]
        if not (self.root / "lakefile.toml").exists():
            (self.root / "lakefile.toml").write_text("")
        tools.stamps, tools.links, tools.link_paths = {}, {}, set()
        tools.native_dependencies = lambda binary, env, prior=(): []
        tools.lean = str(self.root / "bin/lean")
        Path(tools.lean).parent.mkdir(exist_ok=True)
        Path(tools.lean).touch(exist_ok=True)
        tools.startup = ratchet.compiler_stamps(tools.lean)
        tools.plugin = self.root / "observer.so"
        tools.plugin.touch(exist_ok=True)
        tools.paths = {m: self.root / f"{m}.olean" for m in hashes}
        tools.args, tools.weak = ["-j1"], []
        tools.setups = {m: {"name": m, "importArts": {}, "isModule": False, "options": {}, "plugins": [], "dynlibs": []}
                        for m in hashes}
        tools.oleans = lambda modules: {m: hashes[m] for m in modules if m in hashes}
        return tools

    def test_artifact_bytes_override_stale_hash_and_native_order_matters(self):
        path = self.root / "1.olean"
        side = self.root / "1.olean.hash"
        side.write_text("1")
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        setup = dict(tools.setups["A.Top"], name="A.Top", importArts={})
        reply = json.dumps(str(path)) + "\n" + json.dumps(setup)
        with mock.patch.object(ratchet.subprocess, "check_output", return_value=reply):
            path.write_bytes(b"first")
            first = ratchet.Tools.oleans(tools, ["A.Top"])
            path.write_bytes(b"second")
            self.assertNotEqual(first, ratchet.Tools.oleans(tools, ["A.Top"]))
        libs = [str(path), str(side)]
        tools.setups["A.Top"]["dynlibs"] = libs
        previous = tools.kept(["A.Top"])
        libs.reverse()
        self.assertNotEqual(previous, tools.kept(["A.Top"]))
        tools.setups["A.Top"]["options"] = {"diagnostics": True}
        with self.assertRaisesRegex(ValueError, "unsupported setup"):
            tools.kept(["A.Top"])

    def test_tables_replaced_after_the_setup_are_refused(self):
        reader = self.root / ratchet.source(ratchet.TABLES)
        reader.parent.mkdir(parents=True)
        reader.touch()
        (self.root / "A/Top.lean").write_text(f"import {ratchet.TABLES}\n")
        tools = self.tools({"A.Top": "1", ratchet.TABLES: "2"})
        tools.external_inputs = lambda *args: {}
        tools.current_tables = mock.Mock()
        tools.tables_match = mock.Mock(return_value=True)
        self.assertIn("A.Top", tools.inputs(["A.Top"]))
        tools.current_tables.assert_called_once_with(["A.Top"])
        tools.tables_match.assert_called_once_with({ratchet.TABLES: tools.paths[ratchet.TABLES]})
        tools.tables_match.return_value = False
        with self.assertRaisesRegex(ValueError, "no longer matches the tree"):
            tools.inputs(["A.Top"])

    def test_fixture_change_with_unchanged_olean(self):
        tools = self.tools({"A.Top": "1"})
        (self.root / "A/Top.lean").write_text('solc_import "../tests/solc/ScopedFlip.ast.json" hash 0')
        fixture = self.root / "tests/solc/ScopedFlip.ast.json"
        fixture.parent.mkdir(parents=True)
        fixture.write_text("first")
        before = tools.kept(["A.Top"])
        fixture.write_text("second")
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()
        self.assertNotEqual(before, tools.kept(["A.Top"]))

    def test_relative_literal_never_stamps_directories_above_root(self):
        # H11426: "../../" tried against ROOT leaves the checkout (here into
        # the directory above the temporary root, which other runs write).
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        nested = self.root / "A/B/Top.lean"
        nested.parent.mkdir(parents=True)
        (self.root / "A/Top.lean").write_text('solc_import "../../tests/solc/R.ast.json" hash 0')
        tools.setups["A.Top"]["name"] = "A.Top"
        fixture = self.root / "tests/solc/R.ast.json"
        fixture.parent.mkdir(parents=True)
        fixture.write_text("first")
        outside = self.root.parent.parent
        with mock.patch.object(ratchet, "module_file", return_value=nested), \
             mock.patch.object(ratchet, "replay_source", return_value=nested):
            nested.write_text((self.root / "A/Top.lean").read_text())
            tools.kept(["A.Top"])
            root = Path(os.path.realpath(self.root))
            store = Path(os.path.realpath(self.store))
            above = Path(os.path.realpath(outside))
            self.assertEqual([p for p in tools.stamps if Path(os.path.realpath(p)).is_relative_to(above)
                              and not Path(os.path.realpath(p)).is_relative_to(root)
                              and not Path(os.path.realpath(p)).is_relative_to(store)], [])
            self.assertIn(fixture.resolve(), {Path(k).resolve() for k in tools.external[nested] if k != "fixtures"})
            # Writes above ROOT do not abort the measurement.
            (outside / f"unrelated-{os.getpid()}").mkdir()
            self.addCleanup((outside / f"unrelated-{os.getpid()}").rmdir)
            tools.verify_snapshot()
            # A real change of the in-ROOT fixture still does.
            fixture.write_text("second")
            with self.assertRaisesRegex(ValueError, "input changed"):
                tools.verify_snapshot()

    def inventory_tools(self):
        tools = self.tools({"A.Top": "1"})
        (self.root / "A/Top.lean").write_text("#verifier_package_snapshot")
        classifier = self.root / "scripts/coord-tools/controls-classify.py"
        classifier.parent.mkdir(parents=True)
        classifier.touch()
        ratchet.subprocess.check_call(["git", "init", "-q"], cwd=self.root, env={"PATH": os.defpath})
        return tools

    def test_parent_swap_restored_before_acceptance(self):
        for name in ("A", "bin"):
            tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
            directory = self.root / name
            def replay(_tools, module, dest, inputs):
                directory.rename(self.root / "saved")
                directory.mkdir()
                (dest / f"{module}.tsv").write_text("1\t1\t17\teoi\n")
                directory.rmdir()
                (self.root / "saved").rename(directory)
                return True

            with self.subTest(name=name), mock.patch.object(ratchet, "Tools", return_value=tools), \
                 mock.patch.object(ratchet, "measure", side_effect=replay):
                with self.assertRaisesRegex(ValueError, "input changed"):
                    ratchet.collect(self.root / "run", ["A.Top"])
                self.assertFalse(list(self.store.glob("*.sha256")))

    def test_restored_external_parent_swap(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        top = self.root / "A/Top.lean"
        linked = self.root.parent / "linked"
        linked.mkdir()
        top.rename(linked / "Top.lean")
        top.symlink_to(linked / "Top.lean")
        native = self.root.parent / "preloads"
        native.mkdir()
        (native / "early.so").touch()
        tools.native_dependencies = lambda binary, env: [native / "early.so"]
        for directory in (linked, native):
            with self.subTest(directory=directory):
                tools.kept(["A.Top"])
                saved = self.root.parent / "saved"
                directory.rename(saved)
                directory.mkdir()
                directory.rmdir()
                saved.rename(directory)
                with self.assertRaisesRegex(ValueError, "input changed"):
                    tools.verify_snapshot()

    def test_restored_ancestor_above_external_source_and_compiler(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        top = self.root / "A/Top.lean"
        outside = self.root.parent / "outside"
        source = outside / "pkg/src/Top.lean"
        source.parent.mkdir(parents=True)
        top.rename(source)
        top.symlink_to(source)
        install = self.root.parent / "install"
        compiler = install / "version/current/bin/lean"
        compiler.parent.mkdir(parents=True)
        compiler.touch()
        tools.lean = str(compiler)
        tools.startup = ratchet.compiler_stamps(tools.lean)
        for directory in (outside, install):
            with self.subTest(directory=directory):
                tools.kept(["A.Top"])
                saved = self.root.parent / "saved"
                directory.rename(saved)
                directory.mkdir()
                directory.rmdir()
                saved.rename(directory)
                with self.assertRaisesRegex(ValueError, "input changed"):
                    tools.verify_snapshot()

    def test_classifier_preview_path_and_empty_global_config(self):
        tools = self.inventory_tools()
        early = self.root.parent / "early"
        early.mkdir()
        config = self.root.parent / "empty-global"
        config.touch()
        wrapper = self.root / "bin/python3"
        wrapper.write_text(f"""#!/bin/sh
test "$#" = 3 && test "$3" = "" || exit 4
export PATH="{early}:$PATH" GIT_CONFIG_GLOBAL="{config}"
exec /usr/bin/python3 "$@"
""")
        wrapper.chmod(0o755)
        tools.env.update(PATH=str(wrapper.parent) + os.pathsep + os.defpath)
        tools.kept(["A.Top"])
        self.assertIn(config, tools.stamps)
        config.write_text("[core]\nexcludesFile = silent\n")
        config.write_text("")
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()
        tools.kept(["A.Top"])
        program = early / "git"
        program.write_text("#!/bin/sh\nexit 0\n")
        program.chmod(0o755)
        program.unlink()
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()

    def test_reserved_output_git_view_and_restored_scratch_swap(self):
        tools = self.inventory_tools()
        wrapper = self.root / "bin/git"
        wrapper.write_text("""#!/bin/sh
if test "$1" = ls-files && test -f "$HEARTBEATS_DIR/A.Top.tsv"; then
    echo Solidity/Extra.lean
fi
exec /usr/bin/git "$@"
""")
        wrapper.chmod(0o755)
        tools.env.update(PATH=str(wrapper.parent) + os.pathsep + os.defpath)
        tools.scratch = self.store
        inputs = tools.inputs(["A.Top"], self.store)["A.Top"]
        with self.assertRaisesRegex(ValueError, "reserved outputs"):
            ratchet.compile_record(tools, "A.Top", self.store, inputs)
        (self.store / "A.Top.tsv").unlink()
        moved = self.store.with_name("moved")
        self.store.rename(moved)
        moved.rename(self.store)
        with self.assertRaisesRegex(ValueError, "directory moved"):
            tools.verify_snapshot()

    def test_sequential_dynlibs_and_literal_dollar_search(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        del tools.native_dependencies
        home = self.root / "bin/$LIB"
        home.mkdir()
        tools.lean = str(home / "lean")
        ratchet.shutil.copyfile("/bin/true", tools.lean)
        tools.startup = ratchet.compiler_stamps(tools.lean)
        self.assertEqual(tools.loader_tokens("$ORIGIN/$literal", home), str(home / "$literal"))
        def shared(path, code, *args):
            ratchet.subprocess.run(["cc", "-shared", "-fPIC", "-x", "c", "-", "-o", path, *args],
                                   input=code.encode(), check=True)
        shared(tools.plugin, "int plugin(void){return 0;}")
        first = self.root / "first.so"
        second = self.root / "second.so"
        name = "libprior.so"
        late = self.root / "late"
        late.mkdir()
        for code, path in enumerate([first, second, late / name]):
            shared(path, f"int prior(void){{return {code};}}", "-Wl,-soname," + name)
        early = self.root / "$literal[early];extra"
        early.mkdir()
        dependent = self.root / "dependent.so"
        shared(dependent, "extern int prior(void); int use(void){return prior();}",
               "-L", str(late), "-lprior", f"-Wl,-rpath,{early}:{late}")
        for module, initial in (("A.Top", first), ("A.Mid", second)):
            tools.setups[module]["dynlibs"] = [str(initial), str(dependent)]
        inputs = tools.inputs(["A.Top", "A.Mid"])
        for module, initial in (("A.Top", first), ("A.Mid", second)):
            resolution = inputs[module]["dynlibs"][1]["resolution"]
            self.assertIn(str(initial), resolution)
            self.assertNotIn(str(late / name), resolution)
        (late / name).unlink()
        tools.inputs(["A.Top", "A.Mid"])  # Only the earlier SONAME is available.
        self.assertIn(early, tools.loader_dirs)
        (early / name).touch()
        (early / name).unlink()
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()

    def test_classifier_only_empty_system_config(self):
        tools = self.inventory_tools()
        config = self.root.parent / "classifier.config"
        config.touch()
        wrapper = self.root / "bin/git"
        wrapper.write_text(f"""#!/bin/sh
if test "$LC_CTYPE" = C.UTF-8 && test -d "$HEARTBEATS_DIR"; then
  export GIT_CONFIG_SYSTEM="{config}"
fi
exec /usr/bin/git "$@"
""")
        wrapper.chmod(0o755)
        tools.env.update(PATH=str(wrapper.parent) + os.pathsep + os.defpath, LANG="C")
        tools.kept(["A.Top"], self.store)
        self.assertIn(config, tools.stamps)
        config.write_text("[core]\nexcludesFile = ignore\n")
        config.write_text("")
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()

    def test_origin_preload_with_separator_and_executable_runpath(self):
        tools = self.tools({"A.Top": "1"})
        del tools.native_dependencies
        home = self.root / "tool chain:1"
        home.mkdir()
        def cc(name, code, *args):
            ratchet.subprocess.run(["cc", "-x", "c", "-", *args, "-o", home / name],
                                   input=code.encode(), check=True)
        cc("libmapped.so", "int mapped(void){return 0;}", "-shared", "-fPIC", "-Wl,-soname,libmapped.so")
        cc("pre.so", "int first(void){return 0;}", "-shared", "-fPIC")
        cc("lean", "extern int mapped(void); int main(void){return mapped();}",
           "-L", str(home), "-lmapped", "-Wl,-rpath,$ORIGIN")
        cc("setup.so", "extern int mapped(void); int run(void){return mapped();}",
           "-shared", "-fPIC", "-L", str(home), "-lmapped")
        tools.lean = str(home / "lean")
        cc("libprivate.so", "int private_fn(void){return 0;}", "-shared", "-fPIC")
        cc("my setup.so", "extern int private_fn(void); int run(void){return private_fn();}",
           "-shared", "-fPIC", "-L", str(home), "-lprivate", "-Wl,-rpath,$ORIGIN")
        special = home / "my setup.so"
        deps = list(ratchet.Tools.native_dependencies(tools, special, {"LD_PRELOAD": "$ORIGIN/pre.so"}))
        self.assertIn(home / "libprivate.so", deps)
        tools.plugin.unlink()
        tools.plugin.symlink_to(special)
        tools.startup = ratchet.compiler_stamps(tools.lean)
        tools.prepare_environment(self.store)
        self.assertIn(home / "libprivate.so", tools.resolutions[special][1])
        self.assertEqual(tools.observer_path, tools.plugin)
        tools.loader_dirs = set()
        tools.watch_loader(special, {"LD_LIBRARY_PATH": "$ORIGIN/extra"})
        self.assertIn(home / "extra", tools.loader_dirs)
        setup = home / "setup.so"
        setup.chmod(0o644)
        for binary in (tools.lean, setup):
            deps = list(ratchet.Tools.native_dependencies(tools, binary, {"LD_PRELOAD": "$ORIGIN/pre.so"}))
            self.assertIn(home / "pre.so", deps)
            self.assertIn(home / "libmapped.so", deps)

    def test_observer_store_relocation_keeps_identical_inputs(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        def inputs(store, data):
            tools.store = self.root.parent / store
            tools.store.mkdir(exist_ok=True)
            tools.plugin = tools.store / "HeartbeatLinter.so"
            tools.plugin.write_bytes(data)
            tools.args = ["-j1", f"--plugin={tools.plugin}"]
            return tools.inputs(["A.Top"])
        cold = inputs("cold-store", b"observer")
        self.assertEqual(cold, inputs("baseline-store", b"observer"))
        self.assertNotEqual(cold, inputs("baseline-store", b"changed"))

    def test_classifier_inherits_python_locale_and_scratch(self):
        tools = self.inventory_tools()
        wrapper = self.root / "bin/git"
        wrapper.write_text("""#!/bin/sh
if test "$5" = Solidity; then
    test "$LC_CTYPE" = C.UTF-8 && test -d "$HEARTBEATS_DIR" || exit 3
    echo Solidity/Visible.lean
fi
exec /usr/bin/git "$@"
""")
        wrapper.chmod(0o755)
        tools.env.update(PATH=str(wrapper.parent) + os.pathsep + os.defpath, LANG="C")
        tools.kept(["A.Top"], self.store)
        self.assertEqual(tools.git_names[1], ["Solidity/Visible.lean"])

    def test_empty_system_git_config_transient_change(self):
        tools = self.inventory_tools()
        git = self.root / "bin/git"
        config = self.root.parent / "system/gitconfig"
        git.write_text(f'#!/bin/sh\nexport GIT_CONFIG_SYSTEM="{config}"\nexec /usr/bin/git "$@"\n')
        git.chmod(0o755)
        tools.env.update(PATH=str(git.parent) + os.pathsep + os.defpath)
        config.parent.mkdir()
        config.touch()
        tools.kept(["A.Top"])
        config.write_text("[core]\nexcludesFile = /tmp/excludes\n")
        config.write_text("")
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()

    def test_external_source_tmpdir_and_duplicate_replay(self):
        tools = self.inventory_tools()
        temp = self.root.parent / "sources"
        temp.mkdir()
        tools.env["LEAN_SRC_PATH"] = str(temp)
        def replay(_tools, module, dest, inputs):
            self.assertFalse(dest.resolve().is_relative_to(temp))
            (dest / f"{module}.tsv").write_text("1\t1\t17\teoi\n")
            return True

        with mock.patch.object(tempfile, "tempdir", str(temp)), \
             mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "measure", side_effect=replay) as measure:
            self.assertIn("A.Top", ratchet.collect(self.root / "run", ["A.Top", "A.Top"]))
            measure.assert_called_once()

    def test_real_interpreter_and_readable_preload(self):
        tools = self.tools({"A.Top": "1"})
        tools.lean = "/bin/true"
        interpreter = ratchet.elf_interpreter(tools.lean)
        lib = Path(tools.loader_tokens("$LIB", self.root))
        preload = self.root / lib / "pre.so"
        preload.parent.mkdir(parents=True)
        ratchet.subprocess.run(["cc", "-shared", "-fPIC", "-x", "c", "-", "-o", preload],
                               input=b"int hb(void){return 1;}", check=True)
        preload.chmod(0o644)
        child = {"LD_PRELOAD": str(self.root / "${LIB}/pre.so")}
        # A compiler may add DT_NEEDED entries even for this trivial DSO.
        dependencies = list(ratchet.Tools.native_dependencies(tools, preload, {}))
        self.assertIn(interpreter, dependencies)
        self.assertTrue(all(path.is_file() for path in dependencies))
        paths = list(ratchet.Tools.native_dependencies(tools, tools.lean, child))
        self.assertIn(interpreter, paths)
        self.assertIn(preload, paths)

    def test_last_restricted_query_changes_broad_inventory(self):
        tools = self.inventory_tools()
        tools.kept(["A.Top"])
        read = ratchet.subprocess.check_output
        calls = 0

        def change(argv, **kwargs):
            nonlocal calls
            if argv[:2] == ["python3", "-c"] and "ls-files" in argv[2]:
                calls += 1
                if calls == 4:
                    (self.root / "Added.lean").touch()
            return read(argv, **kwargs)

        with mock.patch.object(ratchet.subprocess, "check_output", side_effect=change):
            with self.assertRaisesRegex(ValueError, "input changed"):
                tools.verify_snapshot()
        self.assertEqual(calls, 4)

    def test_git_newlines_and_null_input_match_consumers(self):
        tools = self.inventory_tools()
        wrapper = self.root / "bin/git"
        wrapper.write_text("#!/bin/sh\ntest /dev/stdin -ef /dev/null || exit 2\ntest -p /dev/stderr || exit 3\n"
                           "printf 'Win.lean\\r\\nLinux.lean\\n'\n")
        wrapper.chmod(0o755)
        env = {"PATH": str(wrapper.parent) + os.pathsep + os.defpath}
        self.assertEqual(tools.git_sources(env), (["Linux.lean"], ["Win.lean", "Linux.lean"]))

    def test_empty_worktree_config_transient_exclusion(self):
        tools = self.inventory_tools()
        ratchet.subprocess.check_call(["git", "config", "extensions.worktreeConfig", "true"],
                                      cwd=self.root, env={"PATH": os.defpath})
        config = self.root / ".git/config.worktree"
        config.touch()
        ignore = self.root.parent / "exclude"
        ignore.write_text("Visible.lean\n")
        (self.root / "Visible.lean").touch()
        tools.kept(["A.Top"])
        self.assertIn("Visible.lean", tools.git_names[0])
        config.write_text(f"[core]\nexcludesFile = {ignore}\n")
        self.assertNotIn("Visible.lean", tools.git_sources(tools.child)[0])
        config.write_text("")
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()

    def test_certificate_digest_program_replaced(self):
        tools = self.inventory_tools()
        program = self.root / "bin/sha256sum"
        program.write_text("#!/bin/sh\nexit 0\n")
        program.chmod(0o755)
        tools.env["PATH"] = str(program.parent) + os.pathsep + os.defpath
        before = tools.kept(["A.Top"])
        program.write_text("#!/bin/sh\nexit 1\n")
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()
        self.assertNotEqual(before, tools.kept(["A.Top"]))

    def test_interpolated_fixture_under_linked_directory(self):
        tools = self.tools({"A.Top": "1"})
        (self.root / "A/Top.lean").write_text('s!"tests/{path}.ast.json"')
        external = self.root.parent / "fixtures"
        external.mkdir()
        (self.root / "tests").mkdir()
        (self.root / "tests/solc").symlink_to(external)
        fixture = external / "RemapEmpty.ast.json"
        fixture.write_text("first")
        before = tools.kept(["A.Top"])
        fixture.write_text("second")
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()
        self.assertNotEqual(before, tools.kept(["A.Top"]))
        (external / "loop").symlink_to(external)
        with self.assertRaisesRegex(ValueError, "cyclic fixture"):
            tools.kept(["A.Top"])

    def test_transient_missing_fixture(self):
        tools = self.tools({"A.Top": "1"})
        (self.root / "A/Top.lean").write_text('solc_creation_try "../tests/solc/New.json" hash 0')
        fixture = self.root / "tests/solc/New.json"
        fixture.parent.mkdir(parents=True)
        tools.kept(["A.Top"])
        fixture.write_text("{}")
        fixture.unlink()
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()

    def test_inventory_tracks_tools_headers_and_git_membership(self):
        tools = self.inventory_tools()
        header = self.root / "Tools/Main.lean"
        header.parent.mkdir()
        header.write_text("import A.Leaf")
        before = tools.kept(["A.Top"])
        header.write_text("import A.Mid")
        tools.digest(header)
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()
        changed = tools.kept(["A.Top"])
        self.assertNotEqual(before, changed)
        (self.root / ".gitignore").write_text("Tools/\n")
        with self.assertRaisesRegex(ValueError, "inventory"):
            tools.verify_snapshot()
        self.assertNotEqual(changed, tools.kept(["A.Top"]))

    def test_replay_index_and_late_inventory_change(self):
        tools = self.inventory_tools()
        (self.root / ".gitignore").write_text("A/Top.lean\n")
        ratchet.subprocess.check_call(["git", "add", "-f", "A/Top.lean"], cwd=self.root,
                                      env={"PATH": os.defpath})
        before = tools.kept(["A.Top"])
        alternate = str(self.root / ".git/alternate")
        tools.env["GIT_INDEX_FILE"] = alternate
        with mock.patch.dict(os.environ, GIT_INDEX_FILE=alternate):
            self.assertEqual(before, tools.kept(["A.Top"]))
            late = self.root / "New.lean"
            late.touch()
            with self.assertRaisesRegex(ValueError, "inventory"):
                tools.verify_snapshot()
            self.assertNotEqual(before, tools.kept(["A.Top"]))
            late.unlink()
            with self.assertRaisesRegex(ValueError, "inventory"):
                tools.verify_snapshot()

    def test_git_addition_during_final_inventory_scan(self):
        tools = self.inventory_tools()
        tools.kept(["A.Top"])
        read = ratchet.subprocess.check_output
        def add_after_listing(*args, **kwargs):
            result = read(*args, **kwargs)
            (self.root / "Late.lean").touch()
            return result
        with mock.patch.object(ratchet.subprocess, "check_output", side_effect=add_after_listing):
            with self.assertRaisesRegex(ValueError, "Git inventory changed"):
                tools.verify_snapshot()

    def test_linked_worktree_shared_exclude_transient_change(self):
        tools = self.inventory_tools()
        linked = self.root.parent / "linked-checkout"
        def git(*args):
            ratchet.subprocess.check_call(["git", *args], cwd=self.root, env={"PATH": os.defpath})
        git("add", "A", "scripts", "lakefile.toml")
        git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.org", "commit", "-qm", "base")
        git("worktree", "add", "-q", "--detach", str(linked), "HEAD")
        (linked / "New.lean").touch()
        exclude = self.root / ".git/info/exclude"
        original = exclude.read_bytes()
        with mock.patch.object(ratchet, "ROOT", linked):
            tools.kept(["A.Top"])
            exclude.write_bytes(original + b"\nNew.lean\n")
            self.assertNotIn("New.lean", tools.git_sources(tools.child)[0])
            exclude.write_bytes(original)
            with self.assertRaisesRegex(ValueError, "input changed"):
                tools.verify_snapshot()

            gitdir = Path((linked / ".git").read_text().removeprefix("gitdir: ").strip())
            for pointer in (linked / ".git", gitdir / "commondir"):
                tools.kept(["A.Top"])
                data = pointer.read_bytes()
                pointer.write_bytes(b"redirect")
                pointer.write_bytes(data)
                with self.assertRaisesRegex(ValueError, "input changed"):
                    tools.verify_snapshot()

    def test_concurrent_common_git_directory_writes_do_not_abort(self):
        # H11421: fetches, ref updates and worktree commands write the shared
        # Git directory without changing what ls-files reports.
        tools = self.inventory_tools()
        linked = self.root.parent / "linked-common"
        def git(*args, cwd=self.root):
            ratchet.subprocess.check_call(["git", *args], cwd=cwd, env={"PATH": os.defpath},
                                          stdout=ratchet.subprocess.DEVNULL, stderr=ratchet.subprocess.DEVNULL)
        identity = ("-c", "user.name=Fixture", "-c", "user.email=fixture@example.org")
        git("add", "A", "scripts", "lakefile.toml")
        git(*identity, "commit", "-qm", "base")
        git("worktree", "add", "-q", "--detach", str(linked), "HEAD")
        other = self.root.parent / "other-repo"
        git("clone", "-q", str(self.root), str(other))
        git(*identity, "commit", "-q", "--allow-empty", "-m", "upstream", cwd=other)
        for checkout in (self.root, linked):
            with self.subTest(checkout=checkout.name), mock.patch.object(ratchet, "ROOT", checkout):
                tools.kept(["A.Top"])
                git("update-ref", f"refs/heads/concurrent-{checkout.name}", "HEAD")
                git("fetch", "-q", str(other), f"HEAD:refs/remotes/other/{checkout.name}")
                git("tag", f"t-{checkout.name}")
                git("worktree", "add", "-q", "--detach", str(self.root.parent / f"wt-{checkout.name}"), "HEAD")
                git("worktree", "remove", "--force", str(self.root.parent / f"wt-{checkout.name}"))
                tools.verify_snapshot()
                # A real change of a measured Git input still aborts.
                exclude = self.root / ".git/info/exclude"
                original = exclude.read_bytes()
                exclude.write_bytes(original + b"\n# unrelated\n")
                exclude.write_bytes(original)
                with self.assertRaisesRegex(ValueError, "input changed"):
                    tools.verify_snapshot()
                tools.kept(["A.Top"])
                (self.root / ".git/info/exclude.new").write_bytes(original)
                os.replace(self.root / ".git/info/exclude.new", exclude)
                with self.assertRaisesRegex(ValueError, "input changed"):
                    tools.verify_snapshot()

    def test_collection_watches_shared_config_through_linked_worktree_rewrites(self):
        tools = self.inventory_tools()
        linked = self.root.parent / "config-writer"

        def git(*args, cwd=self.root):
            ratchet.subprocess.check_call(["git", *args], cwd=cwd, env={"PATH": os.defpath})

        ignore = self.root.parent / "exclude"
        ignore.write_text("Visible.lean\n")
        (self.root / "Visible.lean").touch()
        git("add", "A", "scripts", "lakefile.toml")
        git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.org", "commit", "-qm", "base")
        git("worktree", "add", "-q", "--detach", str(linked), "HEAD")
        config = self.root / ".git/config"
        original = config.read_bytes()

        actual_digest = tools.digest
        actual_git_sources = tools.git_sources
        actual_run = subprocess.run
        classifier = self.root / "scripts/coord-tools/controls-classify.py"
        tools.observer_path = tools.plugin
        tools.paths["A.Top"].touch()
        tools.oleans = lambda _modules: {"A.Top": tools.digest(tools.paths["A.Top"])}
        for change in ("identical", "identical during inventory hashing", "persistent",
                       "restored by rename", "restored in place", "restored through a watched alias"):
            directory = self.root.parent / change
            replacement = None
            checked_inventory = False

            def digest(path):
                nonlocal replacement
                if change == "identical during inventory hashing" and path == classifier and replacement is None:
                    initial = config.stat()
                    git("config", "--local", "core.bare", "false", cwd=linked)
                    replacement = config.stat().st_ino
                    self.assertNotEqual(replacement, initial.st_ino)
                    self.assertEqual(config.read_bytes(), original)
                return actual_digest(path)

            def git_sources(*args, **kwargs):
                nonlocal checked_inventory
                if replacement is not None and not checked_inventory:
                    # This is the first source query after the classifier was hashed.
                    watched_inode = next(stamp[1] for path, (stamp, _) in tools.git_names_watch.configs.values()
                                         if path == config)
                    self.assertEqual(watched_inode, replacement, "bind shared config before repeating Git inventory")
                    checked_inventory = True
                return actual_git_sources(*args, **kwargs)

            def replay(argv, *args, **kwargs):
                if argv[0] != tools.lean or "--setup" not in argv:
                    return actual_run(argv, *args, **kwargs)
                setup_path = Path(argv[argv.index("--setup") + 1])
                self.assertEqual(setup_path.name, "A.Top.setup.json")
                initial = config.stat()
                if change == "identical":
                    git("config", "--local", "core.bare", "false", cwd=linked)
                    self.assertNotEqual(config.stat().st_ino, initial.st_ino)
                    with subprocess.Popen(["git", "config", "--local", "--get", "core.bare"], cwd=linked,
                                          env={"PATH": os.defpath}, stdout=subprocess.PIPE) as reader:
                        self.assertEqual(tools.git_sources(tools.child), tools.git_names)
                        self.assertEqual(reader.communicate()[0].strip(), b"false")
                        self.assertEqual(reader.returncode, 0)
                elif change == "persistent":
                    git("config", "--local", "heartbeat.fixture", "changed", cwd=linked)
                elif change == "restored through a watched alias":
                    alias = self.root.parent / "config-alias"
                    git("config", "--local", "core.bare", "false", cwd=linked)
                    tools.git_names_watch.verify()
                    os.link(config, alias)
                    alias.write_bytes(original + b"\n[core]\nexcludesFile = " + os.fsencode(ignore) + b"\n")
                elif change == "restored in place":
                    config.write_bytes(original + b"\n[core]\nexcludesFile = " + os.fsencode(ignore) + b"\n")
                elif change == "restored by rename":
                    git("config", "--local", "core.excludesFile", str(ignore), cwd=linked)
                if change.startswith("restored"):
                    self.assertNotIn("Visible.lean", tools.git_sources(tools.child)[0])
                if change == "restored by rename":
                    git("config", "--local", "--unset", "core.excludesFile", cwd=linked)
                elif change == "restored in place":
                    config.write_bytes(original)
                elif change == "restored through a watched alias":
                    alias.write_bytes(original)
                    alias.unlink()
                (setup_path.parent / "A.Top.tsv").write_text("1\t1\t17\teoi\n")
                return subprocess.CompletedProcess(argv, 0)

            with self.subTest(change=change), mock.patch.object(ratchet, "Tools", return_value=tools), \
                 mock.patch.object(tools, "digest", side_effect=digest), \
                 mock.patch.object(tools, "git_sources", side_effect=git_sources), \
                 mock.patch.object(subprocess, "run", side_effect=replay):
                if change.startswith("identical"):
                    self.assertIn("A.Top", ratchet.collect(directory, ["A.Top"]))
                    if change == "identical during inventory hashing":
                        self.assertTrue(checked_inventory)
                else:
                    with self.assertRaisesRegex(ValueError, "input changed"):
                        ratchet.collect(directory, ["A.Top"])
                    self.assertFalse((directory / "records/A.Top.sha256").exists())
            if change == "persistent":
                self.assertNotEqual(config.read_bytes(), original)
            else:
                self.assertEqual(config.read_bytes(), original)
            self.assertEqual(tools.git_sources(tools.child), tools.git_names)
            config.write_bytes(original)

    def test_collection_ignores_config_read_storm(self):
        tools = self.inventory_tools()
        limit_path = Path("/proc/sys/fs/inotify/max_queued_events")
        limit = int(limit_path.read_text()) if limit_path.is_file() else 16384
        git_dir = self.root / ".git"

        def replay(_tools, module, dest, inputs):
            # Alternate names so a directory-wide OPEN watch cannot
            # coalesce consecutive notifications for these read-only opens.
            paths = git_dir / "config", git_dir / "HEAD"
            for _ in range(limit // 2 + 1):
                for path in paths:
                    with path.open("rb"):
                        pass
            (dest / f"{module}.tsv").write_text("1\t1\t17\teoi\n")
            return True

        with mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "measure", side_effect=replay):
            self.assertIn("A.Top", ratchet.collect(self.root.parent / "read-storm", ["A.Top"]))

    def test_shared_lake_cache_entries_are_bound_by_content(self):
        # H11425: other builds on the host add, touch and hard-link entries of
        # the toolchain Lake cache and the record store without changing bytes.
        tools = self.tools({"A.Top": "1"})
        cache = Path(self.temp.name) / "toolchain/lake/cache"
        artifacts = cache / "artifacts"
        artifacts.mkdir(parents=True)
        store = cache / "heartbeats/key"
        store.mkdir(parents=True)
        tools.env["LAKE_CACHE_DIR"] = str(cache)
        tools.store_root, tools._shared_roots = cache / "heartbeats", None
        olean = artifacts / "1.olean"
        olean.write_bytes(b"olean bytes")
        observer = store / "HeartbeatLinter.so"
        observer.write_bytes(b"observer bytes")
        local = self.root / "A/Top.lean"
        tools.moves = ratchet.DirectoryMoves()
        expected = hashlib.sha256(b"olean bytes").hexdigest()
        self.assertEqual(tools.digest(olean), expected)
        tools.digest(observer)
        tools.watch(store)
        tools.digest(local)
        # Concurrent cache traffic: new entries, a touched entry, a hard link.
        (artifacts / "2.olean").write_bytes(b"another build")
        (store / "Other.tsv").write_bytes(b"1\t1\t1\teoi\n")
        os.utime(olean, ns=(1, 1))
        os.link(olean, artifacts / "linked.olean")
        tools.verify_stamps()
        # A real content change of a read entry still aborts.
        olean.write_bytes(b"other bytes")
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_stamps()
        olean.write_bytes(b"olean bytes")
        tools.verify_stamps()
        # Files outside the shared caches keep their strict stamps.
        os.utime(local, ns=(1, 1))
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_stamps()

    def test_scratch_outside_git_even_with_checkout_tmpdir(self):
        tools = self.inventory_tools()
        temp = self.root / "Solidity"
        temp.mkdir()

        def replay(_tools, name, dest, inputs):
            self.assertFalse(dest.resolve().is_relative_to(self.root))
            transient = dest / "Injected.lean"
            transient.touch()
            self.assertEqual(tools.git_names, tools.git_sources(tools.child))
            transient.unlink()
            (dest / f"{name}.tsv").write_text("1\t1\t17\teoi\n")
            return True

        with mock.patch.object(tempfile, "tempdir", str(temp)), \
             mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "measure", side_effect=replay):
            rows = ratchet.collect(self.root / "run", ["A.Top"])
        self.assertEqual(rows["A.Top"][0][2], 17)

    def test_transient_vendor_shadow_cannot_change_executed_argv(self):
        tools = self.tools({"LeanTeX": "1"})
        (self.root / "lakefile.toml").write_text('srcDir = "vendor"')
        vendor = self.root / "vendor/LeanTeX.lean"
        vendor.parent.mkdir()
        vendor.write_text("prelude")
        shadow = self.root / "LeanTeX.lean"
        inputs = tools.inputs(["LeanTeX"])["LeanTeX"]
        with mock.patch.object(ratchet, "replay_source", side_effect=[shadow, vendor]), \
             mock.patch.object(ratchet.subprocess, "run") as run:
            with self.assertRaisesRegex(ValueError, "replay command changed"):
                ratchet.measure(tools, "LeanTeX", self.store, inputs)
            run.assert_not_called()
        shadow.touch()
        shadow.unlink()
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()

    def test_plugin_environment_origin_is_executable_directory(self):
        tools = self.tools({"A.Top": "1"})
        env = {"LD_LIBRARY_PATH": "$ORIGIN/lib", "LD_PRELOAD": "${ORIGIN}/early.so"}
        with mock.patch.object(ratchet.subprocess, "check_output", return_value="") as probe:
            list(ratchet.Tools.native_dependencies(tools, tools.plugin, env))
        self.assertEqual(probe.call_args.kwargs["env"], {
            "LD_LIBRARY_PATH": str(self.root / "bin/lib"),
            "LD_PRELOAD": str(self.root / "bin/early.so")})

    def test_unnamed_probed_program_is_skipped(self):
        tools = self.tools({"A.Top": "1"})
        unnamed, rest = "\t (0x1000)\n", "\tlinux-vdso.so.1 (0x2000)\n\t/bin/sh (0x3000)\n"
        probe = lambda: list(ratchet.Tools.native_dependencies(tools, tools.lean, {}))
        with mock.patch.object(ratchet, "elf_interpreter", return_value=ratchet.pathlib.Path("/bin/true")), \
             mock.patch.object(ratchet.subprocess, "check_output") as listing:
            listing.return_value = rest
            expected = probe()
            listing.return_value = unnamed + rest
            self.assertEqual(probe(), expected)
            self.assertIn(ratchet.pathlib.Path("/bin/sh"), expected)
            for output in (rest + unnamed, unnamed * 2 + rest):
                listing.return_value = output
                with self.assertRaisesRegex(ValueError, "unresolved native dependency"):
                    probe()

    def test_loader_relative_to_replay_directory(self):
        tools = self.tools({"A.Top": "1"})
        for name in ("./shared.so", "linux-vdso-cache/lib (0x1).so"):
            path = self.root / name
            path.parent.mkdir(exist_ok=True)
            path.touch()
            with mock.patch.object(ratchet.subprocess, "check_output",
                                   return_value=f"linux-vdso.so.1 (0x1)\nlibsame.so => {name} (0x1234)\n"):
                paths = ratchet.Tools.native_dependencies(tools, tools.lean, {})
                self.assertEqual(list(paths), [path])
        # glibc skips a missing preload with a warning, and so does Lean: accept
        # it, but watch the name so a file appearing there changes the snapshot.
        env = {"PATH": os.defpath, "LD_PRELOAD": str(self.root / "missing.so")}
        tools.stamps = {}
        list(ratchet.Tools.native_dependencies(tools, "/bin/true", env))
        self.assertIn(self.root, tools.stamps)
        stamp = tools.stamps[self.root]
        (self.root / "missing.so").write_bytes(b"\x7fELF")
        self.assertNotEqual(ratchet.file_stamp(self.root), stamp)
        with mock.patch.object(ratchet.subprocess, "check_output", return_value="libsame.so => not found"):
            with self.assertRaisesRegex(ValueError, "unresolved"):
                list(ratchet.Tools.native_dependencies(tools, tools.lean, {}))

    def test_transient_empty_git_include(self):
        tools = self.inventory_tools()
        home = self.root.parent / "home"
        home.mkdir()
        tools.env["HOME"] = str(home)
        (home / ".gitconfig").write_text("[include]\npath = extra\n")
        ignore = home / "ignore"
        ignore.write_text("Visible.lean\n")
        (self.root / "Visible.lean").touch()
        extra = home / "extra"
        extra.touch()
        tools.kept(["A.Top"])
        before = tools.git_sources(tools.child)
        self.assertIn("Visible.lean", before[0])
        extra.write_text(f"[core]\nexcludesFile = {ignore}\n")
        self.assertNotIn("Visible.lean", tools.git_sources(tools.child)[0])
        extra.write_text("")
        self.assertEqual(before, tools.git_sources(tools.child))
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()

    def test_git_exclusion_path_retains_line_endings(self):
        tools = self.inventory_tools()
        ignore = self.root.parent / "exclude\r\n"
        ignore.touch()
        ratchet.subprocess.check_call(["git", "config", "core.excludesFile", str(ignore)],
                                      cwd=self.root, env={"PATH": os.defpath})
        tools.kept(["A.Top"])
        self.assertIn(ignore, tools.stamps)
        ignore.write_text("A/Top.lean\n")
        ignore.write_text("")
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()

    def test_transient_global_git_exclusions(self):
        tools = self.inventory_tools()
        home = self.root.parent / "home"
        default = home / ".config/git/ignore"
        default.parent.mkdir(parents=True)
        tools.env["HOME"] = str(home)
        (self.root / "Visible.lean").touch()
        for ignore in (default, home / "custom"):
            if ignore != default:
                (home / ".gitconfig").write_text(f"[core]\nexcludesFile = {ignore}\n")
            ignore.write_text("")
            tools.kept(["A.Top"])
            before = tools.git_sources(tools.child)
            self.assertIn("Visible.lean", before[0])
            ignore.write_text("Visible.lean\n")
            self.assertNotIn("Visible.lean", tools.git_sources(tools.child)[0])
            ignore.write_text("")
            self.assertEqual(before, tools.git_sources(tools.child))
            with self.assertRaisesRegex(ValueError, "input changed"):
                tools.verify_snapshot()

    def test_transient_earlier_path_executable(self):
        tools = self.inventory_tools()
        early = self.root.parent / "earlier"
        early.mkdir()
        tools.env["PATH"] = str(early) + os.pathsep + os.defpath
        for program in ("git", "python3"):
            tools.kept(["A.Top"])
            candidate = early / program
            candidate.write_text("#!/bin/sh\nexit 1\n")
            candidate.chmod(0o755)
            candidate.unlink()
            with self.assertRaisesRegex(ValueError, "input changed"):
                tools.verify_snapshot()

    def test_missing_external_source_root_appears_then_disappears(self):
        tools = self.inventory_tools()
        parent = self.root.parent / "external"
        parent.mkdir()
        missing = parent / "override"
        tools.env["LEAN_SRC_PATH"] = str(missing)
        tools.kept(["A.Top"])
        missing.mkdir()
        (missing / "New.lean").touch()
        (missing / "New.lean").unlink()
        missing.rmdir()
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()

    def test_transient_source_root_retarget(self):
        tools = self.inventory_tools()
        alias = self.root.parent / "override"
        for name in ("real", "temporary"):
            folder = alias.parent / name
            folder.mkdir()
            (folder / "New.lean").write_text(f"import {name}")
        alias.symlink_to("real")
        tools.env["LEAN_SRC_PATH"] = str(alias)
        tools.kept(["A.Top"])
        for name in ("temporary", "real"):
            alias.unlink()
            alias.symlink_to(name)
        with self.assertRaisesRegex(ValueError, "alias changed"):
            tools.verify_snapshot()

    def test_transient_git_member_is_detected(self):
        tools = self.inventory_tools()
        tools.kept(["A.Top"])
        late = self.root / "A/Transient.lean"
        late.touch()
        late.unlink()
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()

    def test_git_change_during_loader_validation(self):
        tools = self.inventory_tools()
        tools.kept(["A.Top"])

        def probe(binary, env):
            (self.root / "Late.lean").touch()
            return []

        tools.native_dependencies = probe
        with self.assertRaisesRegex(ValueError, "Git inventory changed at acceptance"):
            tools.verify_snapshot()

    def test_git_classifier_pathspec_is_validated_separately(self):
        tools = self.inventory_tools()
        wrapper = self.root / "bin/git"
        wrapper.write_text("""#!/bin/sh
if test "$5" = Solidity && test -f flag; then echo Solidity/Extra.lean; fi
exec /usr/bin/git "$@"
""")
        wrapper.chmod(0o755)
        tools.env["PATH"] = str(wrapper.parent) + os.pathsep + os.defpath
        before = tools.kept(["A.Top"])
        (self.root / "flag").touch()
        with self.assertRaisesRegex(ValueError, "import inventory"):
            tools.verify_snapshot()
        self.assertNotEqual(before, tools.kept(["A.Top"]))

    def test_git_addition_while_hashing_classifier(self):
        tools = self.inventory_tools()
        tools.kept(["A.Top"])
        digest = tools.digest

        def late(path):
            result = digest(path)
            if Path(path).name == "controls-classify.py":
                (self.root / "Late.lean").touch()
            return result

        with mock.patch.object(tools, "digest", side_effect=late):
            with self.assertRaisesRegex(ValueError, "Git inventory changed"):
                tools.verify_snapshot()

    def test_directory_sensitive_git_during_collection(self):
        tools = self.inventory_tools()
        run = self.root / "run"
        records = run / "records"
        wrapper = self.root / "bin/git"
        wrapper.write_text(f"""#!/bin/sh
test "$PWD" = "{self.root}" && test -d "$HEARTBEATS_DIR" || exit 2
echo "$HEARTBEATS_DIR" >> "{self.root.parent}/probes"
exec /usr/bin/git "$@"
""")
        wrapper.chmod(0o755)
        tools.env["PATH"] = str(wrapper.parent) + os.pathsep + os.defpath

        def replay(_tools, name, dest, inputs):
            (dest / f"{name}.tsv").write_text("1\t1\t17\teoi\n")
            return True

        with mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "measure", side_effect=replay):
            self.assertEqual(ratchet.collect(run, ["A.Top"])["A.Top"][0][2], 17)
        self.assertNotEqual(tools.child["HEARTBEATS_DIR"], str(records))
        self.assertEqual(set((self.root.parent / "probes").read_text().splitlines()),
                         {tools.child["HEARTBEATS_DIR"]})

    def test_quoted_dotted_component_in_external_source_root(self):
        tools = self.inventory_tools()
        external = Path(self.temp.name) / "external"
        header = external / "Pkg/With.Dot/Header.lean"
        header.parent.mkdir(parents=True)
        header.write_text("prelude")
        (self.root / "A/Leaf.lean").write_text("import Pkg.«With.Dot».Header")
        tools.env["LEAN_SRC_PATH"] = str(external)
        before = tools.kept(["A.Top"])
        header.write_text("import Other")
        with self.assertRaisesRegex(ValueError, "inventory"):
            tools.verify_snapshot()
        self.assertNotEqual(before, tools.kept(["A.Top"]))

    def test_import_snapshot_python_and_override_header(self):
        tools = self.inventory_tools()
        (self.root / "A/Top.lean").write_text("def x := readImportSnapshot")
        python = self.root / "bin/python3"
        python.write_text("#!/bin/sh\n# first\nexec /usr/bin/python3 \"$@\"\n")
        python.chmod(0o755)
        override = self.root.parent / "override/Lean"
        override.mkdir(parents=True)
        header = override / "Core.lean"
        header.write_text("import Init")
        tools.env.update(PATH="bin" + os.pathsep + os.defpath, LEAN_SRC_PATH=str(override.parent))
        before = tools.kept(["A.Top"])
        python.write_text("#!/bin/sh\n# second\nexec /usr/bin/python3 \"$@\"\n")
        with self.assertRaisesRegex(ValueError, "inventory"):
            tools.verify_snapshot()
        changed = tools.kept(["A.Top"])
        self.assertNotEqual(before, changed)
        header.write_text("import Lean")
        with self.assertRaisesRegex(ValueError, "inventory"):
            tools.verify_snapshot()
        self.assertNotEqual(changed, tools.kept(["A.Top"]))

    def test_import_checks_replay_even_with_valid_local_and_shared_records(self):
        module = "A.Top"
        top = self.root / "A/Top.lean"
        run = self.root / "run"
        records = run / "records"
        records.mkdir(parents=True)
        tools = self.inventory_tools()
        top.write_text("#check_controls_imports Solidity.Controls.Source.snapshot")
        python = self.root / "bin/python3"
        header = self.root / "override/Init.lean"
        header.parent.mkdir()
        python.write_text("#!/bin/sh\n# interpreter\nexec /usr/bin/python3 \"$@\"\n")
        header.write_text("prelude")
        python.chmod(0o755)
        tools.env.update(PATH=str(python.parent) + os.pathsep + os.defpath, LEAN_SRC_PATH=str(header.parent))
        tools.inputs([module], records)
        ratchet.write_environment(run, tools.environment)
        def replay(_tools, name, dest, inputs):
            (dest / f"{name}.tsv").write_text("1\t1\t73\teoi\n")
            return True
        with mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "measure", side_effect=replay) as measure:
            kept = tools.kept([module], records)[module]
            local = records / f"{module}.tsv"
            local.write_text("1\t1\t19\teoi\n")
            ratchet.seal(local, kept.name.split(".")[-2])
            ratchet.keep(local.read_bytes(), kept, kept.name.split(".")[-2])
            provenance = {}
            rows = ratchet.collect(run, [module], provenance=provenance)
            self.assertEqual(rows[module][0][2], 73)
            self.assertEqual(provenance, {module: "compiled"})
            self.assertIn("19", kept.read_text())
            self.assertEqual(kept, tools.kept([module])[module])
            header.write_text("import Changed")
            measure.side_effect = None
            measure.return_value = False
            with self.assertRaisesRegex(ValueError, "pinned measurement failed"):
                ratchet.collect(run, [module])
            self.assertEqual(measure.call_count, 2)
            with self.assertRaises(ratchet.ReplayChanged):
                ratchet.collect(run, [module], fresh_only=True)

    def test_git_reader_in_closure_requires_inventory_without_known_command(self):
        tools = self.tools({"A.Top": "1", "A.Leaf": "3"})
        (self.root / "A/Top.lean").write_text("import A.Leaf\n#eval do let fresh \u2190 readSnapshot\n")
        classifier = self.root / "scripts/coord-tools/controls-classify.py"
        classifier.parent.mkdir(parents=True)
        classifier.touch()
        ratchet.subprocess.check_call(["git", "init", "-q"], cwd=self.root, env={"PATH": os.defpath})
        tools.env.update(PATH=os.defpath)
        plain = tools.inputs(["A.Top"])
        self.assertNotIn("inventory", plain["A.Top"]["external"])
        with mock.patch.object(ratchet, "GIT_READERS", frozenset({"A.Leaf"})):
            inputs = tools.inputs(["A.Top"])
            self.assertTrue(ratchet.requires_fresh_replay(inputs["A.Top"]))
            tools.verify_snapshot()
            # An untracked source changes the Git view that the reader lists.
            (self.root / "A/Extra.lean").write_text("")
            with self.assertRaisesRegex(ValueError, "changed"):
                tools.verify_snapshot()

    def test_observer_loader_after_dynlibs_is_bound_without_setup_plugins(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        tools.observer_binary = tools.plugin
        dynlib = self.root / "dyn.so"
        dynlib.touch()
        shadow = self.root / "libshared.so"
        shadow.write_bytes(b"one")
        calls = []
        def resolve(binary, env, prior=()):
            calls.append((Path(binary), tuple(prior)))
            return [shadow] if Path(binary) == tools.plugin and prior else []
        tools.native_dependencies = resolve
        tools.setups["A.Top"]["dynlibs"] = [str(dynlib)]
        first = tools.inputs(["A.Top"])["A.Top"]
        self.assertIn((tools.plugin, (dynlib,)), calls)
        self.assertEqual(first["observer_loader"]["resolution"], [str(shadow)])
        shadow.write_bytes(b"two")
        self.assertNotEqual(tools.inputs(["A.Top"])["A.Top"], first)
        tools.setups["A.Top"]["dynlibs"] = []
        self.assertNotIn("observer_loader", tools.inputs(["A.Top"])["A.Top"])

    def test_setup_plugin_without_dynlibs_resolves_after_observer(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        tools.observer_binary = tools.plugin
        plugin = self.root / "setup.so"
        plugin.touch()
        calls = []
        def resolve(binary, env, prior=()):
            calls.append((Path(binary), tuple(prior)))
            return []
        tools.native_dependencies = resolve
        tools.setups["A.Top"]["plugins"] = [str(plugin)]
        inputs = tools.inputs(["A.Top"])["A.Top"]
        self.assertIn((plugin.resolve(), (tools.plugin,)), calls)
        self.assertNotIn("observer_loader", inputs)

    def test_bare_skipped_preload_watches_loader_search_directories(self):
        tools = self.tools({"A.Top": "1"})
        libs = self.root / "libs"
        (libs / "glibc-hwcaps/x86-64-v2").mkdir(parents=True)
        tools.lean = "/bin/true"
        tools.watch_skipped_preload("libhb-none.so", {"LD_LIBRARY_PATH": str(libs)})
        for path in (libs / "libhb-none.so", libs / "glibc-hwcaps/x86-64-v2/libhb-none.so"):
            self.assertIn(path, tools.link_paths)
        if ratchet.elf_interpreter("/bin/true"):
            self.assertTrue(any(str(p).endswith("/libhb-none.so") and not str(p).startswith(str(self.root))
                                for p in tools.link_paths))

    def test_loader_tokens_need_loader_diagnostics(self):
        tools = self.tools({"A.Top": "1"})
        with mock.patch.object(ratchet, "elf_interpreter", return_value=Path("/lib/ld.so")), \
             mock.patch.object(ratchet.subprocess, "check_output",
                               side_effect=ratchet.subprocess.CalledProcessError(127, "ld.so")):
            with self.assertRaisesRegex(ValueError, "list-diagnostics"):
                tools.loader_tokens("/opt/$LIB/x.so", self.root)
            self.assertEqual(tools.loader_tokens("$ORIGIN/x.so", self.root), str(self.root / "x.so"))

    def test_git_prefix_include_is_watched(self):
        tools = self.tools({"A.Top": "1"})
        ratchet.subprocess.check_call(["git", "init", "-q"], cwd=self.root, env={"PATH": os.defpath})
        (self.root / ".git/config").write_text("[include]\n\tpath = %(prefix)/hb-x/hb-include\n", )
        git = Path(ratchet.shutil.which("git"))
        child = {"PATH": os.defpath, "HOME": str(self.root)}
        tools.git_metadata(child, git)
        core = Path(ratchet.subprocess.check_output(["git", "--exec-path"], text=True).strip())
        for base in (git.resolve().parent.parent, core.parent.parent):
            self.assertIn(base / "hb-x/hb-include", tools.link_paths)

    def test_source_inventory_skips_dot_directories_and_store(self):
        tools = self.inventory_tools()
        tools.env.update(PATH=os.defpath)
        tools.store_root = self.root / "hb-store"
        (tools.store_root / "key").mkdir(parents=True)
        (self.root / ".lake/build").mkdir(parents=True)
        child = {"PATH": os.defpath}
        first = tools.import_inventory(child)
        (self.root / ".lake/build/new").mkdir()
        (tools.store_root / "key/tmp").mkdir()
        self.assertEqual(tools.import_inventory(child), first)
        (self.root / "A/New").mkdir()
        self.assertNotEqual(tools.import_inventory(child), first)

    def test_refresh_scratch_stays_outside_the_checkout(self):
        seen = []
        def collect(directory, modules, fresh_only=False, provenance=None):
            seen.append(Path(directory))
            return ratchet.Measurements({}, (None, None))
        with mock.patch.object(ratchet, "library_modules", return_value={"Solidity": []}), \
             mock.patch.object(ratchet, "read_baselines", return_value={}), \
             mock.patch.object(ratchet, "collect", side_effect=collect), \
             mock.patch.object(ratchet, "write_baselines"), \
             mock.patch.dict(os.environ, {"TMPDIR": str(self.root)}), \
             mock.patch.object(ratchet.tempfile, "tempdir", str(self.root)):
            ratchet.write(None)
        self.assertTrue(seen and not seen[0].resolve().is_relative_to(self.root.resolve()))

    def test_vendor_source_is_measured_under_its_lake_root(self):
        tools = self.tools({"LeanTeX": "1"})
        root = self.root / "vendor/LeanTeX"
        root.mkdir(parents=True)
        (self.root / "lakefile.toml").write_text('srcDir = "vendor/LeanTeX"\n')
        path = root / "LeanTeX.lean"
        path.write_text("def x := 1")
        inputs = tools.inputs(["LeanTeX"])["LeanTeX"]
        self.assertEqual(inputs["argv"][1:3], [f"--root={root}", str(path)])
        self.assertEqual(inputs["source"], ratchet.file_sha256(path))

    def test_effective_replay_inputs_change_key(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        def key():
            return tools.kept(["A.Top"])["A.Top"]
        artifact = self.root / "lib/lean/Lean.olean.private"
        artifact.parent.mkdir(parents=True)
        artifact.write_bytes(b"old")
        for change in (lambda: tools.args.append("-Dpp.all=true"),
                       lambda: tools.weak.append("--tstack=131072"),
                       lambda: tools.env.update(LD_LIBRARY_PATH="/different"),
                       lambda: tools.setups["A.Top"].update(package="different"),
                       lambda: tools.plugin.write_bytes(b"other observer"),
                       lambda: artifact.write_bytes(b"new")):
            before = key()
            change()
            self.assertNotEqual(before, key())

    def test_compiler_replacement_before_snapshot(self):
        hashes = {"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"}
        tools = self.tools(hashes)
        old = tools.kept(["A.Top"])
        Path(tools.lean).write_bytes(b"other compiler")
        with self.assertRaisesRegex(ValueError, "compiler changed"):
            tools.kept(["A.Top"])
        current = self.tools(hashes)
        self.assertNotEqual(old, current.kept(["A.Top"]))
        self.assertNotEqual(tools.environment, current.environment)

    def test_earlier_soname_invalidates_reuse_and_publication(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        early, late = (self.root / name for name in ("early", "late"))
        early.mkdir()
        late.mkdir()
        lib = "libheartbeat.so"
        tools.env["LD_LIBRARY_PATH"] = os.pathsep.join(map(str, (early, late)))
        ratchet.subprocess.run(["cc", "-shared", "-fPIC", "-x", "c", "-", "-Wl,-soname," + lib,
                                "-o", late / lib], input=b"int hb(void){return 1;}", check=True)
        ratchet.subprocess.run(["cc", "-x", "c", "-", "-L", late, "-lheartbeat", "-o", tools.lean],
                               input=b"extern int hb(void); int main(void){return hb();}", check=True)
        tools.startup = ratchet.compiler_stamps(tools.lean)
        native = ratchet.Tools.native_dependencies
        tools.native_dependencies = lambda binary, env: native(tools, binary, env) if binary == tools.lean else []
        kept = tools.kept(["A.Top"])["A.Top"]

        def replay(_tools, name, dest, inputs):
            (dest / f"{name}.tsv").write_text("1\t1\t17\teoi\n")
            (early / lib).write_bytes((late / lib).read_bytes())
            return True

        with mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "measure", side_effect=replay):
            with self.assertRaisesRegex(ValueError, "native resolution changed"):
                ratchet.collect(self.root / "run", ["A.Top"])
        self.assertFalse(kept.exists())
        self.assertFalse((self.root / "run/records/A.Top.sha256").exists())
        (early / lib).unlink()
        with mock.patch.object(ratchet, "Tools", return_value=tools):
            with mock.patch.object(ratchet, "measure", return_value=False) as retry:
                with self.assertRaisesRegex(ValueError, "pinned measurement failed"):
                    ratchet.collect(self.root / "run", ["A.Top"])
                retry.assert_called_once()
        tools.kept(["A.Top"])
        (early / lib).write_bytes((late / lib).read_bytes())
        with self.assertRaisesRegex(ValueError, "native resolution changed"):
            tools.verify_snapshot()
        self.assertNotEqual(kept, tools.kept(["A.Top"])["A.Top"])

    def test_dangling_and_incompatible_loader_candidates(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        early, late, external = (self.root / name for name in ("early", "late", "external"))
        for directory in (early, late, external):
            directory.mkdir()
        tools.env["LD_LIBRARY_PATH"] = os.pathsep.join(map(str, (early, late)))
        name = "libsame.so"
        (late / name).write_bytes(b"valid")
        tools.native_dependencies = lambda binary, env: [
            next(d / name for d in (early, late) if (d / name).exists() and (d / name).read_bytes() == b"valid")]
        target = external / name
        (early / name).symlink_to(target)
        for previous in (None, b"incompatible"):
            if previous:
                target.write_bytes(previous)
            tools.kept(["A.Top"])
            target.write_bytes(b"valid")
            self.assertEqual(tools.native_dependencies(tools.lean, tools.child), [early / name])
            if previous:
                target.write_bytes(previous)
            else:
                target.unlink()
            with self.assertRaisesRegex(ValueError, "input changed"):
                tools.verify_snapshot()

    def test_transient_dangling_hwcaps_directory(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        early = self.root / "early"
        caps = early / "glibc-hwcaps"
        caps.mkdir(parents=True)
        external = self.root / "external"
        external.mkdir()
        target = external / "native"
        (caps / "x86-64-v3").symlink_to(target)
        tools.env["LD_LIBRARY_PATH"] = str(early)
        tools.kept(["A.Top"])
        target.mkdir()
        (target / "libsame.so").touch()
        (target / "libsame.so").unlink()
        target.rmdir()
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()

    def test_transient_loader_directory_retarget(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        alias = self.root / "current"
        (self.root / "first").symlink_to(alias)
        for name in ("default", "shadow"):
            directory = self.root / name / "lib"
            directory.mkdir(parents=True)
            (directory / "libsame.so").write_text(name)
        alias.symlink_to("default", target_is_directory=True)
        tools.env["LD_LIBRARY_PATH"] = str(self.root / "first/lib")
        tools.native_dependencies = lambda binary, child: [alias / "lib/libsame.so"]
        tools.kept(["A.Top"])
        for name in ("shadow", "default"):
            alias.unlink()
            alias.symlink_to(name, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "input alias changed"):
            tools.verify_snapshot()

    def test_transient_higher_priority_library_prevents_publication(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        early, late = self.root / "early", self.root / "late"
        early.mkdir()
        late.mkdir()
        (late / "libsame.so").write_bytes(b"original")
        tools.env["LD_LIBRARY_PATH"] = os.pathsep.join(map(str, (early, late)))
        tools.native_dependencies = lambda binary, env: [
            next(d / "libsame.so" for d in (early, late) if (d / "libsame.so").exists())]

        def replay(_tools, name, dest, inputs):
            shadow = early / "libsame.so"
            shadow.write_bytes(b"shadow")
            self.assertEqual(tools.native_dependencies(tools.lean, tools.child), [shadow])
            (dest / f"{name}.tsv").write_text("1\t1\t17\teoi\n")
            shadow.unlink()
            return True

        with mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "measure", side_effect=replay):
            with self.assertRaisesRegex(ValueError, "input changed"):
                ratchet.collect(self.root / "run", ["A.Top"])
        self.assertFalse(list(self.store.glob("*.tsv")))
        self.assertFalse(list((self.root / "run/records").glob("*.sha256")))

    def test_same_named_external_compiler_directories_keep_logical_identity(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        lib = self.root / "lib/lean"
        lib.mkdir(parents=True)
        for name in ("First", "Second"):
            target = self.root.parent / name / "external"
            target.mkdir(parents=True)
            (target / "X.olean").write_text(name)
            (lib / name).symlink_to(target, target_is_directory=True)
        tools.prepare_environment(self.store)
        first = tools.environment
        (lib / "First/X.olean").write_text("changed")
        tools.prepare_environment(self.store)
        self.assertNotEqual(first, tools.environment)
        second = tools.environment
        (lib / "Second/X.olean").write_text("changed too")
        tools.prepare_environment(self.store)
        self.assertNotEqual(second, tools.environment)

    def test_loader_selection_matters_even_if_both_files_are_hashed(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        paths = [self.root / "lib/lean" / d / "libdep.so" for d in ("first", "second")]
        for path in paths:
            path.parent.mkdir(parents=True)
            path.touch()
        tools.native_dependencies = lambda binary, env: paths[:1]
        before = tools.kept(["A.Top"])
        paths.reverse()
        self.assertNotEqual(before, tools.kept(["A.Top"]))

    def test_concurrent_public_tsv_is_never_sealed_as_fresh(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        run = self.root / "run"
        public = run / "records/A.Top.tsv"
        good = b"1\t1\t17\teoi\n"

        def replay(_tools, name, dest, inputs):
            self.assertNotEqual(dest, public.parent)
            self.assertEqual(str(dest), tools.child["HEARTBEATS_DIR"])
            (dest / public.name).write_bytes(good)
            public.write_text("1\t1\t9999\teoi\n")
            return True

        with mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "measure", side_effect=replay):
            rows = ratchet.collect(run, ["A.Top"])
        self.assertEqual(rows["A.Top"][0][2], 17)
        self.assertEqual(public.read_bytes(), good)
        self.assertEqual(next(self.store.glob("*.tsv")).read_bytes(), good)

    def test_private_output_replaced_before_measure_returns(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})

        def replay(_tools, name, dest, inputs):
            path = dest / f"{name}.tsv"
            path.unlink()
            path.write_text("1\t1\t9999\teoi\n")
            return True

        with mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "measure", side_effect=replay):
            with self.assertRaisesRegex(ValueError, "replaced fresh record"):
                ratchet.collect(self.root / "run", ["A.Top"])
        self.assertFalse(list(self.store.glob("*.tsv")))

    def test_setup_overwrite_during_lean_is_not_published(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        run = self.root / "run"

        def overwrite(argv, **kwargs):
            path = Path(argv[argv.index("--setup") + 1])
            path.write_text("{}")
            (run / "records/A.Top.tsv").write_text("1\t1\t17\teoi\n")
            return mock.Mock(returncode=0)

        with mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet.subprocess, "run", side_effect=overwrite):
            with self.assertRaisesRegex(ValueError, "setup replaced"):
                ratchet.collect(run, ["A.Top"])
        self.assertFalse((run / "records/A.Top.sha256").exists())
        self.assertFalse(list(self.store.glob("*.tsv")))

    def test_no_seal_survives_final_loader_failure(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        run = self.root / "run"
        probe = tools.native_dependencies

        def replay(_tools, name, dest, inputs):
            (dest / f"{name}.tsv").write_text("1\t1\t17\teoi\n")
            tools.native_dependencies = lambda binary, env: [self.root / "shadow.so"]
            return True

        with mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "measure", side_effect=replay), \
             mock.patch.object(ratchet, "seal", wraps=ratchet.seal) as seal:
            with self.assertRaisesRegex(ValueError, "native resolution changed"):
                ratchet.collect(run, ["A.Top"])
            seal.assert_not_called()
            tools.native_dependencies = probe
            with mock.patch.object(ratchet, "measure", return_value=False) as retry:
                with self.assertRaisesRegex(ValueError, "pinned measurement failed"):
                    ratchet.collect(run, ["A.Top"])
                retry.assert_called_once()

    def test_symlinked_compiler_package_is_hashed(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        linked = self.root / "lib/lean/Pkg"
        linked.parent.mkdir(parents=True)
        target = self.root / "external"
        target.mkdir()
        linked.symlink_to(target, target_is_directory=True)
        artifact = target / "Foo.olean"
        artifact.touch()
        before = tools.kept(["A.Top"])
        artifact.write_bytes(b"other")
        with self.assertRaisesRegex(ValueError, "input changed"):
            tools.verify_snapshot()
        self.assertNotEqual(before, tools.kept(["A.Top"]))
        (target / "loop").symlink_to(linked, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "cyclic compiler"):
            tools.verify_snapshot()

    def test_added_compiler_artifact_invalidates_snapshot(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        tools.kept(["A.Top"])
        before = tools.environment
        artifact = self.root / "lib/lean/New.olean"
        artifact.parent.mkdir(parents=True)
        artifact.touch()
        with self.assertRaisesRegex(ValueError, "compiler inventory"):
            tools.verify_snapshot()
        tools.kept(["A.Top"])
        self.assertNotEqual(before, tools.environment)

    def test_changed_manifest_cannot_redirect_fresh_seal(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})

        def replay(_tools, name, dest, inputs):
            ratchet.write_inputs(dest / f"{name}.inputs.json", dict(inputs, imports={}))
            (dest / f"{name}.tsv").write_text("1\t1\t17\teoi\n")
            return True

        with mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "measure", side_effect=replay):
            with self.assertRaisesRegex(ratchet.ReplayChanged, "changed manifest"):
                ratchet.collect(self.root / "run", ["A.Top"])
        self.assertFalse((self.root / "run/records/A.Top.sha256").exists())

    def test_loader_selected_bytes_and_snapshot_drift(self):
        tools = self.tools({"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"})
        del tools.native_dependencies
        lib = self.root / "shared.so"
        tools.env.update(LD_PRELOAD=str(lib))
        with mock.patch.object(ratchet.subprocess, "check_output",
                               return_value=f"\t{lib} (0x1234)\n") as ldd:
            lib.write_bytes(b"old")
            key = tools.kept(["A.Top"])
            before = tools.environment
            self.assertEqual(ldd.call_args.kwargs["env"]["LD_PRELOAD"], str(lib))
            lib.write_bytes(b"new")
            with self.assertRaisesRegex(ValueError, "input changed"):
                tools.verify_snapshot()
            self.assertNotEqual(key, tools.kept(["A.Top"]))
            self.assertNotEqual(before, tools.environment)
            tools.env["GATE_LOGS"] = "/other/logs"
            self.assertNotIn("GATE_LOGS", ratchet.replay_command(tools, "A.Top", "out")[1])

    def test_cache_publication_during_read_recompiles(self):
        hashes = {"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"}
        good = "1\t1\t42\teoi\n"
        self.collect(hashes, good)
        path = self.tools(hashes).kept(["A.Top"])["A.Top"]
        read = Path.read_bytes
        def race(file):
            data = read(file)
            if file == path:
                other = path.with_suffix(".part")
                other.write_text("1\t1\t99\teoi\n")
                other.replace(path)
            return data
        with mock.patch.object(Path, "read_bytes", race):
            rows, provenance, _ = self.collect(hashes, good)
        self.assertEqual(provenance, {"A.Top": "compiled"})
        self.assertEqual(rows["A.Top"][0][2], 42)

    def test_seal_cannot_move_across_inputs(self):
        path = self.root / "sample.tsv"
        path.write_text("1\t1\t42\teoi\n")
        ratchet.seal(path, "old")
        with self.assertRaisesRegex(ValueError, "damaged record"):
            ratchet.verified_record(path, "new")

    def test_incomplete_or_corrupt_record_is_never_reused(self):
        hashes = {"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"}
        for partial in ("", "1\t1\t42\tdefinition x\n", "1\t1\t1\texit\n", "1\t1\t-1\teoi\n"):
            with self.assertRaisesRegex(ValueError, "incomplete measurement"):
                self.collect(hashes, partial)
        self.collect(hashes, "1\t1\t42\tdefinition x\n2\t2\t1\teoi\n")
        kept = self.tools(hashes).kept(["A.Top"])["A.Top"]
        kept.write_text("2\t2\t1\teoi\n")
        rows, provenance, _ = self.collect(hashes, "1\t1\t42\tdefinition x\n2\t2\t1\teoi\n")
        self.assertEqual(provenance, {"A.Top": "compiled"})
        self.assertEqual(len(rows["A.Top"]), 2)

    def test_header_imports_stop_at_the_header(self):
        self.assertEqual(ratchet.header_imports((self.root / "A/Top.lean").read_text()), ["A.Mid", "Lean"])
        self.assertEqual(ratchet.header_imports((self.root / "A/Mid.lean").read_text()), ["A.Leaf"])

    def test_header_forms(self):
        text = ("/- a /- nested -/ import X -/ -- import Y\nimport A.B -- note\nimport C.D "
                "public meta import E /- c -/ import all F\nimport G\ndef h := 1\nimport H\n")
        self.assertEqual(ratchet.header_imports(text), ["A.B", "C.D", "E", "F", "G"])
        self.assertEqual(ratchet.header_imports("module\nimport A\n/-- doc -/\nimport B\n"), ["A"])

    def test_closure_is_transitive_and_local(self):
        (self.root / "lakefile.toml").write_text('[[lean_lib]]\nname = "V"\nsrcDir = "vendor/V"\n')
        self.assertEqual(ratchet.import_closure("A.Top", {}), {"A.Mid", "A.Leaf"})
        (self.root / "vendor/V/V").mkdir(parents=True)
        (self.root / "vendor/V/V/Core.lean").write_text("import A.Leaf\n")
        (self.root / "A/Leaf.lean").write_text("")
        (self.root / "A/Uses.lean").write_text("import V.Core\n")
        self.assertEqual(ratchet.import_closure("A.Uses", {}), {"V.Core", "A.Leaf"})

    def test_same_olean_under_other_imports_is_another_record(self):
        # The 8201/8366 artefact: one module .olean, byte for byte, under two import closures.
        same = {"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"}
        other = dict(same, **{"A.Leaf": "4"})
        records = Path(self.temp.name) / "records"
        records.mkdir()
        first = self.tools(same).kept(["A.Top"], records)["A.Top"]
        inputs = json.loads((records / "A.Top.inputs.json").read_text())
        self.assertEqual(inputs["imports"], {"A.Leaf": "3", "A.Mid": "2"})
        self.assertEqual(inputs["fingerprint"], first.name.split(".")[-2])
        self.assertEqual(first, self.tools(same).kept(["A.Top"])["A.Top"])
        self.assertNotEqual(first, self.tools(other).kept(["A.Top"])["A.Top"])
        changed = self.tools(same)
        changed.options = changed.options[1:]
        self.assertNotEqual(first, changed.kept(["A.Top"])["A.Top"])
        self.assertEqual(self.tools({"A.Top": "1", "A.Mid": "2"}).kept(["A.Top"]), {})

    def collect(self, hashes, measured=None):
        tools = self.tools(hashes)
        directory = Path(tempfile.mkdtemp(dir=self.temp.name))
        def measure(_tools, module, records, inputs):
            if measured is None:
                raise AssertionError("compiled although a record for the same inputs is kept")
            (records / f"{module}.tsv").write_text(measured)
            return True
        provenance, err = {}, []
        with mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "measure", side_effect=measure), \
             mock.patch.object(ratchet.subprocess, "run") as restore, \
             mock.patch.object(ratchet.sys, "stderr", mock.Mock(write=err.append)):
            rows = ratchet.collect(directory, ["A.Top"], provenance=provenance)
        restore.assert_not_called()
        return rows, provenance, "".join(err)

    def test_same_olean_with_moved_lines_is_another_record(self):
        hashes = {"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"}
        first = self.tools(hashes).kept(["A.Top"])
        path = self.root / "A/Top.lean"
        path.write_text("\n" + path.read_text())
        self.assertNotEqual(first, self.tools(hashes).kept(["A.Top"]))

    def test_mixed_route_store_miss_then_canonical_hit(self):
        hashes = {"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"}
        inputs = self.tools(hashes).inputs(["A.Top"])["A.Top"]
        self.assertEqual(inputs.pop("route"), ratchet.ROUTE)
        inputs.pop("source")
        old = self.store / f"A.Top.{ratchet.fingerprint(inputs)}.tsv"
        old.write_text("1\t1\t8366000\tdefinition x\n")
        rows, provenance, _ = self.collect(hashes, "1\t1\t8201109\tdefinition x\n2\t2\t1\teoi\n")
        self.assertEqual((rows["A.Top"][0][2], provenance), (8201109, {"A.Top": "compiled"}))
        rows, provenance, _ = self.collect(hashes)
        self.assertEqual((rows["A.Top"][0][2], provenance), (8201109, {"A.Top": "kept"}))

    def test_record_under_other_inputs_is_reported_and_not_used(self):
        same = {"A.Top": "1", "A.Mid": "2", "A.Leaf": "3"}
        (self.store / "A.Top.1.tsv").write_text("1\t1\t8366000\tdefinition x\n")  # olean-only key
        rows, provenance, err = self.collect(same, "1\t1\t8201000\tdefinition x\n2\t2\t1\teoi\n")
        self.assertEqual(rows["A.Top"][0][2], 8201000)
        self.assertEqual(provenance, {"A.Top": "compiled"})
        self.assertIn("1 kept record(s) measured under other imports, options or environment (or keyed by its .olean alone), not used", err)
        kept = self.tools(same).kept(["A.Top"])["A.Top"]
        self.assertEqual(kept.read_text(), "1\t1\t8201000\tdefinition x\n2\t2\t1\teoi\n")
        rows, provenance, err = self.collect(same)
        self.assertEqual((rows["A.Top"][0][2], provenance), (8201000, {"A.Top": "kept"}))


# Lake 4.24's artifact cache, reduced to what the tests need: the input map is read before
# the local trace, and an artifact is named after its content. The reader's .olean is the
# Git listing, any other one names the .olean files it was built against.
FAKE_LAKE = """#!{python}
import hashlib, json, os, pathlib, re, subprocess, sys, time
cache = os.environ.get("LAKE_CACHE_DIR") or None
inputs = cache and pathlib.Path(cache, "inputs/fixture.jsonl")
known = dict(map(json.loads, inputs.read_text().splitlines())) if cache and inputs.exists() else {{}}
sha = lambda text: hashlib.sha256(text.encode()).hexdigest()[:16]
missing = set()
def save(path, text):  # in place, as Lake does; FAKE_STUB stops half-way until a reader has looked or died
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as out:
        if "FAKE_STUB" in os.environ:
            stub, end = pathlib.Path(os.environ["FAKE_STUB"]), time.time() + 10
            (stub / "truncated").touch()
            while not (stub / "touched").exists() and ") Z" not in (stub / "stat").read_text():
                assert time.time() < end
                time.sleep(.01)
        out.write(text)
def artifact(module):
    source = pathlib.Path(module.replace(".", "/") + ".lean").read_text()
    imports = [artifact(m) for m in re.findall("(?m)^import (Solidity.*)", source)]
    key = sha(source + "".join(sha(p.read_text()) for p in imports))
    local = pathlib.Path(".lake/build/lib/lean", module.replace(".", "/") + ".olean")
    trace = local.with_suffix(".trace")
    if key not in known:
        if trace.exists() and json.loads(trace.read_text())["depHash"] == key:
            known[key] = json.loads(trace.read_text())["outputs"]
        elif "--no-build" in sys.argv:
            raise LookupError(module)
        else:
            text = subprocess.check_output(["git", "ls-files", "-co", "--exclude-standard"], text=True) \\
                if module == {tables!r} else module + "".join(" " + sha(p.read_text()) for p in imports)
            known[key] = {{"o": [sha(text)]}}
            local.parent.mkdir(parents=True, exist_ok=True)
            local.write_text(text)
            trace.write_text(json.dumps({{"depHash": key, "outputs": known[key]}}))
            if cache:
                save(pathlib.Path(cache, "artifacts", sha(text) + ".olean"), text)
            with open(os.environ["FAKE_BUILDS"], "a") as log:
                log.write(module + "\\n")
    elif not trace.exists():
        trace.parent.mkdir(parents=True, exist_ok=True)
        trace.write_text(json.dumps({{"depHash": key, "outputs": known[key]}}))
    return pathlib.Path(cache, "artifacts", known[key]["o"][0] + ".olean") if cache else local
if "--no-build" in sys.argv:
    for arg in sys.argv[4:]:
        try:
            artifact(arg[1:].removesuffix(":olean"))
        except LookupError:
            pass
    sys.exit()
assert sys.argv[1:3] == ["query", "--json"], sys.argv
for arg in sys.argv[3:]:
    print(json.dumps(str(artifact(arg[1:].removesuffix(":olean")))))
if cache:
    inputs.parent.mkdir(parents=True, exist_ok=True)
    inputs.write_text("".join(json.dumps(e) + "\\n" for e in known.items()))
"""
FAKE_LEAN = """#!{python}
import json, pathlib, subprocess, sys
setup = json.loads(pathlib.Path(sys.argv[sys.argv.index("--setup") + 1]).read_text())
tables = pathlib.Path(setup["importArts"][{tables!r}][0]).read_text()
if tables != subprocess.check_output(["git", "ls-files", "-co", "--exclude-standard"], text=True):
    sys.exit("Probe.lean:2:0: error: " + {stale!r})
"""


class ImportTablesTests(unittest.TestCase):
    """TABLES must come from the measured tree, whatever Lake's artifact cache holds (H12531)."""

    GUARD = "Solidity.Examples.Goals.VerifierPackageIndependent"
    LEAF, READER, CHECK = "-- leaf\n", "import Solidity.Leaf\n-- reader\n", "-- guard\n"
    CACHE = True

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        base = Path(self.temp.name).resolve()
        self.root, self.cache, self.log = base / "root", base / "cache", base / "builds"
        self.log.touch()
        for name, text in {"Solidity/Leaf.lean": self.LEAF, ratchet.source(ratchet.TABLES): self.READER,
                           ratchet.source(self.GUARD): f"import {ratchet.TABLES}\n{self.CHECK}",
                           "Solidity/Examples/Old.lean": "", ".gitignore": ".lake/\n",
                           "lakefile.toml": 'name = "fixture"\nenableArtifactCache = true\n'
                                            '[[lean_lib]]\nname = "Solidity"\n'}.items():
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name).write_text(text)
        patches = [mock.patch.object(ratchet, "ROOT", self.root),
                   mock.patch.dict(os.environ, {"LAKE_CACHE_DIR": str(self.cache) if self.CACHE else "",
                                                "FAKE_BUILDS": str(self.log), **self.toolchain(base)})]
        for patch in patches:
            patch.start()
            self.addCleanup(patch.stop)
        ratchet.subprocess.check_call(["git", "init", "-q"], cwd=self.root)
        self.addCleanup(self.end_run)
        self.old = self.artifacts(self.tools())  # the artifacts of the previous tree
        self.end_run()
        if self.CACHE:  # as in a new checkout: only the shared cache is left
            ratchet.shutil.rmtree(self.root / ".lake")
        self.log.write_text("")

    def toolchain(self, base):
        for name, text in {"lake": FAKE_LAKE, "lean": FAKE_LEAN}.items():
            path = base / "bin" / name
            path.parent.mkdir(exist_ok=True)
            path.write_text(text.format(python=sys.executable, tables=ratchet.TABLES, stale=ratchet.TABLES_STALE))
            path.chmod(0o755)
        self.lean = str(base / "bin/lean")
        return {"PATH": f"{base / 'bin'}{os.pathsep}{os.environ['PATH']}"}

    def tools(self):
        """The tools of a new run, with its own private cache as `isolated` makes it."""
        self.end_run()
        if self.CACHE:
            ratchet.CACHE = ratchet.isolate.PrivateCache(self.root, self.cache)
            os.environ.update(ratchet.CACHE.variables())
        tools = object.__new__(ratchet.Tools)
        tools.env, tools.lean, tools.weak = dict(os.environ), self.lean, []
        return tools

    def end_run(self):
        if ratchet.CACHE is not None:
            with ratchet.CACHE:
                ratchet.CACHE.publish()
            ratchet.CACHE = None
            os.environ["LAKE_CACHE_DIR"] = str(self.cache)
        for path in (self.root / ".lake").rglob("*"):
            self.assertFalse(path.is_symlink(), path)

    def artifacts(self, tools):
        """What Lake gives a measurement: the reader's and its importer's .olean bytes."""
        paths = tools.lake_query([f"+{ratchet.TABLES}:olean", f"+{self.GUARD}:olean"])
        return [(self.root / p).read_bytes() for p in paths]

    def builds(self):
        done = self.log.read_text().split()
        self.log.write_text("")
        return done

    def changed_tree(self):
        # The defect: Lake alone returns the previous tree's tables.
        self.assertEqual(self.artifacts(self.tools()), self.old)
        self.assertEqual(self.builds(), [])
        shared = self.cache / "inputs/fixture.jsonl"
        before = ratchet.read_input_map(shared)
        tools = self.tools()
        with mock.patch("builtins.print") as output:
            tools.current_tables([self.GUARD])
        self.assertIn("; rebuilt it (", output.call_args.args[0])
        new = self.artifacts(tools)
        self.assertNotEqual(new[0], self.old[0])
        self.assertNotEqual(new[1], self.old[1])  # built against the new tables
        self.assert_current(new)
        self.assertEqual(self.builds(), self.expected_builds(ratchet.TABLES, self.GUARD))
        # A later step of the run (check, write) reuses that artifact.
        tools.publish_input_map()
        later = self.tools()
        with mock.patch("builtins.print") as output:
            later.current_tables([self.GUARD])
        if self.CACHE:
            self.assertIn("; reused an earlier rebuild (", output.call_args.args[0])
        self.assertEqual(self.artifacts(later), new)
        self.assertEqual(self.builds(), [])
        later.publish_input_map()
        if self.CACHE:
            # Publishing adds the importer built on the new tables and keeps every old entry.
            after = ratchet.read_input_map(shared)
            self.assertEqual({k: after[k] for k in before}, before)
            self.assertEqual(len(after), len(before) + 1)
            self.assertEqual(self.artifacts(self.tools()), self.old)

    def expected_builds(self, *modules):
        return list(modules)

    def assert_current(self, new):
        listed = ratchet.subprocess.check_output(["git", "ls-files", "-co", "--exclude-standard"], cwd=self.root)
        self.assertEqual(new[0], listed)

    def test_example_only_addition(self):
        (self.root / "Solidity/Examples/New.lean").touch()
        self.changed_tree()

    def test_example_only_deletion(self):
        (self.root / "Solidity/Examples/Old.lean").unlink()
        self.changed_tree()

    def test_unchanged_tree_rebuilds_nothing(self):
        tools = self.tools()
        self.assertEqual(tools.current_tables([self.GUARD]), {})
        self.assertEqual(self.artifacts(tools), self.old)
        self.assertEqual(self.builds(), [])
        self.assertFalse((self.root / ".lake/heartbeats-lake-cache").exists())


# A core limit of 1 byte makes the kernel skip a piped core dump (core(5)), which can outlast the stub's wait.
READER_PROCESS = """
import mmap, pathlib, resource, sys, time
resource.setrlimit(resource.RLIMIT_CORE, (1, 1))
with open(sys.argv[1], "rb") as f:
    data = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)
stub = pathlib.Path(sys.argv[2])
print("mapped", flush=True)
while not (stub / "truncated").exists():
    time.sleep(.01)
print(bytes(data).decode(), flush=True)
(stub / "touched").touch()
"""


class MappedArtifactTests(ImportTablesTests):
    """Lake saves an identical artifact in place while another checkout's Lean maps it (H12608)."""

    test_example_only_addition = test_example_only_deletion = test_unchanged_tree_rebuilds_nothing = None

    def rebuild_under_reader(self, tools):
        (self.root / "Solidity/Leaf.lean").write_text(self.LEAF + "-- same output\n")
        path = next(p for p in (self.cache / "artifacts").iterdir() if p.read_text() == "Solidity.Leaf")
        before = path.stat()
        stub = Path(self.temp.name) / "stub"
        stub.mkdir()
        reader = subprocess.Popen([sys.executable, "-c", READER_PROCESS, str(path), str(stub)],
                                  stdout=subprocess.PIPE, text=True)
        self.addCleanup(reader.kill)
        self.assertEqual(reader.stdout.readline(), "mapped\n")
        (stub / "stat").symlink_to(f"/proc/{reader.pid}/stat")
        with mock.patch.dict(os.environ, FAKE_STUB=str(stub)):
            tools.lake_query(["+Solidity.Leaf:olean"])
        self.assertEqual(self.builds(), ["Solidity.Leaf"])
        output = reader.communicate(timeout=10)[0]
        after = path.stat()
        self.assertEqual((path.read_text(), after.st_ino), ("Solidity.Leaf", before.st_ino))
        return reader.returncode, output, after.st_mtime_ns == before.st_mtime_ns

    def test_private_cache_keeps_the_mapped_artifact(self):
        self.assertEqual(self.rebuild_under_reader(self.tools()), (0, "Solidity.Leaf\n", True))
        ratchet.CACHE.publish()
        self.assertEqual(len(ratchet.read_input_map(self.cache / "inputs/fixture.jsonl")), 4)

    def test_former_linked_cache_kills_the_reader(self):
        linked = Path(self.temp.name) / "linked"
        linked.mkdir()
        (linked / "artifacts").symlink_to(self.cache / "artifacts")
        tools = self.tools()
        self.end_run()
        tools.lake_vars = {"LAKE_CACHE_DIR": str(linked)}
        self.assertEqual(self.rebuild_under_reader(tools), (-signal.SIGBUS, "", False))

    def test_second_run_builds_nothing(self):
        self.assertEqual(self.artifacts(self.tools()), self.old)
        self.assertEqual(self.builds(), [])

    def test_setup_fingerprint_is_the_same_in_every_run(self):
        prints = set()
        for _ in range(2):
            path, = self.tools().lake_query(["+Solidity.Leaf:olean"])
            self.assertTrue(path.startswith(str(ratchet.CACHE.dir)))
            setup = ratchet.portable_setup({"name": "M", "importArts": {"Solidity.Leaf": [path]}})
            prints.add(json.dumps(setup))
        self.assertEqual(len(prints), 1)
        self.assertIn(f'"{self.cache / "artifacts"}/', prints.pop())


class IsolatedRunTests(unittest.TestCase):
    """main runs build, check and write with a private cache, or not at all."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.cache = Path(temp.name).resolve() / "cache"
        patch = mock.patch.dict(os.environ, {"LAKE_CACHE_DIR": str(self.cache)})
        patch.start()
        self.addCleanup(patch.stop)
        for name in ("HEARTBEATS_STORE", ratchet.isolate.SESSION):
            os.environ.pop(name, None)

    def run_main(self, status, action=lambda: None):
        seen = {}

        def run(*_):
            private = Path(os.environ["LAKE_CACHE_DIR"])
            seen.update(private=private, store=os.environ["HEARTBEATS_STORE"])
            (private / "artifacts/new.olean").write_text("new")
            action()
            return status
        with mock.patch.object(ratchet, "check", side_effect=run), mock.patch.object(ratchet, "ROOT", self.cache.parent):
            try:
                return ratchet.main(["check", "dir"]), seen
            finally:
                self.assertEqual(list((self.cache / "isolated").iterdir()), [])
                self.assertEqual(os.environ["LAKE_CACHE_DIR"], str(self.cache))
                self.assertIsNone(ratchet.CACHE)

    def test_success_publishes_and_keeps_the_heartbeat_store(self):
        status, seen = self.run_main(0)
        self.assertEqual(status, 0)
        self.assertEqual(seen["private"].parent, self.cache / "isolated")
        self.assertEqual(seen["store"], str(self.cache / "heartbeats"))
        self.assertEqual((self.cache / "artifacts/new.olean").read_text(), "new")

    def test_failure_and_exception_publish_nothing(self):
        self.assertEqual(self.run_main(1)[0], 1)
        with self.assertRaises(ZeroDivisionError):
            self.run_main(0, lambda: 1 // 0)
        self.assertFalse((self.cache / "artifacts/new.olean").exists())

    def test_without_a_private_cache_nothing_runs(self):
        with mock.patch.object(ratchet, "check") as check, mock.patch("sys.stderr") as stderr, \
             mock.patch.object(ratchet.isolate.tempfile, "mkdtemp", side_effect=OSError(28, "No space left on device")):
            self.assertEqual(ratchet.main(["check", "dir"]), 1)
        check.assert_not_called()
        self.assertIn("No space left on device", "".join(c.args[0] for c in stderr.write.call_args_list))


class UncachedImportTablesTests(ImportTablesTests):
    """The same with Lake's artifact cache off: the old build directory is what is stale."""

    CACHE = False


class ImportTablesFailureTests(ImportTablesTests):
    test_example_only_addition = test_example_only_deletion = test_unchanged_tree_rebuilds_nothing = None

    def test_targets_without_the_reader_ask_lake_nothing(self):
        with mock.patch.object(ratchet.Tools, "lake_query") as query:
            self.assertEqual(self.tools().current_tables(["Solidity.Leaf"]), {})
        query.assert_not_called()

    def test_tables_stale_after_a_rebuild_fail(self):
        with mock.patch.object(ratchet.Tools, "tables_match", return_value=False), \
             self.assertRaisesRegex(ValueError, "stale even after a rebuild"):
            self.tools().current_tables([self.GUARD])

    def test_failed_comparison_is_neither_stale_nor_current(self):
        Path(self.lean).write_text("#!/bin/sh\necho INTERNAL PANIC; exit 3\n")
        with self.assertRaisesRegex(ValueError, "cannot compare(?s:.*)exit status 3\nINTERNAL PANIC"):
            self.tools().current_tables([self.GUARD])

    def test_reader_defines_the_command_and_the_message(self):
        text = (Path(__file__).resolve().parents[3] / ratchet.source(ratchet.TABLES)).read_text()
        self.assertIn(f'elab "{ratchet.TABLES_CHECK}" : command', text)
        self.assertIn(f'throwError "{ratchet.TABLES_STALE}', text)


@unittest.skipUnless(ratchet.shutil.which("lake"), "needs the Lean toolchain")
class LakeImportTablesTests(ImportTablesTests):
    """The same scenarios with the pinned Lake and Lean and a small reader."""

    LEAF = "def leaf := 0\n"
    READER = f"""import Solidity.Leaf
import Lean
open Lean Elab Command
def listing : IO String := do
  return (← IO.Process.output {{ cmd := "git", args := #["ls-files", "-co", "--exclude-standard"] }}).stdout
elab "#tables" : command => do
  elabCommand (← `(def $(mkIdent `tables) : String := $(quote (← listing))))
#tables
elab "{ratchet.TABLES_CHECK}" : command => do
  unless (← getConstInfoDefn `tables).value == mkStrLit (← listing) do throwError "{ratchet.TABLES_STALE}"
"""
    CHECK = f"{ratchet.TABLES_CHECK}\ndef guarded := tables\n"

    def toolchain(self, base):
        pinned = Path(__file__).resolve().parents[3] / "lean-toolchain"
        (self.root / "lean-toolchain").write_bytes(pinned.read_bytes())
        self.lean = ratchet.subprocess.check_output(["lake", "env", "printenv", "LEAN"], cwd=self.root, text=True).strip()
        return {}

    def builds(self):
        return []

    def expected_builds(self, *modules):
        return []  # Lake keeps no build log; the artifacts are compared instead

    def assert_current(self, new):
        # The importer elaborated, so its own TABLES_CHECK passed on the new tables.
        for name in ("New", "Old"):
            path = f"Solidity/Examples/{name}.lean"
            self.assertEqual(path.encode() in new[0], (self.root / path).exists())


class EnvironmentTests(unittest.TestCase):
    """A count is compared only with a baseline measured under the same environment (H10202)."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.dir = Path(self.temp.name)
        self.prefix = self.dir / "toolchain"
        (self.prefix / "bin").mkdir(parents=True)
        (self.prefix / "lib/lean").mkdir(parents=True)
        (self.prefix / "bin/lean").write_bytes(b"lean")
        (self.prefix / "lib/lean/libleanshared.so").write_bytes(b"shared")
        self.here = self.dir / "here"
        (self.here / "Solidity").mkdir(parents=True)
        for name, value in {"HERE": self.here, "ROOTS": ("Solidity",)}.items():
            patch = mock.patch.object(ratchet, name, value)
            patch.start()
            self.addCleanup(patch.stop)

    def env(self, variables=None):
        return ratchet.environment(self.prefix / "bin/lean", "g", ["-j1"], variables or {})

    def test_binaries_variables_and_options_are_recorded(self):
        env = self.env({"LEAN_PATH": "/x", "LEAN_NUM_THREADS": "1", "LEAN_EXTRA": "1", "HOME": "/root"})
        self.assertEqual(set(env["binaries"]), {"bin/lean", "lib/lean/libleanshared.so"})
        self.assertEqual(env["variables"], {"LEAN_EXTRA": "1"})
        self.assertEqual(env["options"], ["-j1"])
        same = ratchet.environment_fingerprint(self.env({"LEAN_PATH": "/y", "LEAN_NUM_THREADS": "4"}))
        self.assertEqual(same, ratchet.environment_fingerprint(self.env()))
        (self.prefix / "lib/lean/libleanshared.so").write_bytes(b"another build, same githash")
        other = self.env()
        self.assertNotEqual(ratchet.environment_fingerprint(other), same)
        self.assertEqual(ratchet.environment_difference(env, other)[0].split(":")[0],
                         "binaries.lib/lean/libleanshared.so")

    def test_lean_budget_base_leaves_the_environment_unchanged(self):
        # H11417: the lean-budget checker's base commit, which neither Lean nor
        # its loader reads, must not turn equal counts into a MISMATCH.
        unset = self.env()
        for value in ("6d74a13493fb", ""):
            with self.subTest(value=value):
                given = self.env({"LEAN_BUDGET_BASE": value})
                self.assertNotIn("LEAN_BUDGET_BASE", given["variables"])
                self.assertEqual(ratchet.environment_fingerprint(given), ratchet.environment_fingerprint(unset))
                self.assertEqual(ratchet.environment_difference(unset, given), [])
        # Other LEAN_* variables are still recorded.
        self.assertNotEqual(ratchet.environment_fingerprint(self.env({"LEAN_EXTRA": "1"})),
                            ratchet.environment_fingerprint(unset))

    def test_relative_observer_store_anchored_at_replay_root(self):
        (self.here / "HeartbeatLinter.lean").write_text("fixture")
        key = hashlib.sha256(b"fixtureg").hexdigest()[:16]
        plugin = self.dir / "relative" / key / "HeartbeatLinter.so"
        plugin.parent.mkdir(parents=True)
        plugin.write_bytes(b"observer")
        (self.dir / "lakefile.toml").write_bytes((ratchet.ROOT / "lakefile.toml").read_bytes())
        env = {"LEAN": str(self.prefix / "bin/lean"), "LEAN_GITHASH": "g"}
        with mock.patch.object(ratchet, "ROOT", self.dir), \
             mock.patch.dict(os.environ, {"HEARTBEATS_STORE": "relative"}, clear=True), \
             mock.patch.object(ratchet, "lake_env", return_value=env), \
             mock.patch.object(ratchet.Tools, "native_dependencies", return_value=[]):
            tools = ratchet.Tools()
            tools.prepare_environment(self.dir)
            self.assertEqual(tools.plugin, plugin)
            self.assertIn(f"--plugin={plugin}", tools.args)
            self.assertEqual(tools.environment["runtime"]["observer"], ratchet.file_sha256(plugin))

    def test_prepare_environment_for_renamed_lean_executable(self):
        lean = self.prefix / "bin/lean"
        real = lean.rename(self.prefix / "bin/lean-real")
        lean.symlink_to(real.name)
        (self.here / "HeartbeatLinter.lean").write_text("fixture")
        key = hashlib.sha256(b"fixtureg").hexdigest()[:16]
        (self.dir / key).mkdir()
        (self.dir / key / "HeartbeatLinter.so").touch()
        with mock.patch.dict(os.environ, {"HEARTBEATS_STORE": str(self.dir)}, clear=True), \
             mock.patch.object(ratchet, "lake_env", return_value={"LEAN": str(lean), "LEAN_GITHASH": "g"}), \
             mock.patch.object(ratchet.Tools, "native_dependencies", return_value=[]):
            tools = ratchet.Tools()
            tools.prepare_environment(self.dir)
        self.assertEqual(tools.lean, str(real))
        self.assertEqual(tools.environment["binaries"]["bin/lean"], ratchet.file_sha256(real))

    def test_child_uses_fingerprinted_inheritance_and_lake_overrides(self):
        inherited = {"SOLKEY_U01_TELEMETRY": "enabled", "LD_PRELOAD": "/fixture.so", "LEAN_EXTRA": "caller",
                     "LEAN_NUM_THREADS": "1", "HEARTBEATS_STORE": str(self.dir)}
        overrides = {"LEAN": str(self.prefix / "bin/lean"), "LEAN_EXTRA": "lake",
                     "LEAN_GITHASH": "g", "LEAN_PATH": "/stale"}
        observer = b"fixture"
        key = hashlib.sha256(observer + b"g").hexdigest()[:16]
        (self.here / "HeartbeatLinter.lean").write_bytes(observer)
        (self.dir / key).mkdir()
        (self.dir / key / "HeartbeatLinter.so").touch()
        ratchet.write_inputs(self.dir / "M.inputs.json", {"imports": {}})
        with mock.patch.dict(os.environ, inherited, clear=True), \
             mock.patch.object(ratchet, "lake_env", return_value=overrides), \
             mock.patch.object(ratchet.Tools, "verify_files"), \
             mock.patch.object(ratchet, "measurement_setup", return_value={}), \
             mock.patch.object(ratchet.subprocess, "run", return_value=mock.Mock(returncode=0)) as run:
            tools = ratchet.Tools()
            tools.resolutions = {}
            with mock.patch.object(tools, "native_dependencies", return_value=[]):
                tools.compiler_inputs(ratchet.replay_command(tools, "M", self.dir)[1])
            os.environ["LD_PRELOAD"] = "/later.so"
            ratchet.measure(tools, "M", self.dir, {"imports": {}, "setup": ratchet.fingerprint({}), **command_inputs(tools, "M")})
        child = run.call_args.kwargs["env"]
        self.assertEqual(tools.environment["variables"], {"LD_PRELOAD": "/fixture.so", "LEAN_EXTRA": "lake"})
        for name, value in tools.environment["variables"].items():
            self.assertEqual(child[name], value)
        self.assertNotIn("SOLKEY_U01_TELEMETRY", child)
        self.assertEqual(child["LEAN_NUM_THREADS"], "1")
        self.assertEqual(child["LEAN_PATH"], str(self.prefix / "lib/lean"))
        self.assertEqual(child["HEARTBEATS_DIR"], str(self.dir))

    def test_environment_is_part_of_the_record_inputs(self):
        tools = object.__new__(ratchet.Tools)
        tools.env, tools.graph, tools.others = {"LEAN_GITHASH": "g"}, {}, None
        tools.options, tools.store = ["-j1"], self.dir
        (self.here / "A.lean").write_text("def x := 1")
        tools.stamps, tools.links, tools.link_paths = {}, {}, set()
        tools.native_dependencies = lambda binary, env, prior=(): []
        tools.lean = str(self.prefix / "bin/lean")
        tools.plugin = self.prefix / "lib/lean/libleanshared.so"
        tools.args, tools.weak = ["-j1"], []
        tools.paths = {}
        tools.setups = {"A": {"name": "A", "importArts": {}, "isModule": False, "options": {}, "plugins": [], "dynlibs": []}}
        tools.oleans = lambda modules: {m: "1" for m in modules}
        with mock.patch.object(ratchet, "ROOT", self.here), \
             mock.patch.object(ratchet, "source_dirs", return_value=[self.here]):
            tools.startup = ratchet.compiler_stamps(tools.lean)
            first = tools.kept(["A"])["A"]
            tools.env["LEAN_EXTRA"] = "1"
            self.assertNotEqual(first, tools.kept(["A"])["A"])

    def baseline(self, text):
        (self.here / "Solidity/Solidity.Tools.tsv").write_text(ratchet.HEADER + text)

    def run_check(self, units, fp):
        records = self.dir / "run/records"
        records.mkdir(parents=True, exist_ok=True)
        (self.dir / "run/targets").write_text("Solidity.Tools.M\n")
        ratchet.write_environment(self.dir / "run", dict(self.env(), variables={"LEAN_EXTRA": fp}))
        rows = ratchet.Measurements({"Solidity.Tools.M": [(1, 1, units * 1000, "definition x")]},
                                    ratchet.read_environment(self.dir / "run"))
        out = []
        with mock.patch.object(ratchet, "collect", return_value=rows), \
             mock.patch.object(ratchet, "git", return_value="base\n"), \
             mock.patch.object(ratchet, "added_lines", return_value=None), \
             mock.patch("builtins.print", side_effect=lambda *a, **k: out.append(" ".join(map(str, a)))):
            status = ratchet.check(self.dir / "run")
        return status, "\n".join(out), ratchet.read_environment(self.dir / "run")

    def test_metadata_replacement_after_collection_cannot_relabel_rows(self):
        run = self.dir / "run"
        (run / "records").mkdir(parents=True)
        module = "Solidity.Tools.M"
        (run / "targets").write_text(module + "\n")
        original, replacement = self.env(), self.env({"LEAN_EXTRA": "other"})
        a, b = map(ratchet.environment_fingerprint, (original, replacement))
        self.baseline(f"{ratchet.ENVIRONMENT}{b} {json.dumps(replacement)}\nM\t7\t{b}\n")

        def swapped(*args, **kwargs):
            ratchet.write_environment(run, replacement)
            ratchet.write_inputs(run / f"records/{module}.inputs.json", {"environment": b})
            return ratchet.Measurements({module: [(1, 1, 7000, "eoi")]}, (a, original))

        with mock.patch.object(ratchet, "collect", side_effect=swapped), \
             mock.patch.object(ratchet, "git", return_value="base"), \
             mock.patch.object(ratchet, "library_modules", return_value={"Solidity": [module]}):
            self.assertEqual(ratchet.check(run), 1)
            self.assertEqual(ratchet.write(run), 0)
        measured = {}
        ratchet.read_baselines(measured)
        self.assertEqual(measured[module], (a, original))

    def test_mismatch_is_reported_instead_of_a_delta_and_fails(self):
        run_fp = ratchet.environment_fingerprint(dict(self.env(), variables={"LEAN_EXTRA": "runner"}))
        base_env = dict(self.env(), variables={"LEAN_EXTRA": "container"})
        base_fp = ratchet.environment_fingerprint(base_env)
        self.baseline(f"{ratchet.ENVIRONMENT}{base_fp} {json.dumps(base_env)}\nM\t8201\t{base_fp}\n")
        status, out, (fp, _) = self.run_check(8366, "runner")
        self.assertEqual((status, fp), (1, run_fp))
        self.assertIn(f"MISMATCH Solidity.Tools.M: 8366 measured under environment {run_fp}, baseline 8201 "
                      f"under {base_fp}; not compared (variables.LEAN_EXTRA: 'container' -> 'runner')", out)
        self.assertNotIn("FAIL", out)
        self.assertIn("1 measured under another environment", out)

    def test_same_environment_compares_the_delta(self):
        env = dict(self.env(), variables={"LEAN_EXTRA": "same"})
        fp = ratchet.environment_fingerprint(env)
        self.baseline(f"{ratchet.ENVIRONMENT}{fp} {json.dumps(env)}\nM\t8201\t{fp}\n")
        self.assertEqual(self.run_check(8201, "same")[0], 0)
        status, out, _ = self.run_check(8366, "same")
        self.assertEqual(status, 1)
        self.assertIn("FAIL Solidity.Tools.M: 8366 > 8201", out)

    def test_module_that_grows_with_goals_is_reported_not_failed(self):
        self.baseline("M\t8201\n")
        with mock.patch.object(ratchet, "GROWS_WITH_GOALS", frozenset({"Solidity.Tools.M"})):
            status, out, _ = self.run_check(8366, "any")
        self.assertEqual(status, 0)
        self.assertIn("grows-with-goals Solidity.Tools.M: 8366 (baseline 8201); not ratcheted", out)
        self.assertNotIn("FAIL", out)

    def test_submodule_of_a_module_that_grows_with_goals_is_not_failed(self):
        self.baseline("M\t8201\n")
        with mock.patch.object(ratchet, "GROWS_WITH_GOALS", frozenset({"Solidity.Tools"})):
            status, out, _ = self.run_check(8366, "any")
        self.assertEqual(status, 0)
        self.assertIn("grows-with-goals Solidity.Tools.M", out)

    def test_module_sharing_only_a_name_prefix_is_still_ratcheted(self):
        self.baseline("M\t8201\n")
        with mock.patch.object(ratchet, "GROWS_WITH_GOALS", frozenset({"Solidity.Tools.MM", "Solidity.Tool"})):
            status, out, _ = self.run_check(8366, "any")
        self.assertEqual(status, 1)
        self.assertIn("FAIL Solidity.Tools.M: 8366 > 8201", out)

    def test_baseline_without_environment_is_compared_and_counted(self):
        self.baseline("M\t8201\n")
        status, out, _ = self.run_check(8366, "any")
        self.assertEqual(status, 1)
        self.assertIn("FAIL Solidity.Tools.M: 8366 > 8201", out)
        self.assertIn("1 baseline(s) without one", out)

    def test_write_rejects_foreign_record_environment(self):
        run = self.dir / "mixed"
        (run / "records").mkdir(parents=True)
        ratchet.write_environment(run, self.env())
        (run / "records/M.tsv").write_text("1\t1\t10\tdefinition x\n")
        ratchet.write_inputs(run / "records/M.inputs.json", {"route": ratchet.ROUTE, "environment": "other"})
        with mock.patch.object(ratchet, "library_modules", return_value={"Solidity": ["M"]}):
            with self.assertRaisesRegex(ValueError, "another run environment"):
                ratchet.write(run)

    def test_check_requires_targets_for_existing_run(self):
        run = self.dir / "missing-targets"
        for _ in range(2):
            self.assertEqual(ratchet.check(run), 0)
            self.assertFalse(run.exists())
        (run / "records").mkdir(parents=True)
        (run / "records/M.tsv").write_text("1\t1\t1000\teoi\n")
        self.assertEqual(ratchet.check(run), 1)
        (run / "targets").write_text("")
        self.assertEqual(ratchet.check(run), 1)

    def test_filtered_refresh_moves_root_and_terminates_old_row(self):
        self.baseline("Old\t9")
        previous = self.here / "SolidityControls/Solidity.Tools.tsv"
        previous.parent.mkdir()
        previous.write_text(ratchet.HEADER + "Keep\t8\nZ\t1\n")
        module = "Solidity.Tools.Z"
        env = self.env()
        fp = ratchet.environment_fingerprint(env)
        libraries = {"Solidity": [module], "SolidityControls": []}
        with mock.patch.object(ratchet, "ROOTS", tuple(libraries)):
            ratchet.write_baselines(libraries, [module], {module: 10}, {module: (fp, env)}, full=False)
            self.assertEqual(previous.read_text(), ratchet.HEADER + "Keep\t8\n")
            self.assertEqual(ratchet.read_baselines(), {"Solidity.Tools.Keep": 8, "Solidity.Tools.Old": 9, module: 10})

    def test_landing_tsv_selection_is_all_or_nothing(self):
        self.baseline("M\t7\nOld\t9\n")
        unrelated = self.here / "Solidity/Retired.tsv"
        unrelated.write_text("# unrelated area\n")
        run = self.dir / "landing"
        records = run / "records"
        records.mkdir(parents=True)
        modules = ["Solidity.Tools.M", "Solidity.Tools.N"]
        for module in modules:
            (records / f"{module}.tsv").write_text("1\t1\t1000\teoi\n")
        original = {p: p.read_bytes() for p in records.iterdir()}
        env = self.env()
        tools = mock.Mock(lean="/bin/lean", env={}, environment=env)
        tools.inputs.return_value = {m: {"route": ratchet.ROUTE, "environment": ratchet.environment_fingerprint(env)}
                                     for m in modules}
        def kept(names, dest, *, snapshot):
            self.assertEqual(names, modules)
            for name in names:
                ratchet.write_inputs(dest / f"{name}.inputs.json", {
                    "route": ratchet.ROUTE, "environment": ratchet.environment_fingerprint(env)})
            return {name: self.dir / f"{name}.tsv" for name in names}
        tools.kept.side_effect = kept
        def replay(_tools, name, dest, inputs):
            if incomplete and name == modules[-1]:
                return False
            (dest / f"{name}.tsv").write_text("1\t1\t8000\teoi\n")
            return True
        libraries = {"Solidity": modules}  # Old is outside the selection and no longer registered.
        with mock.patch.object(ratchet, "library_modules", return_value=libraries), \
             mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "source", return_value=__file__), \
             mock.patch.object(ratchet, "measure", side_effect=replay):
            incomplete = True
            baseline = {p: p.read_bytes() for p in self.here.rglob("*.tsv")}
            with self.assertRaisesRegex(ValueError, "pinned measurement failed"):
                ratchet.write(run)
            self.assertEqual(baseline, {p: p.read_bytes() for p in self.here.rglob("*.tsv")})
            incomplete = False
            ratchet.write(run)
            self.assertEqual(ratchet.read_baselines(), {
                modules[0]: 8, modules[1]: 8, "Solidity.Tools.Old": 9})
            self.assertEqual(unrelated.read_bytes(), baseline[unrelated])
            self.assertEqual(original, {p: p.read_bytes() for p in run.rglob("*") if p.is_file()})

    def test_refresh_remeasures_relocated_gate_without_overwriting_it(self):
        self.baseline("M\t7\n")
        run = self.dir / "gate"
        records = run / "records"
        records.mkdir(parents=True)
        module = "Solidity.Tools.M"
        (run / "targets").write_text(module)
        old = records / f"{module}.tsv"
        old.write_text("1\t1\t7000\teoi\n")
        env = self.env()
        ratchet.write_environment(run, env)
        fp = ratchet.environment_fingerprint(env)
        inputs = {"route": ratchet.ROUTE, "environment": fp, "argv": ["/gate/M.lean"]}
        ratchet.write_inputs(old.with_suffix(".inputs.json"), inputs)
        ratchet.seal(old, ratchet.fingerprint(inputs))
        local = dict(inputs, argv=["/merged/M.lean"])
        tools = mock.Mock(lean="/bin/lean", env={}, environment=env)
        tools.inputs.return_value = {module: local}
        def kept(modules, dest, *, snapshot):
            ratchet.write_inputs(dest / f"{module}.inputs.json", local)
            return {module: self.dir / "empty.tsv"}
        tools.kept.side_effect = kept
        def replay(_tools, name, dest, inputs):
            (dest / f"{name}.tsv").write_text("1\t1\t8000\teoi\n")
            return True
        with mock.patch.object(ratchet, "library_modules", return_value={"Solidity": [module]}), \
             mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "source", return_value=__file__), \
             mock.patch.object(ratchet, "measure", side_effect=replay) as measure:
            ratchet.write(run)
            measure.assert_called_once()
            self.assertEqual(ratchet.read_baselines()[module], 8)
            self.assertEqual(old.read_text(), "1\t1\t7000\teoi\n")
            old.unlink()
            tools.kept.side_effect = None
            tools.kept.return_value = {}
            with self.assertRaisesRegex(ValueError, "unresolved measurement"):
                ratchet.write(run)

    def test_refresh_migrates_unsealed_and_damaged_records_without_consuming_them(self):
        self.baseline("M\t7\n")
        module = "Solidity.Tools.M"
        run = self.dir / "gate"
        records = run / "records"
        records.mkdir(parents=True)
        old = records / f"{module}.tsv"
        old.write_text("1\t1\t999000\teoi\n")
        (run / "targets").write_text(module + "\nRemoved.Module\n")
        env = self.env()
        fp = ratchet.environment_fingerprint(env)
        ratchet.write_environment(run, env)
        current = {"route": ratchet.ROUTE, "environment": fp}
        tools = mock.Mock(lean="/bin/lean", env={}, environment=env)
        tools.inputs.return_value = {module: current}
        def candidates(modules, where, *, snapshot):
            self.assertEqual(modules, [module])
            ratchet.write_inputs(where / f"{module}.inputs.json", current)
            return {module: self.dir / "store.tsv"}
        def replay(_tools, name, where, inputs):
            (where / f"{name}.tsv").write_text("1\t1\t8000\teoi\n")
            return True
        tools.kept.side_effect = candidates
        with mock.patch.object(ratchet, "library_modules", return_value={"Solidity": [module]}), \
             mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "measure", side_effect=replay), \
             mock.patch.object(ratchet, "source", return_value=__file__):
            for manifest in ({"environment": fp}, current):
                ratchet.write_inputs(old.with_suffix(".inputs.json"), manifest)
                self.assertEqual(ratchet.write(run), 0)
                self.assertEqual(ratchet.read_baselines()[module], 8)
                self.assertIn("999000", old.read_text())

    def test_refresh_without_run_environment_requests_replay(self):
        run = self.dir / "partial"
        module = "Solidity.Tools.M"
        run.mkdir()
        (run / "targets").write_text(module)
        self.assertEqual(ratchet.collect(run, [module], fresh_only=True), {})
        self.assertFalse((run / "records").exists())
        records = run / "records"
        records.mkdir()
        old = records / f"{module}.tsv"
        old.write_text("1\t1\t7000\teoi\n")
        manifest = {"route": ratchet.ROUTE, "environment": "unavailable"}
        ratchet.write_inputs(old.with_suffix(".inputs.json"), manifest)
        ratchet.seal(old, ratchet.fingerprint(manifest))
        with self.assertRaisesRegex(ratchet.ReplayChanged, "missing refresh environment"):
            ratchet.collect(run, [module], fresh_only=True)
        with self.assertRaisesRegex(ValueError, "another run environment"):
            ratchet.collect(run, [module])

    def test_full_refresh_refuses_partial_measurements_before_writing(self):
        self.baseline("M\t7\n")
        with mock.patch.object(ratchet, "library_modules", return_value={"Solidity": ["Solidity.Tools.M"]}), \
             mock.patch.object(ratchet, "collect", return_value=ratchet.Measurements({}, (None, None))):
            with self.assertRaisesRegex(ValueError, "incomplete refresh"):
                ratchet.write(None)
        self.assertEqual(ratchet.read_baselines(), {"Solidity.Tools.M": 7})

    def test_write_records_the_environment_and_keeps_other_rows(self):
        self.baseline("M\t8201\nOld\t7\n")
        run = self.dir / "run"
        (run / "records").mkdir(parents=True)
        ratchet.write_inputs(run / "records/Solidity.Tools.M.inputs.json", {"route": ratchet.ROUTE, "environment": ratchet.environment_fingerprint(self.env())})
        (run / "records/Solidity.Tools.M.tsv").write_text("1\t1\t8201109\tdefinition x\n2\t2\t1\teoi\n")
        env = self.env()
        ratchet.write_environment(run, env)
        fp = ratchet.environment_fingerprint(env)
        libraries = {"Solidity": ["Solidity.Tools.M", "Solidity.Tools.Old"]}
        ratchet.seal(run / "records/Solidity.Tools.M.tsv", ratchet.fingerprint({"route": ratchet.ROUTE, "environment": fp}))
        tools = mock.Mock(lean="/bin/lean", env={})
        tools.inputs.return_value = {"Solidity.Tools.M": {"route": ratchet.ROUTE, "environment": fp}}
        with mock.patch.object(ratchet, "library_modules", return_value=libraries), \
             mock.patch.object(ratchet, "Tools", return_value=tools), \
             mock.patch.object(ratchet, "ROOT", self.here):
            ratchet.write(run)
        text = (self.here / "Solidity/Solidity.Tools.tsv").read_text()
        self.assertEqual(text, ratchet.HEADER + f"{ratchet.ENVIRONMENT}{fp} {json.dumps(env, sort_keys=True)}\n"
                         f"M\t8201\t{fp}\nOld\t7\n")
        measured = {}
        self.assertEqual(ratchet.read_baselines(measured), {"Solidity.Tools.M": 8201, "Solidity.Tools.Old": 7})
        self.assertEqual(measured, {"Solidity.Tools.M": (fp, env)})


COLLECT_SPEC = importlib.util.spec_from_file_location(
    "collect_ratchet", Path(__file__).resolve().parent.parent / "collect.d" / "ratchet.py")
collect_ratchet = importlib.util.module_from_spec(COLLECT_SPEC)
COLLECT_SPEC.loader.exec_module(collect_ratchet)


class CollectEnvironmentTests(unittest.TestCase):
    """collect.d/ratchet.py: a baseline module names its environment; another one is a mismatch."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.dir = Path(self.temp.name)
        self.base = self.dir / "base.json"

    def run_ratchet(self, mode, heartbeats, env=None):
        run = self.dir / "run.jsonl"
        run.write_text(json.dumps({"module": "M", "heartbeats": heartbeats, "errors": 0, "commands": [
            {"name": "x", "kind": "theorem", "line": 1, "heartbeats": heartbeats}]}) + "\n")
        argv = ["ratchet.py", mode, str(self.base), str(run)]
        found = None
        if env is not None:
            argv += ["--lean", "lean"]
            found = (ratchet.environment_fingerprint(env), env, ratchet.environment_difference)
        out = []
        with mock.patch.object(sys, "argv", argv), \
             mock.patch.object(collect_ratchet, "environment", return_value=found), \
             mock.patch("builtins.print", side_effect=lambda *a, **k: out.append(" ".join(map(str, a)))):
            return collect_ratchet.main(), "\n".join(out)

    def test_mismatch_instead_of_delta(self):
        host = {"toolchain": "g", "binaries": {"bin/lean": "a"}}
        runner = {"toolchain": "g", "binaries": {"bin/lean": "b"}}
        self.assertEqual(self.run_ratchet("write", 8201.109, host)[0], 0)
        written = json.loads(self.base.read_text())
        fp = ratchet.environment_fingerprint(host)
        self.assertEqual((written["modules"]["M"]["environment"], written["environments"]), (fp, {fp: host}))
        self.assertEqual(self.run_ratchet("check", 8201.109, host)[0], 0)
        status, out = self.run_ratchet("check", 8366.0, host)
        self.assertEqual(status, 1)
        self.assertIn("FAIL M:", out)
        status, out = self.run_ratchet("check", 8366.0, runner)
        self.assertEqual(status, 1)
        self.assertIn("MISMATCH M: 8366.000 measured under environment", out)
        self.assertIn("binaries.bin/lean: 'a' -> 'b'", out)
        self.assertNotIn("FAIL", out)
        self.assertEqual(self.run_ratchet("check", 8201.109)[0], 1)  # no environment given: not compared

    def test_baseline_without_environment_is_compared(self):
        self.assertEqual(self.run_ratchet("write", 8201.109)[0], 0)
        self.assertNotIn("environments", json.loads(self.base.read_text()))
        self.assertEqual(self.run_ratchet("check", 8201.109, {"toolchain": "g"})[0], 0)
        status, out = self.run_ratchet("check", 8366.0, {"toolchain": "g"})
        self.assertEqual(status, 1)
        self.assertIn("FAIL M:", out)


def observer_controls(directory):
    """Explicit real-compiler controls; never part of the default fast suite.

    Usage: python3 -B ratchet.test.py --observer-controls NEW_EVIDENCE_DIRECTORY
    Fresh plugin compilation and all observer invocations share a 300s deadline.
    Output/logs remain in the caller's new evidence directory, outside the code tree.
    """
    directory = Path(directory).resolve()
    if directory == ratchet.ROOT or ratchet.ROOT in directory.parents:
        raise ValueError("observer evidence must be outside the code checkout")
    directory.mkdir(parents=True, exist_ok=False)
    env = {"PATH": os.environ["PATH"], "LANG": "C.UTF-8",
           "LEAN_NUM_THREADS": "1", "LAKE_ARTIFACT_CACHE": "false"}
    started = time.monotonic()
    deadline = started + 300
    tool_dir = directory / "tooling"
    tool_dir.mkdir()
    tools = ratchet.protected_tools(tool_dir, env, deadline)
    nonce = "ab" * 32
    source = directory / "Utf8.lean"
    source.write_text("import Lean\ndef α : Nat := 1 def β : Nat := 2\n"
                      "set_option pp.universes true in\ndef γ : Nat := 3\n"
                      "set_option pp.universes true\ndef δ : Nat := 4\n")
    records = {}
    for mode in ("boundaries", "counts"):
        output = directory / mode
        output.mkdir()
        runenv = dict(env, HEARTBEATS_DIR=str(output))
        if mode == "boundaries":
            runenv["HEARTBEATS_BOUNDARY_NONCE"] = nonce
        ratchet.protected_run([tools.lean, "--root=" + str(directory), str(source), *tools.args],
                              directory, runenv, deadline, directory / (mode + ".log"))
        suffix = ".boundaries.json" if mode == "boundaries" else ".tsv"
        records[mode] = output / ("Utf8" + suffix)
        if not records[mode].is_file():
            raise AssertionError("missing real observer output: " + mode)
        # The counted invocation must not run the boundary observer, or vice versa.
        other = ".tsv" if mode == "boundaries" else ".boundaries.json"
        if (output / ("Utf8" + other)).exists():
            raise AssertionError("observer modes were not mutually exclusive")
    boundary = json.loads(records["boundaries"].read_text())
    counts = ratchet.read_record(records["counts"])
    rows = boundary["rows"]
    if boundary["nonce"] != nonce or boundary["module"] != "Utf8" or counts is None:
        raise AssertionError("invalid observer provenance/completion")
    if len(rows) != 6 or len(counts) != len(rows):
        raise AssertionError("expected five commands and explicit EOF")
    data = source.read_bytes()
    for row, count in zip(rows, counts):
        if (row["first"], row["last"], row["label"]) != (count[0], count[1], count[3]):
            raise AssertionError("boundary/count correspondence differs")
        ratchet.protected_identity(row["label"], data, row["start"], row["end"], row["terminal"])
    if rows[0]["first"] != rows[1]["first"] or rows[0]["end"] > rows[1]["start"]:
        raise AssertionError("same-line commands were not separately ranged")
    if "α" not in data[rows[0]["start"]:rows[0]["end"]].decode():
        raise AssertionError("UTF-8 command range lost original token")
    if b"set_option pp.universes true in" not in data[rows[2]["start"]:rows[2]["end"]]:
        raise AssertionError("scoped option wrapper was lost from command range")
    if rows[0]["effective_options"] != rows[2]["effective_options"]:
        raise AssertionError("scoped option did not restore outer linter-time options")
    if rows[0]["effective_options"] == rows[4]["effective_options"]:
        raise AssertionError("persistent option change was not observed")
    if not rows[-1]["terminal"] or not (rows[-1]["start"] == rows[-1]["end"] == len(data)):
        raise AssertionError("invalid explicit EOF sentinel")
    premature = directory / "Premature.lean"
    premature.write_text("import Lean\ndef a := 1\n#exit\n")
    output = directory / "premature"
    output.mkdir()
    try:
        ratchet.protected_run([tools.lean, "--root=" + str(directory), str(premature), *tools.args],
                              directory, dict(env, HEARTBEATS_DIR=str(output),
                                              HEARTBEATS_BOUNDARY_NONCE=nonce),
                              deadline, directory / "premature.log")
    except ratchet.ProtectedError:
        if "premature terminal command" not in (directory / "premature.log").read_text():
            raise AssertionError("premature control failed for an unrelated reason")
    else:
        raise AssertionError("premature #exit was accepted")
    if (output / "Premature.boundaries.json").exists():
        raise AssertionError("premature #exit emitted complete evidence")
    print(json.dumps({"observer_controls": "pass", "seconds": time.monotonic() - started,
                      "evidence": str(directory)}))


def cold_controls(directory):
    """Explicit synthetic cold-pipeline control; not historical initialization."""
    import resource
    directory = Path(directory).resolve()
    if directory == ratchet.ROOT or ratchet.ROOT in directory.parents:
        raise ValueError("cold evidence must be outside the code checkout")
    directory.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix="synthetic-project-", dir=directory) as tmp:
        root = Path(tmp)
        dependency = Path("Solidity/ProtectedFixtureDependency.lean")
        (root / dependency).parent.mkdir(parents=True, exist_ok=True)
        (root / dependency).write_text("import Lean\ndef fixtureDependency : Nat := 7\n")
        files, modules = [dependency], {}
        for module, limit in ratchet.PROTECTED_LIMITS.items():
            old, added = ratchet.PROTECTED_COUNTS[module]
            data, ids = b"import Solidity.ProtectedFixtureDependency\n", []
            for i in range(old + added - 1):
                start = len(data)
                data += f"def item_{i} : Nat := {i}".encode()
                end = len(data)
                data += b"\n"
                ids.append(ratchet.protected_identity(f"definition item_{i}", data, start, end))
            ids.append(ratchet.protected_identity("eoi", data, len(data), len(data), True))
            rel = Path(ratchet.source(module))
            files.append(rel)
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            (root / rel).write_bytes(data)
            protected = ids[:old - 1] + ids[-1:]
            modules[module] = {"limit": limit,
                               "protected": [{"historical": x, "accepted": x} for x in protected],
                               "additions": ids[old - 1:-1], "inventory": ids}
        config = ('name = "protected-fixture"\nenableArtifactCache = true\n'
                  '[[lean_lib]]\nname = "Solidity"\nweakLeanArgs = ["--tstack=131072"]\n')
        for name, data in {"lakefile.toml": config,
                           "lean-toolchain": (ratchet.ROOT / "lean-toolchain").read_text()}.items():
            (root / name).write_text(data)
            files.append(Path(name))
        payload = {"schema": 1, "historical_commit": ratchet.HISTORICAL_COMMIT,
                   "accepted_commit": ratchet.ACCEPTED_COMMIT, "modules": modules}
        raw = json.dumps(payload, sort_keys=True).encode()
        manifest = ratchet.protected_decode(raw, hashlib.sha256(raw).hexdigest())
        with mock.patch.object(ratchet, "ROOT", root), \
                mock.patch.object(ratchet, "protected_snapshot_files", return_value=files):
            receipt = ratchet.protected_measure(directory, manifest)
        if receipt["complete"] is not True or set(receipt["results"]) != set(modules):
            raise AssertionError("cold paired pipeline did not complete both modules")
        success_seconds = receipt["provenance"]["seconds"]
        real_run, real_copy = ratchet.protected_run, ratchet.shutil.copyfile
        rejected = []
        for mutation in ("import", "options", "artifact", "copy"):
            evidence = directory / ("reject-" + mutation)
            mutated = False

            def run_with_mutation(command, cwd, env, deadline, log):
                nonlocal mutated
                real_run(command, cwd, env, deadline, log)
                if not mutated and "HEARTBEATS_BOUNDARY_NONCE" in env:
                    mutated = True
                    if mutation == "import":
                        target = Path(cwd) / dependency
                        target.write_text(target.read_text() + "def changedDependency : Nat := 8\n")
                    elif mutation == "options":
                        target = Path(cwd) / "lakefile.toml"
                        target.write_text(target.read_text().replace("--tstack=131072", "--tstack=131073"))
                    elif mutation == "artifact":
                        (Path(cwd) / ".lake/build/unexpected-artifact").write_text("new artifact\n")

            def copy_with_mutation(src, dst, *args, **kwargs):
                nonlocal mutated
                if mutation == "copy" and not mutated and Path(src) == root / dependency:
                    mutated = True
                    original = Path(src).read_bytes()
                    try:
                        Path(src).write_bytes(original + b"-- transient copy mutation\n")
                        return real_copy(src, dst, *args, **kwargs)
                    finally:
                        Path(src).write_bytes(original)
                return real_copy(src, dst, *args, **kwargs)

            with mock.patch.object(ratchet, "ROOT", root), \
                    mock.patch.object(ratchet, "protected_snapshot_files", return_value=files), \
                    mock.patch.object(ratchet, "protected_run", side_effect=run_with_mutation), \
                    mock.patch.object(ratchet.shutil, "copyfile", side_effect=copy_with_mutation):
                try:
                    ratchet.protected_measure(evidence, manifest)
                except ratchet.ProtectedError as error:
                    expected = ("source/import mutation while copying snapshot" if mutation == "copy"
                                else "source/import/build mutation between paired runs")
                    if not mutated or expected not in str(error):
                        raise AssertionError(f"{mutation} failed for unrelated reason: {error}") from error
                else:
                    raise AssertionError(f"{mutation} mutation was accepted")
            if list(evidence.rglob("*-receipt.json")):
                raise AssertionError(f"{mutation} published a complete receipt")
            rejected.append(mutation)
        print(json.dumps({"cold_controls": "pass", "successful_run_seconds": success_seconds,
                          "rejected_mutations": rejected,
                          "maxrss_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                          "evidence": str(directory)}))


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--observer-controls":
        observer_controls(sys.argv[2])
    elif len(sys.argv) == 3 and sys.argv[1] == "--cold-controls":
        cold_controls(sys.argv[2])
    else:
        unittest.main()
