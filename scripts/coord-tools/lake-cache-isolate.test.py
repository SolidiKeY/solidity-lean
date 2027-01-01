#!/usr/bin/env python3
"""lake-cache-isolate.py on a stub Lake that saves artifacts as Lake 4.24 does: in place."""
import importlib.util
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("lake_cache_isolate", HERE / "lake-cache-isolate.py")
isolate = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(isolate)

# A module's output is the first line of its source: a changed second line gives a new input
# hash and the same artifact. With STUB_DIR set, a save stops half-way, with the file
# truncated, until the reader has looked or died. A source saying `fail` fails after its save.
LAKE = """#!{python}
import hashlib, json, os, pathlib, sys, time
cache, args = pathlib.Path(os.environ["LAKE_CACHE_DIR"]), sys.argv[2:]
stub = os.environ.get("STUB_DIR")
inputs = cache / "inputs/fixture.jsonl"
known = dict(map(json.loads, inputs.read_text().splitlines())) if inputs.exists() else {{}}
sha = lambda text: hashlib.sha256(text.encode()).hexdigest()[:16]
def save(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as out:
        if stub:
            pathlib.Path(stub, "truncated").touch()
            reader, end = pathlib.Path("/proc", os.environ["READER"], "stat"), time.time() + 10
            while not pathlib.Path(stub, "touched").exists() and ") Z" not in reader.read_text():
                assert time.time() < end
                time.sleep(.01)
        out.write(text)
status = 0
for module in [a.lstrip("+") for a in args if not a.startswith("--")]:
    source = pathlib.Path(module + ".lean").read_text()
    key, text = sha(source), source.splitlines()[0]
    trace = pathlib.Path(".lake/build/lib/lean", module + ".trace")
    names = known.get(key)
    if names and (cache / "artifacts" / (names["o"][0] + ".olean")).exists():
        print("fetched", module)
    elif "--no-build" in args:
        status = 3
        continue
    else:
        print("built", module)
        names = {{"o": [sha(text)]}}
        save(cache / "artifacts" / (sha(text) + ".olean"), text)
        if "fail" in source:
            status = 1
            continue
    if "sleep" in source and "--no-build" not in args:
        pathlib.Path(os.environ["SLEEPING"]).write_text(str(os.getpid()))
        time.sleep(60)
    known[key] = names
    trace.parent.mkdir(parents=True, exist_ok=True)
    trace.write_text(json.dumps({{"depHash": key, "outputs": names, "log": [str(cache / "artifacts/x")]}}))
inputs.parent.mkdir(parents=True, exist_ok=True)
inputs.write_text("".join(json.dumps(e) + "\\n" for e in known.items()))
sys.exit(status)
"""
# With a core limit of 1 the kernel skips a piped core dump, which can outlast the stub's wait.
READER = """
import mmap, pathlib, resource, sys, time
hard = resource.getrlimit(resource.RLIMIT_CORE)[1]
if hard != 0:
    resource.setrlimit(resource.RLIMIT_CORE, (1, hard))
with open(sys.argv[1], "rb") as f:
    data = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)
print("mapped", flush=True)
stub = pathlib.Path(sys.argv[2])
while not (stub / "truncated").exists():
    time.sleep(.01)
print(bytes(data).decode())
(stub / "touched").touch()
"""
# Runs a step in which one stage stops half-way: by a signal, or by a full disk (signal 0).
STOPPED = """
import errno, importlib.util, os, sys
helper, stage, signum, *argv = sys.argv[1:]
spec = importlib.util.spec_from_file_location("i", helper)
i = importlib.util.module_from_spec(spec); spec.loader.exec_module(i)
root, cache = os.getcwd(), os.environ["LAKE_CACHE_DIR"]
places = {"unshare": root + "/.lake/build/", "seed": cache + "/isolated/", "publish": cache + "/artifacts/"}
def stop():
    print("stopped", flush=True)
    if signum == "0":
        raise OSError(errno.ENOSPC, "No space left on device")
    os.kill(os.getpid(), int(signum))
def copy(src, dst, _):
    data = src.read()
    dst.write(data[:1]); dst.flush()
    if stage in places and dst.name.startswith(places[stage]):
        stop()
    dst.write(data[1:])
i.shutil.copyfileobj, i.FICLONE = copy, 0  # 0: no reflinks
canonical = i.PrivateCache.canonical
def forget(self, text):
    if stage == "forget":
        stop()
    return canonical(self, text)
i.PrivateCache.canonical = forget
sys.exit(i.main(argv))
"""


class Fixture(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name).resolve()
        self.root, self.cache = self.base / "root", self.base / "cache"
        (self.base / "bin").mkdir()
        self.root.mkdir()
        lake = self.base / "bin/lake"
        lake.write_text(LAKE.format(python=sys.executable))
        lake.chmod(0o755)
        (self.root / "lakefile.toml").write_text('name = "fixture"\n')
        self.env = {k: v for k, v in os.environ.items()
                    if k not in ("HEARTBEATS_STORE", "LAKE_CACHE_ISOLATE_STATS", isolate.SESSION)}
        self.env.update(PATH=f"{self.base / 'bin'}{os.pathsep}{os.environ['PATH']}",
                        LAKE_CACHE_DIR=str(self.cache), SLEEPING=str(self.base / "sleeping"))
        subprocess.check_call(["git", "init", "-q"], cwd=self.root)
        self.source("A", "a\n1")

    def source(self, name, text):
        (self.root / f"{name}.lean").write_text(text)

    def command(self, *command, options=(), kind="step"):
        return [sys.executable, "-B", str(HERE / "lake-cache-isolate.py"), kind, *options, "--", *command]

    def step(self, *command, options=(), kind="step", **env):
        return subprocess.run(self.command(*command, options=options, kind=kind), cwd=self.root,
                              env={**self.env, **env}, text=True, capture_output=True, timeout=60)

    def build(self, *modules, **env):
        done = self.step("lake", "build", *modules, **env)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assert_clean()
        return done.stdout.split()

    def assert_clean(self):
        self.assertEqual(list((self.cache / "isolated").glob("*")), [])
        for path in (self.root / ".lake").rglob("*"):
            self.assertFalse(path.is_symlink(), path)
            if path.is_file():
                self.assertNotIn("/isolated/", path.read_text())

    def artifacts(self):
        return {p.name: p for p in (self.cache / "artifacts").glob("*")}

    def stamps(self):
        return {n: (p.stat().st_ino, p.stat().st_mtime_ns, p.read_text()) for n, p in self.artifacts().items()}

    def entries(self):
        return dict(isolate.read_entries(self.cache / "inputs/fixture.jsonl").values())

    def mapped_rebuild(self, rebuild):
        """Rebuild A with the same output while a reader has the shared artifact mapped."""
        self.build("A")
        before = self.stamps()
        (path,) = self.artifacts().values()
        self.source("A", "a\n2")
        stub = self.base / "stub"
        stub.mkdir()
        reader = subprocess.Popen([sys.executable, "-c", READER, str(path), str(stub)],
                                  stdout=subprocess.PIPE, text=True)
        self.addCleanup(reader.kill)
        self.assertEqual(reader.stdout.readline(), "mapped\n")
        rebuild(dict(STUB_DIR=str(stub), READER=str(reader.pid)))
        output = reader.communicate(timeout=10)[0]
        return reader.returncode, output, before


class MappedReader(Fixture):
    def test_isolated_rebuild_leaves_the_mapped_artifact_alone(self):
        code, output, before = self.mapped_rebuild(lambda env: self.assertEqual(self.build("A", **env), ["built", "A"]))
        self.assertEqual((code, output), (0, "a\n"))
        self.assertEqual(self.stamps(), before)  # inode, mtime and bytes
        self.assertEqual(len(self.entries()), 2)

    def test_linked_cache_shows_the_defect(self):
        linked = self.base / "linked"
        linked.mkdir()
        (linked / "artifacts").symlink_to(self.cache / "artifacts")

        def rebuild(env):
            subprocess.run(["lake", "build", "A"], cwd=self.root, check=True, stdout=subprocess.DEVNULL,
                           env={**self.env, **env, "LAKE_CACHE_DIR": str(linked)})
        code, _, before = self.mapped_rebuild(rebuild)
        self.assertEqual(code, -signal.SIGBUS)
        (old,), (new,) = before.values(), self.stamps().values()
        self.assertEqual((old[0], old[2]), (new[0], new[2]))  # the same file and bytes,
        self.assertNotEqual(old[1], new[1])  # written again


class Publication(Fixture):
    def private(self):
        private = isolate.PrivateCache(self.root, self.cache)
        self.addCleanup(private.close)
        return private

    def test_second_run_reuses_what_the_first_published(self):
        self.assertEqual(self.build("A"), ["built", "A"])
        shutil.rmtree(self.root / ".lake")  # as another checkout
        self.assertEqual(self.build("A"), ["fetched", "A"])

    def test_only_needed_artifacts_are_copied(self):
        self.source("B", "b")
        self.build("A", "B")
        with mock.patch.dict(os.environ, self.env, clear=True):
            private = self.private()
            private.seed(["A"])
            self.assertEqual(len(private.mark()), 1)
            private.seed(["B"])
            self.assertEqual(private.mark(), set(self.artifacts()))

    def test_concurrent_runs_share_no_inode(self):
        self.build("A")
        with mock.patch.dict(os.environ, self.env, clear=True):
            runs = [self.private(), self.private()]
            for run in runs:
                run.seed(["A"])
        files = [next(iter(self.artifacts().values())), *(p for r in runs for p in (r.dir / "artifacts").iterdir())]
        self.assertEqual(len(files), 3)
        self.assertEqual(len({p.stat().st_ino for p in files}), 3)
        self.assertTrue(all(p.stat().st_nlink == 1 and not p.is_symlink() for p in files))

    def test_publication_renames_and_never_replaces(self):
        self.build("A")
        before = self.stamps()
        private = self.private()
        (private.dir / "artifacts/new.olean").write_text("new")
        (private.dir / "artifacts" / next(iter(before))).write_text("other bytes")
        events = []
        real = isolate.rename_new

        def rename(source, dest):
            # Complete under a temporary name in the target directory; the mapping comes later.
            events.append((source.parent, source.read_text(), dest.name, dest.exists(), len(self.entries())))
            return real(source, dest)
        isolate.write_entries(private.dir / "inputs/fixture.jsonl",
                              {"k": ("k", {"o": ["new"]}), "gone": ("gone", {"o": ["absent"]})})
        with mock.patch.object(isolate, "rename_new", side_effect=rename):
            private.publish()
        self.assertEqual(events, [(self.cache / "artifacts", "new", "new.olean", False, 1)])
        after = self.stamps()
        self.assertEqual(after.pop("new.olean")[2], "new")
        self.assertEqual(after, before)
        self.assertEqual(self.entries()["k"], {"o": ["new"]})
        self.assertNotIn("gone", self.entries())  # its artifact is nowhere

    def test_lost_race_keeps_the_first_artifact(self):
        self.build("A")
        before = self.stamps()
        part, dest = self.cache / "artifacts/.isolate-part", self.cache / "artifacts" / next(iter(before))
        part.write_text("late")
        self.assertFalse(isolate.rename_new(part, dest))
        self.assertEqual(self.stamps(), before)
        part.write_text("late")  # and on a file system without RENAME_NOREPLACE
        libc = mock.Mock()
        libc.renameat2.return_value = -1
        with mock.patch.object(isolate, "LIBC", libc), \
             mock.patch.object(isolate.ctypes, "get_errno", return_value=isolate.errno.EINVAL):
            self.assertFalse(isolate.rename_new(part, dest))
        self.assertEqual(self.stamps(), before)

    def test_missing_shared_library_is_linked_before_the_second_probe(self):
        self.source("N:dynlib", "library")
        with mock.patch.dict(os.environ, self.env, clear=True):
            private = self.private()
            with mock.patch.object(private, "probe", side_effect=[(set(), ["+N:dynlib"]), (set(), [])]):
                private.seed(["A"])
        self.assertEqual([p.read_text() for p in self.artifacts().values()], ["library"])

    def test_existing_mapping_stays_unless_its_artifact_is_gone(self):
        self.build("A")
        (key, value), = self.entries().items()
        private = self.private()
        (private.dir / "artifacts/new.olean").write_text("new")
        own = private.dir / "inputs/fixture.jsonl"
        isolate.write_entries(own, {key: (key, {"o": ["new"]})})
        private.publish()
        self.assertEqual(self.entries(), {key: value})
        self.artifacts()[value["o"][0] + ".olean"].unlink()
        private.publish()
        self.assertEqual(self.entries(), {key: {"o": ["new"]}})

    def test_artifact_being_rewritten_is_not_copied(self):
        source = self.base / "torn"
        source.write_text("")
        with self.assertRaisesRegex(isolate.IsolationError, "empty or keeps changing"):
            isolate.copy_settled(source, self.base / "copy", patience=0.2)
        self.assertFalse((self.base / "copy").exists())

    def test_empty_artifact_of_a_killed_lake_counts_as_missing(self):
        self.build("A")
        (path,) = self.artifacts().values()
        path.write_text("")
        os.utime(path, (1, 1))
        self.assertEqual(self.build("A"), ["built", "A"])
        self.assertEqual(path.read_text(), "a")

    def test_output_linked_to_a_shared_artifact_is_unshared(self):
        self.build("A")
        (path,) = self.artifacts().values()
        output = self.root / ".lake/build/ir/A.c"
        output.parent.mkdir(parents=True)
        os.link(path, output)
        self.assertEqual(self.step("sh", "-c", "echo changed > .lake/build/ir/A.c").returncode, 0)
        self.assertEqual((path.read_text(), output.read_text()), ("a", "changed\n"))

    def test_heartbeat_store_stays_shared(self):
        show = ("sh", "-c", 'echo "$HEARTBEATS_STORE"; echo "$LAKE_CACHE_DIR"')
        store, cache = self.step(*show).stdout.split()
        self.assertEqual(store, str(self.cache / "heartbeats"))
        self.assertTrue(cache.startswith(str(self.cache / "isolated/run-")))
        self.assertEqual(self.step(*show, HEARTBEATS_STORE="/kept").stdout.split()[0], "/kept")


class Cleanup(Fixture):
    def test_failure_publishes_nothing_and_leaves_nothing(self):
        self.build("A")
        before = self.stamps(), self.entries()
        self.source("B", "b\nfail")
        done = self.step("lake", "build", "B")
        self.assertEqual((done.returncode, done.stdout), (1, "built B\n"))
        self.assert_clean()
        self.assertEqual((self.stamps(), self.entries()), before)

    def interrupted(self, kind, command, signum, group=False):
        self.source("S", "s\nsleep")
        process = subprocess.Popen(self.command(*command, kind=kind), cwd=self.root, env=self.env,
                                   stdout=subprocess.DEVNULL, start_new_session=True)
        sleeping, end = self.base / "sleeping", time.monotonic() + 20
        while not (sleeping.exists() and sleeping.read_text()):
            self.assertLess(time.monotonic(), end)
            time.sleep(.02)
        (os.killpg if group else os.kill)(process.pid, signum)
        self.assertEqual(process.wait(20), -signum)
        self.assertNotIn(int(sleeping.read_text()), isolate.running())
        self.assert_clean()

    def test_interrupted_step(self):
        self.interrupted("step", ["lake", "build", "S"], signal.SIGTERM)

    def test_interrupted_session_ends_its_step_first(self):
        nested = " ".join(self.command("lake", "build", "S"))
        self.interrupted("session", ["bash", "-c", nested + "; exit 0"], signal.SIGTERM)

    def test_keyboard_interrupt_of_a_session(self):
        nested = " ".join(self.command("lake", "build", "S"))
        self.interrupted("session", ["bash", "-c", nested + "; exit 0"], signal.SIGINT, group=True)

    def test_interrupt_ends_a_pool_that_starts_new_children(self):
        script = f"""
import concurrent.futures, importlib.util, subprocess
spec = importlib.util.spec_from_file_location("i", {str(HERE / "lake-cache-isolate.py")!r})
i = importlib.util.module_from_spec(spec); spec.loader.exec_module(i)
try:
    with i.interruptible(), concurrent.futures.ThreadPoolExecutor(2) as pool:
        print("ready", flush=True)
        list(pool.map(lambda _: subprocess.run(["sleep", "30"]), range(40)))
except i.Interrupted as stop:
    i.end_by(stop.signum)
"""
        process = subprocess.Popen([sys.executable, "-c", script], stdout=subprocess.PIPE, text=True)
        self.addCleanup(process.stdout.close)
        self.assertEqual(process.stdout.readline(), "ready\n")
        time.sleep(.3)
        start = time.monotonic()
        process.terminate()
        self.assertEqual(process.wait(25), -signal.SIGTERM)
        self.assertLess(time.monotonic() - start, 4)

    def stopped(self, stage, signum):
        """A command for a step that stops in the stage, after making every stage necessary."""
        shutil.rmtree(self.root / ".lake", ignore_errors=True)
        shutil.rmtree(self.cache, ignore_errors=True)
        self.build("A")
        (path,) = self.artifacts().values()
        path.write_text("a long text")
        os.utime(path, (1, 1))
        output = self.root / ".lake/build/ir/A.c"
        output.parent.mkdir(parents=True)
        os.link(path, output)
        self.source("N", "new")
        return [sys.executable, "-B", "-c", STOPPED, str(HERE / "lake-cache-isolate.py"), stage, str(int(signum)),
                "step", "--", "lake", "build", "A", "N"]

    def assert_recovered(self):
        self.assertEqual(self.build("A", "N")[1::2], ["A", "N"])
        self.assertEqual(sorted(p.read_text() for p in self.artifacts().values()), ["a long text", "new"])
        self.assertEqual((self.root / ".lake/build/ir/A.c").read_text(), "a long text")
        self.assert_no_part()

    def assert_no_part(self):
        self.assertEqual([p for p in self.base.rglob("*") if isolate.TEMPORARY in p.name], [])

    def test_a_stop_in_any_stage_leaves_nothing_behind(self):
        for stage in ("unshare", "seed", "publish", "forget"):
            for signum in (0, signal.SIGTERM):
                with self.subTest(stage=stage, signum=signum):
                    done = subprocess.run(self.stopped(stage, signum), cwd=self.root, env=self.env, text=True,
                                          capture_output=True, timeout=60)
                    self.assertIn("stopped", done.stdout)
                    self.assertEqual(done.returncode, -signum or 2, done.stderr)
                    if not signum:
                        self.assertIn("No space left", done.stderr)
                        self.assertNotIn("Traceback", done.stderr)
                    self.assertEqual(list((self.cache / "isolated").iterdir()), [])
                    self.assert_no_part()
                    if signum:  # a full disk can also prevent the rewriting of paths
                        self.assert_clean()
                    self.assert_recovered()

    def test_next_run_removes_what_a_killed_one_left_in_the_build(self):
        for stage in ("unshare", "forget"):
            with self.subTest(stage=stage):
                done = subprocess.run(self.stopped(stage, signal.SIGKILL), cwd=self.root, env=self.env, timeout=60,
                                      stdout=subprocess.DEVNULL)
                self.assertEqual(done.returncode, -signal.SIGKILL)
                self.assert_recovered()

    def test_killed_step_leaves_no_half_artifact_to_its_session(self):
        command = self.stopped("seed", signal.SIGKILL)
        again = " ".join(self.command("sh", "-c", "'lake build A && cat $LAKE_CACHE_DIR/artifacts/*.olean'",
                                      options=("--target", "A")))
        done = self.step("bash", "-c", '"$@"; ' + again, "bash", *command, kind="session")
        self.assertEqual((done.returncode, done.stdout), (0, "stopped\nfetched A\na long text"), done.stderr)
        self.assert_recovered()

    def test_ignored_signal_stays_ignored(self):
        for kind in ("step", "session"):
            process = subprocess.Popen(
                self.command("sh", "-c", "echo ready; sleep 1; echo done", kind=kind), cwd=self.root, env=self.env,
                stdout=subprocess.PIPE, text=True, preexec_fn=lambda: signal.signal(signal.SIGHUP, signal.SIG_IGN))
            self.assertEqual(process.stdout.readline(), "ready\n")
            process.send_signal(signal.SIGHUP)
            self.assertEqual((process.communicate(timeout=20)[0], process.returncode), ("done\n", 0))

    def test_directory_of_a_killed_run_is_swept_and_a_live_one_kept(self):
        dead, live = self.cache / "isolated/run-dead", isolate.PrivateCache(self.root, self.cache)
        self.addCleanup(live.close)
        dead.mkdir()
        (dead / "lock").touch()
        self.assertEqual(self.step("true").returncode, 0)
        self.assertEqual(list((self.cache / "isolated").iterdir()), [live.dir])

    def test_no_private_cache_is_an_error_not_a_fallback(self):
        self.build("A")
        full = OSError(isolate.errno.ENOSPC, "No space left on device")
        with mock.patch.dict(os.environ, self.env, clear=True):
            with mock.patch.object(isolate.tempfile, "mkdtemp", side_effect=full), \
                 self.assertRaisesRegex(isolate.IsolationError, "No space left(?s:.*)not used in its place"):
                isolate.PrivateCache(self.root, self.cache)
            private = isolate.PrivateCache(self.root, self.cache)
            self.addCleanup(private.close)
            with mock.patch.object(isolate, "copy_settled", side_effect=full), \
                 self.assertRaisesRegex(isolate.IsolationError, "No space left"):
                private.seed(["A"])
        blocked = self.base / "file"
        blocked.touch()
        for kind in ("step", "session"):
            command = ["lake", "build", "A"] if kind == "step" else self.command("lake", "build", "A")
            done = self.step(*command, kind=kind, LAKE_CACHE_DIR=str(blocked))
            self.assertEqual((done.returncode, done.stdout), (2, ""))
            self.assertIn("cannot make a private copy", done.stderr)


class Session(Fixture):
    def test_steps_share_one_cache_and_the_session_removes_it(self):
        self.source("B", "b")
        self.source("F", "f\nfail")
        step = lambda *c: " ".join(self.command(*c))
        script = "; ".join([step("lake", "build", "A"), step("lake", "build", "F"), step("lake", "build", "B"),
                            'ls "$LAKE_CACHE_ISOLATION/artifacts" | wc -l', "exit 7"])
        done = self.step("bash", "-c", script, kind="session")
        self.assertEqual(done.returncode, 7, done.stderr)
        self.assertEqual(done.stdout.split(), ["built", "A", "built", "F", "built", "B", "2"])
        self.assertEqual(len(self.artifacts()), 2)  # nothing of the failed step
        self.assert_clean()

    def test_cache_turned_off_runs_the_command_unchanged(self):
        done = self.step("sh", "-c", 'echo "<$LAKE_CACHE_DIR>"', LAKE_CACHE_DIR="")
        self.assertEqual((done.returncode, done.stdout), (0, "<>\n"))
        nested = self.command("sh", "-c", 'echo "<$LAKE_CACHE_DIR>"')
        self.assertEqual(self.step(*nested, kind="session", LAKE_CACHE_DIR="").stdout, "<>\n")

    def test_gate_isolates_each_lake_step(self):
        """gate.sh per-file: private cache, unchanged gates.tsv, one retry of exit 135, clean exit."""
        tools = self.root / "scripts/coord-tools"
        tools.mkdir(parents=True)
        for name in ("gate.sh", "gate-process-receipt.py", "lake-cache-isolate.py"):
            shutil.copy(HERE / name, tools / name)
        subprocess.check_call(["git", "-c", "user.name=f", "-c", "user.email=f@example.invalid", "commit", "-q",
                               "--allow-empty", "-m", "f"], cwd=self.root)
        lake = self.base / "bin/lake"
        lake.write_text('#!/bin/sh\necho "$LAKE_CACHE_DIR" >> "$SLEEPING"\n'
                        '[ "$(wc -l < "$SLEEPING")" -gt 1 ] || { echo "Lean exited with code 135"; exit 1; }\n')
        logs = self.base / "logs"
        done = subprocess.run(["bash", str(tools / "gate.sh"), "per-file", "A.lean"], cwd=self.root, text=True,
                              env={**self.env, "GATE_LOGS": str(logs)}, capture_output=True, timeout=60)
        self.assertEqual((done.returncode, done.stderr), (0, ""))
        self.assertIn("PASS lean:A.lean", done.stdout)
        self.assertEqual((logs / "gates.tsv").read_text().split("\t")[4], "lake lean A.lean -- --tstack=131072 \n")
        self.assertEqual((logs / "1.log").read_text(), "Lean exited with code 135\nRETRY-SIGBUS lean:A.lean\n")
        used = (self.base / "sleeping").read_text().split()
        self.assertEqual(len(used), 2)
        self.assertEqual(len(set(used)), 1)
        self.assertTrue(used[0].startswith(str(self.cache / "isolated/run-")))
        self.assert_clean()

    def test_gate_wraps_every_lake_command(self):
        """No plain Lake call in gate.sh, and no gate that runs Lake without its targets."""
        text = (HERE / "gate.sh").read_text()
        for line in text.splitlines():
            if "lake build" in line.split("#")[0] or "lake lean" in line.split("#")[0]:
                self.assertIn('isolated "" lake', line)
        for gate in ("stub-closure", "task-goal", "decl-index", "oracle", "slow-examples", "run-lean", "corpus"):
            calls = [l for l in text.splitlines() if f"run_gate {gate} " in l]
            self.assertTrue(calls)
            for line in calls:
                self.assertIn(f"run_gate {gate} isolated ", line)


class Targets(Fixture):
    def test_command_targets(self):
        (self.root / "lakefile.toml").write_text('defaultTargets = ["X", "y-z"]\n')
        self.source("B", "import Lean\nimport A -- why\npublic import all A\n")
        cwd = os.getcwd()
        self.addCleanup(os.chdir, cwd)
        os.chdir(self.root)
        for command, expected in ((["lake", "build", "-q", "A", "+B"], ["A", "+B"]), (["lake", "build"], ["X", "y-z"]),
                                  (["lake", "lean", "B.lean", "--", "-j1"], ["+A", "+A"]), (["true"], [])):
            self.assertEqual(isolate.command_targets(self.root, command), expected)

    def test_stub_and_goal_targets(self):
        for name, text in {"Solidity/Goals/Stubs/S/T.lean": "", "Solidity/Use.lean": "import Solidity.Goals.Stubs.S.T\n",
                           "Solidity/Top.lean": "import Solidity.Use\n", "Solidity/Other.lean": "",
                           "Solidity/Examples/Goals/G.lean": "/-- info: proved N.g ← x -/\n"}.items():
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name).write_text(text)
        self.assertEqual(isolate.stub_targets(self.root), ["+Solidity.Goals.Stubs.S.T", "+Solidity.Top", "+Solidity.Use"])
        with mock.patch.dict(os.environ, GATE_TASK_GOAL="N.g"):
            self.assertEqual(isolate.goal_targets(self.root), ["+Solidity.Examples.Goals.G"])


if __name__ == "__main__":
    unittest.main()
