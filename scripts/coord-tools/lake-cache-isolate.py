#!/usr/bin/env python3
"""Run Lake against a private copy of its artifact cache (H12608).

  lake-cache-isolate.py session -- COMMAND...            one private cache for all steps of COMMAND
  lake-cache-isolate.py step [TARGETS] -- COMMAND...     run COMMAND with the private cache

Lake 4.24 rewrites `<cache>/artifacts/<hash>.olean` in place, even with the same bytes; a
Lean process that has the file mapped then dies of SIGBUS (exit 135). So a step gives Lake a
LAKE_CACHE_DIR of its own, `<shared cache>/isolated/run-*`, whose artifacts are independent
files (reflinks where the file system has them, else copies; never links to shared files).

* Seed: `lake build --no-build` in an empty scratch workspace names the cached artifacts the
  targets resolve to (it cannot build, so it cannot write an artifact); these and the ones the
  traces of the targets' modules in .lake/build name are copied. A module that must be built
  and comes out byte-identical to an older artifact does not bring in the cached artifacts of
  its importers: those are built again.
* Publish, after a success only: each new artifact through a temporary file and an atomic
  rename that never replaces one already there, then the input mappings of these artifacts.
  After a failure the step's new artifacts are dropped; Lake finds the files in .lake/build.
* No setup or trace file under .lake/build keeps a path into the private directory.
* The private directory is removed on every exit; one left by SIGKILL is removed by a later run.
* If the private cache cannot be made, the step fails (exit 2). It never uses the shared one.

TARGETS (default: read from a `lake build` or `lake lean` COMMAND): --target T, --defaults
(lakefile.toml defaultTargets), --stubs (what reaches Solidity/Goals/Stubs), --task-goal (the
check module of GATE_TASK_GOAL), --changed (Solidity modules changed since GATE_BASE).
The shared cache is LAKE_CACHE_DIR, else the toolchain's (as in scripts/ci/restore-lake-artifacts.py).
LAKE_CACHE_DIR set to the empty string turns Lake's cache off: nothing is shared, COMMAND just runs.
The heartbeat store stays with the shared cache (HEARTBEATS_STORE is set for COMMAND).
LAKE_CACHE_ISOLATE_STATS=1 prints what was copied and published, with times.
"""
import concurrent.futures, contextlib, ctypes, errno, fcntl, json, os, pathlib, re, shutil, signal
import subprocess, sys, tempfile, threading, time

# What a session tells its steps: its directory, "off" (Lake's cache is), or "!" and why it has none.
SESSION = "LAKE_CACHE_ISOLATION"
TEMPORARY = ".isolate-"  # marks a file being written, to be renamed when complete
LEFT = re.compile(re.escape(TEMPORARY) + r"(run-\w+)-\d+$")  # the run that was writing it
FICLONE = 0x40049409
SETTLED = 1.0  # seconds without a change before a shared artifact is taken as complete
NATIVE = re.compile(r"^✖ \[\d+/\d+\] Building (\S+):(dynlib|shared|static)\b", re.M)
SIGNALS = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)
LIBC = ctypes.CDLL(None, use_errno=True)
LIVE = set()  # the private caches this process has not closed


class IsolationError(RuntimeError):
    """The private cache cannot be made or published."""


class Interrupted(BaseException):
    def __init__(self, signum):
        super().__init__(signum)
        self.signum = signum


# ---- Processes --------------------------------------------------------------------------------

def die_with_parent(parent):
    """Ask for SIGTERM when the parent dies: gate.sh sets no traps, so it cannot pass one on."""
    LIBC.prctl(1, signal.SIGTERM)
    if os.getppid() != parent:
        os.kill(os.getpid(), signal.SIGTERM)


def running():
    """pid -> parent of every process that has not ended."""
    out = {}
    for entry in os.listdir("/proc"):
        if entry.isdigit():
            with contextlib.suppress(OSError, IndexError, ValueError):
                stat = pathlib.Path("/proc", entry, "stat").read_text()
                state, parent = stat[stat.rfind(")") + 2:].split()[:2]
                if state not in "ZX":
                    out[int(entry)] = int(parent)
    return out


def stop_descendants(grace=5.0):
    """End everything this process started, Lean below Lake included."""
    seen, deadline = set(), time.monotonic() + grace
    while True:
        parents = running()
        alive = seen & parents.keys()  # an orphan has another parent now
        found = {os.getpid()}
        while found:
            found = {p for p, parent in parents.items() if parent in found} - alive
            alive |= found
        late = time.monotonic() > deadline
        for pid in alive if late else alive - seen:
            with contextlib.suppress(OSError):
                os.kill(pid, signal.SIGKILL if late else signal.SIGTERM)
        if late or not alive:
            return
        seen |= alive
        time.sleep(0.05)


@contextlib.contextmanager
def interruptible():
    """Turn the first signal into Interrupted, after stopping the children; ignore later ones."""
    ended = threading.Event()

    def keep_stopping():  # a thread pool may start its next child before it sees the exception
        while not ended.wait(0.1):
            stop_descendants()

    def handler(signum, _):
        for s in old:
            signal.signal(s, lambda *_: None)  # not SIG_IGN, which a new child would inherit
        stop_descendants()
        threading.Thread(target=keep_stopping, daemon=True).start()
        raise Interrupted(signum)
    old = replace_handlers(handler)
    try:
        yield
    except Interrupted:
        for private in list(LIVE):
            private.close()
        raise
    finally:
        ended.set()
        for s, action in old.items():
            signal.signal(s, action)


def replace_handlers(handler):
    """Handle the signals this process was not told to ignore (nohup, a script's `&`)."""
    return {s: signal.signal(s, handler) for s in SIGNALS if signal.getsignal(s) != signal.SIG_IGN}


@contextlib.contextmanager
def signals_wait():
    """Let a signal act only after the block, so that it cannot leave the work half done."""
    mask = signal.pthread_sigmask(signal.SIG_BLOCK, SIGNALS)
    try:
        yield
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, mask)


def end_by(signum):
    """End with the status the signal alone would have given."""
    sys.stdout.flush()
    signal.signal(signum, signal.SIG_DFL)
    signal.pthread_sigmask(signal.SIG_UNBLOCK, [signum])
    os.kill(os.getpid(), signum)
    os._exit(128 + signum)


# ---- Files ------------------------------------------------------------------------------------

def copy_file(source, dest, reflink=True):
    """An independent copy with the source's mode and times; returns whether it is a reflink.
    A copy that fails leaves no file."""
    with open(source, "rb") as src, signals_wait():
        dst = open(dest, "xb")
        try:
            with dst:
                stat = os.fstat(src.fileno())
                cloned = False
                if reflink:
                    with contextlib.suppress(OSError):
                        fcntl.ioctl(dst.fileno(), FICLONE, src.fileno())
                        cloned = True
                if not cloned:
                    shutil.copyfileobj(src, dst, 1 << 20)
                    dst.flush()
                os.fchmod(dst.fileno(), stat.st_mode & 0o777)
                os.utime(dst.fileno(), ns=(stat.st_atime_ns, stat.st_mtime_ns))
        except BaseException:
            os.unlink(dest)
            raise
    return cloned


def copy_settled(source, dest, reflink=True, patience=60.0):
    """Copy a shared artifact that another Lake may be rewriting in place right now. One that
    stays empty was left by a killed Lake and counts as missing."""
    deadline = time.monotonic() + patience
    while True:
        before = os.stat(source)
        age = time.time() - before.st_mtime
        if not before.st_size and not 0 <= age < SETTLED:
            raise FileNotFoundError(source)
        if before.st_size and not 0 <= age < SETTLED:
            cloned = copy_file(source, dest, reflink)
            after = os.stat(source)
            if ((before.st_ino, before.st_size, before.st_mtime_ns) ==
                    (after.st_ino, after.st_size, after.st_mtime_ns) and
                    os.path.getsize(dest) == before.st_size):
                return cloned
            os.unlink(dest)
        if time.monotonic() > deadline:
            raise IsolationError(f"shared artifact {source} is empty or keeps changing")
        time.sleep(0.05)


def rename_new(source, dest):
    """Atomically rename source to dest unless dest exists; returns whether it was renamed."""
    if LIBC.renameat2(-100, os.fsencode(source), -100, os.fsencode(dest), 1) == 0:  # RENAME_NOREPLACE
        return True
    error = ctypes.get_errno()
    if error == errno.EEXIST:
        os.unlink(source)
        return False
    if error not in (errno.EINVAL, errno.ENOSYS):
        raise OSError(error, os.strerror(error), str(dest))
    # A file system without RENAME_NOREPLACE. The artifact's name is its content's hash.
    if os.path.exists(dest):
        os.unlink(source)
        return False
    os.rename(source, dest)
    return True


def output_hashes(value):
    """The content hashes in one entry of an input mapping or in a trace's outputs."""
    if isinstance(value, dict):
        return {h for v in value.values() for h in output_hashes(v)}
    if isinstance(value, list):
        return {h for v in value for h in output_hashes(v)}
    return set() if value is None or isinstance(value, bool) else {str(value).split(".", 1)[0]}


def parse_entries(lines):
    out = {}
    for line in lines:
        try:
            key, value = json.loads(line)
        except (ValueError, TypeError):
            continue  # Lake skips such a line too
        out[str(key)] = (key, value)
    return out


def read_entries(path):
    """Lake's input mapping (one `[input hash, outputs]` per line), read under Lake's own lock."""
    try:
        with open(path) as stream:
            fcntl.flock(stream, fcntl.LOCK_SH)
            return parse_entries(stream)
    except FileNotFoundError:
        return {}


def write_entries(path, entries, mode=0o644):
    with signals_wait():
        fd, name = tempfile.mkstemp(prefix=TEMPORARY, dir=path.parent)
        try:
            with open(fd, "w") as part:
                part.writelines(json.dumps(e, separators=(",", ":")) + "\n" for e in entries.values())
                os.fchmod(part.fileno(), mode)
            os.replace(name, path)
        except BaseException:
            with contextlib.suppress(OSError):
                os.unlink(name)
            raise


def by_hash(folder):
    names = {}
    for name in os.listdir(folder) if folder.is_dir() else ():
        if not name.startswith("."):
            names.setdefault(name.split(".", 1)[0], []).append(name)
    return names


# ---- Sources ----------------------------------------------------------------------------------

def shared_cache(root, env=os.environ):
    """The cache Lake would use; None when LAKE_CACHE_DIR is empty, which turns it off."""
    named = env.get("LAKE_CACHE_DIR")
    if named == "":
        return None
    if not named:
        try:
            lean = subprocess.check_output(["elan", "which", "lean"], cwd=root, text=True,
                                           stderr=subprocess.PIPE).strip()
        except (OSError, subprocess.CalledProcessError) as error:
            raise IsolationError(f"cannot find Lake's cache (set LAKE_CACHE_DIR, or install elan): {error}") from error
        named = pathlib.Path(lean).parent.parent / "lake/cache"
    return pathlib.Path(os.path.realpath(root / named))


def source_dirs(root):
    config = root / "lakefile.toml"
    found = re.findall(r'(?m)^srcDir\s*=\s*"([^"]+)"', config.read_text()) if config.is_file() else []
    return [root, *(root / d for d in dict.fromkeys(found) if d != ".")]


def source_file(module, dirs):
    return next((p for d in dirs if (p := d / (module.replace(".", "/") + ".lean")).is_file()), None)


def imports_of(path):
    return re.findall(r"(?m)^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([^\s-]\S*)", path.read_text(errors="replace"))


def module_closure(root, targets):
    """The modules of this package that the targets (modules or libraries) are or import."""
    dirs, seen = source_dirs(root), set()
    stack = [t.lstrip("+").split(":", 1)[0] for t in targets]
    while stack:
        module = stack.pop()
        path = None if module in seen else source_file(module, dirs)
        if path:
            seen.add(module)
            stack += imports_of(path)
    return seen


def git_lines(root, *args):
    return [l for l in subprocess.check_output(["git", *args], cwd=root, text=True).split("\0") if l]


def solidity_modules(root):
    files = git_lines(root, "ls-files", "-zco", "--exclude-standard", "--", "Solidity")
    return {f[:-5].replace("/", "."): root / f for f in files
            if f.endswith(".lean") and not f.startswith("Solidity/Scratch/") and (root / f).is_file()}


def stub_targets(root):
    """What statement-first.mjs closure can import: every module that reaches a stub."""
    stubs = "Solidity.Goals.Stubs."
    if not (root / "Solidity/Goals/Stubs").is_dir():
        return []
    users, modules = {}, solidity_modules(root)
    for module, path in modules.items():
        for name in imports_of(path):
            users.setdefault(name, []).append(module)
    out = {m for m in modules if m.startswith(stubs)}
    stack = list(out)
    while stack:
        new = set(users.get(stack.pop(), ())) - out
        out |= new
        stack += new
    return ["+" + m for m in sorted(out)]


def changed_targets(root):
    base = os.environ.get("GATE_BASE") or "origin/master"
    merge = subprocess.check_output(["git", "merge-base", base, "HEAD"], cwd=root, text=True).strip()
    changed = git_lines(root, "diff", "-z", "--name-only", "--diff-filter=AMR", merge, "HEAD", "--", "Solidity")
    return ["+" + m for m, p in sorted(solidity_modules(root).items()) if str(p.relative_to(root)) in changed]


def goal_targets(root):
    """The check module task-gate.sh goal builds."""
    pin = f"proved {os.environ.get('GATE_TASK_GOAL', '')} ←"
    return ["+Solidity.Examples.Goals." + p.stem for p in sorted((root / "Solidity/Examples/Goals").glob("*.lean"))
            if pin in p.read_text(errors="replace")][:1]


def default_targets(root):
    found = re.search(r"(?m)^defaultTargets\s*=\s*\[([^\]]*)\]", (root / "lakefile.toml").read_text())
    return re.findall(r'"([^"]+)"', found[1]) if found else []


def command_targets(root, command):
    """The targets of a plain `lake build TARGET...` or the imports of `lake lean FILE`."""
    if command[:2] == ["lake", "build"]:
        return [a for a in command[2:] if not a.startswith("-")] or default_targets(root)
    if command[:2] == ["lake", "lean"] and len(command) > 2 and os.path.isfile(command[2]):
        dirs = source_dirs(root)
        return ["+" + m for m in imports_of(pathlib.Path(command[2])) if source_file(m, dirs)]
    return []


# ---- The private cache ------------------------------------------------------------------------

class PrivateCache:
    """A private Lake cache. Use as a context manager; leaving it removes the directory if this
    process made it. With `session`, use the directory a surrounding session owns."""

    def __init__(self, root, shared, session=None):
        self.root, self.shared, self.owner = pathlib.Path(root), pathlib.Path(shared), session is None
        self.started = time.time()
        self.reflink = True
        self.stats = {"copied": 0, "bytes": 0, "published": 0, "seed_s": 0.0, "publish_s": 0.0}
        self.overlay = None  # an inputs folder to use in place of the shared one (ratchet.py)
        self.seeded = set()  # modules and other targets seed has handled
        self.dir = self.lock = None
        LIVE.add(self)
        try:
            if session:
                self.dir = pathlib.Path(session)
                self.lock = open(self.dir / "lock")
                fcntl.flock(self.lock, fcntl.LOCK_SH)
            else:
                self.create()
            for name in ("artifacts", "inputs"):
                (self.dir / name).mkdir(exist_ok=True)
        except OSError as error:
            self.close()
            raise self.failure(error) from error

    def failure(self, error):
        return IsolationError(f"cannot make a private copy of the Lake cache {self.shared} ({error}); "
                              "free space or fix its permissions. The shared cache is not used in its place")

    def create(self):
        parent = self.shared / "isolated"
        parent.mkdir(parents=True, exist_ok=True)
        self.sweep(parent)
        while True:
            with signals_wait():
                self.dir = pathlib.Path(tempfile.mkdtemp(prefix="run-", dir=parent))
                self.lock = open(self.dir / "lock", "w")
            fcntl.flock(self.lock, fcntl.LOCK_SH)
            if os.path.exists(self.dir / "lock"):  # else a sweep came first
                return
            self.lock.close()

    @staticmethod
    def sweep(parent):
        """Remove what a killed run left: nobody holds its lock (flock also sees other containers)."""
        for old in parent.glob("run-*"):
            with contextlib.suppress(OSError):
                if not (old / "lock").exists():
                    if time.time() - old.stat().st_mtime > 3600:
                        shutil.rmtree(old, ignore_errors=True)
                    continue
                with open(old / "lock") as lock:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    shutil.rmtree(old, ignore_errors=True)

    def __enter__(self):
        try:
            self.own_outputs()
        except BaseException as error:  # `with` calls __exit__ only after __enter__ returned
            self.close()
            if isinstance(error, OSError):
                raise self.failure(error) from error
            raise
        return self

    def replace_output(self, path, write):
        """Replace a file of .lake/build by what `write` puts at the path it is given."""
        part = f"{path}{TEMPORARY}{self.dir.name}-{os.getpid()}"
        with signals_wait():
            try:
                write(part)
                os.replace(part, path)
            except BaseException:
                with contextlib.suppress(OSError):
                    os.unlink(part)
                raise

    def own_outputs(self):
        """restore-lake-artifacts.py hard-links shared artifacts into .lake/build, and Lean writes
        .c and .ilean files in place (an .olean it renames into place): unshare those.
        Also remove what replace_output left in a run that SIGKILL ended."""
        for folder, _, names in os.walk(self.root / ".lake/build"):
            for name in names:
                path = os.path.join(folder, name)
                run = LEFT.search(name)
                with contextlib.suppress(FileNotFoundError):  # another build in this checkout
                    if run and not (self.shared / "isolated" / run[1]).exists():
                        os.unlink(path)
                    elif name.endswith((".c", ".ilean")) and os.lstat(path).st_nlink > 1:
                        self.replace_output(path, lambda part: copy_file(path, part, self.reflink))

    def __exit__(self, kind, *_):
        with signals_wait():
            try:
                self.forget_paths()
            except OSError as error:
                problem = f"cannot remove the paths of {self.dir} from .lake/build ({error})"
                if kind is None:
                    raise IsolationError(problem) from error
                print(f"lake-cache-isolate: {problem}", file=sys.stderr)  # keep the first error
            finally:
                self.close()

    def close(self, patience=30.0):
        with signals_wait():
            if self.owner and self.dir:
                deadline = time.monotonic() + patience  # an interrupted step may still be stopping
                while self.lock and time.monotonic() < deadline:
                    try:
                        fcntl.flock(self.lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                        break
                    except OSError:
                        time.sleep(0.05)
                shutil.rmtree(self.dir, ignore_errors=True)
                if self.dir.exists():
                    print(f"lake-cache-isolate: could not remove {self.dir}", file=sys.stderr)
                self.dir = None
            if self.lock:
                self.lock.close()
                self.lock = None
            LIVE.discard(self)

    def variables(self):
        """What a process needs to use this cache and still share heartbeat records."""
        return {"LAKE_CACHE_DIR": str(self.dir),
                "HEARTBEATS_STORE": os.environ.get("HEARTBEATS_STORE") or str(self.shared / "heartbeats")}

    def canonical(self, text):
        """text with paths of private artifacts replaced by those of the shared ones."""
        artifacts = os.path.realpath(self.shared / "artifacts")
        return text.replace(f"{self.dir}/artifacts/", f"{artifacts}/").replace(f"{self.dir}/", f"{self.shared}/")

    # Input mappings

    def known_entries(self):
        """file name -> entries a seed may use: our own, then the overlay's or the shared ones."""
        out = {}
        for folder in (self.dir / "inputs", self.overlay or self.shared / "inputs"):
            for path in sorted(folder.glob("*.jsonl")):
                entries = out.setdefault(path.name, {})
                for key, entry in read_entries(path).items():
                    entries.setdefault(key, entry)
        return out

    def write_inputs(self, known):
        """Give Lake the entries whose artifacts are all here: it warns about any other."""
        here = by_hash(self.dir / "artifacts").keys()
        for name, entries in known.items():
            write_entries(self.dir / "inputs" / name,
                          {k: e for k, e in entries.items() if output_hashes(e[1]) <= here})

    def use_overlay(self, inputs, stale):
        """Seed from the mappings in `inputs` from now on, and forget those of the stale artifacts."""
        self.overlay = inputs
        self.seeded.clear()
        for path in (self.dir / "inputs").glob("*.jsonl"):
            write_entries(path, {k: e for k, e in read_entries(path).items() if not output_hashes(e[1]) & stale})

    # Seed

    def seed(self, targets):
        """Copy the cached artifacts Lake will ask for when it builds the targets."""
        names = {t.lstrip("+").split(":", 1)[0] for t in targets}
        if names <= self.seeded:
            return
        start = time.monotonic()
        try:
            native = set()
            while True:
                wanted, blocked = self.probe(targets)
                # A shared library is linked from cached modules and always comes out the same;
                # link it now, or everything that loads it would look new to the probe.
                blocked = [t for t in blocked if t not in native]
                self.fetch(wanted if blocked else wanted | self.traced(targets))
                if not blocked:
                    break
                native.update(blocked)
                before = self.mark()
                if subprocess.run(["lake", "build", *blocked], cwd=self.root, stdout=subprocess.DEVNULL,
                                  stderr=subprocess.DEVNULL, env={**os.environ, **self.variables()}).returncode:
                    self.discard(before)
                    continue  # the command itself will report it
                self.publish()
            self.seeded |= names | module_closure(self.root, targets)
        except OSError as error:
            raise self.failure(error) from error
        finally:
            self.stats["seed_s"] += time.monotonic() - start

    def probe(self, targets):
        """The artifact hashes Lake resolves the targets to, and the missing shared libraries."""
        traces, done = self.resolved(targets)
        dirs = source_dirs(self.root)
        return set().union(*traces.values()), [
            ("+" if source_file(m, dirs) else "") + f"{m}:{facet}"
            for m, facet in dict.fromkeys(NATIVE.findall(done.stdout))]

    def resolved(self, targets):
        """The artifact hashes Lake resolves the targets to, by trace below .lake/build, and the finished Lake.

        The scratch workspace has no build products, and with --no-build Lake stops where it
        would run anything, so no artifact is saved through the link to the shared folder."""
        with tempfile.TemporaryDirectory(prefix="probe-", dir=self.dir) as tmp:
            tmp = pathlib.Path(tmp)
            for entry in os.scandir(self.root):
                if entry.name not in (".git", ".lake"):
                    (tmp / entry.name).symlink_to(entry.path)
            cache = tmp / ".lake/cache"
            (cache / "inputs").mkdir(parents=True)
            (cache / "artifacts").symlink_to(self.shared / "artifacts")
            for name, entries in self.known_entries().items():
                write_entries(cache / "inputs" / name, entries)
            done = subprocess.run(["lake", "build", "--no-build", "--no-ansi", *targets], cwd=tmp, text=True,
                                  errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  env={**os.environ, "LAKE_CACHE_DIR": str(cache)})
            build = tmp / ".lake/build"
            return {t.relative_to(build).as_posix(): self.trace_hashes(t) for t in build.rglob("*.trace")}, done

    @staticmethod
    def trace_hashes(trace):
        try:
            return output_hashes(json.loads(trace.read_text()).get("outputs"))
        except (OSError, ValueError, AttributeError):
            return set()

    def traced(self, targets):
        """What the last build of these modules in this checkout produced or fetched."""
        lib = self.root / ".lake/build/lib/lean"
        if not lib.is_dir():
            return set()
        return set().union(*(self.trace_hashes(lib / (m.replace(".", "/") + ".trace"))
                             for m in module_closure(self.root, targets)))

    def fetch(self, hashes):
        shared, here = by_hash(self.shared / "artifacts"), by_hash(self.dir / "artifacts")
        names = [n for h in hashes for n in shared.get(h, ()) if n not in here.get(h, ())]
        source, dest = self.shared / "artifacts", self.dir / "artifacts"
        sizes = {}
        for name in names:
            with contextlib.suppress(FileNotFoundError):
                sizes[name] = os.stat(source / name).st_size

        def one(name):
            part = dest / f"{TEMPORARY}{os.getpid()}-{name}"  # a step may be killed: never half an artifact
            try:
                cloned = copy_settled(source / name, part, self.reflink)
                os.replace(part, dest / name)
                return cloned
            except FileNotFoundError:
                return True  # evicted since the listing: Lake builds it

        pending = sorted(sizes, key=sizes.get, reverse=True)
        if pending:  # learn from one file whether the file system has reflinks
            self.reflink = one(pending.pop(0))
        if pending and not self.reflink:
            need, free = sum(map(sizes.get, pending)), shutil.disk_usage(self.dir).free
            if need > free:
                raise OSError(errno.ENOSPC, f"{need / 1e9:.1f} GB needed, {free / 1e9:.1f} GB free")
        with concurrent.futures.ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
            list(pool.map(one, pending))
        self.stats["copied"] += len(sizes)
        self.stats["bytes"] += sum(sizes.values())
        self.write_inputs(self.known_entries())

    # After a build

    def mark(self):
        return {n for n in os.listdir(self.dir / "artifacts") if not n.startswith(TEMPORARY)}

    def discard(self, before):
        """Drop what a failed build added: an interrupted Lake can leave half an artifact."""
        for name in self.mark() - before:
            os.unlink(self.dir / "artifacts" / name)
        self.seeded.clear()
        self.write_inputs({p.name: read_entries(p) for p in (self.dir / "inputs").glob("*.jsonl")})

    def publish(self):
        """Give the shared cache the new artifacts, then the mappings that name them."""
        start = time.monotonic()
        source, dest = self.dir / "artifacts", self.shared / "artifacts"
        try:
            dest.mkdir(parents=True, exist_ok=True)
            present = set(os.listdir(dest))
            for name in present:
                if name.startswith(TEMPORARY):  # left by a killed run
                    with contextlib.suppress(OSError):
                        if time.time() - os.stat(dest / name).st_mtime > 86400:
                            os.unlink(dest / name)
            mine = self.mark()
            empty = {n for n in mine & present if not os.stat(dest / n).st_size and os.stat(source / n).st_size}
            for name in sorted(mine - present | empty):
                part = dest / f"{TEMPORARY}{self.dir.name}-{os.getpid()}-{name}"
                try:
                    copy_file(source / name, part, self.reflink)
                    if name in empty:  # left by a killed Lake; nothing can have it mapped
                        os.replace(part, dest / name)
                    else:
                        self.stats["published"] += rename_new(part, dest / name)
                except BaseException:
                    with contextlib.suppress(OSError):
                        os.unlink(part)
                    raise
            hashes = by_hash(dest).keys()
            for path in sorted((self.dir / "inputs").glob("*.jsonl")):
                self.publish_entries(path, hashes)
        except OSError as error:
            raise IsolationError(f"cannot publish to the Lake cache {self.shared} ({error})") from error
        finally:
            self.stats["publish_s"] += time.monotonic() - start

    def publish_entries(self, path, hashes):
        """Add new entries. One already there stays unless an artifact it names is gone.
        An outside Lake waiting for the lock meanwhile saves to the replaced file: its new
        entries are lost, which costs a later rebuild and nothing else."""
        ours = {k: e for k, e in read_entries(path).items() if output_hashes(e[1]) <= hashes}
        target = self.shared / "inputs" / path.name
        target.parent.mkdir(parents=True, exist_ok=True)
        while True:
            with open(target, "a+") as stream:
                fcntl.flock(stream, fcntl.LOCK_EX)  # Lake's own lock
                try:
                    if os.stat(target).st_ino != os.fstat(stream.fileno()).st_ino:
                        continue  # another run renamed its version into place
                except FileNotFoundError:
                    continue
                stream.seek(0)
                entries = parse_entries(stream)
                new = {k: e for k, e in ours.items()
                       if k not in entries or not output_hashes(entries[k][1]) <= hashes}
                if new:
                    write_entries(target, {**entries, **new}, os.fstat(stream.fileno()).st_mode & 0o777)
                return

    def forget_paths(self):
        """Lake writes artifact paths into setup files, response files and trace logs."""
        for folder, _, names in os.walk(self.root / ".lake/build"):
            for name in names:
                if not name.endswith((".setup.json", ".trace", ".rsp")):
                    continue
                path = os.path.join(folder, name)
                with contextlib.suppress(FileNotFoundError):
                    stat = os.stat(path)
                    if stat.st_mtime < self.started - 2:
                        continue
                    text = pathlib.Path(path).read_text(errors="surrogateescape")
                    if str(self.dir) in text:
                        def write(part):
                            pathlib.Path(part).write_text(self.canonical(text), errors="surrogateescape")
                            os.utime(part, ns=(stat.st_atime_ns, stat.st_mtime_ns))
                        self.replace_output(path, write)

    def report(self):
        if os.environ.get("LAKE_CACHE_ISOLATE_STATS"):
            s = self.stats
            print(f"lake-cache-isolate: {s['copied']} artifacts, {s['bytes'] / 1e9:.2f} GB "
                  f"{'reflinked' if self.reflink else 'copied'}; seed {s['seed_s']:.1f} s; "
                  f"{s['published']} published, {s['publish_s']:.1f} s", file=sys.stderr, flush=True)


def attach(root, session):
    """The private cache of this process: the session's, or its own. None: Lake's cache is off."""
    if session and session.startswith("!"):
        raise IsolationError(session[1:])
    shared = None if session == "off" else shared_cache(root)
    return None if shared is None else PrivateCache(root, shared, session or None)


# ---- Commands ---------------------------------------------------------------------------------

def session(root, command):
    parent, private, received = os.getpid(), None, []
    env = dict(os.environ)
    child = None

    def forward(signum, _):
        received.append(signum)
        if child:
            with contextlib.suppress(OSError):
                child.send_signal(signum)
    old = replace_handlers(forward)
    try:
        try:
            private = attach(root, None)
            env[SESSION] = str(private.dir) if private else "off"
        except IsolationError as error:
            env[SESSION] = f"!{error}"  # gates that need no Lean still run; a step fails with this

        def prepare():
            for s, action in old.items():
                signal.signal(s, action)
            die_with_parent(parent)
        if not received:
            child = subprocess.Popen(command, env=env, preexec_fn=prepare)
            if received:  # before `child` was set
                child.send_signal(received[0])
            status = child.wait()
    finally:
        if private:
            private.close()
    if received:
        end_by(received[0])
    if status < 0:
        end_by(-status)
    return status


def step(root, targets, command, marker):
    if marker:
        die_with_parent(os.getppid())
    with interruptible():
        private = attach(root, marker)
        if private is None:
            return subprocess.run(command).returncode
        with private:
            private.seed(targets)
            before = private.mark()
            status = subprocess.run(command, env={**os.environ, **private.variables()}).returncode
            if status == 0:
                private.publish()
            else:
                private.discard(before)
            private.report()
    return status if status >= 0 else 128 - status


def main(argv):
    if "--" not in argv or argv[0] not in ("session", "step") or argv[-1] == "--":
        sys.exit(__doc__.split("\n\n")[1])
    split = argv.index("--")
    options, command = argv[1:split], argv[split + 1:]
    marker = os.environ.pop(SESSION, None)
    try:
        root = pathlib.Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).rstrip("\n"))
        if argv[0] == "session":
            return session(root, command)
        kinds = {"--defaults": default_targets, "--stubs": stub_targets,
                 "--task-goal": goal_targets, "--changed": changed_targets}
        targets, words = [], iter(options)
        for word in words:
            if word == "--target":
                targets.append(next(words, ""))
            elif word in kinds:
                targets += kinds[word](root)
            else:
                sys.exit(f"lake-cache-isolate: unknown option {word}")
        return step(root, targets if options else command_targets(root, command), command, marker)
    except IsolationError as error:
        print(f"lake-cache-isolate: {error}", file=sys.stderr)
        return 2
    except Interrupted as stop:
        end_by(stop.signum)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
