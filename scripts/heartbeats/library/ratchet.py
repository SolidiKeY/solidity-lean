#!/usr/bin/env python3
"""Heartbeat ratchet for the library modules (H1076): a checking-speed guard.

  ratchet.py build DIR TARGET...   lake build TARGET... and record heartbeats in DIR
  ratchet.py check DIR             compare what `build DIR` built with the baselines
  ratchet.py write DIR             update the baselines of the modules `build DIR` built
  ratchet.py write                 regenerate every baseline (builds what is not built)

`gate.sh touched` runs build and check when GATE_HEARTBEATS=1. After a merge, the
baselines are regenerated from the merged head and checked in:

  GATE_HEARTBEATS=1 GATE_LOGS=LOGS bash scripts/coord-tools/gate.sh touched
  python3 -B scripts/heartbeats/library/ratchet.py write LOGS/heartbeats

Baselines: Solidity/ and SolidityExamples/ beside this file, one line per module
of that library root: `Solidity/Solidity.Backend.tsv` holds `A.B<TAB>units` for
Solidity.Backend.A.B (units as in `maxHeartbeats`: raw / 1000, rounded; a file
per area keeps each under the 200 KB hygiene limit). Generated; never edit them.

`build` is the gate's own `lake build` with three more weak arguments (`-j1` and
`-DElab.async=false`, so kernel checking counts, and `--plugin` HeartbeatLinter),
given through a copy of lakefile.toml; they change neither a build hash nor the
`.olean` that the same arguments without the plugin produce. A module that fails this
way (a pinned `maxHeartbeats` proof can, since kernel checking now counts) is
built as the plain gate builds it. A required replay must still succeed.
The plugin's build output only identifies rebuilt modules.
For those modules, and for targets fetched by Lake, the sole measurement route
is Lean with the full Lake import setup and no outputs. DIR/records/<Module>.tsv holds first line, last
line, raw heartbeats, kind and name per command. DIR/records/<Module>.inputs.json
identifies the route, module and transitive import .olean hashes, toolchain,
observer, options and environment. The route excludes legacy mixed records from
the shared store beside Lake's artifact cache (or in $HEARTBEATS_STORE).
An uncached rebuilt module costs one additional elaboration. Import checks
are deliberately transient and replay again when check requests them.

Each run also writes DIR/environment.json: the toolchain by name and by the sha256 of
its binaries, the machine, the options and the LEAN_* variables Lean reads (paths and
LEAN_NUM_THREADS left out), and every record's inputs name it. `write` adds that
fingerprint as a third column to each row it writes, with the environment itself on a
`# environment FP JSON` header line; a row written before has two columns. `check`
compares a module only with a baseline measured under the same environment: under
another one it prints MISMATCH with the entries that differ, no heartbeat delta, and
fails (H10202: the factory runner measured 8366/8196 where every container route
measured 8201/8030 for one source, toolchain name and import closure).

`check` fails when a module exceeds its baseline by more than the tolerance
(GATE_HEARTBEATS_TOLERANCE percent, default TOLERANCE) and by more than FLOOR
units. In a module whose source the branch changed (against the merge base with
GATE_BASE, default origin/master), new and edited commands are set aside (they
only print) and the others together are held to the baseline. Decreases and new modules
only print. A required target without a complete
measurement fails the check, including after a plain build.
A module in GROWS_WITH_GOALS, or a submodule of one, holds `#goal_pin` rows (Pins.Stable
holds most of the Goals.Pins table). Its cost grows as pin rows are added or a pinned
goal's statement changes: `check` prints its delta as `grows-with-goals` and never
fails on it, so a slowdown there is reported, not caught; the land regenerates its
baseline (H10297).
A full `write` compiles what has no record one module at a time; HEARTBEATS_JOBS=N
runs N at once.

Lake runs against a private copy of its artifact cache, made for this run or, under
gate.sh, for the whole gate (scripts/coord-tools/lake-cache-isolate.py, H12608).
"""
import contextlib
import ctypes
import select
import signal
import stat
import struct
import threading
import weakref
import concurrent.futures, hashlib, importlib.util, itertools, json, os, pathlib, platform, re, shutil, subprocess, sys, tempfile, time

# Import drift, measured (hb3 result): 1290 modules rebuilt with unchanged source under six
# leaf merges moved by at most 0.7 units; under a merge that changed 72 widely imported
# files, 2 of 3200 rebuilt modules grew by more than 1% (1.5% and 1.7%), none by 2%.
ROUTE = "lean-full-setup-no-outputs-v5"
TOLERANCE = 2.0  # percent
FLOOR = 10  # units; a growth below this never fails
# Goal-pin modules, whose cost scales with their pin rows (H10297): reported, never a failure.
# Each entry also covers its submodules (Solidity.Goals.Pins.Stable).
# Modules whose IO definitions list the checkout with Git when a command runs them.
GIT_READERS = frozenset({"Solidity.Controls.ImportMetadata", "Solidity.Controls.VerifierPackageImports"})
# The reader that stores the listing in its .olean. Lake keys that artifact by the module's
# source and imports, so a cached one can hold the tables of another tree (H12531).
TABLES = "Solidity.Controls.VerifierPackageImports"
TABLES_CHECK = "#check_verifier_package_imports"  # the module's own comparison with the tree
TABLES_STALE = "verifier package import tables are stale"
GROWS_WITH_GOALS = frozenset({"Solidity.Goals.Pins", "Solidity.Examples.Goals.Pins"})
HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
ISOLATE = importlib.util.spec_from_file_location(
    "lake_cache_isolate", HERE.parent.parent / "coord-tools/lake-cache-isolate.py")
isolate = importlib.util.module_from_spec(ISOLATE)
ISOLATE.loader.exec_module(isolate)
CACHE = None  # the private Lake cache of this run (isolated); None when Lake's cache is off
ROOTS = ("Solidity", "SolidityExamples", "SolidityControls")
HEADER = "# generated by scripts/heartbeats/library/ratchet.py write; never edit by hand\n"
ENVIRONMENT = "# environment "  # a baseline file's header line: fingerprint, then the environment as JSON
# Variables named in the environment: the ones Lean or its loader read that can change a count.
# Paths differ per checkout and toolchain install and say nothing the binary hashes do not;
# LEAN_NUM_THREADS is overridden by -j1 (H10202 measurement: equal counts with it set or unset).
# LEAN_BUDGET_BASE is the base commit of scripts/lean-budget/check.py; neither Lean nor its
# loader reads it, and gate hosts set it differently (H11417).
UNRECORDED = {"LEAN", "LEAN_AR", "LEAN_BUDGET_BASE", "LEAN_CC", "LEAN_GITHASH", "LEAN_NUM_THREADS",
              "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"}


def grows_with_goals(module):
    """A module in GROWS_WITH_GOALS or below one (dot boundary: Pins.Stable, not PinsX)."""
    return any(module == m or module.startswith(m + ".") for m in GROWS_WITH_GOALS)


def lake_env():
    out = subprocess.check_output(["lake", "env"], cwd=ROOT, text=True)
    return dict(line.split("=", 1) for line in out.splitlines() if "=" in line)


HEADER_WORD = re.compile(r"(?:public|meta|all|runtime)$")


def header_imports(text):
    """The modules a Lean header imports; stops at the first command after the header.
    Handles nested block comments and line comments anywhere in the header."""
    out, depth, i, n = [], 0, 0, len(text)
    words = []
    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                i += 1
            continue
        if text.startswith("/-!", i) or text.startswith("/--", i):
            break  # a doc comment is a command: the header has ended
        if text.startswith("/-", i):
            depth, i = 1, i + 2
            continue
        if text.startswith("--", i):
            i = text.find("\n", i)
            i = n if i < 0 else i
            continue
        if text[i].isspace():
            i += 1
            continue
        j = i
        while j < n and not text[j].isspace() and not text.startswith("--", j) and not text.startswith("/-", j):
            j += 1
        words.append(text[i:j])
        i = j
    # `[public] [meta] import [all] Name`, one module per `import`
    expect = False
    for word in words:
        if word in ("prelude", "module") and not out and not expect:
            continue
        if word == "import":
            expect = True
        elif HEADER_WORD.match(word):
            continue
        elif expect:
            out.append(word)
            expect = False
        else:
            break
    return out


def source_dirs():
    """The source directories of the package's libraries (srcDir, default the root)."""
    found = re.findall(r'(?m)^srcDir\s*=\s*"([^"]+)"', (ROOT / "lakefile.toml").read_text())
    return [ROOT] + [ROOT / d for d in dict.fromkeys(found) if d not in (".", "")]


def module_file(name, dirs):
    """The file of a module of this package, or None (a toolchain module)."""
    for d in dirs:
        path = d / source(name)
        if path.is_file():
            return path
    return None


def import_closure(module, graph, dirs=None, watch=None):
    """Every module of this package that module imports, directly or not (memo in graph).
    Toolchain modules (Init, Std, Lean, ...) have no file here; LEAN_GITHASH names them."""
    dirs = source_dirs() if dirs is None else dirs
    seen, stack = set(), [module]
    while stack:
        current = stack.pop()
        if current not in graph:
            path = module_file(current, dirs)
            if path and watch:
                for directory in dirs:
                    candidate = directory / source(current)
                    for parent in candidate.parents:
                        watch(parent)
                        if parent == ROOT:
                            break
                    watch(candidate)
                    if candidate == path:
                        break
            try:
                graph[current] = header_imports(path.read_text()) if path else []
            except OSError:
                graph[current] = []
        for name in graph[current]:
            if name not in seen and module_file(name, dirs):
                seen.add(name)
                stack.append(name)
    seen.discard(module)
    return seen


class DirectoryMoves:
    """A restored ancestor rename need not change any descendant's ctime."""

    def __init__(self):
        self.libc = ctypes.CDLL(None, use_errno=True)
        self.fd = self.libc.inotify_init1(os.O_CLOEXEC | os.O_NONBLOCK)
        if self.fd < 0:
            raise OSError(ctypes.get_errno(), "heartbeats: cannot monitor input directories")
        weakref.finalize(self, os.close, self.fd)

    def watch(self, directory):
        # IN_MOVE_SELF | IN_DELETE_SELF. Unrelated sibling writes, notably
        # in /tmp, must not invalidate the snapshot.
        if self.libc.inotify_add_watch(self.fd, os.fsencode(directory), 0xC00) < 0:
            raise OSError(ctypes.get_errno(), "heartbeats: cannot watch directory", directory)

    def verify(self):
        events = select.poll()
        events.register(self.fd, select.POLLIN)
        if events.poll(0):
            raise ValueError("heartbeats: measurement input changed: directory moved")


class NameWatch:
    """Changes of chosen names in a directory, ignoring its other entries."""

    NAME_EVENTS = 0x100 | 0x200 | 0x40 | 0x80 | 0x400 | 0x800
    MOVED_FROM = 0x40
    MOVED_TO = 0x80
    MODIFY = 0x02
    CLOSE_WRITE = 0x08
    OPEN = 0x20
    CONFIG_EDITS = MODIFY | 0x04 | CLOSE_WRITE  # modify, attrib, close_write
    MASK_ADD = 0x20000000

    def __init__(self):
        self.libc = ctypes.CDLL(None, use_errno=True)
        self.fd = self.libc.inotify_init1(os.O_CLOEXEC | os.O_NONBLOCK)
        if self.fd < 0:
            raise OSError(ctypes.get_errno(), "heartbeats: cannot monitor Git metadata")
        weakref.finalize(self, os.close, self.fd)
        self.names = {}
        self.changed = None
        self.configs = {}
        self.config_inodes = {}
        self.config_locks = {}
        self.config_opens = set()
        self.replaced = set()
        self.verify_lock = threading.Lock()
        self.unwatched = set()

    def add_watch(self, path, mask):
        wd = self.libc.inotify_add_watch(self.fd, os.fsencode(path), mask | self.MASK_ADD)
        if wd < 0:
            raise OSError(ctypes.get_errno(), "heartbeats: cannot watch Git metadata", path)
        return wd

    def watch(self, directory, name, shared_config=False):
        mask = self.NAME_EVENTS | (self.CONFIG_EDITS | self.OPEN if shared_config else 0)
        wd = self.add_watch(directory, mask)
        name = os.fsencode(name)
        self.names.setdefault(wd, set()).add(name)
        return wd, name

    def config_state(self, key, path):
        # Watch the inode as well, so writes via an already open descriptor
        # are seen even when they do not generate a directory event.
        # O_PATH pins the inode without emitting the open event we use to
        # detect consumers of the replacement before it has an inode watch.
        fd = os.open(path, os.O_PATH | os.O_NOFOLLOW)
        try:
            info = os.fstat(fd)
            if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
                self.reject(path)
            opened = pathlib.Path("/proc/self/fd") / str(fd)
            wd = self.add_watch(opened, self.MODIFY)
            self.config_inodes[wd] = path
            if key in self.unwatched:
                # Refuse any open through the shared config name before its
                # inode watch was installed. Final bytes cannot validate
                # what Git could have read through that name earlier.
                self.read_events()
                self.unwatched.remove(key)
            digest = file_sha256(opened)
            stamp = stat_stamp(info)
        finally:
            os.close(fd)
        if stat_stamp(path.lstat()) != stamp:
            self.reject(path)
        return stamp, (info.st_mode, info.st_uid, info.st_gid, digest)

    def watch_config(self, path):
        key = self.watch(path.parent, path.name, shared_config=True)
        if key in self.configs:
            return
        self.configs[key] = (path, self.config_state(key, path))
        self.config_locks[key[0]] = None
        # The baseline must predate any substitution we let through.
        self.read_events()
        if key in self.replaced:
            self.reject(path)

    def reject(self, path):
        self.changed = path
        raise ValueError(f"heartbeats: measurement input changed: Git metadata {self.changed}")

    def read_events(self):
        while self.changed is None:
            try:
                data = os.read(self.fd, 65536)
            except BlockingIOError:
                break
            offset = 0
            while offset < len(data):
                wd, mask, cookie, size = struct.unpack_from("iIII", data, offset)
                name = data[offset + 16:offset + 16 + size].rstrip(b"\0")
                offset += 16 + size
                key = wd, name
                if mask & 0x4000:  # IN_Q_OVERFLOW
                    self.reject("event queue overflow")
                if wd in self.config_inodes and mask & self.MODIFY:
                    self.reject(self.config_inodes[wd])
                if mask & 0x8000:  # IN_IGNORED
                    self.config_inodes.pop(wd, None)
                if wd in self.names and mask & 0xC00:
                    self.reject("directory moved")
                if wd in self.config_locks and name == b"config.lock":
                    if mask == self.CLOSE_WRITE:
                        self.config_locks[wd] = 0  # Git closed the staged write.
                        self.config_opens.discard(wd)
                    elif mask == self.MOVED_FROM and self.config_locks[wd] == 0:
                        self.config_locks[wd] = cookie
                    elif mask & self.NAME_EVENTS:
                        self.config_locks[wd] = None
                if key in self.configs:
                    path = self.configs[key][0]
                    if mask == self.OPEN:
                        if key in self.unwatched:
                            self.reject(f"{path} opened before its replacement was watched")
                        if self.config_locks[wd] is not None:
                            self.config_opens.add(wd)
                        continue
                    # Check Git's lockfile publication. A second unverified
                    # publication can hide changed bytes in an intermediate file.
                    if (mask != self.MOVED_TO or not cookie or cookie != self.config_locks[wd]
                            or key in self.replaced):
                        self.reject(path)
                    # A consumer can open the new pathname before the rename
                    # notification is queued. Also cover opens since the
                    # staged lockfile was closed.
                    if wd in self.config_opens:
                        self.reject(f"{path} opened during lockfile publication")
                    self.config_locks[wd] = None
                    self.replaced.add(key)
                    self.unwatched.add(key)
                elif name in self.names.get(wd, ()) and mask & self.NAME_EVENTS:
                    self.reject(os.fsdecode(name))
        if self.changed is not None:
            self.reject(self.changed)

    def verify(self):
        # Replay workers share the event queue and the observed config state.
        with self.verify_lock:
            self.verify_names()

    def verify_names(self):
        self.read_events()
        # A rename may arrive during the stat pass. Take a new observation
        # for it before accepting, with a bound on concurrent churn.
        for _ in range(2):
            for key, (path, (stamp, identity)) in self.configs.items():
                current = stat_stamp(path.lstat())
                self.read_events()
                if key in self.replaced:
                    current, found = self.config_state(key, path)
                    self.read_events()
                    if current[:2] == stamp[:2] or found != identity:
                        self.reject(path)
                    self.configs[key] = (path, (current, found))
                    self.replaced.remove(key)
                elif current != stamp:
                    self.reject(path)
            self.read_events()
            if not self.replaced:
                return
        self.reject("shared config changed during verification")


def olean_hashes(value):
    """The .olean content hashes in one output entry of Lake's input map."""
    found = value.get("o") if isinstance(value, dict) else None
    return {str(h) for h in (found if isinstance(found, list) else [found])}


def read_input_map(path):
    """Lake's input map: one `[input hash, outputs]` per line."""
    return dict(isolate.read_entries(path).values())


class Tools:
    """The toolchain, the compiled plugin and the record store."""

    # What Lake runs with besides the inherited environment (current_tables sets it).
    lake_vars = {}

    def __init__(self):
        # lake env reports overrides only. Snapshot the inherited values once
        # so the fingerprint and the compiler see the same effective variables.
        import tomllib
        protected_configuration(tomllib.loads((ROOT / "lakefile.toml").read_text()))
        self.env = {**os.environ, **lake_env()}
        self.env.pop("HEARTBEATS_BOUNDARY_NONCE", None)
        self.env["LEAN_NUM_THREADS"] = "1"
        self.lean = str((ROOT / self.env["LEAN"]).resolve(strict=True))
        self.startup = compiler_stamps(self.lean)
        source = (HERE / "HeartbeatLinter.lean").read_bytes()
        key = hashlib.sha256(source + self.env.get("LEAN_GITHASH", "").encode()).hexdigest()[:16]
        self.graph = {}
        self.moves = DirectoryMoves()
        self.stamps, self.links, self.link_paths = {}, {}, set()
        self.git_files, self.git_names_watch = {}, None
        self.paths = {}
        self.setups = {}
        self.others = None
        cache = os.environ.get("HEARTBEATS_STORE") or (
            os.path.join(self.env["LAKE_CACHE_DIR"], "heartbeats") if self.env.get("LAKE_CACHE_DIR")
            else str(ROOT / ".lake/build/heartbeats"))
        self.store_root = ROOT / cache
        self.store = self.store_root / key
        self.plugin = self.store / "HeartbeatLinter.so"
        if not self.plugin.exists():
            self.store.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=self.store) as tmp:
                c, so = os.path.join(tmp, "HeartbeatLinter.c"), os.path.join(tmp, "HeartbeatLinter.so")
                subprocess.check_call([self.lean, f"--root={HERE}", "-c", c, str(HERE / "HeartbeatLinter.lean")])
                leanc = os.path.join(os.path.dirname(self.lean), "leanc")
                subprocess.check_call([leanc, "-shared", "-DLEAN_EXPORTING", "-o", so, c])
                os.replace(so, self.plugin)
        self.weak = weak_args()
        self.args = ["-j1", "-DElab.async=false", f"--plugin={self.plugin}"]
        # What a count depends on besides the source and the imports, without local paths.
        self.options = self.weak + ["-j1", "-DElab.async=false", f"--plugin=HeartbeatLinter@{key}"]

    def loader_tokens(self, value, origin):
        # glibc scans the original string once. Dollars in substituted
        # directory names and unknown tokens are ordinary filename bytes.
        tokens = {"ORIGIN": str(origin)}
        if re.search(r"\$\{?(?:LIB|PLATFORM)", value):
            interpreter = elf_interpreter(self.lean)
            if interpreter:
                try:
                    diagnostics = subprocess.check_output([str(interpreter), "--list-diagnostics"],
                                                          cwd=ROOT, env={}, text=True, stderr=subprocess.DEVNULL)
                except subprocess.CalledProcessError as error:
                    # glibc before 2.33 cannot report its $LIB and $PLATFORM expansions.
                    raise ValueError("heartbeats: the loader cannot report $LIB/$PLATFORM "
                                     "(ld.so --list-diagnostics needs glibc 2.33)") from error
                for token, key in (("LIB", "dl_dst_lib"), ("PLATFORM", "dl_platform")):
                    match = re.search(rf'^{key}="([^"]+)"$', diagnostics, re.M)
                    if match:
                        tokens[token] = match[1]
        return re.sub(r"\$(?:\{(ORIGIN|LIB|PLATFORM)\}|(ORIGIN|LIB|PLATFORM)(?![a-zA-Z0-9_]))",
                      lambda m: tokens.get(m[1] or m[2], m[0]), value)

    def loader_environment(self, child):
        # Environment tokens refer to the executable, even for a plugin.
        # In contrast, ELF RUNPATH tokens refer to the declaring binary.
        env = child.copy()
        for key in ("LD_LIBRARY_PATH", "LD_PRELOAD"):
            if key in env:
                env[key] = self.loader_tokens(env[key], pathlib.Path(self.lean).parent)
        return env

    def native_dependencies(self, binary, env, prior=()):
        """Resolve ELF dependencies under the replay loader settings, including preloads."""
        # Query the kernel-selected interpreter directly. ldd can substitute
        # its own loader and warn on perfectly readable non-executable DSOs.
        interpreter = elf_interpreter(self.lean)
        with contextlib.ExitStack() as stack:
            aliases = {}

            def literal(path):
                # --preload and --library-path parse lists. Use descriptors
                # for names containing delimiters and restore logical paths
                # before recording the result.
                if not re.search(r"[ :;$]", str(path)):
                    return str(path)
                fd = os.open(path, os.O_PATH)
                stack.callback(os.close, fd)
                aliases[fd] = str(path)
                return f"/proc/self/fd/{fd}"

            if interpreter:
                yield interpreter
                command = [str(interpreter), "--list"]
                child = env.copy()
                if str(binary) != self.lean:
                    # Probe the literal DSO (including its own $ORIGIN) in
                    # the presence of Lean's already mapped SONAMEs. Resolve
                    # preloads once in executable context, before token expansion.
                    mapped = itertools.chain(self.native_dependencies(self.lean, env), prior)
                    preload = [literal(p) for p in dict.fromkeys(mapped)
                               if not p.samefile(interpreter) and not p.samefile(binary)]
                    child.pop("LD_PRELOAD", None)
                    if preload:
                        command.extend(["--preload", ":".join(preload)])
                    if "LD_LIBRARY_PATH" in child:
                        directories = [ROOT / self.loader_tokens(item, pathlib.Path(self.lean).parent)
                                       for item in re.split("[:;]", child["LD_LIBRARY_PATH"])]
                        child["LD_LIBRARY_PATH"] = ":".join(literal(d) for d in directories if d.is_dir())
            else:
                command = ["ldd"]
                child = self.loader_environment(env)
            output = subprocess.check_output([*command, str(binary)], env=child, cwd=ROOT, text=True,
                                             pass_fds=tuple(aliases), stderr=subprocess.STDOUT)
            output = re.sub(r"/proc/self/fd/(\d+)(?=/| \(|')", lambda m: aliases.get(int(m[1]), m[0]), output)
        lines = []
        for line in output.splitlines():
            # glibc warns about and skips a missing or wrong-class preload
            # (common in multilib lists). Lean runs with it skipped too;
            # watch the name so a later loadable file changes the snapshot.
            ignored = re.fullmatch(r"ERROR: ld\.so: object '(.+)' from (?:LD_PRELOAD|--preload|"
                                   r"/etc/ld\.so\.preload) cannot be preloaded \(.*\): ignored\.", line)
            if ignored:
                self.watch_skipped_preload(ignored[1], env)
            else:
                lines.append(line)
        if interpreter and "\n".join(lines).strip() == "statically linked":
            return  # A DSO with no DT_NEEDED entries.
        for line in lines:
            match = re.fullmatch(r"\s*(.+) \(0x[0-9a-fA-F]+\)", line)
            if not match:
                raise ValueError(f"heartbeats: unresolved native dependency of {binary}: {line}")
            entry = match[1]
            if entry in ("linux-vdso.so.1", "linux-gate.so.1"):
                continue
            name = entry.split(" => ", 1)[-1]
            path = ROOT / name
            if not path.is_file():
                raise ValueError(f"heartbeats: unresolved native dependency of {binary}: {line}")
            # The probed DSO is hashed independently of its dependencies.
            if not interpreter or path != ROOT / binary:
                yield path

    def watch_skipped_preload(self, name, env):
        """Watch every place a skipped preload could later be found."""
        name = self.loader_tokens(name, pathlib.Path(self.lean).parent)
        if "/" in name:
            self.watch(ROOT / name)
            return
        directories = [ROOT / self.loader_tokens(item, pathlib.Path(self.lean).parent)
                       for item in re.split("[:;]", env.get("LD_LIBRARY_PATH", "")) if item]
        interpreter = elf_interpreter(self.lean)
        if interpreter:
            usage = subprocess.run([str(interpreter), "--help"], cwd=ROOT, env={}, text=True,
                                   capture_output=True).stdout
            directories += [pathlib.Path(d) for d in
                            re.findall(r"^\s+(/\S*) \(system search path\)$", usage, re.M)]
        for directory in directories:
            self.watch(directory / name)
            caps = directory / "glibc-hwcaps"
            self.watch(caps)
            if caps.is_dir():
                for subdir in caps.iterdir():
                    self.watch(subdir / name)

    def watch_links(self, path):
        # Follow the full chain, not only lexical ancestors. A missing target
        # can briefly become loadable without changing the symlink itself.
        if path in self.link_paths:
            return
        self.link_paths.add(path)
        if path.parent != path:
            self.watch_links(path.parent)
        if path.is_dir():
            if not hasattr(self, "moves"):
                self.moves = DirectoryMoves()
            self.moves.watch(path)
        if path.is_symlink():
            self.links.setdefault(path, stat_stamp(path.lstat()))
            target = path.parent / path.readlink()
            self.watch(target.parent)
            self.watch(target)

    def shared_roots(self):
        """Caches every build on the host writes to (H11425): the Lake cache and the record store."""
        roots = getattr(self, "_shared_roots", None)
        if roots is None:
            roots = []
            if getattr(self, "env", {}).get("LAKE_CACHE_DIR"):
                roots.append(ROOT / self.env["LAKE_CACHE_DIR"])
            if getattr(self, "store_root", None) is not None:
                roots.append(self.store_root)
            roots = self._shared_roots = [pathlib.Path(os.path.realpath(r)) for r in roots]
        return roots

    def stamp_of(self, path):
        """A file's stamp; for an entry of a shared cache, its content only.

        Concurrent builds add cache entries and hard-link or touch existing
        ones (directory mtime, file ctime) without changing their bytes."""
        real = pathlib.Path(os.path.realpath(ROOT / path))
        if any(real == r or real.is_relative_to(r) for r in self.shared_roots()):
            if real.is_dir():
                return ("shared directory",)
            return ("shared", os.stat(real).st_size, file_sha256(real))
        return file_stamp(path)

    def watch(self, path):
        # Even if the entry disappears again, its parent retains a new ctime.
        self.watch_links(path)
        while not path.exists():
            path = path.parent
        if path not in self.stamps:
            self.stamps[path] = self.stamp_of(path)

    def watch_loader(self, binary, child):
        """Detect transient search-path entries that two ldd calls alone miss."""
        binary = ROOT / binary
        paths = []
        if "LD_LIBRARY_PATH" in child:
            paths.append((child["LD_LIBRARY_PATH"], pathlib.Path(self.lean).parent, "[:;]"))
        with binary.open("rb") as stream:
            elf = stream.read(4) == b"\x7fELF"
        if elf:
            dynamic = subprocess.check_output(["readelf", "-d", str(binary)], cwd=ROOT,
                                              env={"PATH": os.defpath, "LC_ALL": "C"}, text=True)
            paths.extend((value, binary.parent, ":") for value in
                         re.findall(r"\((?:RUNPATH|RPATH)\).*?\[(.*)\]", dynamic))
        for value, origin, separator in paths:
            for entry in re.split(separator, value):
                entry = self.loader_tokens(entry, origin)
                directory = ROOT / entry
                self.watch(directory)
                self.loader_dirs.add(directory)
                caps = directory / "glibc-hwcaps"
                self.watch(caps)
                if caps.is_dir():
                    for subdir in caps.iterdir():
                        # A dangling link can become a usable search directory
                        # and disappear again without touching the link itself.
                        self.watch(subdir)
                        if subdir.is_dir():
                            self.loader_dirs.add(subdir)

    def resolved_dependencies(self, binary, child, prior=()):
        self.watch_loader(binary, child)
        paths = tuple(self.native_dependencies(binary, child, prior) if prior else
                      self.native_dependencies(binary, child))
        for path in paths:
            if path not in self.watched:
                self.watch_loader(path, child)
                self.watched.add(path)
        # An existing incompatible candidate can be overwritten and restored
        # in place without touching its containing directory.
        for path in paths:
            self.watch(path)
            for directory in self.loader_dirs:
                candidate = directory / path.name
                if candidate.is_file() or candidate.is_symlink():
                    self.watch(candidate)
        self.resolutions[(binary, prior) if prior else binary] = (child, paths)
        return paths

    def watched_files(self, root, kind):
        # Lean follows linked directories. Preserve logical names and fail on cycles.
        self.watch(root)
        pending = [(root, set())] if root.is_dir() else []
        while pending:
            directory, parents = pending.pop()
            resolved = directory.resolve(strict=True)
            if resolved in parents:
                raise ValueError(f"heartbeats: cyclic {kind} directory: {directory}")
            self.watch(directory)
            for path in directory.iterdir():
                if path.is_symlink():
                    self.watch(path)
                if path.is_dir():
                    pending.append((path, parents | {resolved}))
                else:
                    yield path

    def compiler_files(self):
        lib = pathlib.Path(self.lean).parent.parent / "lib/lean"
        return {path for path in self.watched_files(lib, "compiler")
                if ".olean" in path.suffixes or path.suffix in (".ir", ".so")}

    def compiler_inputs(self, child):
        # The setup pins project imports. Lean can also load toolchain modules
        # (including private parts and IR) by search. Hash that tree once per run.
        lib = pathlib.Path(self.lean).parent.parent / "lib/lean"
        self.watched = set()
        self.loader_dirs = set()
        self.watch(lib.parent.parent)
        self.watch(lib.parent)
        self.watch(pathlib.Path(self.lean).parent)
        self.watch(self.plugin.parent)
        self.watch_links(pathlib.Path(self.lean))
        self.watch_links(self.plugin)
        for config in ("/etc/ld.so.cache", "/etc/ld.so.preload"):
            self.watch(pathlib.Path(config))
        self.compiler_tree = self.compiler_files()
        # Key the common runtime separately. Per-module native dependencies
        # belong only to modules loading them, independent of query batch size.
        # Lean.loadPlugin resolves the path before dlopen, so the real
        # directory determines $ORIGIN. Keep the lexical path for argv.
        self.observer_binary = self.plugin.resolve(strict=True)
        runtime = {self.lean, self.plugin, *self.compiler_tree}
        for binary in (self.lean, self.observer_binary):
            runtime.update(self.resolved_dependencies(binary, child))
        hashes = {str(p): self.digest(p) for p in runtime}
        # Use the exact bytes hashed for replay for the portable identity too.
        # A compiler replaced since Tools construction invalidates the run.
        current = environment(self.lean, child.get("LEAN_GITHASH", ""), self.options,
                              child, digest=lambda p: hashes[str(p)])
        if self.startup != compiler_stamps(self.lean):
            raise ValueError("heartbeats: compiler changed since environment capture")
        for path in self.resolutions[self.lean][1]:
            expected = current["binaries"].get(f"lib/lean/{path.name}")
            if expected and hashes[str(path)] != expected:
                raise ValueError(f"heartbeats: compiler library shadowed: {path}")
        # Paths select the local cache entry. Portable comparisons depend on
        # the selected bytes, including preloads outside the install prefix.
        current["runtime"] = {
            "modules": fingerprint({str(p.relative_to(lib)): hashes[str(p)] for p in self.compiler_tree}),
            "observer": hashes[str(self.plugin)],
            "interpreter": str(elf_interpreter(self.lean) or ""),
            "loader": [[[p.name, hashes[str(p)]] for p in self.resolutions[binary][1]]
                       for binary in (self.lean, self.observer_binary)]}
        self.environment = current
        self.observer_path = self.plugin
        # Store locations differ across fresh baseline and factory runs.
        # Bind the observer bytes and actual resolution, not its cache path.
        return fingerprint({"files": {k: v for k, v in hashes.items() if k != str(self.plugin)},
                            "observer": hashes[str(self.plugin)],
                            "loader": [list(map(str, self.resolutions[b][1]))
                                       for b in (self.lean, self.observer_binary)]})

    def digest(self, path):
        # A rename of the containing directory and its restoration leave
        # the file inode untouched, including for Lake and direct preloads.
        self.watch((ROOT / path).parent)
        self.watch_links(ROOT / path)
        stamp = self.stamp_of(path)
        if stamp[0] == "shared":
            result = stamp[2]  # bound by content: the hash is the stamp
        else:
            result = file_sha256(path)
            if stamp != file_stamp(path):
                raise ValueError(f"heartbeats: changed while hashing: {path}")
        self.stamps.setdefault(path, stamp)
        return result

    @staticmethod
    def git_sources(child, classifier_env=None):
        # ImportMetadata launches python3 -c. Let that interpreter coerce
        # LC_CTYPE, decode stdout and translate newlines just as tree() does.
        command = ["git", "ls-files", "-co", "--exclude-standard"]
        def read(argv):
            return subprocess.check_output(argv, cwd=ROOT, env=child,
                                           stdin=subprocess.DEVNULL, stderr=subprocess.PIPE)

        broad = read(command).decode("utf-8")
        # Match the empty preview argument in ImportMetadata. Capture the
        # environment from the very Python process that starts Git.
        restricted, actual = json.loads(read(["python3", "-c",
            "import json, os, subprocess\n"
            f"result = subprocess.run({command + ['--', 'Solidity']!r}, capture_output=True, "
            "text=True, check=True)\nprint(json.dumps([result.stdout, dict(os.environ)]))", ""]))
        if classifier_env is not None:
            classifier_env.update(actual)
        return tuple([name for name in listing.split("\n") if name.endswith(".lean")]
                     for listing in (broad, restricted))

    def watch_git(self, path, shared_config=False):
        """Bind a file inside a Git directory without stamping the directory.

        The common Git directory is shared with concurrent fetches, ref updates
        and worktree commands that cannot change what ls-files reports (H11421).
        A file that appears, disappears or changes bytes still changes the
        snapshot; an ancestor rename is still caught by the move monitor."""
        path = ROOT / path
        self.watch_links(path)
        if getattr(self, "git_files", None) is None:
            self.git_files = {}
        if path in self.git_files:
            return
        if getattr(self, "git_names_watch", None) is None:
            self.git_names_watch = NameWatch()
        if shared_config and path.is_file() and not path.is_symlink() and path.stat().st_nlink == 1:
            self.git_names_watch.watch_config(path)
            return
        # Creation, deletion or replacement of this very name, even if undone.
        parent = path.parent
        while not parent.is_dir():
            path, parent = parent, parent.parent
        self.git_names_watch.watch(parent, path.name)
        # In-place writes to an existing file (not a directory: a fetch
        # writes refs and objects inside the shared directory).
        self.git_files[path] = file_stamp(path) if path.is_file() else None

    def git_metadata(self, child, program):
        # In a linked worktree these can be in different Git directories.
        metadata = {}
        dirs = []
        for flag in ("--absolute-git-dir", "--git-common-dir"):
            location = subprocess.check_output(["git", "rev-parse", flag], cwd=ROOT, env=child,
                                               stdin=subprocess.DEVNULL, stderr=subprocess.PIPE)
            dirs.append((ROOT / os.fsdecode(location.removesuffix(b"\n"))).resolve())

        def watch(path):
            path = ROOT / path
            resolved = path.parent.resolve() / path.name
            if any(resolved == d or resolved.is_relative_to(d) for d in dirs):
                self.watch_git(path, shared_config=resolved == dirs[1] / "config")
            else:
                self.watch(path)

        # Linked worktrees can redirect both the per-worktree and shared paths.
        watch(ROOT / ".git")
        for name in ("index", "info/exclude", "config", "config.worktree",
                     "commondir", "gitdir", "HEAD"):
            location = subprocess.check_output(["git", "rev-parse", "--git-path", name],
                                               cwd=ROOT, env=child, stdin=subprocess.DEVNULL,
                                               stderr=subprocess.PIPE)
            path = ROOT / os.fsdecode(location.removesuffix(b"\n"))
            watch(path)
            metadata[name] = str(path)
        # Git can read global ignores and included configuration outside the
        # worktree. Watch their origins without recording any config values.
        def git_config(*args):
            output = subprocess.check_output(["git", "config", "--null", *args], cwd=ROOT, env=child,
                                             stdin=subprocess.DEVNULL, stderr=subprocess.PIPE)
            return os.fsdecode(output)

        # An empty system config produces no --show-origin entries. Cover
        # distribution and prefix-relative installations even before creation.
        for variable in ("GIT_CONFIG_SYSTEM", "GIT_CONFIG_GLOBAL"):
            result = subprocess.run(["git", "var", variable], cwd=ROOT, env=child,
                                    stdin=subprocess.DEVNULL, capture_output=True)
            if child.get(variable):
                watch(ROOT / child[variable])
            if result.returncode == 0:
                value = os.fsdecode(result.stdout.removesuffix(b"\n"))
                for name in ([value] if variable == "GIT_CONFIG_SYSTEM" else value.split("\n")):
                    if name:
                        watch(ROOT / name)
                        if variable == "GIT_CONFIG_GLOBAL" and pathlib.Path(name).name == "config":
                            watch((ROOT / name).with_name("ignore"))
            elif result.returncode not in (1, 129):
                result.check_returncode()
        # Older Git versions do not expose GIT_CONFIG_SYSTEM through var.
        prefix = program.resolve().parent.parent

        def prefixes():
            exec_path = subprocess.check_output([str(program), "--exec-path"], cwd=ROOT, env=child,
                                                stdin=subprocess.DEVNULL, stderr=subprocess.PIPE)
            core = ROOT / os.fsdecode(exec_path.removesuffix(b"\n"))
            return dict.fromkeys((prefix, core.parent.parent, core.resolve().parent.parent))
        for path in (pathlib.Path("/etc/gitconfig"), prefix / "etc/gitconfig"):
            watch(path)
        home = child.get("HOME")
        if child.get("XDG_CONFIG_HOME"):
            xdg = ROOT / child["XDG_CONFIG_HOME"] / "git"
            watch(xdg / "config")
            watch(xdg / "ignore")
        config = git_config("--show-origin", "--list", "--includes").split("\0")
        for origin, entry in zip(config[::2], config[1::2]):
            if not origin.startswith("file:"):
                continue
            path = ROOT / origin[5:]
            watch(path)
            # Empty and absent includes have no origin rows of their own.
            key, _, value = entry.partition("\n")
            if value and re.fullmatch(r"include(?:if\..*)?\.path", key, re.I):
                if value.startswith("~/") and home:
                    included = ROOT / home / value[2:]
                elif value.startswith("%(prefix)/"):
                    # Git's install prefix: cover the program's and the exec path's.
                    for base in prefixes():
                        watch(base / value[len("%(prefix)/"):])
                    continue
                else:
                    included = path.parent / pathlib.Path(value).expanduser()
                watch(included)
        if home:
            watch(ROOT / home / ".gitconfig")
            watch(ROOT / home / ".config/git/config")
        default = str(ROOT / home / ".config/git/ignore") if home else ""
        excludes = git_config("--path", "--default", default, "--get", "core.excludesFile").removesuffix("\0")
        if excludes:
            watch(ROOT / excludes)
        return metadata

    def import_inventory(self, child):
        """Mirror the Git view of VerifierPackageImports and cover ImportMetadata's source search."""
        classifier_env = {}
        names = self.git_sources(child, classifier_env)

        def resolve(tool, env):
            search = os.pathsep.join(str(ROOT / d) for d in os.get_exec_path(env))
            program = shutil.which(tool, path=search)
            if not program:
                raise ValueError(f"heartbeats: cannot resolve replay {tool}")
            for directory in search.split(os.pathsep):
                candidate = pathlib.Path(directory) / tool
                self.watch(candidate)
                if candidate == pathlib.Path(program):
                    break
            return pathlib.Path(program)

        programs = {tool: resolve(tool, child) for tool in ("git", "python3", "sha256sum")}
        metadata = [self.git_metadata(child, programs["git"])]
        if classifier_env != child:
            programs["classifier_git"] = resolve("git", classifier_env)
            metadata.append(self.git_metadata(classifier_env, programs["classifier_git"]))
        # Cover the full source trees instead of approximating Lean.parseImports'.
        # Keep directory membership too: findLean selects the first package root,
        # even when the requested submodule is absent there.
        src = pathlib.Path(self.lean).parent.parent / "src/lean"
        roots = [ROOT, ROOT / "vendor/LeanTeX",
                 *(ROOT / d for d in child.get("LEAN_SRC_PATH", "").split(os.pathsep)),
                 src / "lake", src]
        sources, directories = {}, {}
        for root in roots:
            if not root.is_dir():
                self.watch(root)
        pending = list(dict.fromkeys(roots))
        while pending:
            directory = pending.pop()
            if directory in directories or not directory.is_dir():
                continue
            resolved = directory.resolve(strict=True)
            if resolved == getattr(self, "scratch", None):
                raise ValueError("heartbeats: replay scratch is reachable from source inventory")
            directories[directory] = str(resolved)
            self.watch(directory)
            if resolved != directory:
                pending.append(resolved)
                continue
            for path in directory.iterdir():
                if path.is_symlink():
                    self.watch(path)
                if path.name == ".gitignore" and path.is_file():
                    self.watch(path)
                if path.suffix == ".lean" and path.is_file():
                    sources[str(path)] = self.digest(path)
                elif path.is_dir() and not path.name.startswith(".") and path != getattr(self, "store_root", None):
                    # Module components never start with a dot, so findLean
                    # cannot select .git, .lake or the record store; their
                    # churn (index locks, publication) is not a source input.
                    # Git-listed files there are still hashed below.
                    pending.append(path)
        for name in itertools.chain.from_iterable(names):
            path = ROOT / name
            if str(path) not in sources and path.is_file():
                sources[str(path)] = self.digest(path)
        identities = {tool: [str(path), str(path.resolve(strict=True)), self.digest(path)]
                      for tool, path in programs.items()}
        classifier = self.digest(ROOT / "scripts/coord-tools/controls-classify.py")
        self.verify_git_names()
        if self.git_sources(child) != names:
            raise ValueError("heartbeats: Git inventory changed while hashing")
        self.git_names = names
        return fingerprint({
            "listed": names,
            "directories": {str(k): v for k, v in directories.items()},
            "sources": sources, "programs": identities, "metadata": metadata,
            "classifier": classifier})

    def external_inputs(self, path, inventories, child, git_reader=False):
        """Elaborators read fixtures independently of Lake's import graph."""
        text = path.read_text()
        result = {}
        # The source-units checks interpolate filenames. Include the whole
        # fixture collection, including sibling JSON and command policies.
        if any(token in text for token in ("solc_", ".json", ".txt", "include_str", "include_bytes")):
            if "fixtures" not in inventories:
                files = {}
                for root in (ROOT / "tests", ROOT / "Solidity"):
                    for entry in self.watched_files(root, "fixture"):
                        if entry.suffix in (".json", ".txt", ".sol") and entry.is_file():
                            files[str(entry.relative_to(ROOT))] = self.digest(entry)
                inventories["fixtures"] = fingerprint(files)
            result["fixtures"] = inventories["fixtures"]
        # Direct literal reads, including ProofTree's source lookup and paths
        # relative to the importing file outside the fixture trees.
        for name in re.findall(r'"([^"\n]+\.(?:json|txt|lean|sol))"', text):
            for base in (path.parent, ROOT):
                candidate = base / name
                # H11426: a "../" literal tried against ROOT can point above
                # the checkout, into directories other builds write. Never
                # watch or stamp there; an existing file there is bound by
                # content only (and checked again at acceptance).
                real = pathlib.Path(os.path.realpath(candidate))
                if not real.is_relative_to(pathlib.Path(os.path.realpath(ROOT))):
                    if real.is_file():
                        result[str(real)] = file_sha256(real)
                    continue
                self.watch(candidate)
                if candidate.is_file():
                    result[str(candidate)] = self.digest(candidate)
        if any(command in text for command in ("#check_controls_imports", "#check_verifier_package_imports",
                                               "#verifier_package_snapshot", "#controls_import_certificate",
                                               "readImportSnapshot")) or git_reader:
            if self.inventory is None:
                self.inventory = (child, self.import_inventory(child))
            result["inventory"] = self.inventory[1]
        return result

    def verify_files(self, module, inputs):
        setup = self.setups[module]
        paths = [self.lean, self.plugin, replay_source(module), self.paths[module],
                 *setup["plugins"], *setup["dynlibs"],
                 *(self.paths[name] for name in inputs["imports"])]
        for path in paths:
            if self.stamp_of(path) != self.stamps[path]:
                raise ValueError(f"heartbeats: measurement input changed: {path}")

    def lake_query(self, args):
        if CACHE is not None:
            CACHE.seed(args)
        env = {**os.environ, **self.lake_vars} if self.lake_vars else None
        lines = subprocess.check_output(["lake", "query", "--json", *args], cwd=ROOT, env=env, text=True).splitlines()
        if len(lines) != len(args):
            raise ValueError("heartbeats: incomplete Lake query")
        return [json.loads(line) for line in lines]

    def current_tables(self, modules):
        """Make Lake use a TABLES artifact elaborated from the measured tree (H12531).

        Does nothing unless TABLES is in the import closure of modules. An artifact is
        accepted only when TABLES_CHECK passes on it. Otherwise Lake runs with a private
        input map without the stale entry: it elaborates TABLES again and, since the
        .olean hash is part of their inputs, builds the importers against that artifact.
        The shared map is left alone: its entry can be right for another checkout.
        Returns the variables every later Lake call of this measurement needs."""
        self.lake_vars = {}
        graph, dirs = {}, source_dirs()
        if not any(TABLES == m or TABLES in import_closure(m, graph, dirs) for m in modules):
            return self.lake_vars
        closure = sorted(import_closure(TABLES, graph, dirs) | {TABLES})
        start, stale, known = time.monotonic(), set(), set()
        # The shared cache, then the artifact an earlier step of this run rebuilt, then a rebuild.
        for attempt in range(3):
            if attempt:
                known = self.private_input_map(stale)
                for folder in ("lib/lean", "ir"):  # else Lake takes the old build as up to date
                    local = ROOT / ".lake/build" / folder / source(TABLES)
                    for path in local.parent.glob(f"{local.stem}.*"):
                        path.unlink()
            found = self.lake_query([f"+{m}:olean" for m in closure])
            paths = {m: (ROOT / p).resolve(strict=True) for m, p in zip(closure, found)}
            if self.tables_match(paths):
                if attempt:
                    how = "reused an earlier rebuild" if paths[TABLES].stem in known else "rebuilt it"
                    print(f"heartbeats: the cached {TABLES} predates this tree; {how} "
                          f"({time.monotonic() - start:.1f} s added)", file=sys.stderr)
                return self.lake_vars
            stale.add(paths[TABLES].stem)
        raise ValueError(f"heartbeats: {TABLES} is stale even after a rebuild; cannot measure its importers")

    def private_input_map(self, stale):
        """Give Lake this checkout's own input map: the shared one plus what earlier steps added,
        without the entries of the stale artifacts. The run's private cache takes its
        artifacts by this map. Returns the .olean hashes the map knows."""
        if CACHE is None:
            return set()  # no artifact cache: the build directory is all Lake has
        shared, private = CACHE.shared, ROOT / ".lake/heartbeats-lake-cache"
        (private / "inputs").mkdir(parents=True, exist_ok=True)
        (private / "artifacts").unlink(missing_ok=True)  # once a link to the shared folder
        known = set()
        for name in {p.name for d in (shared, private) for p in (d / "inputs").glob("*.jsonl")}:
            entries = {}
            for folder in (shared, private):
                for key, value in read_input_map(folder / "inputs" / name).items():
                    if not olean_hashes(value) & stale:
                        entries.setdefault(key, value)
            with tempfile.NamedTemporaryFile(dir=private, delete=False, mode="w") as part:
                part.writelines(json.dumps(entry, separators=(",", ":")) + "\n" for entry in entries.items())
            os.replace(part.name, private / "inputs" / name)
            known.update(*map(olean_hashes, entries.values()))
        CACHE.use_overlay(private / "inputs", stale)
        self.lake_vars = {"LAKE_CACHE_DIR": str(CACHE.dir)}
        return known

    def publish_input_map(self):
        """Give other checkouts what was built. Only new input hashes: the shared entry of TABLES
        stays, and its importers' hashes name the tables they were built on. This checkout's own
        map keeps the entry of the rebuilt tables for the later steps of the run."""
        if CACHE is None:
            return
        CACHE.publish()
        if self.lake_vars:
            for path in (CACHE.dir / "inputs").glob("*.jsonl"):
                own = CACHE.overlay / path.name
                isolate.write_entries(own, {**isolate.read_entries(own), **isolate.read_entries(path)})

    def tables_match(self, paths):
        """Whether TABLES_CHECK, run as a replay runs, accepts the artifact at paths[TABLES]."""
        with tempfile.TemporaryDirectory(prefix="heartbeat-tables-", dir=scratch_parent(self)) as tmp:
            probe, setup = pathlib.Path(tmp) / "Probe.lean", pathlib.Path(tmp) / "setup.json"
            probe.write_text(f"import {TABLES}\n{TABLES_CHECK}\n")
            setup.write_text(json.dumps({"name": "Probe", "isModule": False, "options": {}, "dynlibs": [],
                                         "plugins": [], "importArts": {m: [str(p)] for m, p in paths.items()}}))
            done = subprocess.run([self.lean, str(probe), "--setup", str(setup), *self.weak], cwd=ROOT, text=True,
                                  env=replay_environment(self, tmp), stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if done.returncode and TABLES_STALE not in done.stdout:
            raise ValueError(f"heartbeats: cannot compare {TABLES} with the tree: "
                             f"{exit_status(done.returncode)}\n{done.stdout[-4000:]}")
        return done.returncode == 0

    def oleans(self, modules):
        """Hash the files Lean will read, even when a .hash sidecar is stale."""
        out = {}
        for start in range(0, len(modules), 500):
            part = modules[start:start + 500]
            # One query for both facets. Keep the actual setup for compilation;
            # querying again after a cache lookup could select different inputs.
            args = [f"+{m}:{facet}" for m in part for facet in ("olean", "setup")]
            found = self.lake_query(args)
            for i, module in enumerate(part):
                path = (ROOT / found[2*i]).resolve(strict=True)
                setup = found[2*i + 1]
                if setup["name"] != module or path.suffix != ".olean":
                    raise ValueError(f"heartbeats: unexpected query result for {module}")
                for kind in ("dynlibs", "plugins"):
                    setup[kind] = [str(ROOT / lib) for lib in setup[kind]]
                self.paths[module] = path
                self.setups[module] = setup
                out[module] = self.digest(path)
        return out

    def prepare_environment(self, records):
        """Stamp even a fully fetched build, using the same snapshot as replay."""
        self.resolutions = {}
        self.external, self.git_readers = {}, {}
        self.inventory = None
        self.moves = DirectoryMoves()
        self.stamps, self.links, self.link_paths = {}, {}, set()
        self.git_files, self.git_names_watch = {}, None
        self.compiler_inputs(replay_environment(self, records))
        self.verify_snapshot()

    def inputs(self, modules, records="<records>"):
        """module -> the inputs its count depends on: its own `.olean`, the name and `.olean`
        of every module it imports (directly or not), the toolchain, the observer and the
        options. Missing when one of those `.olean` hashes is unknown."""
        if not modules:
            return {}
        self.inventory = None
        self.graph.clear()
        self.resolutions = {}
        self.external, self.git_readers = {}, {}
        # Retain the earliest observations, including links seen during header parsing.
        self.moves = DirectoryMoves()
        self.stamps, self.links, self.link_paths = {}, {}, set()
        self.git_files, self.git_names_watch = {}, None
        if hasattr(self, "scratch"):
            self.watch_links(self.scratch)
        self.watch(ROOT / "lakefile.toml")
        self.current_tables(modules)
        dirs = source_dirs()
        closures = {m: import_closure(m, self.graph, dirs, self.watch) for m in modules}
        if CACHE is not None:  # at once, not for every query of a few hundred modules
            CACHE.seed(["+" + m for m in modules])
        hashes = self.oleans(sorted(set(modules).union(*closures.values())))
        out = {}
        native, inventories = {}, {}
        _, child = replay_command(self, modules[0], records)
        self.child = child
        compiler = self.compiler_inputs(child)
        # Never persist arbitrary inherited environment values in receipts.
        replay = {"compiler": compiler, "env": fingerprint(dict(child, HEARTBEATS_DIR="<records>"))}
        for module, closure in closures.items():
            path = module_file(module, dirs)
            if path and module in hashes and closure <= hashes.keys():
                setup = self.setups[module]
                if setup["isModule"] or setup.get("imports") is not None or setup["options"]:
                    raise ValueError(f"heartbeats: unsupported setup for {module}")
                # Frontend loads dynlibs in order, then command-line and
                # setup plugins. A later DT_NEEDED can reuse an earlier SONAME.
                libraries = {}
                prior = ()
                for kind in ("dynlibs", "plugins"):
                    libraries[kind] = []
                    if kind == "plugins" and (prior or setup[kind]):
                        # The command-line observer loads after the dynlibs and
                        # before setup plugins. After dynlibs it can resolve
                        # differently even without setup plugins: bind that.
                        observer = self.resolved_dependencies(self.observer_binary, child, prior)
                        if prior:
                            libraries["observer_loader"] = {
                                "resolution": [str(p) for p in observer],
                                "dependencies": {str(p): self.digest(p) for p in observer}}
                        prior = tuple(dict.fromkeys((*prior, self.observer_binary, *observer)))
                    for lib in setup[kind]:
                        lib_path = ROOT / lib
                        self.watch(lib_path)
                        binary = lib_path.resolve(strict=True) if kind == "plugins" else lib_path
                        key = (binary, prior)
                        if key not in native:
                            paths = self.resolved_dependencies(binary, child, prior)
                            deps = {str(p): self.digest(p) for p in paths if p != self.observer_binary}
                            native[key] = (paths, {"binary": self.digest(lib),
                                                   "resolution": ["<observer>" if p == self.observer_binary else str(p)
                                                                  for p in paths],
                                                   "dependencies": deps})
                        paths, identity = native[key]
                        libraries[kind].append(identity)
                        prior = tuple(dict.fromkeys((*prior, binary, *paths)))
                imports = {m: hashes[m] for m in sorted(closure)}
                setup = measurement_setup(self, module, {"imports": imports})
                source_hash = self.digest(path)
                # Any command can run an imported Git reader under another
                # name (VerifierPackage's readSnapshot): bind the inventory
                # whenever one is in the closure, not only for known commands.
                reader = bool(GIT_READERS & (closure | {module}))
                self.external[path] = self.external_inputs(path, inventories, child, reader)
                self.git_readers[path] = reader
                argv, _ = replay_command(self, module, "<records>")
                argv = ["--plugin=<observer>" if arg == f"--plugin={self.plugin}" else arg
                        for arg in argv]
                if argv[argv.index("--setup") - 1] != str(path):
                    raise ValueError(f"heartbeats: replay source changed for {module}")
                out[module] = {"observer": self.environment["runtime"]["observer"], **libraries,
                               "replay": replay, "setup": fingerprint(portable_setup(setup)),
                               "argv": argv,
                               "route": ROUTE, "module": module, "olean": hashes[module],
                               "source": source_hash, "external": self.external[path],
                               "imports": imports,
                               "toolchain": self.env.get("LEAN_GITHASH", ""), "options": self.options,
                               "environment": environment_fingerprint(self.environment)}
        # The inventory is bound now: the artifact to be replayed must still match it.
        if TABLES in hashes and not self.tables_match(
                {m: self.paths[m] for m in import_closure(TABLES, self.graph, dirs) | {TABLES}}):
            raise ValueError(f"heartbeats: measurement input changed: {TABLES} no longer matches the tree")
        self.verify_snapshot()
        return out

    def verify_git_names(self):
        if getattr(self, "git_names_watch", None) is not None:
            self.git_names_watch.verify()

    def verify_snapshot(self):
        # Bind any replacement before the verifier itself invokes Git.
        self.verify_git_names()
        inventories = {}
        for path, expected in self.external.items():
            if self.external_inputs(path, inventories, self.child, getattr(self, "git_readers", {}).get(path, False)) != expected:
                raise ValueError(f"heartbeats: measurement input changed: external files of {path}")
        if self.inventory is not None:
            child, expected = self.inventory
            if self.import_inventory(child) != expected:
                raise ValueError("heartbeats: measurement input changed: import inventory")
        for key, (env, paths) in self.resolutions.items():
            binary, prior = key if isinstance(key, tuple) else (key, ())
            current = self.native_dependencies(binary, env, prior) if prior else self.native_dependencies(binary, env)
            if tuple(current) != paths:
                raise ValueError(f"heartbeats: native resolution changed: {binary}")
        if self.inventory is not None and self.git_sources(child) != self.git_names:
            raise ValueError("heartbeats: Git inventory changed at acceptance")
        if self.compiler_files() != self.compiler_tree:
            raise ValueError("heartbeats: compiler inventory changed")
        self.verify_stamps()
        if self.inventory is not None:
            if self.git_sources(child) != self.git_names:
                raise ValueError("heartbeats: Git inventory changed during verification")
            # Either query can mutate the view observed by the other one.
            self.verify_stamps()

    def verify_stamps(self):
        for path, stamp in (getattr(self, "git_files", None) or {}).items():
            if stamp != (file_stamp(path) if path.is_file() else None):
                raise ValueError(f"heartbeats: measurement input changed: {path}")
        self.verify_git_names()
        for link, stamp in self.links.items():
            if stat_stamp(link.lstat()) != stamp:
                raise ValueError(f"heartbeats: input alias changed: {link}")
        for path, stamp in self.stamps.items():
            if stamp != self.stamp_of(path):
                raise ValueError(f"heartbeats: measurement input changed: {path}")

        self.moves.verify()

    def kept(self, modules, records=None, *, snapshot=None):
        """module -> where its record is kept: named after a fingerprint of all its inputs, so a
        record is reused only for the same module built against the same imports and options.
        With records, also writes each module's inputs to records/<Module>.inputs.json."""
        out = {}
        snapshot = self.inputs(modules, records if records is not None else "<records>") if snapshot is None else snapshot
        for module in modules:
            if module not in snapshot:
                continue
            inputs = snapshot[module]
            if records is not None:
                write_inputs(pathlib.Path(records) / f"{module}.inputs.json", inputs)
            out[module] = self.store / f"{module}.{fingerprint(inputs)}.tsv"
        return out

    def foreign(self, module, path):
        """How many records of module the store keeps under inputs other than path's."""
        if self.others is None:
            self.others = {}
            for entry in (os.listdir(self.store) if self.store.is_dir() else ()):
                if entry.endswith(".tsv"):
                    name = entry[:-4].rsplit(".", 1)[0]
                    self.others.setdefault(name, set()).add(entry)
        return len(self.others.get(module, set()) - {path.name})


def weak_args():
    return json.loads(re.search(r"(?m)^weakLeanArgs = (\[.*\])$", (ROOT / "lakefile.toml").read_text()).group(1))


def fingerprint(inputs):
    return hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest()[:32]


def file_stamp(path):
    return stat_stamp(os.stat(path))


def stat_stamp(stat):
    return stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns


def file_sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def elf_interpreter(binary):
    with open(binary, "rb") as stream:
        if stream.read(4) != b"\x7fELF":
            return None
    headers = subprocess.check_output(["readelf", "-lW", str(binary)], cwd=ROOT,
                                      env={"PATH": os.defpath, "LC_ALL": "C"}, text=True)
    match = re.search(r"Requesting program interpreter: (.+?)\]", headers)
    return ROOT / match[1] if match else None


def compiler_stamps(lean):
    """Notice startup replacement without hashing a second compiler snapshot."""
    binary = pathlib.Path(lean)
    files = [binary, *(binary.parent.parent / "lib/lean").glob("lib*.so")]
    stamps = {path: file_stamp(path) for path in files}
    stamps[binary.parent] = file_stamp(binary.parent)[:2]
    return stamps


def environment(lean, githash, options, variables=None, *, digest=file_sha256):
    """What a count depends on besides the source and the imports: the toolchain by name and by
    the bytes of its binaries (the same LEAN_GITHASH can name another build), the machine, the
    options and the variables Lean reads. A count is compared only with a baseline measured under
    the same environment (H10202: 8366/8196 on the factory runner, 8201/8030 in containers, for
    one source and one toolchain name)."""
    variables = os.environ if variables is None else variables
    prefix = pathlib.Path(lean).resolve().parent.parent
    binaries = {"bin/lean": digest(pathlib.Path(lean))}
    for library in sorted((prefix / "lib/lean").glob("lib*.so")):
        binaries[f"lib/lean/{library.name}"] = digest(library)
    return {"toolchain": githash, "binaries": binaries, "machine": platform.machine(),
            "system": platform.system(), "options": list(options),
            "variables": {k: variables[k] for k in sorted(variables)
                          if (k.startswith("LEAN_") and k not in UNRECORDED) or k == "LD_PRELOAD"}}


def environment_fingerprint(env):
    return hashlib.sha256(json.dumps(env, sort_keys=True).encode()).hexdigest()[:16]


def write_environment(directory, env):
    """The run's environment beside its records: DIR/environment.json."""
    path = pathlib.Path(directory) / "environment.json"
    path.write_text(json.dumps(dict(env, fingerprint=environment_fingerprint(env)), sort_keys=True, indent=1) + "\n")


def read_environment(directory):
    """(fingerprint, environment) of a run, or (None, None) when it recorded none."""
    try:
        env = json.loads((pathlib.Path(directory) / "environment.json").read_text())
        return env.pop("fingerprint"), env
    except (OSError, ValueError, KeyError, AttributeError):
        return None, None


def environment_difference(old, new):
    """The entries in which two environments differ, for the mismatch report."""
    if old is None or new is None:
        return ["environment unknown"]
    out = []
    for key in sorted(set(old) | set(new)):
        a, b = old.get(key), new.get(key)
        if isinstance(a, dict) and isinstance(b, dict):
            out += [f"{key}.{k}: {a.get(k)!r} -> {b.get(k)!r}" for k in sorted(set(a) | set(b)) if a.get(k) != b.get(k)]
        elif a != b:
            out.append(f"{key}: {a!r} -> {b!r}")
    return out


def write_inputs(path, inputs):
    path.write_text(json.dumps(dict(inputs, fingerprint=fingerprint(inputs)), sort_keys=True, indent=1) + "\n")


def source(module):
    return module.replace(".", "/") + ".lean"


def replay_source(module):
    path = ROOT / source(module)
    if path.is_file() or not (ROOT / "lakefile.toml").is_file():
        return path
    return module_file(module, source_dirs()) or path


def read_record(path, data=None):
    """Rows (first line, last line, raw heartbeats, label); None when unreadable."""
    rows = []
    try:
        for line in (pathlib.Path(path).read_bytes() if data is None else data).decode().splitlines():
            first, last, raw, label = line.split("\t", 3)
            rows.append((int(first), int(last), int(raw), label))
    except (OSError, ValueError):
        return None
    return rows


def trace_difference(directory, module, canonical, origin):
    """Locate the first divergent linter row without using build counts for the gate."""
    raw = read_record(directory / "build-records" / f"{module}.tsv")
    if raw is None or raw == canonical:
        return
    path = directory / "records" / f"{module}.inputs.json"
    inputs = json.loads(path.read_text()) if path.exists() else {}
    for index, (left, right) in enumerate(itertools.zip_longest(raw, canonical), 1):
        if left != right:
            print(f"heartbeats: {module}: first route difference at command {index}: "
                  f"lake build {left!r}, pinned lean ({origin}) {right!r}; "
                  f"raw totals {sum(r[2] for r in raw)} vs {sum(r[2] for r in canonical)}; "
                  f"inputs {inputs.get('fingerprint', 'unknown')}, "
                  f"environment {inputs.get('environment', 'unknown')}", file=sys.stderr)
            break


def complete_record(path, data=None):
    """The ordinary observer also flushes on #exit. Require the real EOF."""
    rows = read_record(path, data)
    if not rows or rows[-1][3] != "eoi" or any(
            first < 0 or last < first or raw < 0 or not label or
            (label in ("exit", "import", "eoi") and i != len(rows) - 1)
            for i, (first, last, raw, label) in enumerate(rows)):
        raise ValueError(f"heartbeats: incomplete measurement {path}")
    return rows


def record_digest(data, key):
    """Bind the entire stream to its input key, including for run-local reads."""
    return hashlib.sha256(key.encode() + b"\n" + data).hexdigest()


def seal(path, key, data=None):
    side = path.with_suffix(".sha256")
    digest = record_digest(path.read_bytes() if data is None else data, key)
    with tempfile.NamedTemporaryFile(dir=side.parent, delete=False, mode="w") as part:
        part.write(digest + "\n")
    os.replace(part.name, side)


def verified_record(path, key, dest=None):
    """Validate, parse and optionally install one snapshot of a stable pair."""
    side = path.with_suffix(".sha256")
    before = file_stamp(path), file_stamp(side)
    data = path.read_bytes()
    digest = record_digest(data, key)
    if side.read_text().strip() != digest:
        raise ValueError(f"heartbeats: damaged record {path}")
    rows = complete_record(path, data)
    if before != (file_stamp(path), file_stamp(side)):
        raise ValueError(f"heartbeats: concurrent publication of {path}")
    if dest is not None:
        dest.write_bytes(data)
        dest.with_suffix(".sha256").write_text(digest + "\n")
    return rows


def keep(data, kept, key):
    """Publish only the validated bytes. A torn pair is a cache miss."""
    with tempfile.NamedTemporaryFile(dir=kept.parent, delete=False) as part:
        part.write(data)
    os.replace(part.name, kept)
    seal(kept, key, data)


def build(directory, targets):
    targets = list(dict.fromkeys(targets))
    directory = pathlib.Path(directory).resolve()
    records = directory / "records"
    records.mkdir(parents=True, exist_ok=True)
    for pattern in ("*.tsv", "*.inputs.json", "*.setup.json", "*.sha256"):
        for stale in records.glob(pattern):
            stale.unlink()
    built = directory / "build-records"
    failed_dir = built / "failed"
    failed_dir.mkdir(parents=True, exist_ok=True)
    for folder in (built, failed_dir):
        for stale in folder.glob("*.tsv"):
            stale.unlink()
    (directory / "plain").unlink(missing_ok=True)
    (directory / "environment.json").unlink(missing_ok=True)
    (directory / "kept").unlink(missing_ok=True)
    (directory / "targets").write_text("".join(t + "\n" for t in targets))
    try:
        tools = Tools()
        tools.prepare_environment(records)
    except (OSError, subprocess.CalledProcessError, KeyError) as error:
        print(f"heartbeats: no plugin or environment ({error}); plain build", file=sys.stderr)
        return plain_build(targets)
    write_environment(directory, tools.environment)
    extra = "".join(json.dumps(a) + ", " for a in tools.args)
    lakefile, count = re.subn(r"(?m)^weakLeanArgs = \[", lambda m: m.group(0) + extra, (ROOT / "lakefile.toml").read_text())
    if not count:
        sys.exit("heartbeats: lakefile.toml has no weakLeanArgs to extend")
    (directory / "lakefile.toml").write_text(lakefile)
    env = {**os.environ, "HEARTBEATS_DIR": str(built)}
    env.pop("HEARTBEATS_BOUNDARY_NONCE", None)
    try:
        lake_vars = tools.current_tables(targets)
    except (OSError, subprocess.CalledProcessError, ValueError) as error:
        print(f"heartbeats: cannot build against import tables of this tree ({error})", file=sys.stderr)
        return 1
    env.update(lake_vars)
    if CACHE is not None:
        CACHE.seed(targets)
    plain = set()
    status = 0
    attempt = 0
    for target in targets:
        while True:
            attempt += 1
            current, failed = lake(["-f", str(directory / "lakefile.toml"), "build", target], env)
            for module in failed:  # written before Lean failed
                raw = built / f"{module}.tsv"
                if raw.exists():
                    raw.replace(failed_dir / f"{attempt}-{module}.tsv")
            if current == 0 or not failed or set(failed) <= plain:
                break
            # A proof with a pinned maxHeartbeats can fail only with Elab.async=false:
            # build what failed as the plain gate does, then go on with the rest.
            plain.update(failed)
            print(f"heartbeats: plain build of {' '.join(failed)}", flush=True)
            fallback = plain_build(failed, lake_vars)
            if fallback != 0:
                current = fallback
                break
        if current != 0:
            current = plain_build([target], lake_vars)
        # A later target must not erase an unresolved earlier failure.
        if status == 0:
            status = current
    if status == 0:
        tools.publish_input_map()
    (directory / "plain").write_text("".join(m + "\n" for m in sorted(plain)))
    if status == 0:
        fresh = sorted(record.stem for record in built.glob("*.tsv"))
        if fresh:
            provenance = {}
            rows = collect(directory, fresh, provenance=provenance)
            for module in fresh:
                if module in rows:
                    trace_difference(directory, module, rows[module], provenance.get(module, "unknown"))
            # check runs in a separate process. Preserve hits made during build.
            (directory / "kept").write_text("".join(
                m + "\n" for m in fresh if provenance.get(m) == "kept"))
            missing = sorted(set(fresh) - rows.keys())
            if missing:
                print(f"heartbeats: cannot remeasure {', '.join(missing)}", file=sys.stderr)
                return 1
    return status


def plain_build(targets, lake_vars={}):
    """Build every requested target serially, retaining the first failure."""
    status = 0
    for target in targets:
        current = subprocess.call(["lake", "build", target], cwd=ROOT, env={**os.environ, **lake_vars})
        if status == 0:
            status = current
    return status


def lake(args, env):
    """Run lake, pass its output on, and name the modules whose build failed."""
    failed = []
    with subprocess.Popen(["lake", *args], cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding="utf-8", errors="replace") as process:
        for line in process.stdout:
            sys.stdout.write(line)
            found = re.match(r"✖ \[\d+/\d+\] Building (\S+)", line)
            if found:
                failed.append(found.group(1))
    sys.stdout.flush()
    return process.returncode, failed


def measurement_setup(tools, module, inputs):
    """Use Lake's setup, pinning indirect imports just as Module.buildLean does.

    The setup facet alone names only direct imports. Searching .lake/build for
    the rest can pick up stale files even after restore-lake-artifacts.py.
    """
    setup = dict(tools.setups[module])
    if setup["name"] != module or setup["isModule"]:
        raise ValueError(f"heartbeats: unsupported setup for {module}")
    artifacts = {name: [str(tools.paths[name])] for name in inputs["imports"]}
    for name, paths in setup["importArts"].items():
        if artifacts.get(name) != [str((ROOT / p).resolve()) for p in paths]:
            raise ValueError(f"heartbeats: setup disagrees with fingerprint for {module}: {name}")
    setup["importArts"] = artifacts
    return setup


def portable_setup(setup):
    """The setup with the shared cache's paths: the private ones differ in every run."""
    if CACHE is None:
        return setup
    return {**setup, "importArts": {m: [CACHE.canonical(p) for p in paths]
                                    for m, paths in setup["importArts"].items()}}


def replay_environment(tools, records):
    # Do not pass credentials or per-gate metadata into Lean. Otherwise a
    # later write in a different shell cannot verify the same measurement.
    env = {k: v for k, v in tools.env.items() if k.startswith(("LEAN_", "LC_")) or
           k in ("PATH", "HOME", "LANG", "LD_LIBRARY_PATH", "LD_PRELOAD")}
    env["HEARTBEATS_DIR"] = str(records)
    env["LEAN_PATH"] = str(pathlib.Path(tools.lean).resolve().parent.parent / "lib/lean")
    return env


def replay_command(tools, module, records):
    """Use the same argument and environment construction for hashing and execution."""
    env = replay_environment(tools, records)
    path = replay_source(module)
    extra = []
    if path != ROOT / source(module):
        root = path.parents[len(module.split(".")) - 1]
        extra = [f"--root={root}"]
    return [tools.lean, *extra, str(path), "--setup",
            str(pathlib.Path(records) / f"{module}.setup.json"), *tools.weak, *tools.args], env


def measure(tools, module, records, inputs):
    """Recompile without outputs. Only the toolchain may be found by search."""
    setup = measurement_setup(tools, module, inputs)
    setup_path = records / f"{module}.setup.json"
    if fingerprint(portable_setup(setup)) != inputs["setup"]:
        raise ValueError(f"heartbeats: setup changed for {module}")
    payload = json.dumps(setup, sort_keys=True).encode()
    with setup_path.open("wb") as stream:
        stream.write(payload)
        stream.flush()
        stamp = stat_stamp(os.fstat(stream.fileno()))
    if setup_path.read_bytes() != payload or file_stamp(setup_path) != stamp:
        raise ValueError(f"heartbeats: setup replaced for {module}")
    argv, env = replay_command(tools, module, records)
    # Compare the command we will actually execute. A second source lookup
    # could miss a transient shadow of a vendored module.
    expected = [f"--plugin={tools.observer_path}" if arg == "--plugin=<observer>" else arg
                for arg in inputs["argv"]]
    expected[expected.index("--setup") + 1] = str(setup_path)
    if (argv != expected or
            fingerprint(dict(env, HEARTBEATS_DIR="<records>")) != inputs["replay"]["env"]):
        raise ValueError(f"heartbeats: replay command changed for {module}")
    if requires_fresh_replay(inputs):
        tools.verify_git_names()
        if tools.git_sources(env) != tools.git_names:
            raise ValueError("heartbeats: Git inventory changed with reserved outputs")
    # Output goes to unnamed files outside the checkout; only a failure reads them.
    parent = scratch_parent()
    with tempfile.TemporaryFile(dir=parent) as out, tempfile.TemporaryFile(dir=parent) as err:
        done = subprocess.run(argv, cwd=ROOT, env=env, stdout=out, stderr=err)
        if done.returncode != 0:
            raise ValueError(f"heartbeats: pinned measurement failed for {module}: "
                             f"{exit_status(done.returncode)}\n"
                             f"stdout tail:\n{output_tail(out)}\nstderr tail:\n{output_tail(err)}")
    if setup_path.read_bytes() != payload or file_stamp(setup_path) != stamp:
        raise ValueError(f"heartbeats: setup replaced during replay of {module}")
    tools.verify_files(module, inputs)
    return True


REPLAY_TAIL_BYTES, REPLAY_TAIL_LINES = 64 * 1024, 200


def exit_status(code):
    if code < 0:
        try:
            name = signal.Signals(-code).name
        except ValueError:
            name = f"signal {-code}"
        return f"killed by {name} (exit status {code})"
    return f"exit status {code}"


def output_tail(stream):
    """The last REPLAY_TAIL_LINES lines within the last REPLAY_TAIL_BYTES bytes."""
    size = stream.seek(0, os.SEEK_END)
    stream.seek(max(0, size - REPLAY_TAIL_BYTES))
    lines = stream.read().decode(errors="replace").splitlines()
    cut = size > REPLAY_TAIL_BYTES or len(lines) > REPLAY_TAIL_LINES
    lines = lines[-REPLAY_TAIL_LINES:]
    if not lines:
        return "  (empty)"
    return "\n".join(([f"  ... ({size} bytes, tail only)"] if cut else []) + [f"  {l}" for l in lines])


def compile_record(tools, module, scratch, inputs):
    """Only accept the inode reserved for this invocation, never a run-local TSV."""
    path = scratch / f"{module}.tsv"
    with path.open("x+b") as output:
        if not measure(tools, module, scratch, inputs):
            raise ValueError(f"heartbeats: pinned measurement failed for {module}")
        stamp = stat_stamp(os.fstat(output.fileno()))
        data = output.read()
        if stamp != file_stamp(path) or stamp != stat_stamp(os.fstat(output.fileno())):
            raise ValueError(f"heartbeats: replaced fresh record for {module}")
        complete_record(path, data)
        return data


class ReplayChanged(ValueError):
    """A valid gate measurement needs a fresh replay in the refresh checkout."""


def requires_fresh_replay(inputs):
    """Import checks invoke tools and inspect source paths outside Lake's graph."""
    return "inventory" in inputs.get("external", {})


class Measurements(dict):
    """Rows and their verified environment travel together across the acceptance boundary."""

    def __init__(self, rows, environment):
        super().__init__(rows)
        self.environment = environment


def collect(directory, modules, fresh_only=False, provenance=None):
    """module -> rows, from this build's records, else the ones kept for the same inputs,
    else a compile. provenance, when given, gets module -> fresh, kept or compiled."""
    # The observer writes by module name. Never let concurrent runs share
    # those output paths. All probes must use this very same HEARTBEATS_DIR.
    # Keep generated setup and TSV entries out of the Git source view, even
    # when the caller puts TMPDIR inside the checkout.
    with contextlib.ExitStack() as stack:
        return collect_snapshot(directory, list(dict.fromkeys(modules)), fresh_only, provenance, stack)


def scratch_parent(tools=None):
    roots = [ROOT]
    if tools is not None:
        prefix = pathlib.Path(tools.lean).parent.parent
        roots += [prefix / "src/lean", prefix / "lib/lean",
                  *(ROOT / d for d in tools.env.get("LEAN_SRC_PATH", "").split(os.pathsep))]
    for base in ("/tmp", "/var/tmp", tempfile.gettempdir(), ROOT.parent):
        parent = pathlib.Path(base).resolve()
        if (os.access(parent, os.W_OK | os.X_OK) and
                not any(parent.is_relative_to(root.resolve()) for root in roots)):
            return parent
    raise ValueError("heartbeats: cannot isolate replay scratch")


def collect_snapshot(directory, modules, fresh_only, provenance, stack):
    provenance = {} if provenance is None else provenance
    directory = pathlib.Path(directory)
    records = directory / "records"
    if not fresh_only:
        records.mkdir(parents=True, exist_ok=True)
    local, keys, publish, pending = {}, {}, {}, {}
    tools = None
    run_fp, run_env = initial = read_environment(directory)
    for module in modules:
        if (records / f"{module}.tsv").exists():
            path = records / f"{module}.inputs.json"
            try:
                inputs = json.loads(path.read_text())
            except (OSError, ValueError) as error:
                raise ReplayChanged(f"heartbeats: unknown measurement route for {module} (unreadable inputs)") from error
            if not isinstance(inputs, dict) or inputs.get("route") != ROUTE:
                raise ReplayChanged(f"heartbeats: unknown measurement route for {module}; rerun build")
            if fresh_only and (run_fp is None or not inputs.get("environment")):
                raise ReplayChanged(f"heartbeats: missing refresh environment for {module}")
            if not inputs.get("environment"):
                raise ValueError(f"heartbeats: missing record environment for {module}; rerun build")
            if run_fp is None:
                raise ReplayChanged(f"heartbeats: {module} measured under another run environment (missing run identity)")
            if inputs["environment"] != run_fp or run_fp != environment_fingerprint(run_env):
                raise ValueError(f"heartbeats: {module} measured under another run environment")
            if inputs.pop("fingerprint", None) != fingerprint(inputs):
                raise ReplayChanged(f"heartbeats: damaged inputs for {module}")
            if requires_fresh_replay(inputs):
                if fresh_only:
                    raise ReplayChanged(f"heartbeats: fresh import check required for {module}")
                continue
            local[module] = inputs
            keys[module] = fingerprint(inputs)
    missing = [m for m in modules if m not in local and replay_source(m).is_file()]
    if local or (missing and not fresh_only):
        tools = Tools()
        scratch = pathlib.Path(stack.enter_context(tempfile.TemporaryDirectory(
            prefix="heartbeat-replay-", dir=scratch_parent(tools))))
        tools.scratch = scratch
        # A second query for misses could replace a shared import stamp
        # while leaving an old local measurement in the result.
        snapshot = tools.inputs(sorted(set(local).union(missing)), scratch)
        if any(snapshot.get(m) != inputs for m, inputs in local.items()):
            raise ReplayChanged("heartbeats: measurement inputs changed; rerun build")
    if missing and not fresh_only:
        if run_fp is None:
            run_env = tools.environment
            run_fp = environment_fingerprint(run_env)
        elif run_env != tools.environment or run_fp != environment_fingerprint(tools.environment):
            raise ValueError("heartbeats: measurement environment changed; rerun build")
        kept = tools.kept(missing, scratch, snapshot=snapshot)
        unknown = sorted(set(missing) - kept.keys())
        if unknown:
            raise ValueError(f"heartbeats: unresolved measurement inputs for {', '.join(unknown)}")
        compile_, transient = [], set()
        for module in missing:
            inputs = snapshot[module]
            keys[module] = fingerprint(inputs)
            if requires_fresh_replay(inputs):
                transient.add(module)
                compile_.append(module)
                continue
            dest = scratch / f"{module}.tsv"
            try:
                verified_record(kept[module], keys[module], dest)
            except (OSError, ValueError):
                compile_.append(module)
                other = tools.foreign(module, kept[module]) if module in kept else 0
                if other:  # never a delta against a count taken under other inputs
                    print(f"heartbeats: {module}: {other} kept record(s) measured under other imports, options "
                          "or environment (or keyed by its .olean alone), not used; compiling", file=sys.stderr)
            else:
                data = dest.read_bytes()
                if record_digest(data, keys[module]) != dest.with_suffix(".sha256").read_text().strip():
                    raise ValueError(f"heartbeats: changed kept record for {module}")
                pending[module] = data
                provenance[module] = "kept"
        if compile_:
            print(f"heartbeats: compiling {len(compile_)} module(s) that have no record", file=sys.stderr)
            # one at a time, as the gate builds; HEARTBEATS_JOBS=N for a full `write`
            def compile_one(module):
                return compile_record(tools, module, scratch, snapshot[module])

            with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("HEARTBEATS_JOBS") or 1)) as pool:
                for module, data in zip(compile_, pool.map(compile_one, compile_)):
                    pending[module] = data
                    provenance[module] = "compiled"
                    if module not in transient:
                        publish[module] = kept[module]
    try:
        for module, key in keys.items():
            folder = scratch if module in pending else records
            saved = json.loads((folder / f"{module}.inputs.json").read_text())
            if saved != dict(snapshot[module], fingerprint=key):
                raise ValueError(f"heartbeats: changed manifest for {module}")
        out = {m: verified_record(records / f"{m}.tsv", key)
               for m, key in keys.items() if m not in pending}
        for module, data in pending.items():
            path = scratch / f"{module}.tsv"
            if path.read_bytes() != data:
                raise ValueError(f"heartbeats: changed fresh record for {module}")
            out[module] = complete_record(path, data)
        if keys and read_environment(directory) != initial:
            raise ValueError("heartbeats: run environment changed during collection")
    except (OSError, ValueError) as error:
        raise ReplayChanged(f"heartbeats: cannot validate canonical record ({error})") from error
    # Nothing fresh is sealed until the last acceptance check has passed.
    if tools is not None:
        tools.verify_snapshot()
        if initial[0] is None and not fresh_only:
            write_environment(directory, run_env)
    for module, data in pending.items():
        write_inputs(records / f"{module}.inputs.json", snapshot[module])
        setup = scratch / f"{module}.setup.json"
        if setup.exists():
            saved = portable_setup(json.loads(setup.read_text()))
            (records / setup.name).write_text(json.dumps(saved, sort_keys=True))
        keep(data, records / f"{module}.tsv", keys[module])
    for module, dest in publish.items():
        keep(pending[module], dest, keys[module])
    hits = directory / "kept"
    reused = set(hits.read_text().split()) if hits.exists() else set()
    for module in out:
        if module in reused:
            provenance.setdefault(module, "kept")
        elif module not in provenance:
            # A record counts as from this build only when the build's own
            # observer stream has the same bytes as the accepted record.
            try:
                built = (directory / "build-records" / f"{module}.tsv").read_bytes()
                accepted = (records / f"{module}.tsv").read_bytes()
            except OSError:
                built, accepted = None, b""
            same = built == accepted and read_record(records / f"{module}.tsv", accepted) == out[module]
            provenance[module] = "fresh" if same else "unequal"
    return Measurements(out, (run_fp, run_env))


def library_modules():
    """root -> the modules its (generated) root file imports."""
    return {root: [line.split()[1] for line in (ROOT / f"{root}.lean").read_text().splitlines()
                   if line.startswith("import ") and len(line.split()) > 1] for root in ROOTS}


def area(module):
    """The baseline file of a module is named after its first two name components."""
    parts = module.split(".")
    return ".".join(parts[:2]) if len(parts) > 2 else parts[0]


def read_baselines(environments=None):
    """module -> units. With environments (a dict), also fills it with module -> (fingerprint,
    environment) for the rows that name the environment they were measured under (a third
    column, H10202); rows written before it was recorded have none."""
    base = {}
    for root in ROOTS:
        for path in (HERE / root).glob("*.tsv"):
            known = {}
            for line in path.read_text().splitlines():
                if line.startswith(ENVIRONMENT):
                    fp, _, text = line[len(ENVIRONMENT):].partition(" ")
                    known[fp] = json.loads(text)
                elif line and not line.startswith("#"):
                    name, units, *fp = line.split("\t")
                    base[f"{path.stem}.{name}"] = int(units)
                    if fp and environments is not None:
                        environments[f"{path.stem}.{name}"] = (fp[0], known.get(fp[0]))
    return base


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def added_lines(merge, path):
    """Line ranges the branch added or changed in path; None when it is unchanged."""
    diff = git("diff", "-U0", "--no-renames", merge, "--", path)
    if not diff:
        return None
    ranges = []
    for start, count in re.findall(r"(?m)^@@ -\S+ \+(\d+)(?:,(\d+))? @@", diff):
        # a pure deletion sits between lines start and start + 1
        ranges.append((int(start), int(start) + (int(count or 1) - 1 if count != "0" else 1)))
    return ranges


# A replay killed by a signal (SIGBUS from a file mapped under a parallel land) or an input
# touched mid-run (a concurrent `git status` refreshing the worktree index) says nothing about
# the branch; the whole collection is run once more from scratch.
def transient_failure(error):
    text = str(error)
    return (("pinned measurement failed for" in text and "killed by SIG" in text) or
            "measurement input changed" in text)


def check(directory):
    tolerance = float(os.environ.get("GATE_HEARTBEATS_TOLERANCE") or TOLERANCE)
    targets_file = pathlib.Path(directory) / "targets"
    targets = list(dict.fromkeys(targets_file.read_text().split())) if targets_file.exists() else []
    if not targets:
        # The touched gate skips build entirely for a scripts-only change.
        # Do not let collect create a run that a second check would reject.
        if not targets_file.parent.exists() or not any(targets_file.parent.iterdir()):
            print("heartbeats: no targets")
            return 0
        print("FAIL heartbeats: missing or empty target list")
        return 1
    provenance = {}
    for attempt in (1, 2):
        try:
            rows = collect(directory, targets, provenance=provenance)
            break
        except (OSError, subprocess.CalledProcessError, KeyError, ValueError) as error:
            if attempt == 1 and transient_failure(error):
                print(f"heartbeats: retrying once after a transient failure ({str(error).splitlines()[0]})")
                provenance = {}
                continue
            print(f"heartbeats: cannot record ({error})")
            return 1
    measured = {}
    base = read_baselines(measured)
    run_fp, run_env = rows.environment
    merge = git("merge-base", os.environ.get("GATE_BASE", "origin/master"), "HEAD").strip()
    fails = mismatches = unrecorded = missing = 0
    for module in targets:
        if module not in rows:
            print(f"FAIL {module}: no canonical measurement")
            missing += 1
            continue
        total = sum(r[2] for r in rows[module]) / 1000
        if module not in base:
            if total > FLOOR:
                print(f"new module {module}: {total:.0f}")
            continue
        here = run_fp
        if module in measured:
            there, there_env = measured[module]
            if here != there:
                # Not like with like: no heartbeat delta, and no pass (H10202: no exemption).
                mismatches += 1
                details = environment_difference(there_env, run_env if here == run_fp else None)
                print(f"MISMATCH {module}: {total:.0f} measured under environment {here or 'unrecorded'}, "
                      f"baseline {base[module]} under {there}; not compared ({'; '.join(details)})")
                continue
        else:
            unrecorded += 1
        old, value, label = base[module], total, module
        added = added_lines(merge, os.path.relpath(replay_source(module), ROOT))
        if added is not None:
            edited = [r for r in rows[module] if any(r[0] <= b and a <= r[1] for a, b in added)]
            value = total - sum(r[2] for r in edited) / 1000
            label = f"{module} (commands the branch left unchanged)"
            print(f"changed {module}: {total:.0f} (baseline {old}); {len(edited)} new or edited command(s), {total - value:.0f}")
        if grows_with_goals(module):
            print(f"grows-with-goals {label}: {value:.0f} (baseline {old}); not ratcheted")
        elif value > old * (1 + tolerance / 100) and value - old > FLOOR:
            fails += 1
            print(f"FAIL {label}: {value:.0f} > {old} (+{100 * (value - old) / max(old, 1):.1f}%, tolerance {tolerance:g}%)")
        elif added is None and value < old * (1 - tolerance / 100) and old - value > FLOOR:
            print(f"decrease {module}: {value:.0f} < {old}")
    sources = {kind: sum(1 for m in rows if provenance.get(m) == kind)
               for kind in ("fresh", "kept", "compiled", "unequal")}
    for module in targets:
        if provenance.get(module) == "unequal":
            print(f"heartbeats: {module}: build record missing or unequal to the accepted record; "
                  "not counted as from this build")
    unequal = f", {sources['unequal']} unequal to their build record" if sources["unequal"] else ""
    print(f"heartbeats: {len(rows) - mismatches} of {len(targets)} target(s) compared, {fails} over baseline, "
          f"{mismatches} measured under another environment than their baseline "
          f"(records: {sources['fresh']} from this build, {sources['kept']} kept for the same inputs, "
          f"{sources['compiled']} compiled now{unequal}; inputs in records/*.inputs.json; environment "
          f"{run_fp or 'unrecorded'}, {unrecorded} baseline(s) without one)")
    return 1 if fails or mismatches or missing else 0


def write_baselines(libraries, rows, base, measured, *, full):
    """Use one serializer. A selected module belongs only in its first current root."""
    owners = {}
    for root in ROOTS:
        for module in libraries[root]:
            owners.setdefault(module, root)
    areas = {}
    for module in rows:
        areas.setdefault(area(module), set()).add(module)
    for root in ROOTS:
        folder = HERE / root
        if full:
            for path in folder.glob("*.tsv"):
                if path.stem not in areas:
                    path.unlink()
        for name, selected in areas.items():
            path = folder / f"{name}.tsv"
            body, known, headers = {}, {}, [HEADER.rstrip()]
            if not full and path.exists():
                headers = []
                for line in path.read_text().splitlines():
                    if line.startswith(ENVIRONMENT):
                        known[line[len(ENVIRONMENT):].partition(" ")[0]] = line
                    elif line.startswith("#") or not line:
                        headers.append(line)
                    else:
                        body[line.partition("\t")[0]] = line
            changed = full
            for module in selected:
                short = module[len(name) + 1:]
                if owners[module] != root:
                    if short in body:
                        del body[short]
                        changed = True
                    continue
                changed = True
                fp, env = measured[module]
                known[fp] = f"{ENVIRONMENT}{fp} {json.dumps(env, sort_keys=True)}"
                body[short] = f"{short}\t{base[module]}\t{fp}"
            if not changed:
                continue
            if not body:
                path.unlink(missing_ok=True)
                continue
            used = {fields[2] for line in body.values() if len(fields := line.split("\t")) > 2}
            folder.mkdir(exist_ok=True)
            lines = headers + [known[k] for k in sorted(used & known.keys())] + [body[k] for k in sorted(body)]
            path.write_text("\n".join(lines) + "\n")


def write(directory):
    libraries = library_modules()
    measured = {}
    base = read_baselines(measured)

    def taken(rows):
        run_fp, run_env = rows.environment
        for module, record in rows.items():
            base[module] = round(sum(r[2] for r in record) / 1000)
            if not run_fp or run_fp != environment_fingerprint(run_env):
                raise ValueError(f"heartbeats: cannot write {module} under another run environment")
            measured[module] = (run_fp, run_env)

    registered = set(itertools.chain.from_iterable(libraries.values()))

    def refresh(modules):
        # Never change the supplied run, even when upgrading pre-canonical
        # records. Finish all measurements before touching any baseline file.
        with tempfile.TemporaryDirectory(prefix="heartbeat-refresh-", dir=scratch_parent()) as tmp:
            rows = collect(tmp, modules)
            if set(rows) != set(modules):
                raise ValueError(f"heartbeats: incomplete refresh: {sorted(set(modules) - rows.keys())}")
            taken(rows)
            return rows

    if directory is None:
        rows = refresh(sorted(registered))
    else:
        directory = pathlib.Path(directory)
        records = directory / "records"
        targets = directory / "targets"
        required = {p.stem for p in records.glob("*.tsv")}
        required.update(p.name.removesuffix(".inputs.json") for p in records.glob("*.inputs.json"))
        if targets.exists():
            required.update(targets.read_text().split())
        # Only the current library roots have writable baselines. In particular
        # an earlier build may name a module deleted by the merge.
        modules = sorted(required & registered)
        # Landing copies only the remaining TSVs. Missing manifests request
        # replay in scratch, never a comparison using the supplied rows.
        try:
            rows = collect(directory, modules, fresh_only=True)
            if set(rows) != set(modules):
                raise ReplayChanged("heartbeats: missing gate records")
        except ReplayChanged as error:
            print(f"{error}; measuring refresh inputs", file=sys.stderr)
            rows = refresh(modules)
        else:
            taken(rows)
    write_baselines(libraries, rows, base, measured, full=directory is None)
    print(f"heartbeats: wrote {len(rows)} module(s)", file=sys.stderr)
    return 0


# Protected checking is explicit and experimental until runner/inventory review.
# Ordinary check/write do not activate or initialize this route.
PROTECTED_LIMITS = {
    'Solidity.Source.Agreement.PrimitiveSlot': 3441,
    'Solidity.Source.Agreement.PrimitiveCopySequenceControls': 7337,
}
PROTECTED_COUNTS = {m: (13, 5) if m.endswith('PrimitiveSlot') else (10, 1)
                    for m in PROTECTED_LIMITS}
HISTORICAL_COMMIT = '3f052b9f9bb3c1ce85c13ae565c742657d575500'
ACCEPTED_COMMIT = 'd00e22b1c56067ce35ef613f036c50e3bfcb1c60'
PROTECTED_MANIFEST = HERE / 'protected-commands.json'


class ProtectedError(ValueError):
    """The protected route has no success fallback for unverifiable inputs."""


def protected_require(condition, message):
    if not condition:
        raise ProtectedError(message)


def protected_digest(data):
    return hashlib.sha256(data).hexdigest()


def protected_hex(value):
    return isinstance(value, str) and re.fullmatch('[0-9a-f]{64}', value) is not None


def protected_decode(payload, anchor):
    protected_require(protected_hex(anchor), 'missing/invalid trusted manifest anchor')
    protected_require(protected_digest(payload) == anchor, 'manifest anchor mismatch')
    try:
        manifest = json.loads(payload)
        protected_require(manifest['schema'] == 1, 'manifest schema')
        protected_require(manifest['historical_commit'] == HISTORICAL_COMMIT and
                          manifest['accepted_commit'] == ACCEPTED_COMMIT, 'historical provenance')
        protected_require(set(manifest['modules']) == set(PROTECTED_LIMITS), 'whole inventory omission')
        for module, limit in PROTECTED_LIMITS.items():
            spec = manifest['modules'][module]
            old_count, new_count = PROTECTED_COUNTS[module]
            protected_require(type(spec['limit']) is int and spec['limit'] == limit, 'immutable old limit')
            old = spec['protected']
            protected_require(len(old) == old_count, 'protected inventory count')
            historical = [entry['historical'] for entry in old]
            accepted = [entry['accepted'] for entry in old]
            added, inventory = spec['additions'], spec['inventory']
            protected_require(len(added) == new_count, 'accepted addition count')
            protected_require(all(protected_hex(x) for x in historical + accepted + added + inventory),
                              'invalid command identity')
            protected_require(len(set(historical)) == old_count, 'duplicate historical command')
            protected_require(len(set(accepted + added)) == old_count + new_count, 'addition laundering')
            protected_require(len(inventory) == old_count + new_count and
                              set(inventory) == set(accepted + added), 'incomplete anchor inventory')
        return manifest
    except (KeyError, TypeError, json.JSONDecodeError, UnicodeError) as error:
        raise ProtectedError('malformed protected manifest') from error


def protected_manifest(path, anchor):
    try:
        return protected_decode(pathlib.Path(path).read_bytes(), anchor)
    except OSError as error:
        raise ProtectedError('missing protected manifest; initialization is held') from error


def initialize_protected(path, payload, anchor):
    """Fixture-only idempotent initializer. Production inventory is UNVERIFIABLE.

    No CLI initializes the production path. A fixture digest is not rollout
    authority. Future initialization needs independent historical/anchor review.
    """
    path = pathlib.Path(path)
    protected_require(path.resolve() != PROTECTED_MANIFEST.resolve(),
                      'production initialization blocked: historical inventory UNVERIFIABLE')
    protected_decode(payload, anchor)
    if path.exists():
        protected_require(path.read_bytes() == payload, 'manifest replacement/reseed refused')
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        tmp.write(payload)
        tmp.flush()
        os.fsync(tmp.fileno())
        name = tmp.name
    try:
        try:
            os.link(name, path)  # Atomic no-overwrite publication, including races.
        except FileExistsError:
            protected_require(path.read_bytes() == payload, 'concurrent manifest reseed')
    finally:
        os.unlink(name)


def protected_identity(label, data, start, end, terminal=False):
    protected_require(isinstance(label, str) and isinstance(data, bytes) and
                      type(start) is int and type(end) is int and type(terminal) is bool and
                      0 <= start <= end <= len(data), 'invalid identity boundary')
    try:
        data[:start].decode('utf-8')
        data[:end].decode('utf-8')
        value = [label, data[start:end].decode('utf-8'), terminal]
        return protected_digest(json.dumps(value, ensure_ascii=False, separators=(',', ':')).encode())
    except UnicodeError as error:
        raise ProtectedError('identity splits UTF-8 token') from error


def protected_inputs_equal(before, after):
    return bool(before) and before == after


def protected_rows(module, data, boundary, counts, manifest, nonce):
    """Validate complete paired inventories, then apply the fixed old cost rule."""
    try:
        protected_require(module in PROTECTED_LIMITS, 'unknown protected module')
        protected_require(protected_hex(nonce) and boundary['nonce'] == nonce, 'stale run nonce')
        protected_require(boundary['schema'] == 1 and boundary['module'] == module, 'boundary provenance')
        rows = boundary['rows']
        protected_require(counts is not None and len(rows) == len(counts) and len(rows) > 0,
                          'missing/partial measurement')
        ids, costs, previous = [], {}, 0
        for i, (row, count) in enumerate(zip(rows, counts)):
            start, end = row['start'], row['end']
            protected_require(type(start) is int and type(end) is int and
                              0 <= previous <= start <= end <= len(data), 'ambiguous command boundaries')
            protected_require(row['ordinal'] == i and type(row['terminal']) is bool, 'command ordering')
            terminal = row['terminal']
            protected_require(terminal == (i == len(rows) - 1), 'missing/premature completion')
            protected_require((start == end == len(data)) if terminal else start < end,
                              'invalid EOF or empty command')
            data[:start].decode('utf-8')
            data[:end].decode('utf-8')
            first = 1 + data[:start].count(b'\n')
            last = 1 + data[:end].count(b'\n')
            protected_require(row['first'] == first and row['last'] == last and
                              (count[0], count[1], count[3]) == (first, last, row['label']),
                              'cost/boundary inventory mismatch')
            protected_require(type(count[2]) is int and count[2] >= 0, 'invalid cost')
            protected_require(isinstance(row['effective_options'], str) and row['effective_options'] and
                              isinstance(row.get('parser_tree'), dict) and bool(row['parser_tree']),
                              'missing parser/options evidence')
            identity = protected_identity(row['label'], data, start, end, terminal)
            protected_require(identity not in costs, 'duplicate command')
            ids.append(identity)
            costs[identity] = count[2]
            previous = end
        spec = manifest['modules'][module]
        protected_require(ids == spec['inventory'], 'changed/missing command or addition laundering')
        old_raw = sum(costs[entry['accepted']] for entry in spec['protected'])
        limit = PROTECTED_LIMITS[module] * 1000
        # Deliberately independent of GATE_HEARTBEATS_TOLERANCE and ordinary baselines.
        protected_require(not (old_raw * 100 > limit * 102 and old_raw - limit > 10000),
                          f'old-command regression: {module}: {old_raw}/1000 > {limit}/1000')
        return {'old_raw': old_raw, 'total_raw': sum(costs.values())}
    except (KeyError, TypeError, IndexError, UnicodeError) as error:
        raise ProtectedError('malformed or incomplete protected evidence') from error


def protected_file_hash(path):
    digest = hashlib.sha256()
    with pathlib.Path(path).open('rb') as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b''):
            digest.update(chunk)
    return digest.hexdigest()


def protected_tree_hashes(root, files):
    result = {}
    for rel in sorted(files):
        path = root / rel
        protected_require(path.is_file() and not path.is_symlink() and
                          path.resolve().is_relative_to(root.resolve()), f'unverifiable input: {rel}')
        result[str(rel)] = protected_file_hash(path)
    return result


def protected_snapshot_files():
    names = git('ls-files', '-z').split('\0')
    files = [pathlib.Path(p) for p in names if p and
             (p.endswith('.lean') or p in ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain') or
              p == 'scripts/heartbeats/library/ratchet.py')]
    protected_require(pathlib.Path('lakefile.toml') in files, 'missing project configuration')
    return files


def protected_configuration(config):
    """Only the audited in-tree, dependency-free Lake configuration is supported."""
    protected_require(set(config) <= {'name', 'version', 'defaultTargets', 'enableArtifactCache',
                                     'lean_lib', 'lean_exe'}, 'unsupported package configuration')
    for kind in ('lean_lib', 'lean_exe'):
        for entry in config.get(kind, []):
            allowed = {'name', 'roots', 'globs', 'root', 'srcDir', 'weakLeanArgs',
                       'precompileModules', 'supportInterpreter'}
            protected_require(set(entry) <= allowed, 'unsupported compiler/build configuration')
            src = pathlib.PurePosixPath(entry.get('srcDir', '.'))
            protected_require(not src.is_absolute() and '..' not in src.parts,
                              'external library source directory')
            args = entry.get('weakLeanArgs', [])
            protected_require(args in ([], ['--tstack=131072']),
                              'unsupported compiler options or external plugin/search path')
            names = [entry['name']] + entry.get('roots', []) + entry.get('globs', [])
            if 'root' in entry:
                names.append(entry['root'])
            protected_require(all(isinstance(name, str) and
                                  re.fullmatch(r'[A-Za-z0-9_.-]+', name) for name in names),
                              'unsupported module/library name')


def protected_resource_limits():
    import resource
    resource.setrlimit(resource.RLIMIT_AS, (12 * 1024 ** 3, 12 * 1024 ** 3))


def protected_run(command, cwd, env, deadline, log):
    import time
    import signal
    remaining = deadline - time.monotonic()
    protected_require(remaining > 0, 'protected group exhausted 300s budget')
    with log.open('ab') as output:
        output.write((json.dumps(command) + '\n').encode())
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=output, stderr=subprocess.STDOUT,
                                   start_new_session=True, preexec_fn=protected_resource_limits)
        try:
            status = process.wait(timeout=remaining)
        except subprocess.TimeoutExpired as error:
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            raise ProtectedError('protected group exceeded 300s; no budget increase') from error
    protected_require(status == 0, f'protected subprocess failed; see {log}')


def protected_tools(directory, env, deadline):
    """Compile the trusted observer source afresh; never trust a plugin cache."""
    from types import SimpleNamespace
    discovery = directory / 'toolchain-env.log'
    protected_run(['lake', 'env'], ROOT, env, deadline, discovery)
    values = dict(line.split('=', 1) for line in discovery.read_text().splitlines()
                  if '=' in line and not line.startswith('['))
    lean = values.get('LEAN')
    protected_require(lean and pathlib.Path(lean).is_absolute(), 'unresolved pinned compiler')
    cfile = directory / 'HeartbeatLinter.c'
    plugin = directory / 'HeartbeatLinter.so'
    protected_run([lean, '-j1', f'--root={HERE}', '-c', str(cfile),
                   str(HERE / 'HeartbeatLinter.lean')], ROOT, env, deadline,
                  directory / 'plugin-build.log')
    protected_run([str(pathlib.Path(lean).parent / 'leanc'), '-shared', '-DLEAN_EXPORTING',
                   '-o', str(plugin), str(cfile)], ROOT, env, deadline,
                  directory / 'plugin-build.log')
    return SimpleNamespace(lean=lean, plugin=plugin,
                           args=['-j1', '-DElab.async=false', f'--plugin={plugin}'])


def protected_measure(directory, manifest):
    """Cold paired runs. Never consumes an existing cached measurement record."""
    import secrets
    import time
    import tomllib
    started = time.monotonic()
    memory = pathlib.Path('/proc/meminfo').read_text()
    available = int(re.search(r'MemAvailable:\s+(\d+)', memory).group(1))
    swap = int(re.search(r'SwapTotal:\s+(\d+)', memory).group(1))
    protected_require(swap == 0 and available >= 14 * 1024 ** 2, 'swap/headroom preflight')
    deadline = started + 300
    directory = pathlib.Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    nonce = secrets.token_hex(32)
    directory = directory / nonce
    directory.mkdir()
    files = protected_snapshot_files()
    original = protected_tree_hashes(ROOT, files)
    config = (ROOT / 'lakefile.toml').read_text()
    parsed = tomllib.loads(config)
    protected_configuration(parsed)
    package = ROOT / 'lake-manifest.json'
    protected_require(not package.exists() or not json.loads(package.read_text()).get('packages'),
                      'external package closure is not supported or verified')
    protected_require(not parsed.get('require'), 'unverified external package configuration')
    libraries = parsed.get('lean_lib', [])
    weak = next((x.get('weakLeanArgs', []) for x in libraries if x['name'] == 'Solidity'), None)
    protected_require(isinstance(weak, list) and all(isinstance(a, str) for a in weak), 'compiler options')
    env = {'PATH': os.environ['PATH'], 'LANG': 'C.UTF-8',
           'LEAN_NUM_THREADS': '1', 'LAKE_ARTIFACT_CACHE': 'false'}
    tool_dir = directory / (nonce + '-tooling')
    tool_dir.mkdir()
    tools = protected_tools(tool_dir, env, deadline)
    toolroot = pathlib.Path(tools.lean).resolve().parent.parent
    toolfiles = [p.relative_to(toolroot) for p in (toolroot / 'lib/lean').rglob('*')
                 if p.is_file()]
    toolfiles += [pathlib.Path('bin') / name for name in ('lean', 'lake', 'leanc')]
    toolchain = protected_tree_hashes(toolroot, toolfiles)
    plugin_hash = protected_file_hash(tools.plugin)
    provenance = {'source': original, 'toolchain': toolchain, 'plugin': plugin_hash,
                  'options': weak + tools.args, 'nonce': nonce}
    # No caller LEAN_PATH, cache, weak arguments or boundary mode is inherited.
    with tempfile.TemporaryDirectory(prefix='protected-', dir=directory) as tmp:
        tree = pathlib.Path(tmp)
        for rel in files:
            dest = tree / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, dest)
        protected_require(original == protected_tree_hashes(tree, files),
                          'source/import mutation while copying snapshot')
        changed, count = re.subn(r'(?m)^enableArtifactCache\s*=.*$', 'enableArtifactCache = false', config)
        protected_require(count == 1, 'cannot disable project artifact cache unambiguously')
        changed, args_count = re.subn(r'(?m)^weakLeanArgs = \[',
                                     'weakLeanArgs = [\"-j1\", \"-DElab.async=false\", ', changed)
        protected_require(args_count > 0, 'no bounded compiler arguments')
        (tree / 'lakefile.toml').write_text(changed)
        env['LAKE_CACHE_DIR'] = str(tree / 'empty-cache')
        env['PATH'] = str(toolroot / 'bin') + os.pathsep + env.get('PATH', '')
        provenance['environment'] = dict(env)
        provenance['mode_environment'] = {'boundaries': {'HEARTBEATS_BOUNDARY_NONCE': nonce},
                                          'counts': {}}
        provenance['effective_config'] = protected_file_hash(tree / 'lakefile.toml')
        snapshot = protected_tree_hashes(tree, files)
        cmd = [str(toolroot / 'bin/lake'), 'build', *PROTECTED_LIMITS]
        protected_run(cmd, tree, env, deadline, directory / 'cold-build.log')
        buildfiles = [p.relative_to(tree) for p in (tree / '.lake/build').rglob('*')
                      if p.is_file()]
        protected_require(buildfiles, 'missing cold dependency build evidence')
        for rel in buildfiles:
            if rel.suffix == '.trace':
                trace = json.loads((tree / rel).read_text())
                protected_require(not trace.get('synthetic', False) and isinstance(trace.get('inputs'), list)
                                  and trace['inputs'] and trace.get('outputs') and trace.get('log'),
                                  'incomplete/synthetic dependency build trace')
        provenance['build'] = protected_tree_hashes(tree, buildfiles)
        results = {}
        provenance['runs'] = []
        for module in PROTECTED_LIMITS:
            rowfiles = {}
            for mode in ('boundaries', 'counts'):
                out = tree / (mode + '-' + module)
                out.mkdir()
                runenv = {**env, 'HEARTBEATS_DIR': str(out)}
                if mode == 'boundaries':
                    runenv['HEARTBEATS_BOUNDARY_NONCE'] = nonce
                command = [str(toolroot / 'bin/lake'), 'env', tools.lean, source(module),
                           *weak, *tools.args]
                provenance['runs'].append({'module': module, 'mode': mode,
                                           'argv': command, 'environment': runenv})
                protected_run(command, tree, runenv, deadline, directory / (module + '-' + mode + '.log'))
                suffix = '.boundaries.json' if mode == 'boundaries' else '.tsv'
                record = out / (module + suffix)
                protected_require(record.is_file(), f'missing complete fresh {mode}')
                rowfiles[mode] = record
                protected_require(protected_inputs_equal(snapshot, protected_tree_hashes(tree, files)) and
                                  provenance['build'] == protected_tree_hashes(tree, [
                                      p.relative_to(tree) for p in (tree / '.lake/build').rglob('*')
                                      if p.is_file()]),
                                  'source/import/build mutation between paired runs')
            data = (tree / source(module)).read_bytes()
            boundary = json.loads(rowfiles['boundaries'].read_text())
            results[module] = protected_rows(module, data, boundary, read_record(rowfiles['counts']),
                                            manifest, nonce)
            for mode, record in rowfiles.items():
                dest = directory / (nonce + '-' + record.name)
                shutil.copyfile(record, dest)
                results[module][mode + '_sha256'] = protected_file_hash(dest)
        protected_require(original == protected_tree_hashes(ROOT, files) and
                          toolchain == protected_tree_hashes(toolroot, toolfiles) and
                          plugin_hash == protected_file_hash(tools.plugin), 'input mutation during measurement')
        import resource
        provenance['child_maxrss_kib'] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        provenance['seconds'] = time.monotonic() - started
        protected_require(provenance['seconds'] <= 300, 'protected group exhausted 300s budget')
        provenance['logs'] = protected_tree_hashes(directory, [
            p.relative_to(directory) for p in directory.rglob('*.log')])
        receipt = {'provenance': provenance, 'results': results, 'complete': True}
        (directory / (nonce + '-receipt.json')).write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
        return receipt


def protected_check(directory, manifest_path=PROTECTED_MANIFEST):
    """Explicit prototype route; trusted-runner activation is not deployed."""
    try:
        manifest = protected_manifest(manifest_path, os.environ.get('HEARTBEATS_PROTECTED_ANCHOR_SHA256'))
        receipt = protected_measure(directory, manifest)
        print(f'protected heartbeats: {len(receipt["results"])} modules, old limits preserved')
        return 0
    except (ProtectedError, OSError, ValueError, subprocess.SubprocessError) as error:
        print(f'protected heartbeats: FAIL {error}', file=sys.stderr)
        return 1


def isolated(run, *args):
    """run(*args) with a private copy of Lake's cache in this process's environment. Without one
    nothing runs: Lake would rewrite shared artifacts under the readers of other checkouts."""
    global CACHE
    session = os.environ.pop(isolate.SESSION, None)
    if session:
        isolate.die_with_parent(os.getppid())
    saved = dict(os.environ)
    try:
        with isolate.interruptible():
            private = isolate.attach(ROOT, session)
            if private is None:
                return run(*args)
            with private:
                CACHE = private
                os.environ.update(private.variables())
                before = private.mark()
                status = run(*args)
                if status == 0:
                    private.publish()
                else:
                    private.discard(before)
                private.report()
                return status
    except isolate.IsolationError as error:
        print(f"heartbeats: {error}", file=sys.stderr)
        return 1
    except isolate.Interrupted as stop:
        isolate.end_by(stop.signum)
    finally:
        CACHE = None
        os.environ.clear()
        os.environ.update(saved)


def main(argv):
    if len(argv) in (2, 3) and argv[0] == "check-protected":
        ordinary = isolated(check, argv[1])
        guarded = protected_check(argv[1], pathlib.Path(argv[2]) if len(argv) == 3 else PROTECTED_MANIFEST)
        return int(bool(ordinary or guarded))
    if len(argv) >= 3 and argv[0] == "build":
        return isolated(build, argv[1], argv[2:])
    if len(argv) == 2 and argv[0] == "check":
        return isolated(check, argv[1])
    if argv and argv[0] == "write" and len(argv) <= 2:
        return isolated(write, argv[1] if len(argv) == 2 else None)
    sys.exit(__doc__.split("\n\n")[1])


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
