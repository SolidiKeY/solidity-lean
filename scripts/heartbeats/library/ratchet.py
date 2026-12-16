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
built as the plain gate builds it and gets no record. Each module Lean
compiles writes DIR/records/<Module>.tsv: `first line, last line, raw heartbeats,
kind and name` per command, and DIR/records/<Module>.inputs.json: what the count
depends on (the module's `.olean` hash, the name and `.olean` hash of every module it
imports directly or not, LEAN_GITHASH, the observer and the options). Records are
also kept beside Lake's artifact cache (or in $HEARTBEATS_STORE) under a fingerprint
of those inputs, so a module that a later build takes from the cache still has its
count. A kept record is reused only for the same inputs: the same `.olean` built
against other imports is another record (H10183: a record kept by the `.olean` hash
alone let a gate compare a count taken under another import closure). A target with
no record for its inputs is compiled once more with `lake lean`, without outputs,
and a record kept under other inputs is named on stderr, never compared; that
compile is the only cost over the build. `check` says where each record came from.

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
only print) and the others together are held to the baseline. A decrease in an
unchanged module, a new module and a module without a record only print; so
does every target outside the two roots (TestSuite, corpus, slow examples).
A module in GROWS_WITH_GOALS, or a submodule of one, holds `#goal_pin` rows (Pins.Stable
holds most of the Goals.Pins table). Its cost grows as pin rows are added or a pinned
goal's statement changes: `check` prints its delta as `grows-with-goals` and never
fails on it, so a slowdown there is reported, not caught; the land regenerates its
baseline (H10297).
A full `write` compiles what has no record one module at a time; HEARTBEATS_JOBS=N
runs N at once.
"""
import concurrent.futures, hashlib, json, os, pathlib, platform, re, shutil, subprocess, sys, tempfile

# Import drift, measured (hb3 result): 1290 modules rebuilt with unchanged source under six
# leaf merges moved by at most 0.7 units; under a merge that changed 72 widely imported
# files, 2 of 3200 rebuilt modules grew by more than 1% (1.5% and 1.7%), none by 2%.
TOLERANCE = 2.0  # percent
FLOOR = 10  # units; a growth below this never fails
# Goal-pin modules, whose cost scales with their pin rows (H10297): reported, never a failure.
# Each entry also covers its submodules (Solidity.Goals.Pins.Stable).
GROWS_WITH_GOALS = frozenset({"Solidity.Goals.Pins", "Solidity.Examples.Goals.Pins"})
HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
ROOTS = ("Solidity", "SolidityExamples", "SolidityControls")
HEADER = "# generated by scripts/heartbeats/library/ratchet.py write; never edit by hand\n"
ENVIRONMENT = "# environment "  # a baseline file's header line: fingerprint, then the environment as JSON
# Variables named in the environment: the ones Lean or its loader read that can change a count.
# Paths differ per checkout and toolchain install and say nothing the binary hashes do not;
# LEAN_NUM_THREADS is overridden by -j1 (H10202 measurement: equal counts with it set or unset).
UNRECORDED = {"LEAN", "LEAN_AR", "LEAN_CC", "LEAN_GITHASH", "LEAN_NUM_THREADS", "LEAN_PATH",
              "LEAN_SRC_PATH", "LEAN_SYSROOT"}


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


def import_closure(module, graph, dirs=None):
    """Every module of this package that module imports, directly or not (memo in graph).
    Toolchain modules (Init, Std, Lean, ...) have no file here; LEAN_GITHASH names them."""
    dirs = source_dirs() if dirs is None else dirs
    seen, stack = set(), [module]
    while stack:
        current = stack.pop()
        if current not in graph:
            path = module_file(current, dirs)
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


class Tools:
    """The toolchain, the compiled plugin and the record store."""

    def __init__(self):
        self.env = lake_env()
        self.lean = self.env["LEAN"]
        source = (HERE / "HeartbeatLinter.lean").read_bytes()
        key = hashlib.sha256(source + self.env.get("LEAN_GITHASH", "").encode()).hexdigest()[:16]
        self.graph = {}
        self.others = None
        cache = os.environ.get("HEARTBEATS_STORE") or (
            os.path.join(self.env["LAKE_CACHE_DIR"], "heartbeats") if self.env.get("LAKE_CACHE_DIR")
            else str(ROOT / ".lake/build/heartbeats"))
        self.store = pathlib.Path(cache) / key
        self.plugin = self.store / "HeartbeatLinter.so"
        if not self.plugin.exists():
            self.store.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=self.store) as tmp:
                c, so = os.path.join(tmp, "HeartbeatLinter.c"), os.path.join(tmp, "HeartbeatLinter.so")
                subprocess.check_call([self.lean, f"--root={HERE}", "-c", c, str(HERE / "HeartbeatLinter.lean")])
                leanc = os.path.join(os.path.dirname(self.lean), "leanc")
                subprocess.check_call([leanc, "-shared", "-DLEAN_EXPORTING", "-o", so, c])
                os.replace(so, self.plugin)
        self.args = ["-j1", "-DElab.async=false", f"--plugin={self.plugin}"]
        # What a count depends on besides the source and the imports, without local paths.
        self.options = weak_args() + ["-j1", "-DElab.async=false", f"--plugin=HeartbeatLinter@{key}"]
        self.environment = environment(self.lean, self.env.get("LEAN_GITHASH", ""), self.options)

    def oleans(self, modules):
        """module -> content hash of its current `.olean` (Lake's cache names artifacts by it)."""
        out = {}
        for start in range(0, len(modules), 1000):
            part = modules[start:start + 1000]
            done = subprocess.run(["lake", "query", *(f"+{m}:olean" for m in part)], cwd=ROOT, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
            paths = [line for line in done.stdout.splitlines() if line.endswith(".olean")]
            if done.returncode != 0 or len(paths) != len(part):
                continue
            for module, path in zip(part, paths):
                side = pathlib.Path(path + ".hash")
                key = side.read_text().strip() if side.exists() else pathlib.Path(path).stem
                if key.isdigit():
                    out[module] = key
        return out

    def inputs(self, modules):
        """module -> the inputs its count depends on: its own `.olean`, the name and `.olean`
        of every module it imports (directly or not), the toolchain, the observer and the
        options. Missing when one of those `.olean` hashes is unknown."""
        dirs = source_dirs()
        closures = {m: import_closure(m, self.graph, dirs) for m in modules}
        hashes = self.oleans(sorted(set(modules).union(*closures.values())))
        out = {}
        for module, closure in closures.items():
            if module in hashes and closure <= hashes.keys():
                out[module] = {"module": module, "olean": hashes[module],
                               "imports": {m: hashes[m] for m in sorted(closure)},
                               "toolchain": self.env.get("LEAN_GITHASH", ""), "options": self.options,
                               "environment": environment_fingerprint(self.environment)}
        return out

    def kept(self, modules, records=None):
        """module -> where its record is kept: named after a fingerprint of all its inputs, so a
        record is reused only for the same module built against the same imports and options.
        With records, also writes each module's inputs to records/<Module>.inputs.json."""
        out = {}
        for module, inputs in self.inputs(modules).items():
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


def file_sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def environment(lean, githash, options, variables=None):
    """What a count depends on besides the source and the imports: the toolchain by name and by
    the bytes of its binaries (the same LEAN_GITHASH can name another build), the machine, the
    options and the variables Lean reads. A count is compared only with a baseline measured under
    the same environment (H10202: 8366/8196 on the factory runner, 8201/8030 in containers, for
    one source and one toolchain name)."""
    variables = os.environ if variables is None else variables
    prefix = pathlib.Path(lean).resolve().parent.parent
    binaries = {"bin/lean": file_sha256(prefix / "bin/lean")}
    for library in sorted((prefix / "lib/lean").glob("lib*.so")):
        binaries[f"lib/lean/{library.name}"] = file_sha256(library)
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


def read_record(path):
    """Rows (first line, last line, raw heartbeats, label); None when unreadable."""
    rows = []
    try:
        for line in pathlib.Path(path).read_text().splitlines():
            first, last, raw, label = line.split("\t", 3)
            rows.append((int(first), int(last), int(raw), label))
    except (OSError, ValueError):
        return None
    return rows


def keep(record, kept):
    """Copy a record into the store; other checkouts read it, so replace it whole."""
    part = kept.with_name(f"{kept.name}.{os.getpid()}")
    shutil.copyfile(record, part)
    os.replace(part, kept)


def build(directory, targets):
    directory = pathlib.Path(directory).resolve()
    records = directory / "records"
    records.mkdir(parents=True, exist_ok=True)
    for stale in [*records.glob("*.tsv"), *records.glob("*.inputs.json")]:
        stale.unlink()
    (directory / "environment.json").unlink(missing_ok=True)
    (directory / "targets").write_text("".join(t + "\n" for t in targets))
    try:
        tools = Tools()
    except (OSError, subprocess.CalledProcessError, KeyError) as error:
        print(f"heartbeats: no plugin or environment ({error}); plain build", file=sys.stderr)
        return plain_build(targets)
    write_environment(directory, tools.environment)
    extra = "".join(json.dumps(a) + ", " for a in tools.args)
    lakefile, count = re.subn(r"(?m)^weakLeanArgs = \[", lambda m: m.group(0) + extra, (ROOT / "lakefile.toml").read_text())
    if not count:
        sys.exit("heartbeats: lakefile.toml has no weakLeanArgs to extend")
    (directory / "lakefile.toml").write_text(lakefile)
    env = {**os.environ, "HEARTBEATS_DIR": str(records)}
    plain = set()
    status = 0
    for target in targets:
        while True:
            current, failed = lake(["-f", str(directory / "lakefile.toml"), "build", target], env)
            for module in failed:  # written before Lean failed
                (records / f"{module}.tsv").unlink(missing_ok=True)
            if current == 0 or not failed or set(failed) <= plain:
                break
            # A proof with a pinned maxHeartbeats can fail only with Elab.async=false:
            # build what failed as the plain gate does, then go on with the rest.
            plain.update(failed)
            print(f"heartbeats: plain build of {' '.join(failed)}", flush=True)
            fallback = plain_build(failed)
            if fallback != 0:
                current = fallback
                break
        if current != 0:
            current = plain_build([target])
        # A later target must not erase an unresolved earlier failure.
        if status == 0:
            status = current
    (directory / "plain").write_text("".join(m + "\n" for m in sorted(plain)))
    if status == 0:
        fresh = sorted(record.stem for record in records.glob("*.tsv"))
        for module, kept in tools.kept(fresh, records).items():
            keep(records / f"{module}.tsv", kept)
    return status


def plain_build(targets):
    """Build every requested target serially, retaining the first failure."""
    status = 0
    for target in targets:
        current = subprocess.call(["lake", "build", target], cwd=ROOT)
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


def measure(tools, module, records):
    """Compile one built module again, without outputs, for its record."""
    done = subprocess.run(["lake", "lean", source(module), "--", *weak_args(), *tools.args], cwd=ROOT,
                          env={**os.environ, "HEARTBEATS_DIR": str(records)},
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if done.returncode != 0:
        (records / f"{module}.tsv").unlink(missing_ok=True)
    return (records / f"{module}.tsv").exists()


def collect(directory, modules, fresh_only=False, provenance=None):
    """module -> rows, from this build's records, else the ones kept for the same inputs,
    else a compile. provenance, when given, gets module -> fresh, kept or compiled."""
    provenance = {} if provenance is None else provenance
    directory = pathlib.Path(directory)
    records = directory / "records"
    records.mkdir(parents=True, exist_ok=True)
    plain = set((directory / "plain").read_text().split()) if (directory / "plain").exists() else set()
    missing = [m for m in modules if not (records / f"{m}.tsv").exists() and m not in plain
               and (ROOT / source(m)).is_file()]
    if missing and not fresh_only:
        tools = Tools()
        if read_environment(directory)[0] is None:
            write_environment(directory, tools.environment)
        kept = tools.kept(missing, records)
        compile_ = []
        for module in missing:
            if module in kept and read_record(kept[module]) is not None:
                shutil.copyfile(kept[module], records / f"{module}.tsv")
                provenance[module] = "kept"
            else:
                compile_.append(module)
                other = tools.foreign(module, kept[module]) if module in kept else 0
                if other:  # never a delta against a count taken under other inputs
                    print(f"heartbeats: {module}: {other} kept record(s) measured under other imports, options "
                          "or environment (or keyed by its .olean alone), not used; compiling", file=sys.stderr)
        if compile_:
            print(f"heartbeats: compiling {len(compile_)} module(s) that have no record", file=sys.stderr)
            # `lake lean` reads imports from .lake/build, where Lake leaves no copy of what it
            # fetched from its artifact cache; place them (never overwrites, H91).
            subprocess.run([sys.executable, str(ROOT / "scripts/ci/restore-lake-artifacts.py"), str(ROOT)],
                           cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            # one at a time, as the gate builds; HEARTBEATS_JOBS=N for a full `write`
            with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("HEARTBEATS_JOBS") or 1)) as pool:
                for module, ok in zip(compile_, pool.map(lambda m: measure(tools, m, records), compile_)):
                    if ok:
                        provenance[module] = "compiled"
                    if ok and module in kept:
                        keep(records / f"{module}.tsv", kept[module])
    out = {m: read_record(records / f"{m}.tsv") for m in modules if (records / f"{m}.tsv").exists()}
    out = {m: rows for m, rows in out.items() if rows is not None}
    for module in out:
        provenance.setdefault(module, "fresh")
    return out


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


def check(directory):
    tolerance = float(os.environ.get("GATE_HEARTBEATS_TOLERANCE") or TOLERANCE)
    targets_file = pathlib.Path(directory) / "targets"
    targets = targets_file.read_text().split() if targets_file.exists() else []
    provenance = {}
    try:
        rows = collect(directory, targets, provenance=provenance)
    except (OSError, subprocess.CalledProcessError, KeyError) as error:
        print(f"heartbeats: cannot record ({error})")
        return 1
    measured = {}
    base = read_baselines(measured)
    run_fp, run_env = read_environment(directory)
    merge = git("merge-base", os.environ.get("GATE_BASE", "origin/master"), "HEAD").strip()
    fails = mismatches = unrecorded = 0
    for module in targets:
        if module not in rows:
            print(f"no record {module}")
            continue
        total = sum(r[2] for r in rows[module]) / 1000
        if module not in base:
            if total > FLOOR:
                print(f"new module {module}: {total:.0f}")
            continue
        here = record_environment(directory, module) or run_fp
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
        added = added_lines(merge, source(module))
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
    sources = {kind: sum(1 for m in rows if provenance.get(m) == kind) for kind in ("fresh", "kept", "compiled")}
    print(f"heartbeats: {len(rows) - mismatches} of {len(targets)} target(s) compared, {fails} over baseline, "
          f"{mismatches} measured under another environment than their baseline "
          f"(records: {sources['fresh']} from this build, {sources['kept']} kept for the same inputs, "
          f"{sources['compiled']} compiled now; inputs in records/*.inputs.json; environment "
          f"{run_fp or 'unrecorded'}, {unrecorded} baseline(s) without one)")
    return 1 if fails or mismatches else 0


def record_environment(directory, module):
    """The environment fingerprint a module's record was measured under, from its inputs."""
    try:
        return json.loads((pathlib.Path(directory) / "records" / f"{module}.inputs.json").read_text())["environment"]
    except (OSError, ValueError, KeyError, TypeError):
        return None


def write(directory):
    libraries = library_modules()
    measured = {}
    base = read_baselines(measured)

    def taken(where):
        run_fp, run_env = read_environment(where)
        for module, record in rows.items():
            base[module] = round(sum(r[2] for r in record) / 1000)
            fp = record_environment(where, module) or run_fp
            if fp is None:
                measured.pop(module, None)
            else:
                measured[module] = (fp, run_env if fp == run_fp else measured.get(module, (None, None))[1])

    if directory is None:
        with tempfile.TemporaryDirectory() as tmp:
            rows = collect(tmp, [m for modules in libraries.values() for m in modules])
            taken(tmp)
        for module in (m for modules in libraries.values() for m in modules if m not in rows):
            print(f"no record {module}" + (" (baseline kept)" if module in base else ""))
    else:
        rows = collect(directory, [p.stem for p in (pathlib.Path(directory) / "records").glob("*.tsv")], fresh_only=True)
        taken(directory)
    seen = set()
    for root in ROOTS:
        files, envs = {}, {}
        for module in sorted(m for m in set(libraries[root]) - seen if m in base):
            fp, env = measured.get(module, (None, None))
            files.setdefault(area(module), []).append(
                f"{module[len(area(module)) + 1:]}\t{base[module]}" + (f"\t{fp}" if fp else "") + "\n")
            if fp and env is not None:
                envs.setdefault(area(module), {})[fp] = env
        seen.update(libraries[root])
        (HERE / root).mkdir(exist_ok=True)
        for path in (HERE / root).glob("*.tsv"):
            if path.stem not in files:
                path.unlink()
        for name, lines in files.items():
            named = "".join(f"{ENVIRONMENT}{fp} {json.dumps(env, sort_keys=True)}\n"
                            for fp, env in sorted(envs.get(name, {}).items()))
            (HERE / root / f"{name}.tsv").write_text(HEADER + named + "".join(lines))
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


def main(argv):
    if len(argv) in (2, 3) and argv[0] == "check-protected":
        ordinary = check(argv[1])
        guarded = protected_check(argv[1], pathlib.Path(argv[2]) if len(argv) == 3 else PROTECTED_MANIFEST)
        return int(bool(ordinary or guarded))
    if len(argv) >= 3 and argv[0] == "build":
        return build(argv[1], argv[2:])
    if len(argv) == 2 and argv[0] == "check":
        return check(argv[1])
    if argv and argv[0] == "write" and len(argv) <= 2:
        return write(argv[1] if len(argv) == 2 else None)
    sys.exit(__doc__.split("\n\n")[1])


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
