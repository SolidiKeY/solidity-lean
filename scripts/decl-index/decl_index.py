#!/usr/bin/env python3
"""Declaration index: statement hashes of the built library, for checks a token scan cannot do.

DeclIndex.lean (next to this file) writes one JSON line per user-facing declaration with a
hash of its elaborated statement (binder names, binder info and universe names do not
matter). On that index:
  duplicates  theorems whose statements are equal (aliases `theorem a := b` and deprecated
              declarations are not counted); a group of k counts k-1 redundant theorems.
              Structure-field projections are not counted either.
  ratchet     the redundant count of a full index may not exceed scripts/decl-index/baseline.json
              (lower it with `ratchet --update` once duplicates are removed).
  compare     a head index of the touched modules against the master index: a new theorem
              whose statement equals an existing theorem's (a renamed copy, a requalified copy)
              fails; a changed or removed statement is listed, and fails with
              --statement-preserving. A rename (old name gone, same statement) passes.
              Deliberate cases pass with a Git trailer in base..head:
              `Review-Check: duplicates <reason>` or `Review-Check: statements <reason>`.
  gate        what scripts/coord-tools/gate.sh runs when GATE_DECL_INDEX=1:
              checkpoint|full: index Solidity at HEAD into the cache (incrementally from a
              cached first-parent ancestor: only changed modules are re-indexed; a full run
              after a toolchain or lakefile change or over 400 changed modules), then the ratchet;
              checkpoint reports setup problems as SKIP when GATE_DECL_INDEX=1;
              touched checks duplicates against the merge base or its newest cached
              first-parent ancestor, and statements against the exact merge base only.
              With no usable cached index it reports SKIP.
              GATE_STATEMENT_PRESERVING=1 adds --statement-preserving.
  query       elaborate each file (proofs may use sorry) and find matching theorem
              statements in Solidity, including in modules the file does not import.
Cache: $DECL_INDEX_CACHE, else <git common dir>/decl-index (shared by worktrees), one
<sha>.jsonl per indexed commit (about 45 MB), the newest 10 kept.

Usage: decl_index.py dump [--out FILE] [MODULE...]       (default module Solidity)
       decl_index.py duplicates INDEX [--top N]
       decl_index.py ratchet INDEX [--update]
       decl_index.py compare --base-index B --head-index H [--base REV] [--statement-preserving]
       decl_index.py gate touched|checkpoint|full
       decl_index.py query FILE...
Exit 0 pass/no matches, 1 policy failure/matches, 2 setup error.
"""
import argparse, json, os, pathlib, re, signal, subprocess, sys, tempfile, tomllib
from collections import defaultdict

sys.dont_write_bytecode = True
HERE = pathlib.Path(__file__).resolve().parent
SCRIPT = HERE / "DeclIndex.lean"
BASELINE = HERE / "baseline.json"
KEEP = 10
INCREMENTAL_DEPTH, INCREMENTAL_MODULES = 50, 400


class SetupError(Exception):
    pass


def git(*args, cwd=None):
    r = subprocess.run(["git", *args], capture_output=True, text=True, cwd=cwd)
    if r.returncode: raise SetupError(f"git {' '.join(args)}: {r.stderr.strip()}")
    return r.stdout.strip()


def root():
    return pathlib.Path(git("rev-parse", "--show-toplevel"))


# ---- Index ------------------------------------------------------------------------------------

def artifacts():
    """Every Lake artifact cache directory that may hold this toolchain's oleans. Lake's cache
    location depends on the host (LAKE_CACHE_DIR, the XDG cache, ~/.cache/lake or the elan
    toolchain), so all existing candidates are searched rather than one guess: on the
    coordinator host the guess missed the cache Lake had built into, nothing was linked for a
    module new on the lane, and Lean failed on the missing MemoryStructDefaultPlan.olean."""
    cands = []
    if os.environ.get("LAKE_CACHE_DIR"): cands.append(pathlib.Path(os.environ["LAKE_CACHE_DIR"]))
    xdg = os.environ.get("XDG_CACHE_HOME")
    if xdg: cands.append(pathlib.Path(xdg) / "lake")
    cands.append(pathlib.Path.home() / ".cache/lake")
    try: r = subprocess.run(["elan", "which", "lean"], capture_output=True, text=True)
    except OSError: r = None
    if r is not None and not r.returncode and r.stdout.strip():
        cands.append(pathlib.Path(r.stdout.strip()).parent.parent / "lake/cache")
    out = []
    for c in cands:
        a = (c / "artifacts").resolve()
        if a.is_dir() and a not in out: out.append(a)
    return out


def lake_cache_dirs(top=None):
    """The cache directories Lake itself reports: `lake env` exports the cache it uses
    (LAKE_CACHE_DIR, or the artifact cache of this workspace), so a fetch into a cache none of
    the fixed guesses names is still found (H1071: the coordinator host fetched four Evm modules
    into such a cache). The workspace-local `.lake/cache` is included too."""
    top = top or _top()
    out = []
    if top is not None: out.append(top / ".lake/cache")
    try:
        r = subprocess.run(["lake", "env", "env"], cwd=top, capture_output=True, text=True, timeout=60)
    except Exception: return out  # a probe: no Lake or an odd host leaves the fixed guesses
    if getattr(r, "returncode", 1) or not isinstance(getattr(r, "stdout", None), str): return out
    for line in r.stdout.splitlines():
        k, _, v = line.partition("=")
        if v and k.startswith("LAKE") and "CACHE" in k:
            out.append(pathlib.Path(v))
            if k != "LAKE_CACHE_DIR": out.append(pathlib.Path(v).parent)
    return out


def _top():
    try: return root()
    except Exception: return None


def hash_file_hashes(stem):
    """The artifact hashes Lake recorded next to a module's build path (`X.olean.hash`,
    `X.hash`): a fetched module can have these without a trace naming its outputs."""
    out = []
    for f in (stem.parent / (stem.name + ".olean.hash"), stem.parent / (stem.name + ".hash")):
        try: t = f.read_text().strip()
        except OSError: continue
        if t: out.append(hex_hash(t))
    return out


def hex_hash(h):
    """Lake's artifact file stem for a hash: traces may store it as a decimal number."""
    if isinstance(h, int) or (isinstance(h, str) and h.isdigit()):
        return "%016x" % int(h)
    return str(h).split(".", 1)[0]


def source_dirs(top):
    config = top / "lakefile.toml"
    if not config.is_file():
        return [top]
    with config.open("rb") as f:
        package = tomllib.load(f)
    return list(dict.fromkeys([top, *(top / lib.get("srcDir", ".") for lib in package.get("lean_lib", []))]))


def module_source(dirs, module):
    rel = module.replace(".", "/") + ".lean"
    return next((d / rel for d in dirs if (d / rel).is_file()), None)


def import_closure(top, modules):
    """The named modules and their transitive imports with source files in this Lake package."""
    dirs = source_dirs(top)
    seen, visited, todo = set(), set(), list(modules)
    while todo:
        m = todo.pop()
        if m in visited:
            continue
        visited.add(m)
        if (file := module_source(dirs, m)) is not None:
            seen.add(m)
            try:
                todo.extend(header_imports(file.read_text()))
            except OSError as e:
                raise SetupError(f"{m}: {e}") from e
    return seen


def affected_modules(top, modules, seeds, limit=None):
    """Expand changed Lean inputs to the project modules that can depend on them."""
    reverse = defaultdict(set)
    dirs = source_dirs(top)
    for module in modules:
        source = module_source(dirs, module)
        if source is not None:
            for dep in header_imports(source.read_text()):
                reverse[dep].add(module)
    affected = set(seeds)
    todo = list(affected)
    while todo and (limit is None or len(affected) <= limit):
        added = reverse[todo.pop()] - affected
        affected.update(added)
        todo.extend(added)
    return affected


def header_imports(text):
    """The modules a Lean file's header imports: comments (`--` and nested `/- -/`, doc
    comments included) are skipped, `module`/`prelude` and `public`/`meta` prefixes and `all`
    are allowed, and the header ends at the first other token."""
    out, i, n, words = [], 0, len(text), []
    while i < n:  # tokenize header, dropping comments
        if text.startswith("--", i):
            j = text.find("\n", i); i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i): depth += 1; i += 2
                elif text.startswith("-/", i): depth -= 1; i += 2
                else: i += 1
        elif text[i].isspace(): i += 1
        else:
            j = i
            while j < n and not text[j].isspace() and not text.startswith("--", j) and not text.startswith("/-", j): j += 1
            words.append(text[i:j]); i = j
            if len(words) > 1 and words[-2] not in ("import", "public", "meta", "all", "module", "prelude") \
                    and words[-1] not in ("import", "public", "meta"):
                break
    k = 0
    while k < len(words):
        w = words[k]
        if w in ("module", "prelude", "public", "meta", "all"): k += 1; continue
        if w == "import" and k + 1 < len(words):
            m = words[k + 1]
            if m == "all" and k + 2 < len(words): m = words[k + 2]; k += 1
            out.append(m); k += 2; continue
        break
    return out


def trace_hashes(o):
    """Every artifact hash in a trace's `outputs`: a string, a list, or a dict of them, with
    any `.olean`-style extension dropped (Lake versions differ in the shape)."""
    if isinstance(o, str): return [hex_hash(o)]
    if isinstance(o, int) and not isinstance(o, bool): return [hex_hash(o)]
    if isinstance(o, dict): o = list(o.values())
    if isinstance(o, list): return [h for x in o for h in trace_hashes(x)]
    return []


def trace_dep_hash(t):
    """The input hash (`depHash`) a module's trace records, or None."""
    try: v = json.loads(t.read_text()).get("depHash")
    except (OSError, ValueError, AttributeError): return None
    return None if v is None or isinstance(v, bool) else str(v)


def jsonl_outputs(arts, dep):
    """Resolve the output set in Lake's inputs cache when a trace omits outputs.
    Conflicting records are evidence of an inconsistent build.
    """
    if dep is None:
        return {}
    found = set()
    for art in arts:
        for f in sorted((art.parent / "inputs").glob("*.jsonl")) if (art.parent / "inputs").is_dir() else []:
            try: lines = f.read_text().splitlines()
            except OSError: continue
            for line in lines:
                try: r = json.loads(line)
                except ValueError: continue
                if isinstance(r, list) and len(r) == 2:
                    input_hash, o = r
                elif isinstance(r, dict):
                    input_hash = r.get("i", r.get("depHash"))
                    o = r.get("o", r.get("outputs"))
                else:
                    continue
                if str(input_hash) != dep:
                    continue
                hashes = tuple(olean_outputs(o).items())
                if hashes:
                    found.add(hashes)
    return dict(next(iter(found), ())) if len(found) <= 1 else {"olean": "ambiguous:" + dep}


OLEAN_PARTS = ("olean", "olean.server", "olean.private")


def olean_outputs(outputs):
    """Lake's outputs.o is ordered: primary, server, private. Modules can also need IR."""
    values = outputs.get("o", []) if isinstance(outputs, dict) else outputs
    parts = dict(zip(OLEAN_PARTS, trace_hashes(values)))
    if isinstance(outputs, dict) and outputs.get("r") is not None:
        parts["ir"] = hex_hash(outputs["r"])
    return parts


def _link_pass(build, lib, arts, need, linked, stale):
    """Resolve each required artifact from the trace, with a local fallback checked by Lean."""
    names = {p.name: p for art in reversed(arts) for p in art.iterdir() if p.is_file()}
    for module in sorted(need - linked.keys()):
        stem = build.joinpath(*module.split("."))
        trace = stem.with_suffix(".trace")
        if not trace.is_file() and not hash_file_hashes(stem):
            continue
        try:
            outputs = json.loads(trace.read_text()).get("outputs", {})
        except FileNotFoundError:
            outputs = {}
        except (ValueError, AttributeError) as e:
            raise SetupError(f"{module}: invalid Lake trace {trace}: {e}") from e
        expected = olean_outputs(outputs)
        if not expected and trace.is_file():
            expected = jsonl_outputs(arts, trace_dep_hash(trace))
        if not expected:
            recorded = hash_file_hashes(stem)
            if recorded:
                expected = {"olean": recorded[0]}
        if "olean" not in expected:
            stale[module] = ["no recorded olean hash"]
            continue
        paths = []
        for ext, digest in expected.items():
            file = stem.with_suffix("." + ext)
            if not re.fullmatch(r"[0-9a-f]{1,16}", digest):
                break
            numeric = int(digest, 16)
            cached = names.get(f"{numeric}.{ext}") or names.get(f"{digest}.{ext}")
            if cached is not None:
                file = cached
            else:
                sidecar = file.with_suffix(file.suffix + ".hash")
                if sidecar.is_file() and hex_hash(sidecar.read_text().strip()) != digest:
                    break
            if not file.is_file():
                break
            paths.append((ext, file, numeric))
        else:
            verified = []
            for ext, file, digest in paths:
                dst = lib.joinpath(*module.split(".")).with_suffix("." + ext)
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.symlink_to(file)
                verified.append((str(dst), str(digest)))
            linked[module] = verified
            stale.pop(module, None)
            continue
        stale[module] = list(expected.values())



def link_build(top, lib, need=()):
    """Stage artifacts for the slow-example heartbeat collector, which uses LEAN_PATH."""
    build = top / ".lake/build/lib/lean"
    closure = import_closure(top, need)
    need_all = closure | set(need)
    if not build.is_dir():
        raise SetupError(f"{', '.join(need)}: no build in {build} (run lake build first)")
    arts = list(artifacts() or [])
    linked, stale = {}, {}
    _link_pass(build, lib, arts, need_all, linked, stale)
    if need_all - linked.keys():
        extra = []
        for c in lake_cache_dirs(top):
            a = (c / "artifacts").resolve()
            if a.is_dir() and a not in arts and a not in extra: extra.append(a)
        if extra:
            arts += extra
            _link_pass(build, lib, arts, need_all, linked, stale)
    bad = sorted(need_all & stale.keys())
    if bad:
        raise SetupError("inconsistent Lake build (setup): %s (searched %s and caches %s)"
                         % ("; ".join("%s trace names output %s, absent or stale"
                                      % (m, "/".join(stale[m])) for m in bad), build,
                            [str(a) for a in arts] or "none found"))
    missing = sorted(need_all - linked.keys())
    if missing:
        raise SetupError("no olean for %s in %s or caches %s (set LAKE_CACHE_DIR to Lake's cache)"
                         % (", ".join(missing), build, [str(a) for a in arts] or "none found"))
    return [(module, item) for module, files in linked.items() for item in files]


def lake_build(top, modules):
    """Make Lake resolve the current sources and their imports before reading its traces."""
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    r = subprocess.run(["lake", "build", *modules], cwd=top, env=env, capture_output=True, text=True)
    if r.returncode:
        # Keep the failing job name even if the build emits a long diagnostic.
        details = (r.stdout + r.stderr).strip().splitlines()
        failed = [line for line in details if "error:" in line or "✖" in line]
        raise SetupError(f"lake build {' '.join(modules)} failed (exit {r.returncode}): "
                         + "\n".join(failed[:10] + details[-8:]))


def lake_setup(top, file):
    """Ask Lake which artifacts it would supply to Lean for this source."""
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    r = subprocess.run(["lake", "setup-file", str(file)], cwd=top, env=env,
                       capture_output=True, text=True)
    if r.returncode:
        raise SetupError(f"lake setup-file {file} failed (exit {r.returncode}): "
                         f"{(r.stdout + r.stderr).strip()}")
    return json.loads(r.stdout)


def resolved_artifacts(top, modules, setup, *, tracked, full_closure=True):
    artifacts = setup["importArts"]
    if not isinstance(artifacts, dict):
        raise SetupError("Lake setup-file returned an invalid importArts mapping")
    closure = set(modules)
    if full_closure:
        closure.update(import_closure(top, modules))
    else:
        # Module-mode imports need only the transitive artifacts Lake actually supplied.
        closure.update(artifacts)
    if tracked:
        dirs = source_dirs(top)
        files = set(git("ls-files", "-z", "--", "*.lean", cwd=top).split("\0"))
        untracked = sorted(m for m in closure if str(module_source(dirs, m).relative_to(top)) not in files)
        if untracked:
            raise SetupError(f"untracked source in commit index: {', '.join(untracked)}")
    build = top / ".lake/build/lib/lean"
    manifest = []
    for module in sorted(closure):
        paths = artifacts.get(module, [])
        if (not isinstance(paths, list) or not paths
            or not all(isinstance(path, str) for path in paths) or not paths[0].endswith(".olean")):
            raise SetupError(f"{module}: Lake did not resolve a primary .olean")
        expected = None
        for path in map(pathlib.Path, paths):
            if not path.is_file():
                raise SetupError(f"{module}: Lake resolved a missing artifact {path}")
            stem, _, ext = path.name.partition(".")
            if path.parent.name == "artifacts" and stem.isdecimal():
                digest = str(int(stem))
            else:
                if expected is None:
                    trace = build.joinpath(*module.split(".")).with_suffix(".trace")
                    try:
                        expected = olean_outputs(json.loads(trace.read_text()).get("outputs"))
                    except (OSError, ValueError, AttributeError) as e:
                        raise SetupError(f"{module}: cannot read output hashes from {trace}: {e}") from e
                if ext not in expected:
                    raise SetupError(f"{module}: no recorded hash for {path}")
                digest = str(int(expected[ext], 16))
            manifest.append((module, (str(path), digest)))
    return manifest


def artifact_stamp(module, path):
    """Track which artifact Lean could have read while checking the manifest."""
    try:
        stat = os.stat(path)
    except OSError as e:
        raise SetupError(f"{module}: cannot stat build artifact {path}: {e}") from e
    return stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns


def run_index(top, work, build, imports, out, *, request=None, entry="run", tracked=False):
    """Run the Lean extractor with a verified artifact view and a private output file."""
    subject = ", ".join(imports or build) if request is None else ", ".join(f for f, _ in request)
    try:
        text = SCRIPT.read_text()
        template_import = "import Solidity\n"
        if text.count(template_import) != 1:
            raise SetupError(f"{SCRIPT}: expected one Solidity template import")
        text = text.replace(template_import, "".join(f"import {m}\n" for m in imports), 1)
        text += f"\n#eval DeclIndex.{entry}\n"
        src = work / "DeclIndexRun.lean"
        src.write_text(text)
        lake_build(top, build)
        manifest = work / "oleans.json"
        need = list(dict.fromkeys([*imports, *(m.removeprefix("+") for m in build)]))
        header = work / "Dependencies.lean"
        header.write_text("".join(f"import {m}\n" for m in need))
        setup = lake_setup(top, header)
        checks = resolved_artifacts(top, need, setup, tracked=tracked)
        setup.pop("imports", None)
        setup_file = work / "setup.json"
        setup_file.write_text(json.dumps(setup))
        env = dict(os.environ, DECLINDEX_OUT=str(out), LEAN_NUM_THREADS="1",
                   DECLINDEX_OLEANS=str(manifest))
        env.pop("DECLINDEX_LOCAL", None)
        if tracked or request is not None:
            env.pop("DECLINDEX_PREFIX", None)
        if request is not None:
            inputs = work / "query.json"
            queries = []
            dirs = source_dirs(top)
            for file, module in request:
                file_setup = lake_setup(top, file)
                deps = [m for m in header_imports(pathlib.Path(file).read_text()) if module_source(dirs, m)]
                checks.extend(resolved_artifacts(top, deps, file_setup, tracked=False, full_closure=False))
                queries.append((file, (module, file_setup)))
            inputs.write_text(json.dumps(queries))
            env["DECLINDEX_QUERY"] = str(inputs)
        checks = list(dict.fromkeys(checks))
        manifest.write_text(json.dumps(checks))
        stamps = [(module, path, artifact_stamp(module, path)) for module, (path, _) in checks]
        r = subprocess.run(["lake", "env", "lean", "-j1", "--tstack=131072",
                            "--setup", str(setup_file), str(src)], cwd=top, env=env,
                           capture_output=True, text=True)
        if r.returncode or not out.is_file():
            raise SetupError(f"Lean failed (exit {r.returncode}): {(r.stdout + r.stderr).strip()}")
        for module, path, stamp in stamps:
            if artifact_stamp(module, path) != stamp:
                raise SetupError(f"{module}: build artifact changed during indexing: {path}")
        return r.stdout.strip()
    except (OSError, ValueError, KeyError, TypeError, SetupError, KeyboardInterrupt) as e:
        reason = "interrupted" if isinstance(e, KeyboardInterrupt) else str(e)
        raise SetupError(f"{subject}: {reason}") from e


def dump(out, modules, *, build=None, tracked=False, top=None):
    """Publish only a complete index after both Lake and Lean have succeeded."""
    out = pathlib.Path(out).resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".decl-index.", dir=out.parent) as work:
        part = pathlib.Path(work) / "index.jsonl"
        report = run_index(top or root(), pathlib.Path(work), build or modules, modules, part,
                           entry="run" if modules else "verifyBuild", tracked=tracked)
        result = re.search(r"^decls=(\d+)(?: .*)?$", report, re.MULTILINE)
        if not result:
            raise SetupError(f"{', '.join(modules)}: Lean did not finish writing the index")
        expected = int(result.group(1))
        if sum(1 for _ in read_rows(part)) != expected:
            raise SetupError(f"{', '.join(modules)}: incomplete index (expected {expected} declarations)")
        os.replace(part, out)
    return result.group(0)


def read_rows(path):
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            if not line.strip(): continue
            try:
                row = json.loads(line)
                if not all(isinstance(row[k], str) for k in ("name", "module", "kind")):
                    raise ValueError("invalid name, module or kind")
                type_hash, shape_hash, consts, lit_hash = key(row)
                if (any(type(value) not in (int, str) for value in (type_hash, shape_hash))
                    or type(consts) is not int or consts < 0
                    or type(lit_hash) not in (int, str, type(None))):
                    raise ValueError("invalid statement key")
                hash(identity(row))
                yield row
            except (ValueError, TypeError, KeyError) as e:
                raise SetupError(f"{path}:{n}: invalid index row: {e}") from e


def load(path, allow_empty=False):
    rows = list(read_rows(path))
    if not rows and not allow_empty: raise SetupError(f"{path}: empty index")
    return rows


def countable(r):
    return r["kind"] == "theorem" and not r.get("aliasOf") and not r.get("deprecated") and not r.get("proj")


def key(r):
    """Statement key across runs: Expr.hash is 32-bit and collides on numerals, so the shape
    hash, constant count and literal-set hash join it."""
    return (r["typeHash"], r["shapeHash"], r["typeConsts"], r.get("litHash"))


# ---- Duplicates and ratchet -------------------------------------------------------------------

def duplicate_groups(rows):
    groups = defaultdict(list)
    for r in rows:
        if countable(r): groups[key(r)].append(r)
    return sorted((g for g in groups.values() if len(g) > 1), key=lambda g: (-len(g), g[0]["name"]))


def redundant(groups):
    return sum(len(g) - 1 for g in groups)


def show(groups, top):
    for g in groups[:top]:
        print(f"  {len(g)}x " + ", ".join(f"{r['name']} ({r['module']})" for r in g[:4]) + (" …" if len(g) > 4 else ""))


def read_baseline():
    try:
        b = json.loads(BASELINE.read_text())
        v = b["duplicate_theorems"]
        if not isinstance(v, int) or isinstance(v, bool) or v < 0: raise ValueError("not a count")
        return b
    except (OSError, ValueError, KeyError, TypeError) as e:
        raise SetupError(f"{BASELINE}: {e}")


def ratchet(index, update=False, top=8):
    groups = duplicate_groups(load(index)); n = redundant(groups)
    b = read_baseline(); limit = b["duplicate_theorems"]
    if update:
        if n < limit:
            b["duplicate_theorems"] = n
            BASELINE.write_text(json.dumps(b, indent=1) + "\n"); print(f"lowered duplicate_theorems: {limit} -> {n}")
        return 0
    if n <= limit:
        print(f"ok duplicate_theorems: {n} (baseline {limit})" +
              ("; lower it with `decl_index.py ratchet --update`" if n < limit else ""))
        return 0
    print(f"FAIL duplicate_theorems: {n}, over the baseline {limit}: reuse the existing theorem "
          f"(or state the new one as `theorem new := old`). Largest groups:")
    show(groups, top)
    return 1


# Keep in sync with the exclusions for Solidity.lean in register.sh. These modules
# belong to other libraries (or no library), so the Solidity build need not build them.
def indexed_module(path):
    if not path.startswith("Solidity/") or not path.endswith(".lean"):
        return None
    module = path[:-5].replace("/", ".")
    excluded = ("Solidity.Scratch", "Solidity.Corpus", "Solidity.TestSuite",
                "Solidity.Solkey.TestSuite", "Solidity.Examples")
    if any(module == prefix or module.startswith(prefix + ".") for prefix in excluded):
        return None
    return module


# ---- Base/head comparison ---------------------------------------------------------------------

def touched_modules(base, head="HEAD"):
    """Solidity.* modules of the .lean files added or modified in merge-base(base, head)..head."""
    merge = git("merge-base", base, head)
    out = git("diff", "--name-only", "--diff-filter=AMR", merge, head, "--")
    mods = []
    for p in out.splitlines():
        m = indexed_module(p)
        if m: mods.append(m)
    return merge, sorted(mods)


def waivers(merge, head="HEAD"):
    text = git("log", "--format=%(trailers:key=Review-Check,valueonly)", f"{merge}..{head}")
    return {line.split()[0] for line in text.splitlines() if len(line.split()) > 1}


def identity(r):
    """Private names are local to their module; public names survive module moves."""
    return (r["module"] if r.get("private", False) else "", r["name"])


def compare(base_rows, head_rows, touched, statement_preserving=False, waived=frozenset(),
            *, exact_base=True, existing_names=frozenset()):
    """(ok, report lines)."""
    touched = set(touched)
    base = {identity(r): r for r in base_rows}
    head = {identity(r): r for r in head_rows}
    by_hash = defaultdict(list)
    for r in base_rows:
        if countable(r): by_hash[key(r)].append(identity(r))
    gone = {n for n, r in base.items() if r["module"] in touched and n not in head}
    changed, dups, renames = [], [], []
    fresh = defaultdict(list)
    for r in head_rows:
        if r["module"] not in touched: continue
        old = base.get(identity(r))
        if old is not None:
            if exact_base and key(old) != key(r): changed.append(r)
            continue
        if identity(r) in existing_names: continue
        if not countable(r): continue
        fresh[key(r)].append(r)
        same = by_hash.get(key(r), [])
        live = [n for n in same if n not in gone]
        if live: dups.append((r, [base[n]["name"] for n in live]))
        elif same: renames.append((r, [base[n]["name"] for n in same]))
    for g in fresh.values():
        if len(g) > 1:
            for r in g[1:]: dups.append((r, [g[0]["name"]]))
    rep, ok = [], True
    if exact_base:
        for r, olds in renames: rep.append(f"rename {olds[0]} -> {r['name']} ({r['module']})")
    for r in changed: rep.append(f"statement changed: {r['name']} ({r['module']})")
    if exact_base:
        for n in sorted(gone): rep.append(f"removed: {base[n]['name']} ({base[n]['module']})")
    if dups:
        waived_d = "duplicates" in waived
        ok = ok and waived_d
        rep.append(("waived (Review-Check: duplicates) " if waived_d else "FAIL ") +
                   f"{len(dups)} new theorem(s) restate an existing statement; reuse it or write `theorem new := old`:")
        rep += [f"  {r['name']} ({r['module']}) = {', '.join(olds[:3])}" for r, olds in dups]
    if exact_base and statement_preserving and (changed or gone):
        waived_s = "statements" in waived
        ok = ok and waived_s
        rep.append(("waived (Review-Check: statements) " if waived_s else "FAIL ") +
                   f"statement-preserving change alters {len(changed)} and removes {len(gone)} statement(s)")
    summary = f"{'ok' if ok else 'FAIL'} decl-index: {len(touched)} touched module(s), {len(dups)} new duplicate(s)"
    if exact_base:
        summary += f", {len(changed)} changed, {len(gone)} removed, {len(renames)} renamed"
    rep.append(summary)
    return ok, rep


# ---- Gate -------------------------------------------------------------------------------------

def cache_dir():
    d = os.environ.get("DECL_INDEX_CACHE")
    if not d:
        d = os.path.join(os.path.abspath(git("rev-parse", "--git-common-dir")), "decl-index")
    os.makedirs(d, exist_ok=True)
    return pathlib.Path(d)


def prune(d):
    files = sorted(d.glob("*.jsonl"), key=lambda p: p.stat().st_mtime, reverse=True)
    for p in files[KEEP:]: p.unlink(missing_ok=True)


def changed_modules(old, new):
    """(changed or added Solidity.* modules that exist at `new`, every touched module name), or
    None when a Lean input outside Solidity/ changed (toolchain, lakefile)."""
    out = git("diff", "--name-status", "--no-renames", old, new, "--")
    exist, all_ = set(), set()
    for line in out.splitlines():
        status, path = line.split("\t", 1)
        if path in ("lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json"):
            return None
        if path.startswith("vendor/") and path.endswith(".lean"):
            return None
        m = indexed_module(path)
        if m:
            all_.add(m)
            if status != "D": exist.add(m)
    return sorted(exist), all_


def cached_ancestors(d, commit):
    revisions = git("rev-list", "--first-parent", "-n", str(INCREMENTAL_DEPTH + 1), commit)
    for rev in revisions.splitlines():
        path = d / f"{rev}.jsonl"
        if path.is_file():
            try:
                rows = load(path)
            except (SetupError, OSError, UnicodeError) as e:
                print(f"decl-index: ignoring unusable cache {rev}: {e}", file=sys.stderr)
                continue
            yield rev, rows


def check_index_inputs(head):
    config = ("lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json")
    if git("rev-parse", "HEAD") != head or git("diff", "--name-only", head, "--", "*.lean", *config):
        raise SetupError(f"Solidity: checkout no longer matches index commit {head}")
    if untracked := git("ls-files", "--others", "--", *config):
        raise SetupError(f"Solidity: untracked build configuration: {untracked}")


def index_commit(d, head):
    """Build a full commit index, reusing rows from a compatible first-parent ancestor."""
    out = d / f"{head}.jsonl"
    check_index_inputs(head)
    for prev, old_rows in cached_ancestors(d, head):
        if prev == head:
            return out
        diff = changed_modules(prev, head)
        if diff is None:
            break
        exist, touched = diff
        top = root()
        old_roots = set(header_imports(git("show", f"{prev}:Solidity.lean")))
        new_roots = set(header_imports((top / "Solidity.lean").read_text()))
        new_modules = import_closure(top, ["Solidity"]) - {"Solidity"}
        old_members = {r["module"] for r in old_rows}
        newly_imported = {m for m in new_modules if indexed_module(m.replace(".", "/") + ".lean")}
        pending = (set(exist) & new_modules) | (new_roots - old_roots) | (newly_imported - old_members - old_roots)
        if pending:
            # An unchanged importer can elaborate a different type after an input changes.
            pending = affected_modules(top, new_modules, pending, INCREMENTAL_MODULES)
        exist = sorted(pending)
        if len(exist) > INCREMENTAL_MODULES:
            break
        touched |= old_members - new_modules
        updated = set(exist)
        rows = [r for r in old_rows if r["module"] not in touched | updated]
        with tempfile.TemporaryDirectory(prefix=".decl-index-inc.", dir=d) as work:
            part = pathlib.Path(work) / "delta.jsonl"
            print(dump(part, exist, build=["Solidity"], tracked=True))
            rows.extend(r for r in read_rows(part) if r["module"] in updated)
            if not rows:
                raise SetupError("Solidity: empty incremental index")
            with part.open("w", encoding="utf-8") as stream:
                for r in rows:
                    stream.write(json.dumps(r, sort_keys=True) + "\n")
            check_index_inputs(head)
            os.replace(part, out)
        print(f"incremental index from {prev}: {len(exist)} module(s) re-indexed")
        return out
    with tempfile.TemporaryDirectory(prefix=".decl-index-full.", dir=d) as work:
        part = pathlib.Path(work) / "index.jsonl"
        print(dump(part, ["Solidity"], tracked=True))
        if not part.stat().st_size:
            raise SetupError("Solidity: empty index")
        check_index_inputs(head)
        os.replace(part, out)
    return out


def merge_base_names(top, merge, modules, work):
    """Read names in overlapping modules without putting a partial index in the cache."""
    at_base = set(git("ls-tree", "-r", "--name-only", merge, "--", "Solidity/", cwd=top).splitlines())
    modules = [m for m in modules if m.replace(".", "/") + ".lean" in at_base]
    if not modules:
        return set()
    base_tree = work / "merge-base"
    git("worktree", "add", "--detach", str(base_tree), merge, cwd=top)
    try:
        out = work / "merge-base.jsonl"
        dump(out, modules, top=base_tree)
        return {identity(r) for r in read_rows(out)}
    finally:
        git("worktree", "remove", "--force", str(base_tree), cwd=top)


def gate(mode):
    d = cache_dir()
    if mode in ("checkpoint", "full"):
        read_baseline()
        out = index_commit(d, git("rev-parse", "HEAD"))
        result = ratchet(out)
        prune(d)
        return result
    merge, mods = touched_modules(os.environ.get("GATE_BASE") or "origin/master")
    top = root()
    existing = [m for m in mods if (top / (m.replace(".", "/") + ".lean")).is_file()]
    if not existing:
        print("ok decl-index: no touched Solidity module"); return 0
    for base, rows in cached_ancestors(d, merge):
        if base == merge:
            upstream_touched = set()
            break
        upstream = changed_modules(base, merge)
        if upstream is not None:
            _, upstream_touched = upstream
            break
    else:
        print(f"SKIP decl-index: no usable cached index for {merge} or its first-parent ancestors")
        return 0
    overlap = set()
    if base != merge:
        print(f"decl-index: using cached ancestor {base} for duplicates")
        print(f"SKIP decl-index statements: no usable cached index for exact merge base {merge}")
        # A stale snapshot cannot say which declarations master changed in these modules.
        if upstream_touched:
            imported = import_closure(top, ["Solidity", *existing]) - {"Solidity"}
            upstream_touched = affected_modules(top, imported, upstream_touched)
        rows = [r for r in rows if r["module"] not in upstream_touched]
        overlap = set(existing) & upstream_touched
    with tempfile.TemporaryDirectory(prefix="decl-index-head.", dir=d) as t:
        hp = pathlib.Path(t) / "head.jsonl"
        existing_names = merge_base_names(top, merge, sorted(overlap), pathlib.Path(t)) if overlap else set()
        print(dump(hp, existing))
        ok, rep = compare(rows, load(hp, allow_empty=True), existing,
                          os.environ.get("GATE_STATEMENT_PRESERVING") == "1", waivers(merge),
                          exact_base=base == merge, existing_names=existing_names)
    print("\n".join(rep))
    return 0 if ok else 1


def query(files):
    top = root()
    request, imports = [], set()
    for arg in files:
        file = pathlib.Path(arg).resolve()
        if file.suffix != ".lean" or not file.is_file():
            raise SetupError(f"{arg}: expected a Lean source file")
        imports.update(header_imports(file.read_text()))
        path = file.relative_to(top) if file.is_relative_to(top) else pathlib.Path("DeclIndexQueryDraft", file.name)
        request.append((str(file), ".".join(path.with_suffix("").parts)))
    dirs = source_dirs(top)
    extra = sorted("+" + m for m in imports - {"Solidity"} if module_source(dirs, m) is not None)
    with tempfile.TemporaryDirectory(prefix="decl-index-query.") as t:
        work = pathlib.Path(t)
        out = work / "matches.json"
        run_index(top, work, ["Solidity", *extra], ["Solidity"], out, request=request, entry="query")
        matches = json.loads(out.read_text())
    found = False
    for file, theorems in zip(files, matches, strict=True):
        print(f"{file}:")
        for name, existing in theorems:
            if not existing:
                print(f"  {name}: no matching theorems")
                continue
            found = True
            print(f"  {name}:")
            for other, (module, imported) in existing:
                print(f"    {other} ({module}, {'imported' if imported else 'not imported'})")
        if not theorems:
            print("  no theorems")
    return int(found)


def main(argv):
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = p.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("dump"); s.add_argument("--out", default="decls.jsonl"); s.add_argument("modules", nargs="*")
    s = sub.add_parser("duplicates"); s.add_argument("index"); s.add_argument("--top", type=int, default=20)
    s = sub.add_parser("ratchet"); s.add_argument("index"); s.add_argument("--update", action="store_true")
    s = sub.add_parser("compare"); s.add_argument("--base-index", required=True); s.add_argument("--head-index", required=True)
    s.add_argument("--base", default="origin/master"); s.add_argument("--statement-preserving", action="store_true")
    s = sub.add_parser("gate"); s.add_argument("mode", choices=["touched", "checkpoint", "full"])
    s = sub.add_parser("query"); s.add_argument("files", nargs="+")
    a = p.parse_args(argv)
    try:
        if a.cmd == "dump":
            print(dump(a.out, a.modules or ["Solidity"])); return 0
        if a.cmd == "duplicates":
            g = duplicate_groups(load(a.index))
            print(f"{len(g)} groups, {redundant(g)} redundant theorems"); show(g, a.top); return 0
        if a.cmd == "ratchet":
            return ratchet(a.index, a.update)
        if a.cmd == "compare":
            merge, mods = touched_modules(a.base)
            ok, rep = compare(load(a.base_index), load(a.head_index), mods, a.statement_preserving, waivers(merge))
            print("\n".join(rep)); return 0 if ok else 1
        if a.cmd == "query":
            return query(a.files)
        return gate(a.mode)
    except (SetupError, OSError, ValueError, KeyboardInterrupt) as e:
        reason = "interrupted" if isinstance(e, KeyboardInterrupt) else str(e)
        if a.cmd == "gate" and a.mode == "checkpoint" and os.environ.get("GATE_DECL_INDEX") == "1":
            print(f"SKIP decl-index checkpoint: setup error: {reason}", file=sys.stderr)
            return 0
        print(f"decl-index: setup error: {reason}", file=sys.stderr)
        return 2


def interrupt(_signum, _frame):
    raise KeyboardInterrupt


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, interrupt)
    sys.exit(main(sys.argv[1:]))
