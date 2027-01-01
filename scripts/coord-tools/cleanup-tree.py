#!/usr/bin/env python3
"""The committed tree snapshot of `Solidity/Goals/EndCleanup.lean`, as generated Lean source.

  cleanup-tree.py --pins FILE [--out FILE]   print the snapshot, or write it to FILE
  cleanup-tree.py --pins FILE --check FILE   exit 1 when FILE is not what a run prints now
  cleanup-tree.py --pins FILE --cone         figures of the headline cone as JSON, without Lean
  cleanup-tree.py --pins FILE --certificate  print a Lean ConeCheck certificate, without Lean

FILE of --pins is JSON, and the only source of pins (this script chooses none):
  {"statements": [{"decl": NAME, "module": HOME}, ...], "keptExamples": [MODULE, ...]}
`keptExamples` is checked against the tree and used by --cone and --certificate.
For --certificate, use the snapshot's declaration order for `Pins.statements` and the input
order for `Pins.keptExamples`. Each `entriesN` batch ends at `maskN` for `ConeCheck.run_append`.
Compare the snapshot's `modulesN` batches with `Certificate.slice` in module number order.
For a slice with many imports, `decide +kernel` can check the same equality if `rfl`
reaches the recursion limit.
Imports outside the inventory get lookup-only indices after the inventory rows.
Redirect the certificate output outside the inventoried Solidity/ directory.

The data of the `Tree`:
* modules: every .lean file under Solidity/ in the working tree that git does not ignore, its
  `Solidity` imports in source order and its newline count, as `preCutLines` counts lines;
* openGoals: the registered goals whose status (`Solidity.Goal.status`) is not `proved`;
* goalProofs: every proof name a registered goal names, declared or not;
* statements: type and `#print axioms` line of each pinned declaration. Each is read in an
  environment that imports its home module alone, so its text does not depend on other pins.
Goals and statements come from the environment: `lake lean` on queries written to a temporary
directory, which first builds whatever is out of date.

Import parsing, areas, the goal list and closures are those of
docs/audits/direction-tools/reachability/reach.py. A proof its declaration lookup does not find
(one a macro declares, say) is looked for in every module that mentions all parts of its name.
The environment decides whether it is declared; stderr names the goals whose proof is not. Only
a proof whose name its module does not spell out is missed.

If the copy lies under Solidity/ it is a module of its own snapshot, listed with the text being
written. The proof of a goal may import it, so its status holds for one copy only: --out writes
and observes again until the copy no longer changes (and restores the old one if that fails),
and --check observes with the committed copy. A module that does not build with a copy may
build with the next one; with a stable copy it is an error, never an open goal. The first copy
must be made before a module imports it. --types names the module that defines `Tree` (default
Solidity.Goals.EndCleanup); the copy imports it, so `committedTree` can use the copy only from
another module.
Exit 0 done, 1 stale copy, 2 usage or setup error.
"""
import argparse
import collections
import importlib.util
import json
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import traceback

REPO = Path(__file__).resolve().parents[2]
ROUNDS = 5  # copies --out writes before it gives up on a stable one
BATCH = 64  # modules per generated definition, as in Solidity/Controls/ImportClosure.lean
SPACE = "Solidity.EndCleanup.Snapshot"


class Failure(Exception):
    """The snapshot cannot be made from this tree and these pins."""


def load_reach():
    """reach.py, loaded as olean_reach.py loads it (with the faster, equal `clean`)."""
    path = REPO / "docs/audits/direction-tools/reachability/olean_reach.py"
    spec = importlib.util.spec_from_file_location("olean_reach", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.load_reach("HEAD")


reach = load_reach()


# ---- The file tree --------------------------------------------------------------------------

def module_of(path):
    return path.removesuffix(".lean").replace("/", ".")


def module_row(text):
    imports = [m for row in reach.IMPORT.findall(reach.clean(text)) for m in row.split() if m.startswith("Solidity.")]
    return {"imports": imports, "lines": text.count("\n")}


def goal_registry(texts):
    return reach.goals(texts, {p: module_of(p) for p in texts})


def goal_proofs(registry):
    return sorted({g["proof"] for g in registry})


def read_tree(root):
    """The texts of the .lean files under Solidity/ and one row per module, both sorted."""
    listed = subprocess.run(["git", "-C", str(root), "ls-files", "-zco", "--exclude-standard", "--", "Solidity"],
                            check=True, capture_output=True, text=True).stdout.split("\0")
    paths = sorted({p for p in listed if p.endswith(".lean") and (root / p).is_file()})
    texts = {p: (root / p).read_bytes().decode() for p in paths}
    return texts, {module_of(p): module_row(t) for p, t in texts.items()}


def read_pins(path, modules):
    pins = json.loads(Path(path).read_text())
    if set(pins) != {"statements", "keptExamples"} or any(set(s) != {"decl", "module"} for s in pins["statements"]):
        raise Failure(f"{path}: expected statements (rows of decl and module) and keptExamples")
    decls = [s["decl"] for s in pins["statements"]]
    for name, count in collections.Counter(decls + pins["keptExamples"]).items():
        if count > 1:
            raise Failure(f"{path}: {name} is listed {count} times")
    for name in [s["module"] for s in pins["statements"]] + pins["keptExamples"]:
        if name not in modules:
            raise Failure(f"{path}: no module {name} under Solidity/")
    for name in pins["keptExamples"]:
        if not name.startswith("Solidity.Examples."):
            raise Failure(f"{path}: the kept example {name} is not under Solidity/Examples/")
    return pins


def ordered_statements(statements):
    return sorted(statements, key=lambda s: s["decl"])


def proof_sources(texts, registry):
    """{proof: modules that may declare it}: its home, else the modules that mention its name."""
    wanted = {g["proof"] for g in registry}
    nodes, modules = [], {}
    for path, text in texts.items():
        if not any(p.split(".")[-1] in text for p in wanted):
            continue
        module, clean = module_of(path), reach.clean(text)
        modules[module] = {"path": path}
        nodes += [dict(module=module, name=x.group(2), kind=x.group(1), start=clean.count("\n", 0, x.start()) + 1)
                  for x in reach.DECL.finditer(clean) if x.group(2)]
    found = reach.declared(nodes, texts, modules)
    homes = {p: {m for m, _ in found[p]} for p in sorted(wanted) if p in found}
    for proof, where in homes.items():
        if len(where) > 1:
            raise Failure(f"{proof} is declared in {' and '.join(sorted(where))}; its home is ambiguous")
    parts = {p: set(p.split(".")) - {"Solidity"} for p in wanted - set(homes)}
    for module, v in modules.items():
        # The goal modules are imported anyway, and name each proof in its goal's attribute. The
        # raw text: `clean` takes the character '"' for the start of a string.
        if parts and not module.startswith("Solidity.Goals."):
            words = {w for t in reach.TOKEN.findall(texts[v["path"]]) for w in t.split(".")}
            for proof, needed in parts.items():
                if needed <= words:
                    homes.setdefault(proof, set()).add(module)
    return homes, set(found)


# ---- The environment ------------------------------------------------------------------------

GOALS_QUERY = """
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  -- Each goal has the heartbeat budget of a command of its own, as under `#roadmap_goal`.
  let rows ← (Solidity.Goal.goalExt.getState env).mapM fun e => do
    let status ← liftTermElabM <| withCurrHeartbeats <| Solidity.Goal.status e
    return Json.mkObj [("goal", toString e.decl), ("proof", toString e.proof),
      ("declared", env.contains e.proof), ("status", status.label)]
  IO.FS.writeFile @OUT@ (Json.arr rows).compress
"""

# Defined in a section: its `open`s must not shorten the names in a printed type.
STATEMENTS_QUERY = """
section
open Lean Elab Command
private def wide (f : Format) : String := (f.pretty (width := 1000000)).trimRight
elab "#observe_statements " home:str out:str names:str* : command => do
  let env ← getEnv
  let mut rows : Array Json := #[]
  for name in names do
    let n := name.getString.toName
    let found := (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
    let some c := env.find? n | rows := rows.push (Json.mkObj [("missing", "is not declared")]); continue
    unless found == some home.getString.toName do
      rows := rows.push (Json.mkObj [("missing", s!"is declared in {found.getD .anonymous}, not")]); continue
    let type ← liftTermElabM <| withOptions (fun o =>
      ((o.setBool `pp.deepTerms true).setBool `pp.proofs true).setNat `pp.maxSteps 1000000000) <|
        Meta.ppExpr c.type
    let before ← modifyGet fun s => (s.messages, { s with messages := {} })
    elabCommand (← `(#print axioms $(mkIdent n)))
    let lines ← (← get).messages.toList.mapM fun m => return wide (← m.data.format)
    modify ({ · with messages := before })
    rows := rows.push (Json.mkObj [("type", wide type), ("axioms", "\\n".intercalate lines)])
  IO.FS.writeFile out.getString (Json.arr rows).compress
end
"""


def query(root, imports, source):
    """The JSON that `source` writes to the file its @OUT@ stands for."""
    with tempfile.TemporaryDirectory(prefix="cleanup-tree-") as scratch:
        file, out = Path(scratch, "Query.lean"), Path(scratch, "out.json")
        header = "".join(f"import {m}\n" for m in ["Lean", *imports])
        file.write_text(header + source.replace("@OUT@", quote(str(out))))
        run = subprocess.run(["lake", "lean", str(file), "--", "--tstack=131072"], cwd=root,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if run.returncode or not out.exists():
            raise Failure(f"the query on {' '.join(imports)} failed:\n{run.stdout[-4000:]}")
        return json.loads(out.read_text())


def build_error(root, module):
    """Why the module does not build, or None."""
    run = subprocess.run(["lake", "build", f"+{module}"], cwd=root,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return f"{module} does not build:\n{run.stdout[-4000:]}" if run.returncode else None


def read_goals(root, registry, sources, declared, uses_copy):
    """The open goals and the proof names, both sorted, and the build errors of modules that use
    the copy. A goal whose proof may be in such a module is read by a query of its own."""
    apart = [g for g in registry if any(map(uses_copy, sources.get(g["proof"], ())))]
    shared = {m for ms in sources.values() for m in ms if not uses_copy(m)} - {"Solidity.Goals"}
    rows = query(root, ["Solidity.Goals", *sorted(shared)], GOALS_QUERY)
    listed, seen = {(g["goal"], g["proof"]) for g in registry}, {(r["goal"], r["proof"]) for r in rows}
    if listed != seen:
        raise Failure(f"reach.py's goals are not the registered ones; they differ in {sorted(listed ^ seen, key=str)}")
    rows = {r["goal"]: r for r in rows}
    unread = []
    for g in apart:
        if rows[g["goal"]]["declared"]:
            continue
        errors = {m: build_error(root, m) for m in sorted(sources[g["proof"]])}
        unread += filter(None, errors.values())
        built = [m for m, error in errors.items() if not error and m != "Solidity.Goals"]
        only = GOALS_QUERY.replace("getState env)", f"getState env |>.filter fun e => toString e.decl == {quote(g['goal'])})")
        rows[g["goal"]], = query(root, ["Solidity.Goals", *built], only)
    for row in rows.values():
        if row["proof"] in declared and not row["declared"] and not unread:
            raise Failure(f"{min(sources[row['proof']])} does not declare {row['proof']}, though its source seems to")
    missing = sorted(goal for goal, r in rows.items() if not r["declared"])
    print(f"cleanup-tree: {len(missing)} goals have no declared proof: {' '.join(missing)}", file=sys.stderr)
    return sorted(goal for goal, r in rows.items() if r["status"] != "proved"), goal_proofs(registry), unread


def read_statements(root, pinned, uses_copy):
    """The observed statements, and the build errors of homes that use the copy."""
    by_home = collections.defaultdict(list)
    for s in ordered_statements(pinned):
        by_home[s["module"]].append(s["decl"])
    out, unread = [], []
    for home, decls in sorted(by_home.items()):
        call = f"#observe_statements {quote(home)} @OUT@ {' '.join(map(quote, decls))}\n"
        if uses_copy(home) and (error := build_error(root, home)):
            unread.append(error)
            continue
        for decl, row in zip(decls, query(root, [home], STATEMENTS_QUERY + call), strict=True):
            if "missing" in row:
                raise Failure(f"the pinned {decl} {row['missing']} in {home}")
            out.append((decl, home, row["type"], row["axioms"]))
    return sorted(out), unread


# ---- Lean source ----------------------------------------------------------------------------

def quote(s):
    """A Lean string literal."""
    named = {"\\": "\\\\", '"': '\\"', "\n": "\\n", "\t": "\\t"}
    return '"' + re.sub(r'[\\"\x00-\x1f\x7f]', lambda c: named.get(c[0]) or f"\\x{ord(c[0]):02x}", s) + '"'


def listing(rows):
    return "[\n  " + ",\n  ".join(rows) + "]\n" if rows else "[]\n"


def render(types, modules, open_goals, proofs, statements):
    rows = [f"⟨{quote(m)}, [{', '.join(map(quote, v['imports']))}], {v['lines']}⟩" for m, v in sorted(modules.items())]
    batches = [rows[i:i + BATCH] for i in range(0, len(rows), BATCH)]
    names = [f"modules{i}" for i in range(len(batches))]
    out = [f"import {types}\n\n/-! The tree snapshot of the end-cleanup goals. Generated by\n"
           "`scripts/coord-tools/cleanup-tree.py` from the file tree and the environment; do not edit. -/\n\n"
           f"namespace {SPACE}\n"]
    out += [f"def {name} : List Module := {listing(batch)}" for name, batch in zip(names, batches)]
    out += [f"def modules : List Module := List.flatten {listing(names)}",
            f"def openGoals : List String := {listing(map(quote, open_goals))}",
            f"def goalProofs : List String := {listing(map(quote, proofs))}",
            f"def statements : List Statement := {listing(['⟨' + ', '.join(map(quote, s)) + '⟩' for s in statements])}",
            f"def tree : Tree := {{ modules, openGoals, goalProofs, statements }}\n\nend {SPACE}\n"]
    return "\n".join(out)


def snapshot(root, pins_path, types, target):
    """The generated source, observed with the copy now at `target` (where it is or will be),
    and the errors of modules that did not build with that copy."""
    texts, modules = read_tree(root)
    own = None
    if target and target.resolve().is_relative_to(root / "Solidity"):
        path = target.resolve().relative_to(root).as_posix()
        own = module_of(path)
        texts.pop(path, None)
        modules[own] = {"imports": [types], "lines": 0}
    pins = read_pins(pins_path, modules)
    registry = goal_registry(texts)
    graph = {m: v["imports"] for m, v in modules.items()}

    def uses_copy(module):
        return own in reach.closure(graph, [module])

    *goals, unbuilt = read_goals(root, registry, *proof_sources(texts, registry), uses_copy)
    statements, unread = read_statements(root, pins["statements"], uses_copy)
    data = types, modules, *goals, statements
    if own:  # the count is a digit string on one line, so filling it in moves no line
        modules[own]["lines"] = render(*data).count("\n")
    return render(*data), unbuilt + unread


def settled(text, unread, copy):
    """Is `copy` the snapshot observed with `copy` in place?"""
    if text == copy and unread:
        raise Failure("\n".join(dict.fromkeys(unread)))
    return text == copy


def write(root, pins_path, types, target):
    """Write the snapshot; under Solidity/, one that is observed with itself in place."""
    before = target.read_bytes() if target.is_file() else None
    try:
        for _ in range(ROUNDS):
            text, unread = snapshot(root, pins_path, types, target)
            if target.is_file() and settled(text, unread, target.read_bytes().decode()):
                return
            target.write_bytes(text.encode())
            if not target.resolve().is_relative_to(root / "Solidity"):
                return
        raise Failure(f"{target} still changes after {ROUNDS} rounds")
    except BaseException:
        if before is None:
            target.unlink(missing_ok=True)
        else:
            target.write_bytes(before)
        raise


# ---- Headline cone --------------------------------------------------------------------------

def cone_roots(modules, pins, proofs):
    """The allowed roots and their Lean reasons, preferring goal, proof, then kept."""
    roots = {m: ".goal" for m in modules if reach.is_goal_module(m)}
    proof_index = {name: i for i, name in enumerate(proofs)}
    for i, statement in enumerate(ordered_statements(pins["statements"])):
        j = proof_index.get(statement["decl"])
        if j is not None:
            roots.setdefault(statement["module"], f".proof {i} {j}")
    for i, module in enumerate(pins["keptExamples"]):
        roots.setdefault(module, f".kept {i}")
    return roots


def table_shape(start, stop):
    """A leaf index or a branch with an absolute pivot and two subtrees."""
    if stop - start <= 1:
        return start
    pivot = (start + stop) // 2
    return pivot, table_shape(start, pivot), table_shape(pivot, stop)


def table_get(table, rows, index):
    while isinstance(table, tuple):
        pivot, below, above = table
        table = below if index < pivot else above
    return rows[table]


def render_table(table, rows, start, stop, out):
    def expression(node):
        if isinstance(node, int):
            name, imports, lines = rows[node]
            return f'.leaf ⟨{quote(name)}, [{", ".join(map(str, imports))}], {lines}⟩'
        pivot, below, above = node
        return f".branch {pivot} ({expression(below)}) ({expression(above)})"

    if stop - start <= BATCH:
        name = f"table{start}"
        out.append(f"private def {name} : Table := {expression(table)}")
        return name
    pivot, below, above = table
    left = render_table(below, rows, start, pivot, out)
    right = render_table(above, rows, pivot, stop, out)
    return f"(.branch {pivot} {left} {right})"


def certificate(root, pins_path):
    texts, modules = read_tree(root)
    pins = read_pins(pins_path, modules)
    names = sorted(modules)
    import_only = sorted({m for row in modules.values() for m in row["imports"]} - modules.keys())
    index = {name: i for i, name in enumerate(names + import_only)}
    reasons = cone_roots(names, pins, goal_proofs(goal_registry(texts)))
    queue = collections.deque(sorted(reasons))
    entries = []
    while queue:
        name = queue.popleft()
        entries.append((index[name], reasons[name]))
        for child in modules[name]["imports"]:
            if child in modules and child not in reasons:
                reasons[child] = f".parent {index[name]}"
                queue.append(child)
    if outside := sorted(modules.keys() - reasons.keys()):
        raise Failure("unreachable modules:\n" + "\n".join(outside))

    rows = []
    for name in names:
        row = modules[name]
        rows.append((name, [index[m] for m in row["imports"]], row["lines"]))
    # Lean decodes imports through the whole table, but visits only the first size rows.
    size = len(rows)
    rows.extend((name, [], 0) for name in import_only)
    table_size = len(rows)
    table = table_shape(0, table_size)
    for i, expected in enumerate(names):
        name, imports, lines = table_get(table, rows, i)
        decoded = {"imports": [table_get(table, rows, j)[0] for j in imports], "lines": lines}
        if name != expected or decoded != modules[expected]:
            raise Failure(f"certificate table does not reconstruct the row for {expected}")

    space = "Solidity.EndCleanup.GeneratedCone"
    out = ["import Solidity.EndCleanup.ConeCheck\n",
           f"namespace {space}\n", "open ConeCheck\n"]
    # Table has no empty constructor, and a certificate of size zero never looks up a leaf.
    table_source = render_table(table, rows, 0, table_size, out) if table_size else '.leaf ⟨"", [], 0⟩'
    out.append(f"def table : Table := {table_source}\n")
    seen, batches = 0, []
    for n, start in enumerate(range(0, len(entries), BATCH)):
        batch, name = [], f"entries{n}"
        for i, reason in entries[start:start + BATCH]:
            batch.append(f"⟨{i}, {reason}⟩")
            seen |= 1 << i
        batches.append(name)
        out.append(f"def {name} : List Entry := {listing(batch)}"
                   f"def mask{n} : Nat := {seen:#x}\n")
    out.append(f"def certificate : Certificate := ⟨{size}, table, List.flatten {listing(batches).rstrip()}⟩\n")
    out.append(f"end {space}\n")
    return "\n".join(out)


# ---- Figures --------------------------------------------------------------------------------

def totals(modules, names):
    return {"modules": len(names), "lines": sum(modules[m]["lines"] for m in names)}


def example_group(module):
    """`Solidity.Examples.A.B…` is in the group of the directory `A`; files directly in it form one."""
    parts = module.split(".")
    return ".".join(parts[:3]) if len(parts) > 3 else "Solidity.Examples"


def cone(root, pins_path):
    """`Tree.HeadlineCone` on this tree, from source alone: the modules no kept root imports."""
    texts, modules = read_tree(root)
    pins = read_pins(pins_path, modules)
    proofs = goal_proofs(goal_registry(texts))
    graph = {m: v["imports"] for m, v in modules.items()}
    roots = cone_roots(modules, pins, proofs)
    outside = set(modules) - reach.closure(graph, roots)
    examples = {m for m in outside if m.startswith("Solidity.Examples.")}
    library = outside - examples
    areas, groups = collections.defaultdict(set), collections.defaultdict(set)
    for m in modules:
        areas[reach.area(m)].add(m)
    for m in examples:
        groups[example_group(m)].add(m)
    options = {}
    for name, members in sorted(groups.items()):
        # Pinning the members no other member needs keeps the whole group.
        inner = reach.closure(graph, {d for m in members for d in graph[m]})
        gained = reach.closure(graph, members) & outside
        options[name] = {**totals(modules, members), "pins_needed": sorted(members - inner),
                         "library_gained": totals(modules, gained & library),
                         "other_examples_gained": totals(modules, (gained & examples) - members)}
    return {"total": totals(modules, modules), "roots": len(roots),
            "areas": {a: {**totals(modules, ms), "outside": totals(modules, ms & outside)} for a, ms in sorted(areas.items())},
            "outside_library": {**totals(modules, library), "names": sorted(library)},
            "outside_examples": {**totals(modules, examples), "names": sorted(examples)},
            "library_outside_with_every_example": totals(modules, outside - reach.closure(graph, examples)),
            "example_options": options}


def first_difference(old, new):
    old, new = old.split("\n"), new.split("\n")
    at = next((i for i, (a, b) in enumerate(zip(old, new)) if a != b), min(len(old), len(new)))
    line = lambda rows: rows[at] if at < len(rows) else "(end of file)"
    return f"line {at + 1}\n  committed: {line(old)}\n  now:       {line(new)}"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--pins", required=True, metavar="FILE")
    parser.add_argument("--root", type=Path, default=REPO, help="the checkout to read (default: this one)")
    parser.add_argument("--types", default="Solidity.Goals.EndCleanup", metavar="MODULE")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--out", type=Path, metavar="FILE")
    mode.add_argument("--check", type=Path, metavar="FILE")
    mode.add_argument("--cone", action="store_true")
    mode.add_argument("--certificate", action="store_true")
    args = parser.parse_args(argv)
    root = args.root.resolve()
    try:
        if args.cone:
            print(json.dumps(cone(root, args.pins), indent=1))
            return 0
        if args.certificate:
            sys.stdout.buffer.write(certificate(root, args.pins).encode())
            return 0
        if args.check and not args.check.is_file():
            raise Failure(f"no committed copy at {args.check}")
        if args.out:
            signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))  # so that `write` restores
            write(root, args.pins, args.types, args.out)
            return 0
        text, unread = snapshot(root, args.pins, args.types, args.check)
        old = args.check.read_bytes().decode() if args.check else None
        current = settled(text, unread, old)
    except Exception as error:  # Python's own status for these is 1, which means stale here
        if not isinstance(error, Failure):
            traceback.print_exc()
        print(f"cleanup-tree: {error}", file=sys.stderr)
        return 2
    if args.check:
        if not current:
            print(f"cleanup-tree: {args.check} is stale at {first_difference(old, text)}", file=sys.stderr)
            return 1
        print(f"cleanup-tree: {args.check} is current")
    else:
        sys.stdout.buffer.write(text.encode())
    return 0


if __name__ == "__main__":
    sys.exit(main())
