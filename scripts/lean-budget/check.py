#!/usr/bin/env python3
"""Lean size budget ratchet (plan step lb-lean-budget).

Compares the `*.lean` files of HEAD with a base revision and fails when, outside the
globs of steps named by a `Lean-Budget: <step-id>` commit trailer in base..head,
  (a) any frozen area of allow.json grows (net lines over the area), or
  (b) the net Lean lines over all counted files exceed allow.json's `cap`.
Counts come from tree contents (per-file line totals at base vs head), not diff hunks:
a rename into a frozen area grows it, a move out shrinks it. Generated library roots
(read from scripts/coord-tools/register.sh and fragments.py) are not counted.

Import-closure budget (allow.json `closure`, plan step bd1-budget-by-closure): a module in
the import closure of a `free_roots` module (the policy finish goal's proof module and the
SolkeyTestSuite root) is free; every other counted Lean file is budgeted per top-level area
(`Solidity/<Dir>`, e.g. Solidity/Correctness, Solidity/Examples; else its first directory), and
an area's net lines may grow only when a commit in base..head carries a `Lean-Goal: <goal>`
trailer naming an @[goal] declaration of Solidity/Goals/** at head that is not in `parked_goals`.
A file is free only when it is in the closure at head and, if it existed at base, at base too; a
new file only when its directory held a free module at base. A module pulled into the closure
by the change itself is still budgeted for that change. Goals are read at the merge base.
Switch `closure.require_goal` (H10240): false, as committed, makes the area rule report-only
(WARN lines, no failure); true makes it fail. Unknown and parked Lean-Goal names are refused
either way, and the frozen areas and the cap are enforced either way. This adds
to (never replaces) the frozen areas and the cap.

Optional strict_aggregate_steps additionally enforces the cap including registered
paths, both excluding and including generated roots, when a selected trailer occurs.

Base (computed, never committed):
  --base REV                   explicit (CI: github.event.before on a push to master,
                               the PR base's merge base on a pull request)
  $LEAN_BUDGET_BASE            the same, from the environment
  default                      merge-base(HEAD, origin/master) (lane gate); on master
                               that is HEAD itself, so CI passes --base there
Usage:
  check.py [--base REV] [--head REV] [--per-merge]   run the check (exit 0 pass, 1 fail, 2 error);
      --per-merge checks each first-parent commit of base..head on its own (a master push that
      lands several merges is not aggregated). A trailer the factory adds to a merge commit counts.
  check.py measure [--days N] [--ref R]   per first-parent merge on R: net lines, p50/p75/p90
  check.py replay [--count N] [--ref R]   run the check on the last N first-parent merges of R
"""
import argparse, json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ALLOW = os.path.join(HERE, "allow.json")
TRAILER = "Lean-Budget"
GOAL_TRAILER = "Lean-Goal"


def git(*args, check=True):
    r = subprocess.run(["git", *args], capture_output=True, text=True)
    if check and r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)}: {r.stderr.strip()}")
    return r.stdout


def glob_re(g):
    out, i = [], 0
    while i < len(g):
        if g.startswith("**/", i): out.append("(?:.*/)?"); i += 3
        elif g.startswith("**", i): out.append(".*"); i += 2
        elif g[i] == "*": out.append("[^/]*"); i += 1
        elif g[i] == "?": out.append("[^/]"); i += 1
        else: out.append(re.escape(g[i])); i += 1
    return re.compile("".join(out) + r"\Z")


def matches(path, globs): return any(glob_re(g).match(path) for g in globs)


def generated_roots(rev):
    """The generated roots, read from the generators at `rev` (not a hand list)."""
    roots = set()
    for f in ("scripts/coord-tools/register.sh", "scripts/coord-tools/fragments.py"):
        r = subprocess.run(["git", "show", f"{rev}:{f}"], capture_output=True, text=True)
        if r.returncode != 0: continue
        roots |= set(re.findall(r'\(\s*"([^"\s]+\.lean)"', r.stdout))  # ("Root.lean", ... tuples
        for m in re.finditer(r"ROOTS\s*=\s*\[([^\]]*)\]", r.stdout):  # ROOTS = ["a.lean", ...]
            roots |= set(re.findall(r'"([^"\s]+\.lean)"', m.group(1)))
    return roots


class Lines:
    """Line counts of blobs, read in one `git cat-file --batch` stream."""
    def __init__(self): self.cache = {}

    def count(self, shas):
        todo = [s for s in set(shas) if s and s not in self.cache]
        if todo:
            p = subprocess.run(["git", "cat-file", "--batch"], input="\n".join(todo).encode() + b"\n",
                               capture_output=True, check=True)
            data, pos = p.stdout, 0
            for s in todo:
                nl = data.index(b"\n", pos); hdr = data[pos:nl].split()
                if len(hdr) < 3: raise RuntimeError(f"blob {s} missing (shallow clone? fetch full history)")
                size = int(hdr[2])
                body = data[nl + 1: nl + 1 + size]; pos = nl + 2 + size
                self.cache[s] = body.count(b"\n") + (1 if body and not body.endswith(b"\n") else 0)
        return {s: self.cache.get(s, 0) for s in shas}


LINES = Lines()
ZERO = "0" * 40


def deltas(base, head, roots):
    """{path: head_lines - base_lines} for every changed *.lean path but generated roots."""
    out = git("diff-tree", "-r", "--no-renames", "-z", base, head)
    toks = out.split("\0"); rows = []
    for i in range(0, len(toks) - 1, 2):
        meta, path = toks[i].split(), toks[i + 1]
        if not path.endswith(".lean") or path in roots: continue
        a, b = meta[2], meta[3]
        rows.append((path, None if a == ZERO else a, None if b == ZERO else b))
    n = LINES.count([s for _, a, b in rows for s in (a, b) if s])
    return {p: (n[b] if b else 0) - (n[a] if a else 0) for p, a, b in rows}


def load_allow(path=ALLOW):
    with open(path) as f: cfg = json.load(f)
    if not isinstance(cfg.get("cap"), int) or cfg["cap"] <= 0: raise ValueError("allow.json: cap must be a positive int")
    strict = cfg.get("strict_aggregate_steps", [])
    if (not isinstance(strict, list) or any(not isinstance(s, str) for s in strict)
            or any(s not in cfg["steps"] for s in strict)):
        raise ValueError("allow.json: strict_aggregate_steps must list registered step ids")
    cl = cfg.get("closure")
    if cl is not None:
        for k in ("free_roots", "parked_goals"):
            v = cl.get(k)
            if not isinstance(v, list) or any(not isinstance(x, str) or not x for x in v):
                raise ValueError(f"allow.json: closure.{k} must be a list of names")
        if not cl["free_roots"]: raise ValueError("allow.json: closure.free_roots must name a module")
        if not isinstance(cl.get("require_goal"), bool):
            raise ValueError("allow.json: closure.require_goal must be true or false")
    return cfg


def trailers(base, head, key=TRAILER):
    out = git("log", "--format=%(trailers:key=" + key + ",valueonly,separator=%x00)%x01", f"{base}..{head}")
    ids = set()
    for rec in out.split("\x01"):
        for v in rec.split("\0"):
            for w in v.replace(",", " ").split():
                ids.add(w.strip())
    return ids


def evaluate(base, head, cfg, roots=None):
    """Returns (ok, report lines)."""
    roots = generated_roots(head) | generated_roots(base) if roots is None else roots
    d = deltas(base, head, roots)
    steps = trailers(base, head)
    rep, ok = [], True
    unknown = sorted(steps - set(cfg["steps"]))
    if unknown:
        ok = False; rep.append(f"FAIL unknown {TRAILER} step id(s): {', '.join(unknown)} (known: see scripts/lean-budget/allow.json)")
    exempt_globs = [g for s in steps if s in cfg["steps"] for g in cfg["steps"][s]]
    counted = {p: v for p, v in d.items() if not matches(p, exempt_globs)}
    exempt = {p: v for p, v in d.items() if p not in counted}
    if steps: rep.append(f"trailers: {', '.join(sorted(steps))}; exempt net {sum(exempt.values()):+d} over {len(exempt)} file(s)")
    for area in cfg["frozen"]:
        files = {p: v for p, v in counted.items() if matches(p, area["globs"]) and not matches(p, area["except"])}
        net = sum(files.values())
        if net > 0:
            ok = False
            rep.append(f"FAIL frozen area {area['name']} ({', '.join(area['globs'])}) grew by {net} line(s); it is shrink-only.")
            for p, v in sorted(files.items(), key=lambda x: -x[1])[:10]:
                if v: rep.append(f"  {v:+d} {p}")
            rep.append(f"  to allow: a commit trailer `{TRAILER}: <step-id>` for a step in allow.json whose globs cover "
                       f"these files ({hint(cfg, files)})")
        elif files: rep.append(f"ok frozen area {area['name']}: net {net:+d}")
    total, cap = sum(counted.values()), cfg["cap"]
    if total > cap:
        ok = False
        rep.append(f"FAIL net Lean lines {total:+d} exceed the per-merge cap {cap} by {total - cap} line(s).")
        for p, v in sorted(counted.items(), key=lambda x: -x[1])[:10]:
            if v > 0: rep.append(f"  {v:+d} {p}")
        rep.append(f"  to allow: a commit trailer `{TRAILER}: <step-id>` for a step in allow.json whose globs cover "
                   f"the growth ({hint(cfg, counted)})")
    else: rep.append(f"ok net Lean lines {total:+d} (cap {cap}) over {len(counted)} changed file(s)")
    if steps.intersection(cfg.get("strict_aggregate_steps", [])):
        # Preserve the original aggregate independently: shrinking generated roots
        # must not offset excess growth in non-generated files.
        for label, changes in (("non-generated", d), ("including generated", deltas(base, head, set()))):
            net = sum(changes.values())
            passed = net <= cap
            ok = ok and passed
            rep.append(f"{'ok' if passed else 'FAIL'} strict aggregate {label} Lean lines "
                       f"{net:+d} (cap {cap}; registered paths included)")
    c_ok, c_rep = evaluate_closure(base, head, cfg, d, roots)
    return ok and c_ok, rep + c_rep


# ---------------------------------------------------------------- import closure

def lean_tree(rev):
    """{path: blob sha} of every *.lean file at `rev`."""
    out = git("ls-tree", "-r", "--full-tree", "-z", rev).split("\0")
    tree = {}
    for rec in out:
        if not rec: continue
        meta, path = rec.split("\t", 1)
        if path.endswith(".lean"): tree[path] = meta.split()[2]
    return tree


def blobs(shas):
    """{sha: bytes} for the given blobs, in one `git cat-file --batch` stream."""
    todo = sorted(set(shas))
    if not todo: return {}
    p = subprocess.run(["git", "cat-file", "--batch"], input="\n".join(todo).encode() + b"\n",
                       capture_output=True, check=True)
    data, pos, out = p.stdout, 0, {}
    for s in todo:
        nl = data.index(b"\n", pos); hdr = data[pos:nl].split()
        if len(hdr) < 3: raise RuntimeError(f"blob {s} missing (shallow clone? fetch full history)")
        size = int(hdr[2]); out[s] = data[nl + 1: nl + 1 + size]; pos = nl + 2 + size
    return out


HEADER_WORDS = {"module", "prelude", "public", "private", "meta", "all"}


def header_imports(text):
    """The modules named by the `import` lines of a Lean file's header (before its first command)."""
    mods, i, n, expect = [], 0, len(text), False
    while i < n:
        if text.startswith("/-", i):  # block comment, nested
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i): depth += 1; i += 2
                elif text.startswith("-/", i): depth -= 1; i += 2
                else: i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i); i = n if j < 0 else j + 1; continue
        if text[i].isspace(): i += 1; continue
        m = re.compile(r"[^\s]+").match(text, i); tok = m.group(0); i = m.end()
        if tok == "import": expect = True; continue
        if expect and tok in HEADER_WORDS: continue
        if expect: mods.append(tok); expect = False; continue
        if tok in HEADER_WORDS: continue
        break
    return mods


SRC_DIRS = ("", "vendor/LeanTeX/")


class Closure:
    """Import graph of the *.lean files of one revision."""
    def __init__(self, rev):
        self.tree = lean_tree(rev)
        data = blobs(self.tree.values())
        self.imports = {p: header_imports(data[s].decode("utf-8", "replace")) for p, s in self.tree.items()}

    def path(self, mod):
        rel = mod.replace(".", "/") + ".lean"
        for d in SRC_DIRS:
            if d + rel in self.tree: return d + rel
        return None

    def of(self, roots):
        """(files in the import closure of `roots`, roots missing at this revision)."""
        seen, todo, missing = set(), [], []
        for r in roots:
            p = self.path(r)
            if p: todo.append(p)
            else: missing.append(r)
        while todo:
            p = todo.pop()
            if p in seen: continue
            seen.add(p)
            todo.extend(q for q in map(self.path, self.imports.get(p, [])) if q and q not in seen)
        return seen, missing


def strip_comments(text):
    """`text` with Lean comments (`--` lines, nested `/- -/` blocks) blanked; strings kept."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i): depth += 1; i += 2
                elif text.startswith("-/", i): depth -= 1; i += 2
                else: i += 1
            out.append(" "); continue
        if text.startswith("--", i):
            j = text.find("\n", i); i = n if j < 0 else j; continue
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"': j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1]); i = j + 1; continue
        out.append(text[i]); i += 1
    return "".join(out)


_GOAL = re.compile(r"@\[goal\s+[^\]]*\]\s*(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev|theorem)\s+([^\s:(]+)", re.S)


def goals_at(rev, tree=None):
    """{name: full name} of every @[goal] declaration under Solidity/Goals/ at `rev`, keyed by
    both its short and its full name. The budget reads them at the base: a change cannot
    create the goal it names."""
    tree = lean_tree(rev) if tree is None else tree
    files = {p: s for p, s in tree.items() if p.startswith("Solidity/Goals/")}
    data, out = blobs(files.values()), {}
    for p, s in files.items():
        text = strip_comments(data[s].decode("utf-8", "replace"))
        for m in _GOAL.finditer(text):
            ns = re.findall(r"^namespace\s+(\S+)", text[:m.start()], re.M)
            ends = re.findall(r"^end\s+(\S+)", text[:m.start()], re.M)
            open_ns = [x for x in ns if x not in ends]
            short = m.group(1); full = ".".join(open_ns + [short]) if open_ns else short
            out[short] = full; out[full] = full
    return out


def area_lines(tree, files):
    n = LINES.count([tree[p] for p in files])
    acc = {}
    for p in files: acc[area_of(p)] = acc.get(area_of(p), 0) + n[tree[p]]
    return acc


def evaluate_closure(base, head, cfg, d, roots):
    """The per-area import-closure budget over the deltas `d`. Returns (ok, report lines)."""
    cl = cfg.get("closure")
    if not cl: return True, []
    rep, ok = [], True
    # require_goal false: report-only; the area rule prints WARN instead of failing. Unknown and
    # parked Lean-Goal names are refused either way.
    enforce = cl["require_goal"]
    bad = "FAIL" if enforce else "WARN"
    cb, ch = Closure(base), Closure(head)
    free_h, miss_h = ch.of(cl["free_roots"]); free_b, _ = cb.of(cl["free_roots"])
    if not enforce: rep.append("closure.require_goal is false: the area rule is report-only (WARN)")
    if miss_h:
        ok = ok and not enforce; rep.append(f"{bad} closure free root(s) missing at head: {', '.join(miss_h)} (scripts/lean-budget/allow.json closure.free_roots)")
    # A new file is free only beside a module that was free at base (its directory already
    # holds verifier code); otherwise a change could add any module plus one import line.
    free_dirs = {os.path.dirname(p) for p in free_b}
    free = {p for p in free_h if p in free_b or (p not in cb.tree and os.path.dirname(p) in free_dirs)}
    joined = sorted(p for p in free_h if p not in free and d.get(p))
    budgeted = {p: v for p, v in d.items() if p not in free}
    freed = {p: v for p, v in d.items() if p in free}
    rep.append(f"closure: {len(free_h)} free module(s) at head (roots {', '.join(cl['free_roots'])}); "
               f"free net {sum(freed.values()):+d} over {len(freed)} changed file(s)")
    for p in joined: rep.append(f"  note: {p} joins the closure in this change; budgeted until it is merged")
    named = sorted(trailers(base, head, GOAL_TRAILER))
    goals = goals_at(base, cb.tree) if named else {}
    parked = set(cl.get("parked_goals", []))
    valid = []
    for gname in named:
        full = goals.get(gname) or goals.get("Solidity.Goals." + gname)
        if not full:
            ok = False; rep.append(f"FAIL {GOAL_TRAILER}: {gname} names no @[goal] declaration under Solidity/Goals/ at the merge base")
        elif full in parked or full.rsplit(".", 1)[-1] in parked:
            ok = False; rep.append(f"FAIL {GOAL_TRAILER}: {gname} ({full}) is parked (allow.json closure.parked_goals); it advances no growth")
        else: valid.append(full)
    if valid: rep.append(f"goals advanced: {', '.join(valid)}")
    per = {}
    for p, v in budgeted.items(): per.setdefault(area_of(p), {})[p] = v
    grown = {a: fs for a, fs in per.items() if sum(fs.values()) > 0}
    base_free = {p for p in cb.tree if p in free_b}
    baseline = area_lines(cb.tree, [p for p in cb.tree if p not in base_free and p not in roots]) if grown else {}
    for a in sorted(per):
        net = sum(per[a].values())
        if net <= 0: rep.append(f"ok budgeted area {a}: net {net:+d}"); continue
        if valid:
            rep.append(f"ok budgeted area {a}: net {net:+d} over base {baseline.get(a, 0)} (advances {', '.join(valid)})")
            continue
        ok = ok and not enforce
        rep.append(f"{bad} budgeted area {a} grew by {net} line(s) over its merge-base size {baseline.get(a, 0)}; "
                   f"outside the import closure of {', '.join(cl['free_roots'])} an area grows only for a named goal.")
        for p, v in sorted(per[a].items(), key=lambda x: -x[1])[:10]:
            if v: rep.append(f"  {v:+d} {p}")
        rep.append(f"  to allow: a commit trailer `{GOAL_TRAILER}: <goal>` naming the @[goal] (Solidity/Goals/**) the change "
                   f"advances, not parked ({', '.join(sorted(parked)) or 'none'} parked)")
    return ok, rep


def hint(cfg, files):
    grown = [p for p, v in files.items() if v > 0]
    ids = [s for s, gs in cfg["steps"].items() if grown and any(matches(p, gs) for p in grown)]
    return "candidates: " + ", ".join(ids) if ids else "no listed step covers them; shrink, or ESCALATE for a new step"


def default_base(head):
    env = os.environ.get("LEAN_BUDGET_BASE")
    if env: return env
    if subprocess.run(["git", "rev-parse", "-q", "--verify", "origin/master"], capture_output=True).returncode != 0:
        raise RuntimeError("no origin/master; pass --base")
    # On master itself this is HEAD and checks nothing; CI passes --base there.
    return git("merge-base", head, "origin/master").strip()


def pct(xs, q):
    xs = sorted(xs)
    if not xs: return 0
    k = (len(xs) - 1) * q; lo = int(k); hi = min(lo + 1, len(xs) - 1)
    return round(xs[lo] + (xs[hi] - xs[lo]) * (k - lo))


def merges(ref, days=None, count=None):
    args = ["log", "--first-parent", "--merges", "--format=%H %cI %s"]
    if days: args.append(f"--since={days}.days.ago")
    if count: args.append(f"-{count}")
    return [l.split(" ", 2) for l in git(*args, ref).splitlines() if l]


def area_of(p):
    parts = p.split("/")
    if parts[0] != "Solidity": return parts[0] if len(parts) > 1 else "(top)"
    return "Solidity/" + (parts[1] if len(parts) > 2 else "(root)")


def cmd_measure(a):
    ms = merges(a.ref, days=a.days)
    totals, per = [], {}
    roots = generated_roots(a.ref)
    for h, date, subj in ms:
        d = deltas(f"{h}^1", h, roots)
        totals.append(sum(d.values()))
        acc = {}
        for p, v in d.items(): acc[area_of(p)] = acc.get(area_of(p), 0) + v
        for k in set(per) | set(acc): per.setdefault(k, []).append(acc.get(k, 0))
        if a.verbose: print(f"{h[:9]} {date[:10]} {sum(d.values()):+8d} {subj[:60]}")
    n = len(ms)
    for k in per: per[k] = [0] * (n - len(per[k])) + per[k] if len(per[k]) < n else per[k]
    print(f"{n} first-parent merges on {a.ref} in the last {a.days} days (generated roots excluded)")
    print(f"{'area':40} {'p50':>7} {'p75':>7} {'p90':>7} {'sum':>9} {'touched':>7} {'p75 touched':>11}")
    t = [x for x in totals if x]
    print(f"{'ALL *.lean':40} {pct(totals,.5):7d} {pct(totals,.75):7d} {pct(totals,.9):7d} {sum(totals):9d} {len(t):7d} {pct(t,.75):11d}")
    for k in sorted(per, key=lambda k: -sum(per[k])):
        xs = per[k]
        if sum(abs(x) for x in xs) == 0: continue
        t = [x for x in xs if x]
        print(f"{k:40} {pct(xs,.5):7d} {pct(xs,.75):7d} {pct(xs,.9):7d} {sum(xs):9d} {len(t):7d} {pct(t,.75):11d}")
    p75 = pct(totals, .75)
    print(f"cap = p75 {p75} rounded up to a multiple of 500 = {max(500, -(-p75 // 500) * 500)}")


def cmd_replay(a):
    cfg = load_allow(a.allow); failed = 0
    for h, date, subj in merges(a.ref, count=a.count):
        ok, rep = evaluate(f"{h}^1", h, cfg)
        failed += not ok
        print(f"{'PASS' if ok else 'FAIL'} {h[:9]} {date[:10]} {subj[:60]}")
        for l in rep:
            if not ok and (l.startswith("FAIL") or l.startswith("trailers")): print("   ", l)
    print(f"{failed} of {a.count} would have failed")


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("mode", nargs="?", default="check", choices=["check", "measure", "replay"])
    ap.add_argument("--base"); ap.add_argument("--head", default="HEAD")
    ap.add_argument("--per-merge", action="store_true",
                    help="check each first-parent commit of base..head against its first parent (CI push to master)")
    ap.add_argument("--allow", default=ALLOW)
    ap.add_argument("--ref", default="origin/master"); ap.add_argument("--days", type=int, default=14)
    ap.add_argument("--count", type=int, default=20); ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args(argv)
    try:
        if a.mode == "measure": return cmd_measure(a) or 0
        if a.mode == "replay": return cmd_replay(a) or 0
        cfg = load_allow(a.allow)
        base = a.base or default_base(a.head)
        base = git("rev-parse", base + "^{commit}").strip()
        if a.per_merge:
            commits = git("rev-list", "--first-parent", "--reverse", f"{base}..{a.head}").split()
            ok = True
            for c in commits:
                c_ok, rep = evaluate(f"{c}^1", c, cfg)
                print(f"lean-budget: {'PASS' if c_ok else 'FAIL'} {c[:12]} vs its first parent")
                print("\n".join("  " + l for l in rep))
                ok = ok and c_ok
        else:
            print(f"lean-budget: base {base[:12]} head {git('rev-parse', a.head).strip()[:12]}")
            ok, rep = evaluate(base, a.head, cfg)
            print("\n".join(rep))
        print("lean-budget: PASS" if ok else "lean-budget: FAIL")
        return 0 if ok else 1
    except (RuntimeError, ValueError, OSError, subprocess.CalledProcessError) as e:
        print(f"lean-budget: error: {e}", file=sys.stderr); return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
