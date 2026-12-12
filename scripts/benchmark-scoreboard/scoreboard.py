#!/usr/bin/env python3
"""Benchmark scoreboard (plan step bd1-budget-by-closure): proved / refuted / unknown specified
functions of the benchmark corpus (Solidity/Examples/Benchmark), counted from the census in the
Lean sources (`census1` in Examples/BenchmarkCorpus/CorpusCensus.lean, `census2` in
CorpusStatement.lean; `#bench_census` checks that census against the corpus modules when that
module builds). This number is the progress measure for verifier work.

Ratchet: the number of unknown verdicts may only fall. It is checked against
  * the merge base (`--base REV`, default merge-base(HEAD, origin/master)): the census at REV, and
  * the pinned counts in baseline.json (a floor: unknown may not exceed the pin).
A change that lowers unknown may lower the pin with `--update`; a pin is never raised by it.

Usage:
  scoreboard.py                    print the counts and the unknowns grouped by blocking reason
  scoreboard.py check [--base REV] ratchet check (exit 0 pass, 1 fail, 2 error)
  scoreboard.py check --per-merge --base REV
                                   check each first-parent commit of REV..HEAD against its first
                                   parent (a push to master landing several merges is not netted)
  scoreboard.py update             lower baseline.json to the current counts (refuses a rise)
  scoreboard.py --json             machine-readable counts and unknowns
  --allow-removed                  opt-in: accept unknowns removed from the census (default: a removal fails)
"""
import argparse, json, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import census as C  # noqa: E402

BASELINE = os.path.join(HERE, "baseline.json")
REASONS = os.path.join(HERE, "reasons.json")
KINDS = ("proved", "refuted", "unknown")


def repo_root():
    return subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True,
                          check=True, cwd=HERE).stdout.strip()


def rows(entries):
    """One row per specified function: module, contract, fn, verdict, ref, gap."""
    return [dict(module=e["module"], contract=c["contract"], gap=e["gap"], **s)
            for e in entries for c in e["contracts"] for s in c["specs"]]


def counts(rs):
    out = {k: sum(r["verdict"] == k for r in rs) for k in KINDS}
    out["total"] = len(rs)
    return out


def load_reasons(path=REASONS):
    with open(path, encoding="utf-8") as f: cfg = json.load(f)
    return [(name, re.compile(pat, re.I)) for name, pat in cfg["reasons"]]


def clauses(gap):
    return [c for c in re.split(r"(?<=[.;])\s+(?=[A-Z`(])|;\s+", gap) if c.strip()]


def classify(row, reasons):
    """(reason, clause): the first class matching a sentence of the module's fragment row that names
    the function, else a sentence that says unknown, else the whole row."""
    gap, fn = row["gap"], row["fn"]
    cs = clauses(gap)
    named = [c for c in cs if re.search(r"(?<![\w])`?" + re.escape(fn) + r"`?(?![\w])", c)]
    said = [c for c in cs if re.search(r"unknown|missing|gap|retained", c, re.I)]
    for scope in (named, said, [gap]):
        for name, pat in reasons:
            for c in scope:
                if pat.search(c): return name, c.strip()
    if not gap: return "no fragment row recorded", ""
    return "unclassified", gap


def census_at(rev, root):
    """The census rows at a git revision (the census files read from the tree at `rev`)."""
    with tempfile.TemporaryDirectory() as d:
        for f in C.CENSUS_FILES:
            r = subprocess.run(["git", "show", f"{rev}:{f}"], capture_output=True, cwd=root)
            if r.returncode != 0: return None
            os.makedirs(os.path.dirname(os.path.join(d, f)), exist_ok=True)
            with open(os.path.join(d, f), "wb") as h: h.write(r.stdout)
        return rows(C.load(d))


def coverage(entries, root):
    """Corpus modules with no census entry, and census entries with no module."""
    have = {e["module"] for e in entries}; mods = set(C.corpus_modules(root))
    return sorted(mods - have), sorted(have - mods)


def report(rs, reasons, out=sys.stdout):
    c = counts(rs)
    out.write(f"benchmark scoreboard: {c['proved']} proved / {c['refuted']} refuted / {c['unknown']} unknown "
              f"of {c['total']} specified functions\n")
    groups = {}
    for r in rs:
        if r["verdict"] != "unknown": continue
        reason, clause = classify(r, reasons)
        groups.setdefault(reason, []).append((r, clause))
    out.write("unknowns by blocking reason:\n")
    for reason, items in sorted(groups.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        out.write(f"  {len(items):4d}  {reason}\n")
        for r, clause in items:
            out.write(f"          {r['module']}.{r['contract']}.{r['fn']}"
                      + (f"  -- {clause[:140]}" if clause else "") + "\n")
    return groups


def default_base(root):
    env = os.environ.get("SCOREBOARD_BASE")
    if env: return env
    r = subprocess.run(["git", "merge-base", "HEAD", "origin/master"], capture_output=True, text=True, cwd=root)
    if r.returncode != 0: raise RuntimeError("no origin/master; pass --base")
    return r.stdout.strip()


def check(rs, root, base, baseline_path=BASELINE, out=sys.stdout, allow_removed=False):
    ok, c = True, counts(rs)
    pin = None
    if baseline_path:
        with open(baseline_path) as f: pin = json.load(f)
    if pin is None: pass
    elif c["unknown"] > pin["unknown"]:
        ok = False
        out.write(f"FAIL unknown {c['unknown']} exceeds the pinned {pin['unknown']} (scripts/benchmark-scoreboard/baseline.json); "
                  "unknown may only fall\n")
    else:
        out.write(f"ok unknown {c['unknown']} <= pinned {pin['unknown']}"
                  + (" (lower the pin: scoreboard.py update)" if c["unknown"] < pin["unknown"] else "") + "\n")
    if base:
        b = census_at(base, root)
        if b is None: out.write(f"ok no census at base {base[:12]}; base ratchet skipped\n")
        else:
            bc = counts(b)
            key = lambda r: (r["module"], r["contract"], r["fn"])
            removed = sorted({key(r) for r in b if r["verdict"] == "unknown"} - {key(r) for r in rs})
            if removed and not allow_removed:
                ok = False
                out.write(f"FAIL {len(removed)} unknown verdict(s) at the merge base are gone from the census; an unknown "
                          "falls by a proof or a refutation, not by removal (--allow-removed when a decision drops them)\n")
                for m, k, fn in removed[:20]: out.write(f"  removed unknown {m}.{k}.{fn}\n")
            if c["unknown"] > bc["unknown"]:
                ok = False
                grown = sorted({(r["module"], r["contract"], r["fn"]) for r in rs if r["verdict"] == "unknown"}
                               - {(r["module"], r["contract"], r["fn"]) for r in b if r["verdict"] == "unknown"})
                out.write(f"FAIL unknown {c['unknown']} exceeds {bc['unknown']} at the merge base {base[:12]}; unknown may only fall\n")
                for m, k, fn in grown[:20]: out.write(f"  new unknown {m}.{k}.{fn}\n")
            else:
                out.write(f"ok unknown {c['unknown']} <= {bc['unknown']} at the merge base {base[:12]} "
                          f"(proved {c['proved'] - bc['proved']:+d}, refuted {c['refuted'] - bc['refuted']:+d}, "
                          f"unknown {c['unknown'] - bc['unknown']:+d})\n")
    return ok


def update(rs, baseline_path=BASELINE, out=sys.stdout):
    c = counts(rs)
    with open(baseline_path) as f: pin = json.load(f)
    if c["unknown"] > pin["unknown"]:
        out.write(f"refused: unknown {c['unknown']} exceeds the pinned {pin['unknown']}\n"); return False
    pin.update(c)
    with open(baseline_path, "w") as f: json.dump(pin, f, indent=2); f.write("\n")
    out.write(f"pinned {c}\n"); return True


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("mode", nargs="?", default="report", choices=["report", "check", "update"])
    ap.add_argument("--base"); ap.add_argument("--root"); ap.add_argument("--json", action="store_true")
    ap.add_argument("--baseline", default=BASELINE)
    ap.add_argument("--per-merge", action="store_true")
    ap.add_argument("--allow-removed", action="store_true",
                    help="opt-in: accept unknown entries removed from the census (only on a decision)")
    a = ap.parse_args(argv)
    try:
        root = a.root or repo_root()
        entries = C.load(root); rs = rows(entries)
        missing, extra = coverage(entries, root)
        if a.json:
            reasons = load_reasons()
            json.dump({"counts": counts(rs), "missing_modules": missing, "extra_modules": extra,
                       "unknowns": [dict(r, reason=classify(r, reasons)[0]) for r in rs if r["verdict"] == "unknown"]},
                      sys.stdout, indent=1, ensure_ascii=False); print(); return 0
        if a.mode == "update": return 0 if update(rs, a.baseline) else 1
        if a.mode == "report":
            report(rs, load_reasons())
            if missing or extra: print(f"census coverage: missing {missing}, extra {extra}")
            return 0
        ok = True
        if missing or extra:
            ok = False
            print(f"FAIL census does not cover the corpus: modules without an entry {missing}, entries without a module {extra}")
        base = a.base or default_base(root)
        if a.per_merge:
            commits = subprocess.run(["git", "rev-list", "--first-parent", "--reverse", f"{base}..HEAD"],
                                     capture_output=True, text=True, check=True, cwd=root).stdout.split()
            for c in commits:
                cr = census_at(c, root)
                if cr is None: print(f"ok no census at {c[:12]}"); continue
                print(f"{c[:12]} vs its first parent:")
                ok = check(cr, root, c + "^1", None, allow_removed=a.allow_removed) and ok
        ok = check(rs, root, None if a.per_merge else base, a.baseline, allow_removed=a.allow_removed) and ok
        c = counts(rs)
        print(f"benchmark scoreboard: {c['proved']} proved / {c['refuted']} refuted / {c['unknown']} unknown of {c['total']}")
        print("benchmark-scoreboard: PASS" if ok else "benchmark-scoreboard: FAIL")
        return 0 if ok else 1
    except (RuntimeError, ValueError, OSError, KeyError, subprocess.CalledProcessError) as e:
        print(f"benchmark-scoreboard: error: {e}", file=sys.stderr); return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
