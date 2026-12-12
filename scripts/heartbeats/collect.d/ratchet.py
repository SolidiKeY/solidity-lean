#!/usr/bin/env python3
"""Heartbeat ratchet over collect.sh output (scripts/heartbeats/README.md).

write BASELINE RUN: record each collected module's total and its commands of at
least --min units (default 10), keeping the other modules already in BASELINE.
check BASELINE RUN: fail when a module or recorded command exceeds its baseline
by more than --tolerance percent (default 1) and by more than 1 unit; a
decrease, a new or a removed entry only prints.

With --lean (collect.sh passes it), write also records with each module the
environment its count was measured under (toolchain name and binaries, driver
source, machine, options, Lean variables; library/ratchet.py `environment`), and check
does not compare a module whose baseline names another environment: it reports
the mismatch instead of a delta and fails (H10202). A module written without an
environment is compared as before.
"""
import argparse, importlib.util, json, pathlib, subprocess, sys

FLOOR = 1.0  # units; below this a growth is noise (H1076: 1k raw out of 973M)


def entries(row, min_units):
    """Commands keyed by declared name, else `kind#n` (n-th unnamed of that kind)."""
    out, seen, keys = {}, {}, set()
    for c in row["commands"]:
        key = c["name"]
        if key is None:
            seen[c["kind"]] = seen.get(c["kind"], 0) + 1
            key = f'{c["kind"]}#{seen[c["kind"]]}'
        while key in keys:
            key += "'"
        keys.add(key)
        if c["heartbeats"] >= min_units:
            out[key] = {"heartbeats": c["heartbeats"], "line": c["line"]}
    return out


def environment(lean, driver, options):
    """The run's environment and its fingerprint, as the library ratchet records them."""
    path = pathlib.Path(__file__).resolve().parent.parent / "library" / "ratchet.py"
    spec = importlib.util.spec_from_file_location("library_ratchet", path)
    library = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(library)
    githash = subprocess.check_output([lean, "--githash"], text=True).strip()
    env = library.environment(lean, githash, options)
    if driver:  # by its source: the linked binary is built per checkout
        env["driver"] = library.file_sha256(driver)
    return library.environment_fingerprint(env), env, library.environment_difference


def main():
    p = argparse.ArgumentParser()
    p.add_argument("mode", choices=["write", "check"])
    p.add_argument("baseline")
    p.add_argument("run")
    p.add_argument("--tolerance", type=float, default=1.0)
    p.add_argument("--min", type=float, default=None)
    p.add_argument("--lean", default=None, help="the toolchain's lean, to record the environment")
    p.add_argument("--driver", default=None, help="the collector's source, recorded with the environment")
    p.add_argument("--option", action="append", default=[], help="a counting option, recorded with the environment")
    a = p.parse_args()
    fp = env = difference = None
    if a.lean:
        fp, env, difference = environment(a.lean, a.driver, a.option)
    with open(a.run) as f:
        rows = [json.loads(l) for l in f if l.strip()]
    try:
        with open(a.baseline) as f:
            base = json.load(f)
    except FileNotFoundError:
        if a.mode == "check":
            sys.exit(f"ratchet: no baseline {a.baseline}; create it with --write")
        base = {"min_units": 10, "modules": {}}
    min_units = base.get("min_units", 10) if a.min is None else a.min
    bad = [r["module"] for r in rows if r["errors"]]
    if bad:
        print(f"ratchet: elaboration errors in {', '.join(bad)}; not compared", file=sys.stderr)
    rows = [r for r in rows if not r["errors"]]
    if a.mode == "write":
        if bad:
            return 1
        for r in rows:
            base["modules"][r["module"]] = {"heartbeats": r["heartbeats"], "commands": entries(r, min_units)}
            if fp is not None:
                base["modules"][r["module"]]["environment"] = fp
        if fp is not None:
            base.setdefault("environments", {})[fp] = env
        # Keep only the environments a module still names.
        if "environments" in base:
            named = {m.get("environment") for m in base["modules"].values()}
            base["environments"] = {k: v for k, v in base["environments"].items() if k in named}
        base["modules"] = dict(sorted(base["modules"].items()))
        with open(a.baseline, "w") as f:
            json.dump(base, f, indent=1, sort_keys=True)
            f.write("\n")
        print(f"ratchet: wrote {len(rows)} module(s) to {a.baseline}", file=sys.stderr)
        return 0
    fails = mismatches = unrecorded = 0

    def compare(label, old, new):
        nonlocal fails
        limit = old * (1 + a.tolerance / 100)
        if new > limit and new - old > FLOOR:
            fails += 1
            print(f"FAIL {label}: {new:.3f} > {old:.3f} (+{100 * (new - old) / max(old, 1e-9):.2f}%, tolerance {a.tolerance}%)")
        elif new < old - FLOOR:
            print(f"decrease {label}: {new:.3f} < {old:.3f}")

    for r in rows:
        m = r["module"]
        old = base["modules"].get(m)
        if old is None:
            print(f"new module {m}: {r['heartbeats']:.3f}")
            continue
        there = old.get("environment")
        if there is None:
            unrecorded += 1
        elif there != fp:
            # Not like with like: report the mismatch, never a heartbeat delta, and fail.
            mismatches += 1
            details = (difference(base.get("environments", {}).get(there), env) if difference
                       else ["environment unrecorded (run collect.sh, or pass --lean)"])
            print(f"MISMATCH {m}: {r['heartbeats']:.3f} measured under environment {fp or 'unrecorded'}, "
                  f"baseline {old['heartbeats']:.3f} under {there}; not compared ({'; '.join(details)})")
            continue
        compare(m, old["heartbeats"], r["heartbeats"])
        cur = entries(r, 0)
        for k, o in old["commands"].items():
            if k in cur:
                compare(f"{m} {k} (line {cur[k]['line']})", o["heartbeats"], cur[k]["heartbeats"])
            else:
                print(f"removed {m} {k}")
        for k, c in entries(r, min_units).items():
            if k not in old["commands"]:
                print(f"new {m} {k} (line {c['line']}): {c['heartbeats']:.3f}")
    print(f"ratchet: {len(rows)} module(s), {fails} over baseline"
          + (f", {mismatches} measured under another environment than their baseline" if mismatches else "")
          + (f", {unrecorded} baseline(s) without an environment" if unrecorded and fp else ""), file=sys.stderr)
    return 1 if fails or bad or mismatches else 0


if __name__ == "__main__":
    sys.exit(main())
