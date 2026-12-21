#!/usr/bin/env python3
"""measure_land_conflicts.py: score cone_conflict.py against the land conflicts of the
last DAYS days of origin/master, before the factory switches the rule on.

  measure_land_conflicts.py [--days 30] [--rev origin/master] [--json OUT] [--limit N]

Needs history back to DAYS + LIFE days (`git fetch --shallow-since=...`). Writes a
report to stdout and, with --json, the numbers and every conflict pair to OUT (keep
OUT outside the checkout: results are never committed).

Method
  lands      first-parent merges `Merge <branch>` of REV; a land's lane commits are
             `m1..L` (m1 = master before the merge, L = the lane head), its life runs
             from its oldest lane commit to the merge, its work is diff(merge-base(m1, L), L).
  conflicts  every merge in a land's history is replayed with `git merge-tree`: the land
             merge (m1, L) and each lane-side merge of master. A conflicted path is pinned
             on the lands (and the integrator's `Regenerate ... after <branch>` commits) that
             reached master inside that merge's window and touched the path. Each such
             (lane, culprit) is an observed conflict pair.
  steps      a land becomes a Step: its scope is the non-generated files it changed (the
             leases of past steps are not in git; real globs are wider, so the measured
             serialization is a lower bound); added, removed and import-changing modules
             come from the diff, the cone from the import graph at its merge-base.
  scoring    over every pair of lands whose lives overlap (different steps), the rule's
             verdict against the observed pairs, per component and per variant.

Limits: past leases are not in git, so a land's scope is the files it changed (real
globs are wider: serialization is a lower bound, scope recall an upper bound). The
"goal rule" variants get each land's real facts (modules added, removed, imports
changed); "as deployed" gives cone_conflict.Step only the scope and lets it guess, as
the CLI does. A conflicted path is pinned on every land in the merge window that
touched it, which over-counts pairs on generated files edited by many lands: read
"source recall" (paths no generator rewrites, resolved by hand) first. Build or proof
breakage after a clean merge is not counted.
"""
import argparse, collections, json, re, subprocess, sys, time, os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cone_conflict as cc  # noqa: E402

LIFE_DAYS = 7  # lanes landed in the window may have started this long before it
REGEN = re.compile(r"^Regenerate .* after (\S+)$")
LAND = re.compile(r"^Merge (?:branch '([^']+)'|(\S+))$")


def git(*a):
    return subprocess.check_output(["git", *a], text=True)


def git_ok(*a):
    p = subprocess.run(["git", *a], capture_output=True, text=True)
    return p.returncode, p.stdout


def step_id(branch):
    """The plan step a branch lands (re-lands of one step share it)."""
    step = re.sub(r"-[0-9a-f]{12}$", "", branch)
    return re.sub(r"^plan-.*?-\d{4}(?:-\d+)?-", "", step)


def replay(p1, p2):
    """Conflicted paths of merging p1 and p2 (empty: clean); None if it cannot replay."""
    code, out = git_ok("merge-tree", "--write-tree", "--name-only", "--no-messages", p1, p2)
    if code == 0:
        return []
    if code != 1:
        return None
    return [l for l in out.splitlines()[1:] if l]


def raw_diff(a, b):
    """[(status, path, old_blob, new_blob)] with renames as delete plus add."""
    out = subprocess.check_output(["git", "diff", "--raw", "-z", "--no-renames", "--no-abbrev", a, b])
    parts = out.decode(errors="ignore").split("\0")
    rows = []
    for k in range(0, len(parts) - 1, 2):
        meta = parts[k].split()
        if len(meta) < 5:
            continue
        rows.append((meta[4][0], parts[k + 1], meta[2], meta[3]))
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--days", type=int, default=30)
    ap.add_argument("--rev", default="origin/master")
    ap.add_argument("--json")
    ap.add_argument("--limit", type=int, help="newest N lands only (a quick run)")
    args = ap.parse_args()
    now = int(git("log", "-1", "--format=%ct", args.rev))
    since = now - args.days * 86400
    early = since - LIFE_DAYS * 86400

    first = []
    for line in git("log", "--first-parent", f"--since={early}", "--format=%H\x1f%P\x1f%ct\x1f%s",
                    args.rev).splitlines():
        h, parents, ct, subj = line.split("\x1f", 3)
        first.append((h, parents.split(), int(ct), subj))
    first.reverse()
    lands, by_commit, by_branch = [], {}, {}
    for h, parents, ct, subj in first:
        m = LAND.match(subj)
        if len(parents) == 2 and m:
            branch = m.group(1) or m.group(2)
            land = {"id": len(lands), "branch": branch, "step": step_id(branch), "merge": h,
                    "m1": parents[0], "head": parents[1], "landed": ct}
            lands.append(land)
            by_commit[h] = land
            by_branch[branch] = land
        else:
            r = REGEN.match(subj)
            if r and r.group(1) in by_branch:
                by_commit[h] = by_branch[r.group(1)]
                by_branch[r.group(1)].setdefault("regen", []).append(h)
    # Score only lands of the window; older ones serve as culprits and concurrent partners.
    lands_eval = [l for l in lands if l["landed"] >= since]
    if args.limit:
        lands_eval = lands_eval[-args.limit:]
    print(f"lands since {time.strftime('%Y-%m-%d', time.gmtime(early))}: {len(lands)}; "
          f"scored window from {time.strftime('%Y-%m-%d', time.gmtime(since))}", file=sys.stderr)

    reader, index = cc.BlobReader(), {}
    graphs = {}
    touched_cache = {}

    def touched(land):
        """Every path a land put on master: its work and its regeneration commits."""
        if land["id"] not in touched_cache:
            paths = set(land.get("files_all", ()))
            for r in land.get("regen", ()):
                paths |= set(git("show", "--name-only", "--format=", r).split())
            touched_cache[land["id"]] = paths
        return touched_cache[land["id"]]

    t0 = time.time()
    need = {l["id"] for l in lands_eval}
    # Culprits and concurrent lanes may be older than the evaluated set: describe them too.
    lo = min(l["landed"] for l in lands_eval) - LIFE_DAYS * 86400
    for n, land in enumerate(l for l in lands if l["landed"] >= lo or l["id"] in need):
        code, base = git_ok("merge-base", land["m1"], land["head"])
        log_code, log = git_ok("log", "--format=%H %ct %P", f"{land['m1']}..{land['head']}")
        if code or log_code or not log.strip():
            land["skip"] = "no merge-base or no lane commits (shallow history?)"
            continue
        base = base.strip()
        commits = [l.split() for l in log.splitlines()]
        land["start"] = min(int(c[1]) for c in commits)
        land["merges"] = [(c[2], c[3]) for c in commits if len(c) > 3]
        rows = raw_diff(base, land["head"])
        land["files_all"] = {r[1] for r in rows}
        added = {cc.module_of(p) for s, p, *_ in rows if s == "A"} - {None}
        removed = {cc.module_of(p) for s, p, *_ in rows if s == "D"} - {None}
        imports = False
        for s, p, old, new in rows:
            if p.endswith(".lean") and s == "M" and not cc.is_generated(p):
                if reader.info(old)[0] != reader.info(new)[0]:
                    imports = True
                    break
        tree = git("rev-parse", base + "^{tree}").strip()
        if tree not in graphs:
            if len(graphs) > 64:
                graphs.pop(next(iter(graphs)))
            graphs[tree] = cc.ImportGraph(base, reader, index)
        data = {"name": land["branch"], "scope": sorted(p for p in land["files_all"] if not cc.is_generated(p)),
                "edits": sorted(land["files_all"]), "added_modules": sorted(added),
                "removed_modules": sorted(removed), "adds_modules": bool(added or removed),
                "changes_imports": imports or bool(added or removed)}
        step = cc.Step(data, graphs[tree], cc.FAMILIES)
        existing = {cc.module_of(p) for p in step.files} - {None} - added
        step.registries_file = cc.registry_keys(existing, added, data["changes_imports"], cc.FAMILIES,
                                                removed, cc.parse_grain("file"))
        land["step_obj"] = step
        # The rule as deployed sees only the scope and guesses the rest (cone_conflict.Step).
        land["guess_obj"] = cc.Step({"name": land["branch"], "scope": data["scope"]}, graphs[tree], cc.FAMILIES)
        land["base"] = base
        if n % 100 == 0:
            print(f"  described {n} lands ({time.time() - t0:.0f}s)", file=sys.stderr)

    # Observed conflicts.
    pairs = collections.defaultdict(lambda: {"paths": set(), "where": set()})
    events = {"merges": 0, "conflicted": 0, "unattributed": 0, "unreplayable": 0}
    unattributed = []
    for land in lands_eval:
        if "skip" in land:
            continue
        merges = [(land["m1"], land["head"], "land")] + [(p[0], p[1], "lane") for p in land["merges"]]
        for p1, p2, where in merges:
            events["merges"] += 1
            paths = replay(p1, p2)
            if paths is None:
                events["unreplayable"] += 1
                continue
            if not paths:
                continue
            events["conflicted"] += 1
            code, mb = git_ok("merge-base", p1, p2)
            if code:
                events["unattributed"] += 1
                continue
            # The master side is p1 for the land merge and p2 for a lane-side merge.
            side = p1 if where == "land" else p2
            window = git("rev-list", "--first-parent", f"{mb.strip()}..{side}").split()
            culprits = {by_commit[c]["id"] for c in window if c in by_commit}
            hit = False
            for path in paths:
                for cid in culprits:
                    other = lands[cid]
                    if other["step"] == land["step"] or path not in touched(other):
                        continue
                    key = tuple(sorted((land["id"], cid)))
                    pairs[key]["paths"].add(path)
                    pairs[key]["where"].add(where)
                    hit = True
            if not hit:
                events["unattributed"] += 1
                unattributed.append({"lane": land["branch"], "where": where, "paths": paths[:5]})

    # Concurrent pairs and the rule's verdicts.
    live = [l for l in lands if "step_obj" in l]
    live.sort(key=lambda l: l["start"])
    in_eval = {l["id"] for l in lands_eval}
    regs = tuple("reg_" + f for f in cc.FAMILIES)
    regs_file = tuple("regF_" + f for f in cc.FAMILIES)
    comps = ("files", "cones") + regs + regs_file + ("guessed",)
    counts = collections.Counter()
    hits = collections.Counter()
    goal = "goal rule, default grain"
    variants = {
        "files (the shipped default)": ("files",),
        "files+cones": ("files", "cones"),
        "files+registries (default grain)": ("files",) + regs,
        "goal rule, every registry file-grain": ("files", "cones") + regs_file,
        goal: ("files", "cones") + regs,
        "goal rule minus fingerprint": ("files", "cones") + tuple(r for r in regs if r != "reg_fingerprint"),
        "goal rule minus fingerprint, roots": ("files", "cones") + tuple(r for r in regs if r not in ("reg_fingerprint", "reg_roots")),
        "goal rule as deployed (guessed from scope)": ("guessed",),
    }
    vstats = {v: collections.Counter() for v in variants}
    missed = collections.defaultdict(list)

    def components(a, b):
        sa, sb = a["step_obj"], b["step_obj"]
        out = set()
        if sa.files & sb.files:
            out.add("files")
        if sa.cone_mask & sb.cone_mask:
            out.add("cones")
        for key in sa.registries & sb.registries:
            out.add("reg_" + key.split(":", 1)[0])
        for key in sa.registries_file & sb.registries_file:
            out.add("regF_" + key.split(":", 1)[0])
        if cc.overlap(a["guess_obj"], b["guess_obj"], use_cones=True):
            out.add("guessed")
        return out

    def is_source(key):
        """A conflict someone resolves by hand: on a path no generator rewrites."""
        return any(not cc.is_generated(p) for p in pairs[key]["paths"])

    seen = set()
    for i, a in enumerate(live):
        for b in live[i + 1:]:
            if b["start"] >= a["landed"]:
                break
            if a["step"] == b["step"] or not (a["id"] in in_eval or b["id"] in in_eval):
                continue
            if b["landed"] <= a["start"]:
                continue
            key = tuple(sorted((a["id"], b["id"])))
            seen.add(key)
            got = components(a, b)
            conflict = key in pairs
            counts["pairs"] += 1
            counts["conflict"] += conflict
            source = conflict and is_source(key)
            for c in got:
                hits[(c, conflict)] += 1
            for v, use in variants.items():
                pred = bool(got & set(use))
                vstats[v][(pred, conflict)] += 1
                if source:
                    vstats[v][("source", pred)] += 1
                if conflict and not pred:
                    missed[v].append(key)
    # Observed pairs whose lives do not overlap by commit dates (a lane rebased on old work).
    for key in pairs:
        if key in seen:
            continue
        a, b = lands[key[0]], lands[key[1]]
        if "step_obj" not in a or "step_obj" not in b:
            counts["conflict_undescribed"] += 1
            continue
        got = components(a, b)
        counts["pairs"] += 1
        counts["conflict"] += 1
        counts["conflict_outside_overlap"] += 1
        for c in got:
            hits[(c, True)] += 1
        for v, use in variants.items():
            pred = bool(got & set(use))
            vstats[v][(pred, True)] += 1
            if is_source(key):
                vstats[v][("source", pred)] += 1
            if not pred:
                missed[v].append(key)

    def kind(paths):
        return "registry" if all(cc.is_generated(p) for p in paths) else "source"

    by_kind = collections.Counter(kind(v["paths"]) for v in pairs.values())
    print(f"\nland conflicts, last {args.days} days ({len(lands_eval)} lands, {events['merges']} merges replayed)")
    print(f"  conflicted merges {events['conflicted']}, attributed pairs {len(pairs)} "
          f"({by_kind['source']} source, {by_kind['registry']} registry-only), unattributed merges "
          f"{events['unattributed']}, unreplayable {events['unreplayable']}")
    print(f"  concurrent pairs scored {counts['pairs']} (observed conflicts {counts['conflict']}, "
          f"{counts['conflict_outside_overlap']} outside the dated overlap, {counts['conflict_undescribed']} undescribed)")
    print("\ncomponent        fires on conflict pairs   fires on clean pairs")
    nconf, nclean = counts["conflict"], counts["pairs"] - counts["conflict"]
    for c in comps:
        print(f"  {c:16s} {hits[(c, True)]:6d} / {nconf:<6d} {hits[(c, True)] / max(nconf, 1):6.1%}"
              f"   {hits[(c, False)]:7d} / {nclean:<7d} {hits[(c, False)] / max(nclean, 1):6.1%}")
    paths = collections.Counter(p for v in pairs.values() for p in v["paths"])
    print("\nmost conflicted paths: " + ", ".join(f"{p} ({n})" for p, n in paths.most_common(6)))
    print("\nsource recall: hand-resolved conflicts (a path no generator rewrites) the variant keeps apart;"
          "\nrecall: all attributed pairs, dominated by generated files that are pinned on every land of the"
          "\nmerge window that touched them (an over-count); serialized: concurrent pairs the variant forbids.")
    print("\nvariant                                      source recall  recall  serialized  precision  missed")
    report = {"days": args.days, "lands": len(lands_eval), "events": events, "pairs": counts,
              "by_kind": by_kind, "components": {f"{c}|{t}": n for (c, t), n in hits.items()},
              "variants": {}, "unattributed": unattributed[:50], "paths": dict(paths.most_common(40))}
    for v, st in vstats.items():
        tp, fn, fp = st[(True, True)], st[(False, True)], st[(True, False)]
        total = tp + fn + fp + st[(False, False)]
        rec = tp / max(tp + fn, 1)
        ser = (tp + fp) / max(total, 1)
        prec = tp / max(tp + fp, 1)
        stp, sfn = st[("source", True)], st[("source", False)]
        srec = stp / max(stp + sfn, 1)
        print(f"  {v:44s} {srec:6.1%} of {stp + sfn:<4d} {rec:6.1%}  {ser:9.1%}  {prec:8.1%}  {fn:5d}")
        report["variants"][v] = {"tp": tp, "fn": fn, "fp": fp, "tn": st[(False, False)], "recall": rec,
                                 "source_recall": srec, "source_pairs": stp + sfn,
                                 "serialized": ser, "precision": prec}
    if missed[goal]:
        print(f"\nconflicts the goal rule misses ({len(missed[goal])}):")
        for a, b in missed[goal][:15]:
            print(f"  {lands[a]['branch']}  x  {lands[b]['branch']}: "
                  + ", ".join(sorted(pairs[(a, b)]["paths"])[:4]))
    report["missed"] = {v: [{"a": lands[a]["branch"], "b": lands[b]["branch"],
                             "paths": sorted(pairs[(a, b)]["paths"])} for a, b in ks] for v, ks in missed.items()}
    report["conflict_pairs"] = [{"a": lands[a]["branch"], "b": lands[b]["branch"], "paths": sorted(v["paths"]),
                                 "where": sorted(v["where"])} for (a, b), v in pairs.items()]
    if args.json:
        with open(args.json, "w") as f:
            json.dump(report, f, indent=1, default=lambda o: dict(o) if isinstance(o, collections.Counter) else str(o))
    print(f"\n({time.time() - t0:.0f}s)", file=sys.stderr)


if __name__ == "__main__":
    main()
