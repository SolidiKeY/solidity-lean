#!/usr/bin/env python3
"""Per-area size ratchet of gate.sh (plan step ec4-size-ratchet), run only with GATE_SIZE_RATCHET=1.

  size-ratchet.py check                 the gate (exit 0 pass, 1 refused, 2 error)
  size-ratchet.py update --decision ID  rewrite size-ratchet.tsv from HEAD

An area is a directory directly under Solidity/ with the file of the same name beside it
(`area` in Solidity/Goals/EndCleanup.lean); its size is the newline count of its *.lean files.
The gate refuses a change that grows an area over the merge base with GATE_BASE (default
origin/master), unless the change names an @[goal] it advances: a `Lean-Goal: NAME` commit
trailer (as scripts/lean-budget/check.py), or GATE_TASK_GOAL, the target of a factory task
step. The goal must be pinned `open` in Solidity/Examples/Goals/ at the merge base and may not
be a cleanup goal; a parked goal counts here, though lean-budget refuses it as a trailer.
size-ratchet.lean gives the verdict; the head is the working tree.

size-ratchet.tsv is the committed baseline: the lines per area at a recorded commit. The gate
checks that it states that commit's counts and that a change to it gives a new decision id
(H<number> or Q-<id>; only the form is checked, not that the decision exists). Growth is judged against the merge base, so a cut tightens the ratchet
at once; the baseline shows how far an area has moved since the decision.
"""
import argparse, collections, importlib.util, os, pathlib, re, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TABLE = "scripts/coord-tools/size-ratchet.tsv"
CHECKER = "scripts/coord-tools/size-ratchet.lean"
SPEC = importlib.util.spec_from_file_location("lean_budget", ROOT / "scripts/lean-budget/check.py")
budget = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(budget)
git = budget.git
PIN = re.compile(r"^(?:/--\s*)?(?:info: )?open (\S+) ←", re.M)
DECISION = re.compile(r"H\d+|Q-[A-Z0-9-]+")


class Refused(Exception):
    """The change breaks a rule of the ratchet."""


def counted(path):
    return path.startswith("Solidity/") and path.endswith(".lean") and not path.startswith("Solidity/Scratch/")


def module(path): return path[:-len(".lean")].replace("/", ".")


def tree_lines(rev):
    """{module: newline count} of the counted files at `rev`."""
    tree = {p: s for p, s in budget.lean_tree(rev).items() if counted(p)}
    size = {s: data.count(b"\n") for s, data in budget.blobs(tree.values()).items()}
    return {module(p): size[s] for p, s in tree.items()}


def worktree_lines():
    files = git("ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "Solidity").split("\0")
    return {module(p): (ROOT / p).read_bytes().count(b"\n")
            for p in set(files) if counted(p) and (ROOT / p).is_file()}


def areas(lines):
    total = collections.Counter()
    for name, n in lines.items(): total[name.split(".")[1]] += n
    return total


def open_goals(rev):
    """The goals a check module pins as open at `rev` (its build verifies the pin)."""
    tree = {p: s for p, s in budget.lean_tree(rev).items() if p.startswith("Solidity/Examples/Goals/")}
    return {g for data in budget.blobs(tree.values()).values() for g in PIN.findall(data.decode("utf-8", "replace"))}


def is_ancestor(old, new):
    return subprocess.run(["git", "merge-base", "--is-ancestor", old, new], capture_output=True).returncode == 0


def change_range():
    """(merge base, tips) of the change. An uncommitted merge has two tips and, whichever way it
    goes, the later of their merge bases with GATE_BASE: what master already holds is not the change."""
    tips = ["HEAD"]
    if subprocess.run(["git", "rev-parse", "-q", "--verify", "MERGE_HEAD"], capture_output=True).returncode == 0:
        tips.append("MERGE_HEAD")
    bases = [git("merge-base", os.environ.get("GATE_BASE") or "origin/master", t).strip() for t in tips]
    return (bases[-1] if is_ancestor(bases[0], bases[-1]) else bases[0]), tips


def named_goals(base, tips):
    """The goals the change names, by commit trailer or task."""
    return set(os.environ.get("GATE_TASK_GOAL", "").split()).union(
        *(budget.trailers(base, t, budget.GOAL_TRAILER) for t in tips))


def parse_table(text):
    rows = [line.split("\t") for line in text.splitlines() if line and not line.startswith("#")]
    if any(len(r) != 2 for r in rows) or [r[0] for r in rows[:2]] != ["decision", "commit"]:
        raise Refused(f"{TABLE} is malformed; it is written by size-ratchet.py update")
    return rows[0][1], rows[1][1], rows[2:]


def rows_at(rev): return [[a, str(n)] for a, n in sorted(areas(tree_lines(rev)).items())]


def check_table(base):
    """The baseline {area: lines}, once it is honest and changed only by a decision."""
    path = ROOT / TABLE
    if not path.is_file(): raise Refused(f"{TABLE} is missing")
    text = path.read_text()
    decision, commit, rows = parse_table(text)
    old = subprocess.run(["git", "show", f"{base}:{TABLE}"], capture_output=True, text=True)
    if old.returncode == 0:
        if old.stdout == text: return {a: int(n) for a, n in rows}
        if not DECISION.fullmatch(decision) or decision == parse_table(old.stdout)[0]:
            raise Refused(f"{TABLE} changed without a new decision; "
                          "regenerate it with size-ratchet.py update --decision H<number>")
    if not re.fullmatch(r"[0-9a-f]{40}", commit) or not is_ancestor(commit, "HEAD"):
        raise Refused(f"{TABLE}: commit {commit} is not an ancestor of HEAD")
    if rows != rows_at(commit): raise Refused(f"{TABLE} does not state the line counts of {commit}")
    return {a: int(n) for a, n in rows}


def verdict(base, head, opened, advances):
    """Whether size-ratchet.lean admits the change."""
    records = [f"{side}\t{m}\t{n}" for side, lines in (("base", base), ("head", head)) for m, n in sorted(lines.items())]
    records += [f"open\t{g}" for g in sorted(opened)] + [f"advances\t{g}" for g in sorted(advances)]
    with tempfile.TemporaryDirectory() as tmp:
        change = pathlib.Path(tmp) / "change.tsv"
        change.write_text("".join(r + "\n" for r in records))
        out = subprocess.run(["lake", "lean", CHECKER, "--", "--run", CHECKER, str(change)],
                             cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE).stdout.strip()
    if out not in ("admitted", "refused"): raise RuntimeError(f"size-ratchet.lean printed {out!r}")
    return out == "admitted"


def check():
    base, tips = change_range()
    baseline = check_table(base)
    before, after = tree_lines(base), worktree_lines()
    old, new = areas(before), areas(after)
    opened, named = open_goals(base), named_goals(base, tips)
    advances = {n if n in opened or "." in n else "Solidity.Goals." + n for n in named}
    admitted = verdict(before, after, opened, advances)
    for a in sorted(set(old) | set(new)):
        if old[a] != new[a]:
            print(f"{a}: {new[a] - old[a]:+d} lines ({old[a]} at the merge base, {new[a]} now, "
                  f"{baseline.get(a, 0)} in the baseline)")
    for g in sorted(advances): print(f"named: {g} ({'open' if g in opened else 'not pinned open'} at the merge base)")
    if not admitted:
        raise Refused("an area grew and the change names no open goal it advances. Shrink the area, or add the "
                      "commit trailer `Lean-Goal: <short name>` with a goal that Solidity/Examples/Goals/ pins as open "
                      "at the merge base (not a cleanup goal)")
    print("size-ratchet: admitted")


def update(decision):
    commit = git("rev-parse", "HEAD").strip()
    rows = [["decision", decision], ["commit", commit]] + rows_at(commit)
    (ROOT / TABLE).write_text("# Lean lines per area; written by size-ratchet.py update, never by hand.\n"
                              + "".join("\t".join(r) + "\n" for r in rows))


def main():
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("check")
    commands.add_parser("update").add_argument("--decision", required=True)
    args = parser.parse_args()
    os.chdir(ROOT)
    try:
        if args.command == "update": update(args.decision)
        else: check()
    except Refused as error:
        print(f"size-ratchet: {error}", file=sys.stderr)
        return 1
    except (RuntimeError, OSError, subprocess.CalledProcessError) as error:
        print(f"size-ratchet: error: {error}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
