#!/usr/bin/env python3
"""Rebuild the test census; reject evidence, orphans and unjustified additions."""
import argparse
import fcntl
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

SCOPE = ("tests/", "scripts/h55/", "scripts/h62/")
OUTPUT = "scripts/tests-inventory.json"


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])


def check(root, base=None):
    head = git(root, "rev-parse", "HEAD").decode().strip()
    added = set()
    if base is not None:
        base = git(root, "rev-parse", "--verify", "--end-of-options",
                   base + "^{commit}").decode().strip()
        added = {p.decode("utf-8", "surrogateescape") for p in
                 git(root, "diff", "--name-only", "--diff-filter=A", "--no-renames",
                     "-z", base, head, "--", *SCOPE).split(b"\0") if p}
    target = root / OUTPUT
    # A failed rebuild must never reuse a stale local inventory.
    target.unlink(missing_ok=True)
    result = subprocess.run([sys.executable, "scripts/check-tests-used.py",
                             "--ref", "HEAD", "--write"], cwd=root)
    if result.returncode not in (0, 1) or not target.is_file():
        raise ValueError("census did not produce an inventory")
    data = json.loads(target.read_bytes())
    if data["measured_revision"] != head or git(root, "rev-parse", "HEAD").decode().strip() != head:
        raise ValueError("census revision does not match the checked-out commit")
    records = data["records"]
    rows = {r["path"]: r for r in records}
    if len(rows) != len(records) or added - rows.keys():
        raise ValueError("duplicate records or added census paths missing from inventory")
    bad = {}
    for path, row in rows.items():
        cls = row["class"]
        if cls not in (None, "keep", "regenerable", "evidence", "orphan"):
            raise ValueError("unknown census class for " + repr(path))
        if cls in ("evidence", "orphan"):
            bad[path] = cls
        elif path in added and cls not in ("keep", "regenerable"):
            bad[path] = "added path has class " + str(cls)
    unresolved = sum(r["class"] is None for r in records)
    gaps = len(data["analysis_gaps"])
    if unresolved:
        print(f"WARNING: {unresolved} unresolved census paths (added paths are checked separately)")
    if gaps:
        print(f"WARNING: {gaps} census analysis gaps")
    if bad:
        print(f"FAIL: {len(bad)} disallowed census paths (showing at most 40)")
        for path in sorted(bad)[:40]:
            print(f"  {json.dumps(path)}: {bad[path]}")
        return 1
    print(f"PASS: census guard; {len(records)} paths, {len(added)} additions checked")
    return 0


def self_test():
    source = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="tests-census-guard-") as temporary:
        root = Path(temporary)
        (root / "scripts").mkdir()
        # Real unchanged classifier and helpers, without the project's historical
        # route catalogs: each throwaway commit supplies its own census universe.
        for script in source.glob("check-tests-used*.py"):
            shutil.copyfile(script, root / "scripts" / script.name)
        git(root, "init", "-q")
        git(root, "config", "user.name", "Census guard self-test")
        git(root, "config", "user.email", "census-guard@example.invalid")
        git(root, "config", "core.hooksPath", "/dev/null")
        git(root, "config", "commit.gpgsign", "false")
        (root / ".gitignore").write_text("/scripts/tests-inventory.json\n")

        def commit():
            git(root, "add", "-A")
            git(root, "commit", "-qm", "self-test fixture")
            return git(root, "rev-parse", "HEAD").decode().strip()

        def expect(label, status, *args, contains=()):
            result = subprocess.run([sys.executable, "scripts/check-tests-used-guard.py", *args],
                                    cwd=root, capture_output=True, text=True)
            output = result.stdout + result.stderr
            if result.returncode != status or any(s not in output for s in contains):
                raise AssertionError(f"{label}: exit {result.returncode}\n{output}")
            print("self-test: " + label + " PASS")

        commit()
        expect("clean tree", 0, contains=("PASS: census guard",))
        (root / "tests").mkdir()
        receipt = root / "tests/receipt.json"
        receipt.write_text(json.dumps({"command": ["old-runner"], "exit": 7,
                                      "elapsed_seconds": 1.0, "resource_stop": False,
                                      "peak_group_rss_bytes": 12}))
        commit()
        expect("added receipt fails without base", 1, contains=("receipt.json", "evidence"))
        receipt.unlink()
        (root / "tests/existing.txt").write_text("unresolved historical input\n")
        base = commit()
        expect("pre-existing null only warns", 0, "--base", base,
               contains=("WARNING: 1 unresolved", "PASS: census guard"))
        (root / "tests/added.txt").write_text("unreferenced new input\n")
        commit()
        expect("added unreferenced path fails with base", 1, "--base", base,
               contains=("added.txt", "added path has class None"))
        expect("null paths without base only warn", 0,
               contains=("WARNING: 2 unresolved", "PASS: census guard"))
        # Prove a failed census cannot accept an inventory from an earlier run.
        (root / "scripts/check-tests-used.py").write_text("raise SystemExit(1)\n")
        expect("failed rebuild refuses stale inventory", 1,
               contains=("census did not produce an inventory",))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", metavar="REV")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    try:
        if args.self_test:
            self_test()
            return 0
        root = Path(git(Path.cwd(), "rev-parse", "--show-toplevel").decode().strip())
        lock_path = Path(git(root, "rev-parse", "--path-format=absolute", "--git-path",
                             "tests-census-guard.lock").decode().strip())
        with lock_path.open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            return check(root, args.base)
    except (OSError, ValueError, KeyError, TypeError, AssertionError, subprocess.CalledProcessError) as error:
        print("tests-census-guard: " + str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
