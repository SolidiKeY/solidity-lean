#!/usr/bin/env python3
"""Read-only reproducibility guard; --history emits focused master diffs.

This validates audit inputs/scope, not Solidity semantics or proof adequacy.
"""
import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[4]
BASE = "203da071f130006167665108435788785007c44e"
HERE = Path(__file__).resolve().parent
REPORT = HERE.with_suffix(".md").relative_to(ROOT).as_posix()
LEASE = HERE.relative_to(ROOT).as_posix() + "/"
SCOPE = ["Solidity/Evm", "Solidity/Yul",
         "Solidity/Backend/Passes/Bytes/FullMachine", "docs/solc-alignment.md",
         "Solidity/Backend/Scalar/Slice.lean", "Solidity/Backend/LabelExec",
         "Solidity/Backend/Environment", "Solidity/Backend/Failure/Slice.lean",
         "Solidity/Backend/Creation/Execution.lean", "Solidity/Backend/Jumpdest.lean",
         "Solidity/Syntax/Raw.lean", "Solidity/Frontend/SolcJson/Admission.lean",
         "Solidity/Frontend/SolcJson/Contract.lean"]
SEARCHES = [
    ("sarWord", "Solidity/Evm/Machine.lean"),
    ("def Lmax", "Solidity/Evm/Machine.lean"),
    ("m.calls", "Solidity/Evm/MachineV2.lean"),
    ("memoryWriteByteV3", "Solidity/Evm/MachineV3.lean"),
    ("tmod", "Solidity/Yul/Words.lean"),
    ("def clz", "Solidity/Yul/Words.lean"),
    ("transientRoots", "Solidity/Syntax/Raw.lean"),
    ("transient storage is not ordinary persistent state",
     "Solidity/Frontend/SolcJson/Admission.lean"),
    ("Never erase a transaction-local declaration",
     "Solidity/Frontend/SolcJson/Contract.lean"),
    ("returnWindow", "Solidity/Yul/World/Raw.lean"),
    ("parent.static", "Solidity/Yul/World/Frames.lean"),
    ("checkedEffect", "Solidity/Backend/Passes/Bytes/FullMachine/Checked.lean"),
    ("storageStep", "Solidity/Backend/Passes/Bytes/FullMachine/Storage.lean"),
]


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", action="store_true")
    parser.add_argument("--generated-catalog", action="store_true",
                        help="Allow the factory-requested generated catalog repair")
    args = parser.parse_args()
    subprocess.run(["git", "merge-base", "--is-ancestor", BASE, "HEAD"],
                   cwd=ROOT, check=True)
    # Inspect the same working tree the report and frozen-input checks read.
    # --no-renames includes both paths of moves across the lease boundary.
    changed = set()
    for args_ in [("diff", "--name-only", "--no-renames", "origin/master...HEAD"),
                  ("diff", "--name-only", "--no-renames", "HEAD"),
                  ("diff", "--name-only", "--no-renames", "--cached"),
                  ("ls-files", "--others", "--exclude-standard")]:
        changed.update(git(*args_, "-z").rstrip("\0").split("\0"))
    changed.discard("")
    allowed = {REPORT}
    if args.generated_catalog:
        allowed.add("docs/document-index.md")
    forbidden = sorted(p for p in changed if p not in allowed and not p.startswith(LEASE))
    if forbidden:
        raise SystemExit("Outside audit write scope: " + repr(forbidden))
    if args.generated_catalog:
        subprocess.run(["python3", "scripts/check-doc-navigation.py"],
                       cwd=ROOT, check=True)
    drift = git("diff", "--name-only", BASE, "--", *SCOPE)
    if drift:
        raise SystemExit("Frozen semantic inputs changed; repeat review: " + drift)
    git("diff", "--check")
    git("diff", "--check", "origin/master...HEAD")
    text = (ROOT / REPORT).read_text()
    commits = set(re.findall(r"`([0-9a-f]{40})`", text))
    # The solc tag object is an external identity, not a local repository commit.
    commits.discard("73712a01b2de56d9ad91e3b6936f85c90cb7de36")
    for commit in sorted(commits):
        git("cat-file", "-e", commit + "^{commit}")
        subprocess.run(["git", "merge-base", "--is-ancestor", commit, BASE],
                       cwd=ROOT, check=True)
    for _, path in SEARCHES:
        if not (ROOT / path).is_file():
            raise SystemExit("Missing audit input: " + path)
    print("sf3 review inputs: PASS (scope, frozen semantics, commit identities)")
    print("Semantic correctness and external execution are not tested by this guard.")
    if args.history:
        for needle, path in SEARCHES:
            print("PICKAXE", needle, path, flush=True)
            subprocess.run(["git", "log", "origin/master", "-p", "-S", needle,
                            "--", path], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
