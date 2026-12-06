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
REPORT = "docs/audits/semantic-fidelity-tools/sf3-machine-semantics.md"
LEASE = "docs/audits/semantic-fidelity-tools/sf3-machine-semantics/"
SCOPE = ["Solidity/Evm", "Solidity/Yul",
         "Solidity/Backend/Passes/Bytes/FullMachine", "docs/solc-alignment.md",
         "Solidity/Backend/Scalar/Slice.lean", "Solidity/Backend/LabelExec",
         "Solidity/Backend/Environment", "Solidity/Backend/Failure/Slice.lean",
         "Solidity/Backend/Creation/Execution.lean", "Solidity/Backend/Jumpdest.lean"]
SEARCHES = [
    ("sarWord", "Solidity/Evm/Machine.lean"),
    ("def Lmax", "Solidity/Evm/Machine.lean"),
    ("m.calls", "Solidity/Evm/MachineV2.lean"),
    ("memoryWriteByteV3", "Solidity/Evm/MachineV3.lean"),
    ("tmod", "Solidity/Yul/Words.lean"),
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
                        help="R12 opt-in: permit only the exact generated document catalog")
    args = parser.parse_args()
    subprocess.run(["git", "merge-base", "--is-ancestor", BASE, "HEAD"],
                   cwd=ROOT, check=True)
    changed = git("diff", "--name-only", "origin/master...HEAD").splitlines()
    generated = {"docs/document-index.md"} if args.generated_catalog else set()
    assert all(p == REPORT or p.startswith(LEASE) or p in generated
               for p in changed), changed
    if args.generated_catalog:
        subprocess.run(["python3", "scripts/check-doc-navigation.py"],
                       cwd=ROOT, check=True)
    drift = git("diff", "--name-only", BASE, "--", *SCOPE)
    assert not drift, "Frozen semantic inputs changed; repeat review: " + drift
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
        assert (ROOT / path).is_file(), path
    print("sf3 review inputs: PASS (scope, frozen semantics, commit identities)")
    print("Semantic correctness and external execution are not tested by this guard.")
    if args.history:
        for needle, path in SEARCHES:
            print("PICKAXE", needle, path, flush=True)
            subprocess.run(["git", "log", "origin/master", "-p", "-S", needle,
                            "--", path], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
