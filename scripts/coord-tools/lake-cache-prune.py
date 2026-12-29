#!/usr/bin/env python3
"""Remove the artifacts of Lake's shared cache that nothing current resolves to.

  lake-cache-prune.py [--delete] [--grace-days N] [--jobs N] [--branch REF]

Lake 4.24 never removes an artifact, and the times on the files do not say which are in use:
lake-cache-isolate.py clones them, which leaves the access time as it was. So this asks Lake
(`PrivateCache.resolved`) what each current tree resolves to. An artifact is kept when it is

* wanted by the tip of BRANCH (default origin/master) or by any branch or lane head
  (refs/lane-heads) not merged into it, those that appear while it asks included,
* named by a trace in the .lake/build of a checkout of this repository, or
* newer than the grace period (default 2 days): lanes at work have not pushed theirs yet.

The rest is removed with --delete, else only counted. A removed artifact costs a rebuild when
its tree comes back, never a wrong result. Nothing is removed (exit 1) when the answers cannot
be trusted: Lake was killed or could not run for some tree, BRANCH does not resolve at least half
of its modules, or more than a tenth of the branches committed to in the last week resolve to
nothing or make Lake fail (exit 1: a tree that is broken itself; what it did resolve is kept).
"""
import argparse, concurrent.futures, contextlib, importlib.util, os, pathlib, re, signal, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("lake_cache_isolate", HERE / "lake-cache-isolate.py")
isolate = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(isolate)
DAY = 86400


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args], text=True)


class Untrusted(Exception):
    """An answer that must not decide what is removed."""


def tips(root, branch):
    """BRANCH's commit, and commit -> commit time of every branch and lane head not merged into it."""
    base = git(root, "rev-parse", "--verify", f"{branch}^{{commit}}").strip()
    lines = git(root, "for-each-ref", "--no-merged", base, "--format=%(objectname) %(committerdate:unix)",
                "refs/heads", "refs/remotes", "refs/lane-heads").splitlines()
    return base, {c: int(t) for c, t in map(str.split, lines)}


def targets(tree):
    """Every library and executable of the package."""
    config = tree / "lakefile.toml"
    text = config.read_text() if config.is_file() else ""
    return re.findall(r'(?m)^\[\[lean_(?:lib|exe)\]\]\s*\nname\s*=\s*"([^"]+)"', text)


def wanted(root, shared, commit):
    """The artifact hashes the tree of a commit resolves to, the share of its modules that resolve,
    and whether Lake could answer for the whole tree."""
    with tempfile.TemporaryDirectory(prefix="cache-prune-") as tmp:
        tree = pathlib.Path(tmp)
        archive = subprocess.Popen(["git", "-C", str(root), "archive", commit], stdout=subprocess.PIPE)
        unpacked = subprocess.run(["tar", "x", "-C", tmp], stdin=archive.stdout).returncode
        archive.stdout.close()
        if archive.wait() or unpacked:
            raise Untrusted(f"cannot unpack {commit[:12]}")
        names = targets(tree)
        if not names:
            return set(), 0.0, True
        with isolate.PrivateCache(tree, shared) as cache:
            traces, done = cache.resolved(names)
        if done.returncode not in (0, 1, 3):  # 3: something would have to be built
            raise Untrusted(f"Lake ended with {done.returncode} for {commit[:12]}: {done.stdout[-300:]}")
        modules = isolate.module_closure(tree, names)
        found = sum(bool(traces.get(f"lib/lean/{m.replace('.', '/')}.trace")) for m in modules)
        return set().union(*traces.values()), found / max(len(modules), 1), done.returncode != 1


def checkouts(root):
    for line in git(root, "worktree", "list", "--porcelain").splitlines():
        if line.startswith("worktree "):
            yield pathlib.Path(line.removeprefix("worktree "))


def traced(root):
    """The artifact hashes named by the traces of every checkout, its nested packages included."""
    out = set()
    for checkout in checkouts(root):
        for build in (checkout / ".lake/build", *checkout.glob("*/.lake/build")):
            for folder, _, names in os.walk(build):
                for name in names:
                    if name.endswith(".trace"):
                        out |= isolate.PrivateCache.trace_hashes(pathlib.Path(folder, name))
    return out


def unwanted(artifacts, keep, before):
    """(name, stat) of each artifact outside `keep` that was last written or renamed before a time."""
    for entry in os.scandir(artifacts):
        if entry.name.startswith(".") or entry.name.split(".", 1)[0] in keep:
            continue
        with contextlib.suppress(FileNotFoundError):
            info = entry.stat(follow_symlinks=False)
            if entry.is_file(follow_symlinks=False) and max(info.st_mtime, info.st_ctime) < before:
                yield entry.name, info


def kept(root, shared, branch, jobs):
    """The artifact hashes in use, and the number of trees asked; Untrusted when the answers are no basis."""
    started, silent, recent = time.time(), [], 0
    base, new = tips(root, branch)
    keep, share, _ = wanted(root, shared, base)
    if share < .5:
        raise Untrusted(f"{branch} resolves {share:.0%} of its modules")
    asked = {base}
    pool = concurrent.futures.ThreadPoolExecutor(jobs)
    try:
        while new:
            answers = {pool.submit(wanted, root, shared, commit): commit for commit in new}
            for future in concurrent.futures.as_completed(answers):
                hashes, _, whole = future.result()
                keep |= hashes
                commit = answers[future]
                if not whole:
                    print(f"lake-cache-prune: Lake fails on {commit[:12]}", file=sys.stderr)
                if started - new[commit] < 7 * DAY:
                    recent += 1
                    silent += [] if hashes and whole else [commit[:12]]
            asked |= set(new)
            base, new = tips(root, branch)  # what was pushed meanwhile
            new = {commit: at for commit, at in {base: time.time(), **new}.items() if commit not in asked}
    finally:
        pool.shutdown(cancel_futures=True)
    if 10 * len(silent) > recent:
        raise Untrusted(f"{len(silent)} of {recent} recent branches do not resolve ({' '.join(silent[:5])})")
    return keep | traced(root), len(asked)


def main(argv):
    parser = argparse.ArgumentParser(description="Remove artifacts of Lake's shared cache that nothing current uses.")
    parser.add_argument("--delete", action="store_true", help="remove them; without it only count them")
    parser.add_argument("--grace-days", type=float, default=2.0, help="keep what is newer (default 2)")
    parser.add_argument("--jobs", type=int, default=4, help="branches asked at a time (default 4)")
    parser.add_argument("--branch", default="origin/master")
    options = parser.parse_args(argv)
    root = pathlib.Path(git(".", "rev-parse", "--show-toplevel").strip())
    shared = isolate.shared_cache(root)
    if shared is None or not (shared / "artifacts").is_dir():
        print("lake-cache-prune: no shared cache")
        return 0
    started = time.time()
    try:
        keep, asked = kept(root, shared, options.branch, options.jobs)
    except (Untrusted, OSError, subprocess.SubprocessError, isolate.IsolationError) as error:
        print(f"lake-cache-prune: {error}; nothing removed", file=sys.stderr)
        return 1
    count = size = 0
    for name, info in list(unwanted(shared / "artifacts", keep, started - options.grace_days * DAY)):
        path = shared / "artifacts" / name
        if options.delete:
            try:
                if os.lstat(path).st_ino != info.st_ino:
                    continue  # replaced since
                os.unlink(path)  # a process that has it mapped or open keeps it
            except FileNotFoundError:
                continue
        count, size = count + 1, size + info.st_size
    print(f"lake-cache-prune: {'removed' if options.delete else 'would remove'} {count} artifacts, "
          f"{size / 2**30:.1f} GiB; asked {asked} trees in {time.time() - started:.0f} s")
    return 0


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))  # a time limit: still remove the scratch trees
    sys.exit(main(sys.argv[1:]))
