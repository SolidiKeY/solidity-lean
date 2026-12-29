#!/usr/bin/env python3
"""lake-cache-prune.py on the stub Lake of lake-cache-isolate.test.py."""
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import unittest

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("isolate_test", HERE / "lake-cache-isolate.test.py")
stub = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(stub)
DAY = 86400


class Prune(stub.Fixture):
    def setUp(self):
        super().setUp()
        self.env.update(GIT_CONFIG_GLOBAL="/dev/null", GIT_AUTHOR_NAME="Fixture", GIT_AUTHOR_EMAIL="f@example.org",
                        GIT_COMMITTER_NAME="Fixture", GIT_COMMITTER_EMAIL="f@example.org")
        (self.root / "lakefile.toml").write_text('name = "fixture"\n[[lean_lib]]\nname = "A"\n')
        (self.root / ".gitignore").write_text(".lake\n")
        self.git("checkout", "-q", "-b", "master")
        self.old = self.version("old")
        self.new = self.version("new")

    def git(self, *args, **env):
        return subprocess.check_output(["git", *args], cwd=self.root, env={**self.env, **env}, text=True).strip()

    def version(self, text, **env):
        """Commit and build a version of A; the name of its artifact."""
        self.source("A", text)
        self.git("add", "-A")
        self.git("commit", "-qm", text, **env)
        before = set(self.artifacts())
        self.build("A")
        (name,) = set(self.artifacts()) - before
        return name

    def prune(self, *options, grace=0):
        time.sleep(.02)  # later than the artifacts just written
        return subprocess.run([sys.executable, "-B", str(HERE / "lake-cache-prune.py"), "--branch", "master",
                               "--grace-days", str(grace), *options], cwd=self.root, env=self.env, text=True,
                              capture_output=True, timeout=60)

    def kept(self, *options, **settings):
        done = self.prune(*options, **settings)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertEqual(list((self.cache / "isolated").glob("*")), [])
        return set(self.artifacts())

    def test_removes_only_what_nothing_current_resolves_to(self):
        self.assertEqual(self.kept("--delete"), {self.new})
        self.assertEqual(self.build("A"), ["fetched", "A"])

    def test_only_counts_without_delete(self):
        self.assertIn("would remove 1 artifacts", self.prune().stdout)
        self.assertEqual(set(self.artifacts()), {self.old, self.new})

    def test_keeps_what_an_unmerged_branch_needs(self):
        self.git("checkout", "-qb", "lane", "HEAD~1")
        lane = self.version("lane")
        self.git("checkout", "-q", "master")
        self.build("A")
        self.assertEqual(self.kept("--delete"), {self.new, lane})

    def test_keeps_what_an_unmerged_lane_head_needs(self):
        self.git("checkout", "-qb", "lane", "HEAD~1")
        lane = self.version("lane")
        self.git("update-ref", "refs/lane-heads/one", "HEAD")
        self.git("checkout", "-q", "master")
        self.git("branch", "-qD", "lane")
        self.build("A")
        self.assertEqual(self.kept("--delete"), {self.new, lane})

    def lake_ends(self, status, branch):
        """Lake answers as before, but ends with this status on the tree of a branch."""
        self.git("checkout", "-qb", branch)
        (self.root / "marker").write_text(branch)
        self.git("add", "-A")
        self.git("commit", "-qm", branch, GIT_COMMITTER_DATE=f"{int(time.time() - 30 * DAY)} +0000")
        self.git("checkout", "-q", "master")
        lake = Path(shutil.which("lake", path=self.env["PATH"]))
        lake.rename(lake.with_name("lake-real"))
        lake.write_text(f'#!/bin/sh\n"{lake}-real" "$@"; rc=$?\n[ -e marker ] && exit {status}\nexit $rc\n')
        lake.chmod(0o755)

    def test_removes_nothing_when_lake_is_killed_on_any_branch(self):
        self.lake_ends(137, "lane")
        done = self.prune("--delete")
        self.assertEqual(done.returncode, 1)
        self.assertIn("Lake ended with 137", done.stderr)
        self.assertEqual(set(self.artifacts()), {self.old, self.new})

    def test_an_old_broken_branch_does_not_stop_it(self):
        self.lake_ends(1, "lane")
        self.assertEqual(self.kept("--delete"), {self.new})

    def test_removes_nothing_when_most_modules_do_not_resolve(self):
        (self.root / "lakefile.toml").write_text('name = "fixture"\n[[lean_lib]]\nname = "A"\n[[lean_lib]]\nname = "B"\n'
                                                 '[[lean_lib]]\nname = "C"\n')
        self.source("B", "b")
        self.source("C", "c")
        self.git("add", "-A")
        self.git("commit", "-qm", "unbuilt")
        done = self.prune("--delete")
        self.assertEqual(done.returncode, 1)
        self.assertIn("resolves 33% of its modules", done.stderr)

    def test_keeps_what_a_checkout_names(self):
        self.source("A", "old")
        self.build("A")  # uncommitted: only the trace in .lake/build names the old artifact
        self.assertEqual(self.kept("--delete"), {self.old, self.new})

    def test_keeps_the_grace_period_whatever_the_access_time(self):
        os.utime(self.cache / "artifacts" / self.old, (0, 0))  # its change time stays new
        self.assertEqual(self.kept("--delete", grace=1), {self.old, self.new})

    def test_a_removed_artifact_is_built_again(self):
        self.kept("--delete")
        self.git("checkout", "-q", "HEAD~1")
        self.assertEqual(self.build("A"), ["built", "A"])
        self.assertIn(self.old, self.artifacts())

    def test_removes_nothing_when_the_branch_does_not_answer(self):
        (self.cache / "inputs/fixture.jsonl").unlink()
        done = self.prune("--delete")
        self.assertEqual(done.returncode, 1)
        self.assertIn("nothing removed", done.stderr)
        self.assertEqual(set(self.artifacts()), {self.old, self.new})

    def test_removes_nothing_when_recent_branches_do_not_answer(self):
        self.git("checkout", "-qb", "lane")
        (self.root / "lakefile.toml").write_text("")
        self.git("commit", "-qam", "no targets")
        self.git("checkout", "-q", "master")
        self.assertEqual(self.prune("--delete").returncode, 1)
        self.assertEqual(set(self.artifacts()), {self.old, self.new})

    def test_an_old_silent_branch_does_not_stop_it(self):
        self.git("checkout", "-qb", "lane")
        (self.root / "lakefile.toml").write_text("")
        self.git("commit", "-qam", "no targets", GIT_COMMITTER_DATE=f"{int(time.time() - 30 * DAY)} +0000")
        self.git("checkout", "-q", "master")
        self.assertEqual(self.kept("--delete"), {self.new})


if __name__ == "__main__":
    unittest.main()
