"""Replay the frozen v1 completeness regression against its pinned source tree."""

import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import test_census as frozen


class HistoricalCensusTests(unittest.TestCase):
    def test_frozen_real_map_completeness(self):
        repo = frozen.ROOT
        base = frozen.census.BASE
        git_dir = subprocess.check_output(
            ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
            cwd=repo, text=True,
        ).strip()
        with tempfile.TemporaryDirectory(prefix="label-census-v2-") as directory:
            source = Path(directory)
            # Materialize only the source areas and map read by the frozen census.
            # The original frozen_bytes guard independently compares each read
            # against the pinned Git object, including the module map itself.
            archive = subprocess.check_output(
                ["git", "archive", base, "--", "Solidity", "Bridge/SolidityBridge",
                 frozen.census.MAP], cwd=repo,
            )
            archive_path = source / "source.tar"
            archive_path.write_bytes(archive)
            with tarfile.open(archive_path) as snapshot:
                snapshot.extractall(source, filter="data")
            with patch.dict(os.environ, {"GIT_DIR": git_dir, "GIT_WORK_TREE": directory}):
                with patch.object(frozen, "ROOT", source):
                    frozen.CensusTests(
                        "test_frozen_real_map_completeness"
                    ).test_frozen_real_map_completeness()


if __name__ == "__main__":
    unittest.main()
