"""Numerical boundary and failure controls; these do not run the U01 suite."""
import json
from pathlib import Path
import unittest
from u01_budgets import function_violations, fast_percentile_violations, repetition_maximum, WALL_CAP, RSS_CAP


class BudgetTests(unittest.TestCase):
    def test_approved_absolute_caps(self):
        proposal = json.loads((Path(__file__).resolve().parents[2] / "docs/benchmarks/u01-proposal.json").read_text())
        for mode, cap in WALL_CAP.items():
            self.assertEqual(cap, proposal["proposedBudgets"][mode]["eachFunctionWallMax"])
            self.assertEqual(RSS_CAP, proposal["proposedBudgets"][mode]["eachFunctionTreeRssMax"])
            self.assertEqual(function_violations(mode, [int(cap)] * 3, [int(RSS_CAP)] * 3), [])
            self.assertEqual(function_violations(mode, [0, int(cap) + 1, 0], [1, 1, int(RSS_CAP) + 1]), ["wallMs", "treeRssKiB"])

    def test_relative_equality_and_maxima(self):
        baseline = ([1, 1000, 10], [100, 100000, 10])
        self.assertEqual(function_violations("certified", [1, 1300, 1], [1, 126384, 1], baseline=baseline), [])
        self.assertEqual(function_violations("certified", [1300.01] * 3, [126384.01] * 3, baseline=baseline), ["wallMs", "treeRssKiB"])
        # Decimal arithmetic keeps exact decimal equality at the approved boundary.
        self.assertEqual(function_violations("fast", [100.12] * 3, [16384.11] * 3, baseline=([0.1] * 3, [0.1] * 3)), [])

    def test_absolute_cap_still_binds_regression(self):
        self.assertEqual(function_violations("fast", [10001] * 3, [4194305] * 3,
                         baseline=([10000] * 3, [4194304] * 3)), ["wallMs", "treeRssKiB"])

    def test_nearest_rank_full_denominator(self):
        # n=20: p50 is element 10, p95 is element 19; no interpolation.
        rows = [[0, 1000, 0]] * 10 + [[0, 10000, 0]] * 9 + [[0, 20000, 0]]
        self.assertEqual(fast_percentile_violations(rows, selected_count=20), [])
        rows[9] = [1001] * 3
        rows[18] = [10001] * 3
        self.assertEqual(fast_percentile_violations(rows, selected_count=20), ["fastP50WallMs", "fastP95WallMs"])
        self.assertEqual(fast_percentile_violations([[10001] * 3], selected_count=1), ["fastP50WallMs", "fastP95WallMs"])

    def test_missing_invalid_or_extra_data_fails(self):
        for value in (None, True, "1", -1, float("nan"), float("inf"), -float("inf")):
            with self.subTest(value=value), self.assertRaises(ValueError):
                function_violations("fast", [1, value, 1], [1] * 3)
            with self.subTest(rss=value), self.assertRaises(ValueError):
                function_violations("fast", [1] * 3, [1, value, 1])
            with self.subTest(baseline=value), self.assertRaises(ValueError):
                function_violations("fast", [1] * 3, [1] * 3, baseline=([value] * 3, [1] * 3))
        for values in (None, [], [1], [1, 1], [1] * 4):
            with self.subTest(values=values), self.assertRaises(ValueError):
                repetition_maximum(values)
        for count in (0, -1, True, 1.0, 2):
            with self.subTest(count=count), self.assertRaises(ValueError):
                fast_percentile_violations([[1] * 3], selected_count=count)
        with self.assertRaises(ValueError):
            fast_percentile_violations([[1] * 3, [1] * 3], selected_count=1)
        with self.assertRaises(ValueError):
            fast_percentile_violations([[1, None, 1]], selected_count=1)
        with self.assertRaises(ValueError):
            function_violations("direct", [1] * 3, [1] * 3)
        with self.assertRaises(ValueError):
            function_violations("fast", [1] * 3, [1] * 3, baseline=())


if __name__ == "__main__":
    unittest.main()
