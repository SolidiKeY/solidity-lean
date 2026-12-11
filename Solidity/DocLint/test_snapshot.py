import contextlib
import importlib.util
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

spec = importlib.util.spec_from_file_location("doclint_snapshot", Path(__file__).with_name("snapshot.py"))
snapshot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(snapshot)


class SnapshotTests(unittest.TestCase):
    def test_rows_preserve_measurements_and_policy_parts(self):
        policy = {
            "calibration": {"A": {"metrics": {"docs_lines": {"ratio": "2/3", "margin": "5/7"}}}},
            "activation": {"residuals": {"A": {"docs_lines": "11/13"}}},
        }
        checker = Mock()
        checker.read_baseline.return_value = {"_candidate": policy}
        checker.candidate_report.return_value = {"rows": [
            {"area": "A", "metric": "docs_lines", "numerator": 17, "denominator": 19, "residual": "11/13", "enforced": True},
            {"area": "new/G1😀", "metric": "comment_lines", "numerator": 1, "denominator": 2, "residual": "0", "enforced": False},
        ]}
        with patch.object(snapshot, "load_checker", return_value=checker):
            output = snapshot.render()
        self.assertIn('⟨"A", "docs_lines", 17, 19, 2, 3, 5, 7, 11, 13, true⟩', output)
        self.assertIn('⟨"new/G1😀", "comment_lines", 1, 2, 0, 1, 0, 1, 0, 1, false⟩', output)
        checker.validate_history.assert_called_once()
        checker.validate_active.assert_called_once()

    def test_lean_string_controls_and_literal_backslash(self):
        self.assertEqual(snapshot.lean_string("a\bb\fc"), r'"a\u0008b\u000cc"')
        self.assertEqual(snapshot.lean_string(r"a\b"), r'"a\\b"')
        self.assertEqual(snapshot.lean_string("G1"), '"G1"')

    def test_write_rechecks_until_stable(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp) / "Corpus.lean"
            with patch.object(snapshot, "DEST", dest), patch.object(snapshot, "MANIFEST", dest.with_suffix(".sha256")), patch.object(snapshot, "render", side_effect=["first\n", "stable\n", "stable\n"]) as render, patch.object(sys, "argv", ["snapshot.py", "--write"]):
                with contextlib.redirect_stdout(io.StringIO()):
                    snapshot.main()
                self.assertEqual(dest.read_text(encoding="utf-8"), "stable\n")
                self.assertEqual(render.call_count, 3)

    def test_write_boundary_and_nonconvergence_restore(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp) / "Corpus.lean"
            dest.write_text("original\n", encoding="utf-8")
            with patch.object(snapshot, "DEST", dest), patch.object(snapshot, "MANIFEST", dest.with_suffix(".sha256")), patch.object(sys, "argv", ["snapshot.py", "--write"]):
                with patch.object(snapshot, "render", side_effect=["a", "b", "c", "d", "d"]):
                    with contextlib.redirect_stdout(io.StringIO()):
                        snapshot.main()
                    self.assertEqual(dest.read_text(encoding="utf-8"), "d")
                with patch.object(snapshot, "render", side_effect=["a", "b", "c", "d", "e"]):
                    with self.assertRaises(SystemExit):
                        snapshot.main()
                    self.assertEqual(dest.read_text(encoding="utf-8"), "d")

    def test_check_detects_stale_and_missing_snapshot(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp) / "Corpus.lean"
            with patch.object(snapshot, "DEST", dest), patch.object(snapshot, "MANIFEST", dest.with_suffix(".sha256")), patch.object(snapshot, "render", return_value="current\n"), patch.object(sys, "argv", ["snapshot.py"]):
                with self.assertRaises(SystemExit):
                    snapshot.main()
                dest.write_text("stale\n", encoding="utf-8")
                with self.assertRaises(SystemExit):
                    snapshot.main()
                dest.write_text("current\n", encoding="utf-8")
                with self.assertRaises(SystemExit):
                    snapshot.main()
                snapshot.write_manifest("current\n")
                with contextlib.redirect_stdout(io.StringIO()):
                    snapshot.main()


if __name__ == "__main__":
    unittest.main()
