"""Reject unrelated diagnostics instead of claiming setup noninterference."""
import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location('setup_failure',
    Path(__file__).with_name('check-sdk-setup-failure.py'))
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class DiagnosticBoundary(unittest.TestCase):
    def test_successful_controls_require_silence(self):
        for case in ('off', 'valid'):
            checker.check_stderr(case, b'')
            for diagnostic in (b'runtime error\n',
                               b'U01_TELEMETRY_ERROR: native kernel observer invalid\n'):
                with self.subTest(case=case, diagnostic=diagnostic), self.assertRaises(ValueError):
                    checker.check_stderr(case, diagnostic)

    def test_failed_setup_allows_only_pinned_complete_lines(self):
        message = b'U01_TELEMETRY_ERROR: native kernel observer invalid\n'
        for case in ('invalid-context', 'public-directory'):
            for allowed in (b'', message, message * 2):
                checker.check_stderr(case, allowed)
            for bad in (b'runtime error\n', message + b'other\n', message[:-1],
                        b'prefix' + message, message + b'\n'):
                with self.subTest(case=case, diagnostic=bad), self.assertRaises(ValueError):
                    checker.check_stderr(case, bad)


if __name__ == '__main__':
    unittest.main()
