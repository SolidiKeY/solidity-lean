"""Timeout/framing controls, not Lean or whole-suite acceptance tests."""
import importlib.util
import itertools
import time
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location('native_controls',
    Path(__file__).with_name('check-native-telemetry.py'))
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class ControlDeadline(unittest.TestCase):
    def run_control(self, body, *, residency=False):
        processes = []
        original = subprocess.Popen
        def spawn(*args, **kwargs):
            child = original(*args, **kwargs)
            processes.append(child)
            return child
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            binary = root / 'control'
            binary.write_text('#!' + sys.executable + '\nimport os,sys,time\n' + body)
            binary.chmod(0o700)
            with patch.object(checker.subprocess, 'Popen', side_effect=spawn):
                try:
                    return checker.run(binary, 'off', root, 'a'*64,
                                       configured=False, residency=residency)
                finally:
                    self.assertTrue(processes)
                    self.assertIsNotNone(processes[0].poll(), 'control must be reaped')
                    marker = root / 'descendant.pid'
                    if marker.exists():
                        pid = int(marker.read_text())
                        until = time.monotonic() + 1
                        while Path(f'/proc/{pid}/stat').exists():
                            state = Path(f'/proc/{pid}/stat').read_text().split(')')[-1].split()[0]
                            if state == 'Z':
                                break
                            self.assertLess(time.monotonic(), until, 'descendant remains alive')
                            time.sleep(0.01)

    def test_silent_and_partial_boot_timeout_and_reap(self):
        for prefix in ('', 'sys.stdout.write("BOOT ");sys.stdout.flush()\n'):
            with self.subTest(prefix=prefix), patch.object(checker, 'CONTROL_TIMEOUT_SECONDS', 0.3):
                with self.assertRaisesRegex(AssertionError, 'handshake timeout'):
                    self.run_control(prefix+'time.sleep(30)\n')

    def test_partial_residency_handshake_times_out_and_reaps(self):
        body = 'print(f"BOOT {os.getpid()}",flush=True)\nsys.stdin.readline()\n'
        body += 'sys.stdout.write("REA");sys.stdout.flush()\ntime.sleep(30)\n'
        with patch.object(checker, 'CONTROL_TIMEOUT_SECONDS', 0.5):
            with self.assertRaisesRegex(AssertionError, 'handshake timeout'):
                self.run_control(body, residency=True)

    def test_closed_and_oversized_handshake_fail(self):
        for body, message in [('pass\n', 'closed handshake'),
                              ('print("x"*129,flush=True)\ntime.sleep(30)\n', 'oversized handshake')]:
            with self.subTest(message=message), self.assertRaisesRegex(AssertionError, message):
                self.run_control(body)

    def test_descendant_held_pipes_do_not_hang_cleanup(self):
        body = 'import subprocess\nfrom pathlib import Path\n'
        body += 'child=subprocess.Popen([sys.executable,"-c","import time;time.sleep(30)"])\n'
        body += 'Path(__file__).with_name("descendant.pid").write_text(str(child.pid))\n'
        body += 'sys.stdout.write("BOOT ");sys.stdout.flush()\ntime.sleep(30)\n'
        with patch.object(checker, 'CONTROL_TIMEOUT_SECONDS', 0.6):
            with self.assertRaisesRegex(AssertionError, 'handshake timeout'):
                self.run_control(body)

    def test_output_is_preserved_and_completion_uses_remaining_deadline(self):
        body = 'print(f"BOOT {os.getpid()}",flush=True)\nsys.stdin.readline()\nprint("PASS off",flush=True)\n'
        original = subprocess.Popen.communicate
        timeouts = []
        def communicate(process, *args, **kwargs):
            timeouts.append(kwargs.get('timeout'))
            return original(process, *args, **kwargs)
        with patch.object(checker.time, 'monotonic', side_effect=itertools.chain([100], itertools.repeat(119))), \
             patch.object(subprocess.Popen, 'communicate', communicate):
            result = self.run_control(body)
        self.assertEqual(result[3], 'PASS off\n')
        self.assertEqual(timeouts, [100], 'completion must retain elapsed time and cleanup reserve')


if __name__ == '__main__':
    unittest.main()
