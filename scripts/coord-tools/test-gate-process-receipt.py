#!/usr/bin/env python3
"""Synthetic fixtures only: no retained candidate or real OOM workload."""
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location('receipt', HERE / 'gate-process-receipt.py')
receipt = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(receipt)


def stat(pid=100, parent=1, start=123):
    fields = ['S', str(parent)] + ['0'] * 17 + [str(start)] + ['0'] * 3
    return f'{pid} (synthetic (comm)) ' + ' '.join(fields)


class Fields(unittest.TestCase):
    def test_stat_identity(self):
        self.assertEqual(receipt.stat_identity(stat()), dict(pid=100, ppid=1, start_ticks=123, state='S'))

    def test_attribution_is_conservative(self):
        self.assertEqual(receipt.lean_source(['/bin/lean', 'Synthetic/Example.lean']), 'Synthetic/Example.lean')
        for args in (['lake', 'build', 'Synthetic.Example'], ['lean', '-o', 'Output.lean'],
                     ['lean', '--run', 'Synthetic.lean'], ['echo', 'Synthetic.lean'], ['lean']):
            self.assertIsNone(receipt.lean_source(args))

    def test_missing_fields_are_unknown(self):
        with tempfile.TemporaryDirectory() as tmp:
            proc = Path(tmp); (proc / '100').mkdir()
            (proc / '100/stat').write_text(stat())
            result = receipt.observe(proc, receipt.stat_identity(stat()))
            self.assertIsNone(result['rss_bytes'])
            self.assertIsNone(result['argv'])
            self.assertTrue(result['errors'])
            self.assertIsNone(result['exit_code'])
            self.assertIsNone(result['signal'])

    def test_identity_change_discards_fields(self):
        with tempfile.TemporaryDirectory() as tmp:
            proc = Path(tmp); (proc / '100').mkdir()
            (proc / '100/stat').write_text(stat(start=456))
            (proc / '100/cmdline').write_bytes(b'lean\0Synthetic.lean\0')
            result = receipt.observe(proc, receipt.stat_identity(stat()))
            self.assertIsNone(result['argv'])
            self.assertIsNone(result['rss_bytes'])
            self.assertIn('fields discarded', result['errors'][-1])

    def test_pid_reuse_not_retained(self):
        root = receipt.stat_identity(stat())
        reused = receipt.stat_identity(stat(200, 999, 999))
        child = receipt.stat_identity(stat(300, 100, 800))
        selected = receipt.descendants({100: root, 200: reused, 300: child}, (100, 123), {(200, 456)}, set())
        self.assertEqual(set(selected), {100, 300})

    def test_reparented_identity_retained(self):
        root = receipt.stat_identity(stat())
        child = receipt.stat_identity(stat(200, 1, 456))
        selected = receipt.descendants({100: root, 200: child}, (100, 123), {(200, 456)}, set())
        self.assertIn(200, selected)

    def test_reparenting_cannot_mix_parent_fields(self):
        initial = receipt.stat_identity(stat())
        observed = dict(receipt.stat_identity(stat(parent=2)), errors=[])
        with tempfile.TemporaryDirectory() as tmp:
            self.assertIsNone(receipt.parent_identity(Path(tmp), initial, observed, {}))
        self.assertIn('parent changed', observed['errors'][0])

    def test_root_pid_reuse_at_start_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp); (path / '100').mkdir()
            (path / '100/stat').write_text(stat(start=456))
            (path / 'HEAD').write_text('synthetic-head')
            receipt.run(100, path, stat(), proc=path, cgroup_root=path)
            rows = [json.loads(line) for line in (path / 'process-receipt.jsonl').read_text().splitlines()]
            self.assertIsNone(rows[0]['gate_identity'])
            self.assertEqual(rows[-1]['reason'], 'gate identity unavailable')

    def test_missing_memory(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = receipt.memory(Path(tmp), Path(tmp), None)
            self.assertIsNone(result['meminfo'])
            self.assertIsNone(result['cgroup_v2'])
            self.assertTrue(result['errors'])

    def test_cgroup_traversal_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = receipt.memory(Path(tmp), Path(tmp), '0::/../../outside')
            self.assertIsNone(result['cgroup_v2'])
            self.assertIn('cgroup namespace path unavailable', result['errors'])

    def test_observer_never_signals(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(os, 'kill', side_effect=AssertionError('signal')):
            path = Path(tmp); (path / 'HEAD').write_text('synthetic-head\n')
            receipt.run(123, path, proc=path, cgroup_root=path)
            rows = [json.loads(line) for line in (path / 'process-receipt.jsonl').read_text().splitlines()]
            self.assertEqual(rows[-1]['reason'], 'gate identity unavailable')


@unittest.skipUnless(Path('/proc/self/stat').exists(), 'Linux procfs required')
class GateSubprocess(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        scripts = self.root / 'scripts/coord-tools'; scripts.mkdir(parents=True)
        for name in ('gate.sh', 'gate-process-receipt.py'):
            (scripts / name).write_bytes((HERE / name).read_bytes())
        subprocess.run(['git', 'init', '-q', str(self.root)], check=True)
        subprocess.run(['git', '-C', str(self.root), '-c', 'user.name=Synthetic', '-c', 'user.email=synthetic@example.invalid', 'commit', '--allow-empty', '-qm', 'fixture'], check=True)
        self.bin = self.root / 'bin'; self.bin.mkdir()
        self.logs = self.root / 'logs'
        self.env = dict(os.environ, PATH=str(self.bin) + os.pathsep + os.environ['PATH'], GATE_LOGS=str(self.logs))
        for name in ('GATE_HEARTBEATS', 'GATE_DECL_INDEX', 'GATE_TASK_SCOPE', 'GATE_TASK_GOAL'):
            self.env.pop(name, None)

    def lake(self, body):
        path = self.bin / 'lake'
        path.write_text('#!/usr/bin/env python3\n' + body)
        path.chmod(0o755)

    def gate(self):
        return subprocess.Popen(['bash', 'scripts/coord-tools/gate.sh', 'per-file', 'Synthetic.lean'],
                                cwd=self.root, env=self.env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                start_new_session=True)

    def rows(self):
        path = self.logs / 'process-receipt.jsonl'
        deadline = time.monotonic() + 5
        while time.monotonic() < deadline:
            if path.exists():
                rows = [json.loads(line) for line in path.read_text().splitlines()]
                if rows and rows[-1]['kind'] == 'observer-end':
                    return rows
            time.sleep(.02)
        self.fail('observer did not finish')

    def test_success_and_children(self):
        self.lake('import subprocess,time\nchild=subprocess.Popen(["sleep","0.8"])\nprint("synthetic stdout",flush=True)\nchild.wait()\ntime.sleep(.1)\n')
        process = self.gate(); out, err = process.communicate(timeout=10)
        self.assertEqual(process.returncode, 0)
        self.assertEqual(err, b'')
        self.assertIn(b'PASS lean:Synthetic.lean', out)
        self.assertEqual((self.logs / '1.log').read_text(), 'synthetic stdout\n')
        rows = self.rows()
        expected_head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=self.root, text=True).strip()
        self.assertEqual(rows[0]['candidate_head'].strip(), expected_head)
        processes = [r for r in rows if r['kind'] == 'process']
        self.assertTrue(any(r.get('argv') == ['sleep', '0.8'] for r in processes))
        self.assertTrue(all('parent_identity' in r for r in processes))
        self.assertTrue(any(r['kind'] == 'stage' and r['shell_status'] == '0' for r in rows))
        self.assertTrue(any('between samples' in v for v in rows[0]['limitations']))

    def test_observed_lean_operand(self):
        (self.bin / 'lean').symlink_to(sys.executable)
        (self.root / 'Synthetic.lean').write_text('import time; time.sleep(.8)')
        self.lake('import subprocess\nsubprocess.run(["lean","Synthetic.lean"],check=True)\n')
        process = self.gate(); process.communicate(timeout=10)
        self.assertEqual(process.returncode, 0)
        self.assertTrue(any(r.get('lean_source') == 'Synthetic.lean' for r in self.rows()))

    def test_child_spans_stages_without_origin_relabel(self):
        self.lake('import subprocess,sys,time\nif sys.argv[2]=="First.lean":\n subprocess.Popen(["sleep","1.2"],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)\n time.sleep(.55)\nelse: time.sleep(1)\n')
        process = subprocess.Popen(['bash', 'scripts/coord-tools/gate.sh', 'per-file', 'First.lean', 'Second.lean'],
                                   cwd=self.root, env=self.env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        process.communicate(timeout=10)
        self.assertEqual(process.returncode, 0)
        rows = self.rows()
        survivors = [r for r in rows if r.get('argv') == ['sleep', '1.2'] and r.get('sampled_stage') and r['sampled_stage']['index'] == '2']
        self.assertTrue(survivors)
        self.assertTrue(all(r['first_observed_stage']['index'] == '1' for r in survivors))

    def test_failed_command_status_and_routes(self):
        self.lake('import sys,time\nprint("synthetic error",file=sys.stderr)\ntime.sleep(.4)\nsys.exit(7)\n')
        process = self.gate(); out, err = process.communicate(timeout=10)
        self.assertEqual(process.returncode, 1)
        self.assertEqual(err, b'')
        self.assertIn(b'FAIL lean:Synthetic.lean', out)
        self.assertEqual((self.logs / '1.log').read_text(), 'synthetic error\n')
        self.assertTrue(any(r['kind'] == 'stage' and r['shell_status'] == '7' for r in self.rows()))

    def test_existing_sigbus_retry_once(self):
        self.lake('from pathlib import Path\nimport sys\np=Path("attempt")\nn=int(p.read_text())+1 if p.exists() else 1\np.write_text(str(n))\nprint("Lean exited with code 135" if n==1 else "retry success")\nsys.exit(1 if n==1 else 0)\n')
        process = self.gate(); process.communicate(timeout=10)
        self.assertEqual(process.returncode, 0)
        self.assertEqual((self.root / 'attempt').read_text(), '2')
        self.assertEqual((self.logs / '1.log.first').read_text(), 'Lean exited with code 135\n')
        rows = self.rows()
        self.assertTrue(any(r['kind'] == 'stage' and r['sampled_stage']['attempt'] == '2' and r['shell_status'] == '0' for r in rows))

    def test_unreaped_interrupted_gate_stops_observer(self):
        self.lake('import time\ntime.sleep(3)\n')
        process = self.gate()
        try:
            path = self.logs / 'process-receipt.jsonl'
            deadline = time.monotonic() + 3
            while time.monotonic() < deadline:
                if path.exists() and '"kind": "process"' in path.read_text():
                    break
                time.sleep(.02)
            else:
                self.fail('no incremental process evidence')
            children = Path(f'/proc/{process.pid}/task/{process.pid}/children').read_text().split()
            observers = []
            for child in children:
                try:
                    if b'scripts/coord-tools/gate-process-receipt.py' in Path(f'/proc/{child}/cmdline').read_bytes().split(b'\0'):
                        observers.append(receipt.stat_identity(Path(f'/proc/{child}/stat').read_text()))
                except FileNotFoundError:
                    pass
            self.assertEqual(len(observers), 1)
            observer = observers[0]
            before = path.read_text()
            process.send_signal(signal.SIGTERM)
            # Do not poll/wait/communicate: all can reap Popen's gate child.
            deadline = time.monotonic() + 2
            state = None
            while time.monotonic() < deadline:
                state = receipt.stat_identity(Path(f'/proc/{process.pid}/stat').read_text())
                if state['state'] == 'Z':
                    break
                time.sleep(.02)
            self.assertEqual(state['state'], 'Z')
            rows = self.rows()
            self.assertEqual(rows[-1]['reason'], 'gate exited but remains unreaped')
            self.assertEqual(rows[-1]['gate_state'], 'Z')
            self.assertIsNone(rows[-1]['gate_exit_status'])
            self.assertTrue(path.read_text().startswith(before))
            self.assertEqual(receipt.stat_identity(Path(f'/proc/{process.pid}/stat').read_text())['state'], 'Z')
            deadline = time.monotonic() + 2
            while time.monotonic() < deadline:
                try:
                    observed = receipt.stat_identity(Path(f"/proc/{observer['pid']}/stat").read_text())
                except FileNotFoundError:
                    break
                if receipt.key(observed) != receipt.key(observer) or observed['state'] in ('Z', 'X'):
                    break
                time.sleep(.02)
            else:
                self.fail('observer remains alive after gate became zombie')
            size = path.stat().st_size
            time.sleep(receipt.INTERVAL * 2)
            self.assertEqual(path.stat().st_size, size)
            self.assertIsNone(process.returncode)
        finally:
            # Reap only after observer completion assertions, even on failure.
            try:
                os.killpg(process.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            process.communicate(timeout=5)

    def test_interruption_preserves_incremental_evidence(self):
        self.lake('import time\ntime.sleep(1.5)\n')
        process = self.gate()
        try:
            path = self.logs / 'process-receipt.jsonl'
            deadline = time.monotonic() + 3
            while time.monotonic() < deadline:
                if path.exists() and '"kind": "process"' in path.read_text():
                    break
                time.sleep(.02)
            else:
                self.fail('no incremental process evidence')
            before = path.read_text()
            process.send_signal(signal.SIGTERM)
            process.communicate(timeout=5)
            self.assertEqual(process.returncode, -signal.SIGTERM)
            rows = self.rows()
            self.assertTrue(path.read_text().startswith(before))
            self.assertEqual(rows[-1]['reason'], 'gate disappeared or PID identity changed')
            self.assertIsNone(rows[-1]['gate_exit_status'])
        finally:
            # Only this test's newly-created process group, never observer cleanup.
            try:
                os.killpg(process.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            process.wait(timeout=5)


if __name__ == '__main__':
    unittest.main()
