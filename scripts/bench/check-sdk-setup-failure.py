#!/usr/bin/env python3
"""Check setup-failure noninterference in an already-built RuntimeControl binary.

The caller supplies a hash-bound prior runtime identity record (binary, sdkId,
loadedFiles). No compilation, SDK selection, baseline or full coverage claim.
Loaded files are sampled at HOLD, not a proof of lifetime loader closure.
Either a static or dynamic compiled fixture may be bound. It must exercise
accepted, rejected and unchecked kernel submissions.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import selectors
import subprocess
import tempfile
import time

from u01_kernel_intervals import WorkerBinding, read_sidecar


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def line(process, expected, deadline):
    # Bounded reads avoid readline hanging on a partial line after readiness.
    data = bytearray()
    with selectors.DefaultSelector() as selector:
        selector.register(process.stdout, selectors.EVENT_READ)
        while not data.endswith(b'\n'):
            remaining = deadline - time.monotonic()
            need(remaining > 0 and selector.select(remaining), 'handshake timeout')
            part = os.read(process.stdout.fileno(), 1)
            need(part, 'worker closed handshake early')
            data.extend(part)
            need(len(data) <= 128, 'oversized handshake')
    need(bytes(data) == expected, 'unexpected kernel-control handshake')


def check_stderr(case, stderr):
    if case in ('off', 'valid'):
        need(stderr == b'', 'unexpected diagnostic on successful setup')
    else:
        # send(MSG_DONTWAIT) can be silent on pipe stderr. Permit only the pinned
        # observer diagnostic, including repeats, never unrelated runtime output.
        expected = b'U01_TELEMETRY_ERROR: native kernel observer invalid\n'
        need(all(row == expected for row in stderr.splitlines(keepends=True)),
             'unrelated or malformed setup-failure diagnostic')


def run(binding, case, directory):
    directory.chmod(0o755 if case == 'public-directory' else 0o700)
    context = 'g' * 64 if case == 'invalid-context' else 'b' * 64
    env = dict(os.environ)
    for key in ('SOLKEY_U01_KERNEL_DIR', 'SOLKEY_U01_KERNEL_CONTEXT_SHA256',
                'SOLKEY_U01_TELEMETRY', 'LD_PRELOAD', 'LD_LIBRARY_PATH'):
        env.pop(key, None)
    if case != 'off':
        env.update(SOLKEY_U01_KERNEL_DIR=str(directory),
                   SOLKEY_U01_KERNEL_CONTEXT_SHA256=context,
                   SOLKEY_U01_TELEMETRY=json.dumps(dict(schemaVersion=1,
                       runId='setup-failure-control', selectionId=case, mode='certified')))
    start = time.monotonic_ns()
    deadline = time.monotonic() + 60
    process = subprocess.Popen([binding['binary']], env=env, stdin=subprocess.PIPE,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0)
    try:
        raw = Path(f'/proc/{process.pid}/stat').read_text()
        ticks = int(raw[raw.rfind(')') + 2:].split()[19])
        line(process, b'READY\n', deadline)
        process.stdin.write(b'go\n')
        line(process, b'PASS HOLD\n', deadline)
        maps = Path(f'/proc/{process.pid}/maps').read_text()
        paths = {row.split(maxsplit=5)[5] for row in maps.splitlines()
                 if len(row.split(maxsplit=5)) == 6 and row.split(maxsplit=5)[5].startswith('/')}
        loaded = {path: digest(path) for path in sorted(paths) if not path.endswith('.kernel-v1')}
        need(loaded == binding['loadedFiles'], 'loaded identity sample differs from bound control')
        remaining = deadline - time.monotonic()
        need(remaining > 0, 'control deadline expired')
        stdout, stderr = process.communicate(b'go\n', timeout=remaining)
        end = time.monotonic_ns()
        need(process.returncode == 0 and stdout == b'', 'kernel-control behavior changed')
        check_stderr(case, stderr)
        files = list(directory.iterdir())
        records = None
        if case == 'valid':
            expected = directory / f'{process.pid}:{ticks}.kernel-v1'
            need(files == [expected], 'missing or unexpected valid sidecar')
            records = read_sidecar(expected.read_bytes(), binding=WorkerBinding(
                process.pid, ticks, 1, binding['sdkId'], context),
                lifetime_start_ns=start, lifetime_exit_ns=end)
            need([(a.requested_check, a.returned_normally, a.declaration_kind) for a in records]
                 == [(True, True, 1), (True, False, 1), (False, True, 1)],
                 'accepted/rejected/unchecked submissions changed')
            verdict = 'valid focused control'
        else:
            need(not files, 'unexpected channel from disabled or rejected setup')
            verdict = 'disabled' if case == 'off' else 'INCOMPLETE: telemetry setup rejected'
        return dict(case=case, exit=process.returncode, pid=process.pid, startTicks=ticks,
                    semanticTranscript='READY\nPASS HOLD\n', telemetryVerdict=verdict,
                    records=None if records is None else [vars(a) for a in records],
                    stderr=stderr.decode(errors='replace'), mapsSha256=hashlib.sha256(maps.encode()).hexdigest())
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
        for stream in (process.stdin, process.stdout, process.stderr):
            stream.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binding', type=Path, required=True)
    parser.add_argument('--binding-sha256', required=True)
    args = parser.parse_args()
    raw = args.binding.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == args.binding_sha256, 'binding identity mismatch')
    binding = json.loads(raw)
    need(platform.system() == 'Linux' and platform.machine() == 'x86_64', 'unsupported control platform')
    need(set(binding) == {'binary', 'sdkId', 'loadedFiles'}, 'invalid binding fields')
    need(re.fullmatch('[0-9a-f]{64}', binding['sdkId']), 'invalid SDK identity')
    need(Path(binding['binary']).is_absolute() and binding['binary'] in binding['loadedFiles'], 'unbound binary')
    for path, expected in binding['loadedFiles'].items():
        need(Path(path).is_absolute() and re.fullmatch('[0-9a-f]{64}', expected), 'invalid loaded-file binding')
        need(digest(path) == expected, 'bound input changed: ' + path)
    results = []
    with tempfile.TemporaryDirectory(prefix='u01-setup-failure-') as temporary:
        for case in ('off', 'valid', 'invalid-context', 'public-directory'):
            directory = Path(temporary) / case
            directory.mkdir(mode=0o700)
            results.append(run(binding, case, directory))
    need(len({(r['exit'], r['semanticTranscript']) for r in results}) == 1, 'noninterference mismatch')
    print(json.dumps(dict(status='FOCUSED_SETUP_CONTROLS_PASS_NOT_SDK_ACCEPTANCE',
        bindingSha256=args.binding_sha256, sdkId=binding['sdkId'],
        selectedRuntime=dict(binary=binding['binary'],
                             sha256=binding['loadedFiles'][binding['binary']]),
        results=results,
        boundary='One bound compiled runtime sampled only; no lifetime, descendant, full ABI, suite or baseline acceptance.'), indent=2))


if __name__ == '__main__':
    main()
