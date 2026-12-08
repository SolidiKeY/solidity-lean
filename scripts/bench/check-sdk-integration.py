#!/usr/bin/env python3
"""Replay prebuilt H7320 integration controls; never SDK/U01 acceptance.

Config is a hash-bound test-runner receipt, not a production producer interface.
Loaded files/RSS are sampled at HOLD only, not lifetime loader closure or peaks.
The 60-second run cap includes a one-second cleanup reserve. Failure kills the
owned process group; escaped descendants and uninterruptible tasks are not
supervised. No SDK or standalone-fixture rebuild is performed; interpreted
controls elaborate their bound Lean sources. No fixture generation or SDK
selection is performed.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import selectors
import signal
import subprocess
import tempfile
import time

from u01_kernel_intervals import WorkerBinding, read_sidecar, FILE_BYTES

ROUTES = ('interpreted', 'dynamic', 'static', 'eval', 'plugin')
SUCCESS = (True, True, 1)
TRIPLE = [SUCCESS, (True, False, 1), (False, True, 1)]
TOTAL = {'interpreted': [SUCCESS]*7+TRIPLE, 'dynamic': TRIPLE,
         'static': TRIPLE, 'eval': [SUCCESS, (True, True, 3), SUCCESS, SUCCESS], 'plugin': [SUCCESS]+TRIPLE}
TIMEOUT_SECONDS = 60


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(file):
    with Path(file).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def unique_pairs(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, 'duplicate JSON key')
        result[key] = value
    return result


def bindings(files):
    need(isinstance(files, dict) and files, 'missing file bindings')
    for name, sha in files.items():
        need(isinstance(name, str) and Path(name).is_absolute() and
             isinstance(sha, str) and re.fullmatch('[0-9a-f]{64}', sha), 'invalid file binding')
        need(Path(name).is_file() and digest(name) == sha, 'bound file changed: '+name)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def sdk_bindings(config):
    records = []
    for key in ('descriptor', 'phaseSeal'):
        record = config[key]
        need(isinstance(record, dict) and set(record) == {'path','sha256'}, 'invalid SDK receipt binding')
        bindings({record['path']:record['sha256']})
        records.append(json.loads(Path(record['path']).read_bytes(), object_pairs_hook=unique_pairs))
    descriptor, seal = records
    need(descriptor.get('kind') == 'u01-hybrid-sdk-source-v1' and type(descriptor.get('schemaVersion')) is int and descriptor['schemaVersion'] == 1, 'unexpected SDK descriptor kind')
    need(seal.get('detail', {}).get('status') == 'HYBRID_BUILT_NOT_ACCEPTED' and
         all(seal['detail'].get(key) is False for key in
             ('abiValidated','measurementAccepted','observerValidated')), 'unexpected SDK seal acceptance state')
    need(hashlib.sha256(canonical(descriptor)).hexdigest() == config['sdkId'], 'SDK descriptor identity mismatch')
    need(seal['sdkId'] == config['sdkId'] and seal['phase'] == 'seal' and
         seal['detail']['sdkId'] == config['sdkId'], 'SDK seal identity mismatch')
    need(hashlib.sha256(canonical(seal['detail']['files'])).hexdigest() ==
         seal['detail']['fileManifestSha256'], 'SDK seal file manifest mismatch')
    return descriptor, seal['detail']['files']


def classify_loaded(config, route):
    descriptor, sealed = sdk_bindings(config)
    system = {v['resolvedPath']:v['sha256'] for v in descriptor['linkInputs']['files'].values()}
    sdk = Path(config['sdkRoot'])
    private = {'control-dynamic','control-static','libPluginControl.so','PluginControl.olean',
               'PluginControl.olean.private','PluginControl.olean.server','PluginControl.ir'}
    for name, value in route['loadedFiles'].items():
        file = Path(name)
        if file.is_relative_to(sdk):
            record = sealed.get(str(file.relative_to(sdk)))
            need(record is not None and record['sha256'] == value, 'loaded SDK file not sealed')
        elif name in system:
            need(system[name] == value, 'loaded system file differs from descriptor')
        else:
            need(file.parent == Path(route['cwd']) and file.name in private and
                 route['boundFiles'].get(name) == value, 'unclassified loaded fixture')


def validate_config(config):
    need(isinstance(config, dict) and set(config) == {'sdkId','sdkRoot','routes','descriptor','phaseSeal'}, 'invalid config fields')
    need(isinstance(config['sdkId'], str) and re.fullmatch('[0-9a-f]{64}', config['sdkId']), 'invalid SDK identity')
    sdk = Path(config['sdkRoot'])
    need(sdk.is_absolute() and sdk.is_dir(), 'invalid SDK root')
    sdk_bindings(config)
    routes = config['routes']
    need(isinstance(routes, list) and [r.get('name') for r in routes if isinstance(r, dict)] == list(ROUTES)
         and len(routes) == len(ROUTES), 'complete ordered integration matrix required')
    for route in routes:
        need(set(route) == {'name','argv','cwd','boundFiles','loadedFiles'}, 'invalid route fields')
        argv = route['argv']
        need(isinstance(argv, list) and argv and all(isinstance(a, str) and a for a in argv), 'invalid argv')
        cwd = Path(route['cwd'])
        need(cwd.is_absolute() and cwd.is_dir(), 'invalid working directory')
        name = route['name']
        fixture = {'interpreted':'RuntimeControl.lean','eval':'EvalControl.lean','plugin':'PluginCaller.lean'}
        if name in fixture:
            expected = [str(sdk/'bin/lean')]
            if name == 'plugin':
                expected += ['--plugin='+str(cwd/'libPluginControl.so')]
            expected += ['--root='+str(cwd), '-j1', '-M8192']
            if name == 'eval':
                expected += ['--tstack=131072']
            else:
                expected += ['--run']
            expected += [str(cwd/fixture[name])]
            required = [expected[0], expected[-1]]
            if name == 'plugin':
                required += [str(cwd/f) for f in ('libPluginControl.so','PluginControl.olean','PluginControl.lean')]
        else:
            expected = [str(cwd/('control-'+name))]
            required = expected
        need(argv == expected, 'argv differs from existing integration control')
        bindings(route['boundFiles'])
        bindings(route['loadedFiles'])
        classify_loaded(config, route)
        need(all(p in route['boundFiles'] for p in required), 'unbound executable/fixture')
        for p in set(route['boundFiles']) & set(route['loadedFiles']):
            need(route['boundFiles'][p] == route['loadedFiles'][p], 'contradictory file binding')
    return config


def line(process, expected, deadline):
    data = bytearray()
    with selectors.DefaultSelector() as selector:
        selector.register(process.stdout, selectors.EVENT_READ)
        while not data.endswith(b'\n'):
            remaining = deadline-time.monotonic()
            need(remaining > 0 and selector.select(remaining), 'handshake timeout')
            part = os.read(process.stdout.fileno(), 1)
            need(part, 'closed handshake')
            data.extend(part)
            need(len(data) <= 128, 'oversized handshake')
    need(data == expected, 'unexpected handshake')


def wait_file(process, directory, name, deadline):
    file = directory/name
    expected = name.encode()
    while True:
        need(time.monotonic() < deadline and process.poll() is None, 'file handshake timeout/exit')
        need(not file.is_symlink(), 'invalid file handshake')
        if file.exists():
            need(file.is_file(), 'invalid file handshake')
            with file.open('rb') as stream:
                observed = stream.read(len(expected)+1)
            need(expected.startswith(observed), 'invalid file handshake')
            if observed == expected:
                return
        time.sleep(0.005)


def check_records(name, records, before, after):
    signatures = lambda rows: [(r.requested_check, r.returned_normally, r.declaration_kind) for r in rows]
    need(signatures(records) == TOTAL[name], 'whole-run kernel outcomes changed')
    inner = [r for r in records if before <= r.start_ns <= r.end_ns <= after]
    need(signatures(inner) == ([SUCCESS] if name == 'eval' else TRIPLE), 'inner kernel outcomes changed')
    return inner


def check_loaded(expected, observed):
    """Diagnose drift without accepting or updating any independent binding."""
    difference = {
        'added': {p:observed[p] for p in sorted(observed.keys()-expected.keys())},
        'removed': {p:expected[p] for p in sorted(expected.keys()-observed.keys())},
        'changed': {p:{'expected':expected[p], 'observed':observed[p]}
                    for p in sorted(expected.keys() & observed.keys()) if expected[p] != observed[p]},
    }
    need(not any(difference.values()), 'HOLD loaded identities changed: '+json.dumps(difference, sort_keys=True))


def run(config, route, enabled, directory, config_sha):
    # Revalidate every supplied input before each worker, including mapped inputs.
    sdk_bindings(config)
    bindings(route['boundFiles'])
    bindings(route['loadedFiles'])
    context = hashlib.sha256((config_sha+':'+route['name']+':'+str(enabled)).encode()).hexdigest()
    env = dict(os.environ)
    for key in ('SOLKEY_U01_KERNEL_DIR','SOLKEY_U01_KERNEL_CONTEXT_SHA256','SOLKEY_U01_TELEMETRY',
                'LD_PRELOAD','LD_LIBRARY_PATH','LEAN_PATH','LEAN_SYSROOT','U01_CONTROL_DIR'):
        env.pop(key, None)
    env.update(LEAN_PATH=route['cwd']+':'+str(Path(config['sdkRoot'])/'lib/lean'),
               LEAN_SYSROOT=config['sdkRoot'], LEAN_NUM_THREADS='1', U01_CONTROL_DIR=str(directory))
    if enabled:
        env.update(SOLKEY_U01_KERNEL_DIR=str(directory), SOLKEY_U01_KERNEL_CONTEXT_SHA256=context,
                   SOLKEY_U01_TELEMETRY=json.dumps(dict(schemaVersion=1,runId='sdk-integration',
                       selectionId=route['name'],mode='certified')))
    start = time.monotonic_ns()
    deadline = time.monotonic()+TIMEOUT_SECONDS
    action = deadline-min(1.0, TIMEOUT_SECONDS/2)
    process = subprocess.Popen(route['argv'], cwd=route['cwd'], env=env, stdin=subprocess.PIPE,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0, start_new_session=True)
    file_barrier = route['name'] == 'eval'
    try:
        raw = Path(f'/proc/{process.pid}/stat').read_text()
        ticks = int(raw[raw.rfind(')')+2:].split()[19])
        if file_barrier:
            wait_file(process, directory, 'ready', action)
        else:
            line(process, b'READY\n', action)
        before = time.monotonic_ns()
        if file_barrier:
            (directory/'go').write_bytes(b'go\n')
            wait_file(process, directory, 'hold', action)
        else:
            process.stdin.write(b'go\n')
            line(process, b'PASS HOLD\n', action)
        after = time.monotonic_ns()
        need(process.poll() is None, 'worker exited before HOLD sample')
        maps = Path(f'/proc/{process.pid}/maps').read_text()
        paths = {r.split(maxsplit=5)[5] for r in maps.splitlines()
                 if len(r.split(maxsplit=5)) == 6 and r.split(maxsplit=5)[5].startswith('/')}
        sidecar = directory/f'{process.pid}:{ticks}.kernel-v1'
        loaded = {p:digest(p) for p in sorted(paths) if p != str(sidecar)}
        check_loaded(route['loadedFiles'], loaded)
        smaps = Path(f'/proc/{process.pid}/smaps').read_text()
        resident, active = 0, False
        for row in smaps.splitlines():
            if row and row[0] in '0123456789abcdef' and '-' in row.split()[0]:
                active = row.endswith(str(sidecar))
            elif active and row.startswith('Rss:'):
                resident += int(row.split()[1])*1024
        need(time.monotonic() < action, 'control deadline expired')
        if file_barrier:
            (directory/'exit').write_bytes(b'exit\n')
        stdout, stderr = process.communicate(None if file_barrier else b'go\n', timeout=action-time.monotonic())
    except BaseException as error:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        for stream in (process.stdin, process.stdout, process.stderr):
            stream.close()
        try:
            process.wait(timeout=max(0, deadline-time.monotonic()))
        except subprocess.TimeoutExpired:
            error.add_note('control did not reap within original deadline')
        raise
    end = time.monotonic_ns()
    need(process.returncode == 0 and stdout == b'' and stderr == b'', 'control output/exit changed')
    files = set(directory.iterdir())
    expected = {directory/n for n in ('ready','go','hold','exit')} if file_barrier else set()
    need(files == expected | ({sidecar} if enabled else set()), 'unexpected/missing control files')
    records, inner = [], []
    if enabled:
        need(not sidecar.is_symlink() and sidecar.is_file() and resident >= FILE_BYTES, 'sidecar/residency missing')
        records = read_sidecar(sidecar.read_bytes(), binding=WorkerBinding(process.pid,ticks,
            {'x86_64':1,'aarch64':2}[platform.machine()],config['sdkId'],context),
            lifetime_start_ns=start,lifetime_exit_ns=end)
        inner = check_records(route['name'], records, before, after)
    bindings(route['boundFiles'])
    bindings(route['loadedFiles'])
    return dict(route=route['name'],enabled=enabled,argv=route['argv'],pid=process.pid,startTicks=ticks,
        sdkId=config['sdkId'],contextSha256=context,exit=process.returncode,
        stdout='' if file_barrier else 'READY\nPASS HOLD\n',stderr='',
        lifetimeStartNs=start,lifetimeExitNs=end,beforeGoNs=before,afterHoldNs=after,loadedFiles=loaded,maps=maps,
        sidecarRssAtHoldBytes=resident,sidecarSha256=digest(sidecar) if enabled else None,
        records=[vars(r) for r in records],innerRecords=[vars(r) for r in inner])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--config', type=Path, required=True)
    parser.add_argument('--config-sha256', required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    need(re.fullmatch('[0-9a-f]{64}', args.config_sha256) and digest(args.config) == args.config_sha256,
         'config digest differs from independent binding')
    config = validate_config(json.loads(args.config.read_bytes(), object_pairs_hook=unique_pairs))
    # Exclusive publication never overwrites prior evidence or selected inputs.
    with args.out.open('x') as output:
        report = dict(kind='sdk-integration-controls',accepted=False,status='incomplete',
            configSha256=args.config_sha256,boundary='prebuilt controls; HOLD maps only; not full SDK/U01 acceptance',results=[])
        try:
            with tempfile.TemporaryDirectory(prefix='u01-integration-') as scratch:
                for route in config['routes']:
                    pair = []
                    for enabled in (False, True):
                        directory = Path(scratch)/(route['name']+('-on' if enabled else '-off'))
                        directory.mkdir(mode=0o700)
                        row = run(config,route,enabled,directory,args.config_sha256)
                        report['results'].append(row)
                        pair.append((row['exit'],row['stdout'],row['stderr']))
                    need(pair[0] == pair[1], 'off/on behavior changed')
            report['status'] = 'pass'
        except BaseException as error:
            report['error'] = str(error)
            raise
        finally:
            json.dump(report,output,indent=2)
            output.write('\n')


if __name__ == '__main__':
    main()
