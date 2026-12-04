#!/usr/bin/env python3
"""Passive Linux gate observer. Private JSONL, never a command runner.

Polling cannot enumerate between-sample processes or recover their exit causes.
No process is signalled. All proc values are observations, not atomic snapshots.
"""
import argparse
import datetime
import json
import os
import resource
from pathlib import Path
import time

INTERVAL = 0.25
MAX_PROCESSES = 8192
MAX_FIELD = 262144


def read_field(path, errors):
    try:
        with path.open('rb') as stream:
            data = stream.read(MAX_FIELD + 1)
        if len(data) > MAX_FIELD:
            errors.append(str(path) + ': truncated')
        return data[:MAX_FIELD].decode('utf-8', 'replace')
    except OSError as exc:
        errors.append(str(path) + ': ' + str(exc))
        return None


def stat_identity(text):
    """stat's comm may contain spaces and parentheses."""
    fields = text[text.rfind(')') + 2:].split()
    return dict(pid=int(text.split(' ', 1)[0]), ppid=int(fields[1]),
                start_ticks=int(fields[19]), state=fields[0])


def identity(proc, pid, errors):
    raw = read_field(proc / str(pid) / 'stat', errors)
    if raw is None:
        return None
    try:
        return stat_identity(raw)
    except (ValueError, IndexError):
        errors.append(f'{pid}: malformed stat')
        return None


def key(info):
    return info['pid'], info['start_ticks']


def lean_source(argv):
    # Deliberately conservative: only Lean's first operand. Never Lake targets,
    # output filenames or a command printed by another process.
    if len(argv) > 1 and Path(argv[0]).name == 'lean' and argv[1].endswith('.lean') and not argv[1].startswith('-'):
        return argv[1]
    return None


def observe(proc, info):
    errors = []
    directory = proc / str(info['pid'])
    argv = read_field(directory / 'cmdline', errors)
    argv_truncated = any('cmdline: truncated' in error for error in errors)
    argv = argv.rstrip('\0').split('\0') if argv else None
    if argv is None:
        errors.append('argv unavailable or empty')
    status = read_field(directory / 'status', errors)
    rss = None
    if status:
        for line in status.splitlines():
            if line.startswith('VmRSS:'):
                try:
                    rss = int(line.split()[1]) * 1024
                except (ValueError, IndexError):
                    errors.append('VmRSS: malformed')
    if rss is None:
        errors.append('RSS unavailable; unknown, not zero')
    cgroup = read_field(directory / 'cgroup', errors)
    cwd = None
    try:
        cwd = os.readlink(directory / 'cwd')
    except OSError as exc:
        errors.append('cwd: ' + str(exc))
    after = identity(proc, info['pid'], errors)
    if after is None or key(after) != key(info):
        return dict(**info, argv=None, rss_bytes=None, errors=errors + ['identity changed during observation; fields discarded'])
    return dict(**after, argv=argv, lean_source=None if argv_truncated else lean_source(argv or []), cwd=cwd,
                rss_bytes=rss, cgroup=cgroup, errors=errors,
                exit_code=None, signal=None, termination_cause='unknown')


def parent_identity(proc, initial, observed, snapshot):
    if initial['ppid'] != observed['ppid']:
        observed['errors'].append('parent changed during observation; parent identity unknown')
        return None
    parent = snapshot.get(observed['ppid'])
    current = identity(proc, observed['ppid'], observed['errors'])
    if parent and current and key(parent) == key(current):
        return key(parent)
    observed['errors'].append('parent identity unavailable or changed since snapshot')
    return None


def descendants(snapshot, root, previous, excluded):
    selected = {root}
    # Retain previously observed identities after reparenting, never reused PIDs.
    selected.update(key(v) for v in snapshot.values() if key(v) in previous)
    for _ in range(len(snapshot) + 1):
        added = {key(v) for v in snapshot.values()
                 if v['pid'] not in excluded and v['ppid'] in snapshot
                 and key(snapshot[v['ppid']]) in selected}
        if added <= selected:
            break
        selected.update(added)
    return {pid: v for pid, v in snapshot.items() if key(v) in selected and pid not in excluded}


def memory(proc, cgroup_root, cgroup):
    errors = []
    result = {'meminfo': read_field(proc / 'meminfo', errors), 'cgroup_v2': None}
    # Resolve only a visible unified cgroup beneath the configured mount.
    if cgroup:
        for line in cgroup.splitlines():
            if line.startswith('0::'):
                rel = Path(line[3:].lstrip('/'))
                if '..' in rel.parts:
                    errors.append('cgroup namespace path unavailable')
                    continue
                directory = cgroup_root / rel
                result['cgroup_v2'] = {name: read_field(directory / name, errors) for name in
                                       ('memory.current', 'memory.peak', 'memory.max', 'memory.events', 'memory.swap.current', 'memory.swap.max')}
    if result['cgroup_v2'] is None:
        errors.append('cgroup v2 memory fields unavailable; v1 not sampled')
    result['errors'] = errors
    return result


def run(pid, logs, expected_stat="", proc=Path('/proc'), cgroup_root=Path('/sys/fs/cgroup')):
    errors = []
    root = None
    try:
        expected = stat_identity(expected_stat)
        current = identity(proc, pid, errors)
        if expected['pid'] == pid and current and key(expected) == key(current):
            root = expected
        else:
            errors.append('gate PID/start identity does not match launch identity')
    except (ValueError, IndexError):
        errors.append('gate launch identity unavailable')
    boot = read_field(proc / 'sys/kernel/random/boot_id', errors)
    events = logs / 'process-stages.nul'
    offset = 0
    pending = b''
    stage = None
    active = {}
    observer_started = time.monotonic()
    last_sample = time.monotonic()
    with (logs / 'process-receipt.jsonl').open('a', buffering=1) as output:
        def emit(kind, **fields):
            if kind == 'observer-end':
                usage = resource.getrusage(resource.RUSAGE_SELF)
                fields.update(observer_cpu_seconds=usage.ru_utime+usage.ru_stime, observer_wall_seconds=time.monotonic()-observer_started, observer_maxrss_kib=usage.ru_maxrss)
            output.write(json.dumps(dict(kind=kind, utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                                         monotonic=time.monotonic(), sampled_stage=stage, **fields), ensure_ascii=True) + '\n')
            output.flush()
        head = read_field(logs / 'HEAD', errors)
        emit('observer-start', observer_pid=os.getpid(), gate_identity=root, boot_id=boot, candidate_head=head,
             errors=errors, stage_semantics='sampled_stage is current event context, not process origin; first_observed_stage is only first sighting context', sampling_seconds=INTERVAL, max_processes=MAX_PROCESSES,
             max_field_bytes=MAX_FIELD, limitations=[
                 'Processes entirely between samples may be missed; their number is unknown.',
                 'Stage context is not launch/ownership attribution; observed survivors may span stages.',
                 'Proc fields are non-atomic and may be inaccessible or change during exec.',
                 'Disappearance is not an exit status, signal, OOM diagnosis or module attribution.',
                 'lean_source is only an observed first Lean operand; other invocations remain unattributed.',
                 'No kernel events are subscribed; abrupt observer death leaves a receipt without observer-end.'])
        if root is None:
            emit('observer-end', reason='gate identity unavailable')
            return
        while True:
            done = False
            try:
                with events.open('rb') as stream:
                    stream.seek(offset)
                    chunk = stream.read(MAX_FIELD)
                offset += len(chunk)
                pending += chunk
                if len(pending) > MAX_FIELD * 8:
                    emit('observer-end', reason='stage event exceeds 2 MiB bound; observation incomplete')
                    return
                while pending.count(b'\0') >= 7:
                    parts = pending.split(b'\0', 7)
                    pending = parts[7]
                    phase, index, name, attempt, status, stamp, command = [p.decode('utf-8', 'replace') for p in parts[:7]]
                    stage = dict(index=index, name=name, attempt=attempt, command=command)
                    emit('stage', phase=phase, shell_status=status or None, shell_epoch=stamp)
                    done = done or phase == 'gate-end'
                    if phase != 'start':
                        stage = None
            except OSError as exc:
                emit('observation-error', error='stage events: ' + str(exc))
            errors = []
            current_root = identity(proc, pid, errors)
            if current_root is None or key(current_root) != key(root):
                emit('observer-end', reason='gate disappeared or PID identity changed', errors=errors,
                     pending_stage_bytes=len(pending), gate_exit_status=None)
                return
            if current_root['state'] in ('Z', 'X'):
                emit('observer-end', reason='gate exited but remains unreaped',
                     gate_state=current_root['state'], pending_stage_bytes=len(pending),
                     gate_exit_status=None)
                return
            if done:
                emit('observer-end', reason='gate-end event', pending_stage_bytes=len(pending))
                return
            snapshot = {}
            try:
                entries = sorted(int(p.name) for p in proc.iterdir() if p.name.isdigit())
            except OSError as exc:
                entries = []
                errors.append('proc enumeration: ' + str(exc))
            if len(entries) > MAX_PROCESSES:
                errors.append('process scan capped; processes may be missed')
            for child in entries[:MAX_PROCESSES]:
                item = identity(proc, child, errors)
                if item:
                    snapshot[child] = item
            selected = descendants(snapshot, key(root), set(active), {os.getpid()})
            now = time.monotonic()
            emit('sample', gap_seconds=now-last_sample, scan_errors=errors,
                 memory=memory(proc, cgroup_root, read_field(proc / str(pid) / 'cgroup', [])))
            last_sample = now
            seen = {}
            for item in selected.values():
                observed = observe(proc, item)
                observed['parent_identity'] = parent_identity(proc, item, observed, snapshot)
                first_stage = active.get(key(item), stage)
                observed['first_observed_stage'] = first_stage
                seen[key(item)] = first_stage
                emit('process', **observed)
            for missing in active.keys() - seen.keys():
                emit('process-disappeared', pid=missing[0], start_ticks=missing[1],
                     exit_code=None, signal=None, termination_cause='unknown')
            active = seen
            time.sleep(INTERVAL)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('pid', type=int)
    parser.add_argument('logs', type=Path)
    parser.add_argument('gate_stat', help='gate stat captured by its shell before observer launch')
    args = parser.parse_args()
    run(args.pid, args.logs, args.gate_stat)


if __name__ == '__main__':
    main()
