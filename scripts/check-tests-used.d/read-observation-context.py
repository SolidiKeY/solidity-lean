"""Opt-in source/context association candidates; never census/root registration.

Raw helper outputs are not registered checker forms or admitted reader contracts.
Linux/x86-64 syscall sites identify code images, not C/Node source semantics.
Missing runtime-frame/copy/compile evidence stays unavailable.
"""
import hashlib
import importlib.util
import os
import stat
import types
from pathlib import Path


def load(name):
    path = Path(__file__).with_name('read-observation-' + name + '.py')
    spec = importlib.util.spec_from_file_location('observation_context_' + name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def unavailable(reason):
    return dict(status='unavailable', credit='none', reasons=[reason], observations=[])


def frame_codes(primitives, data):
    result = {}
    for optimize in (0, 1, 2):
        todo = [compile(data, '<measured>', 'exec', dont_inherit=True, optimize=optimize)]
        while todo:
            code = todo.pop()
            result[primitives['code_fingerprint'](code)] = (code.co_qualname, code.co_firstlineno,
                {line for _, _, line in code.co_lines() if line is not None})
            todo.extend(x for x in code.co_consts if isinstance(x, types.CodeType))
    return result


def trace_identity(trace):
    import json
    keys = ('command', 'events', 'result', 'measured_revision', 'producer_sources', 'invocation', 'instrumentation_overrides')
    value = {key: trace.get(key) for key in keys}
    value['stdout_sha256'] = hashlib.sha256(trace['stdout']).hexdigest()
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()).hexdigest()


def python_context(package, trace, root, manifest, *, max_capture_bytes, max_events):
    """Recheck observed frame fingerprints against current committed bytes.

    This does not turn the caller into a kept root or authenticate a malicious
    tracee's event stream. Reviewed collector/caller integrity remains required.
    """
    schema, python = load('schema'), load('python')
    if package['status'] != 'candidates' or trace['status'] != 'observed':
        return unavailable('Python frame/read candidate unavailable')
    root = Path(root).resolve()
    argv = trace['command']
    if len(argv) < 3 or argv[1] != '-B':
        return unavailable('unsupported Python source invocation')
    try:
        reader = str((root / argv[2]).resolve().relative_to(root))
        verified = python.collector()['verify_inputs'](root, manifest)
    except (OSError, ValueError):
        return unavailable('current measured Python sources unavailable')
    replay = schema.replay_capture(package['capture'], trace['events'],
                                   max_capture_bytes=max_capture_bytes, max_events=max_events)
    if replay['status'] != 'replayed':
        return unavailable('whole-byte replay unavailable')
    sequences = {x['event_sequence']: t['path'] for t in replay['targets'] for x in t['intervals']}
    observations, compiled = [], {}
    primitives = python.collector()
    for candidate in package['candidates']:
        if candidate['read_sequence'] not in sequences:
            continue
        marker, record = candidate['hook'], candidate['hook']['record']
        actual = next(r for r in package['capture']['records'] if r['sequence'] == candidate['read_sequence'])
        schema.require(str((root / record['target']).resolve()) == sequences[candidate['read_sequence']],
                       'hook/replay target mismatch')
        written = marker['write_sequence']
        schema.shape(written, 'uint')
        opened = trace['events'][actual['open_sequence']]
        schema.require(written < opened['enter_sequence'] < actual['sequence'], 'hook/open/read order')
        write = trace['events'][written]
        entry = trace['events'][opened['enter_sequence']]
        schema.require(write['kind'] == 'leave' and write.get('number') == 1
                       and write['identity'] == marker['task'] == actual['task']
                       and record['event_id'].startswith('READHOOK:%d:' % write['tid'])
                       and record['argument'] == entry.get('path_argument'), 'hook process/open mismatch')
        frames = record['frames']
        schema.require(type(frames) is list and bool(frames) and frames[0]['path'] == reader,
                       'frame root is not invoked measured source')
        for frame in frames:
            schema.require(set(frame) == {'path', 'blob', 'line', 'qualname', 'code_firstlineno', 'code_sha256'},
                           'measured frame keys')
            path = frame['path']
            schema.require(path in verified['files'], 'frame outside measured manifest')
            entry = verified['files'][path]
            schema.require(frame['blob'] == entry['blob'] and frame['code_sha256'] in entry.get('code_hashes', ()),
                           'frame fingerprint or source drift')
            schema.shape(frame['line'], 'positive')
            schema.shape(frame['code_firstlineno'], 'positive')
            if path not in compiled:
                compiled[path] = frame_codes(primitives, (root / path).read_bytes())
            qualname, first, lines = compiled[path][frame['code_sha256']]
            schema.require(frame['qualname'] == qualname and frame['code_firstlineno'] == first
                           and frame['line'] in lines, 'frame code/context mismatch')
        observations.append(dict(read_sequence=candidate['read_sequence'], frames=frames,
                                 target=candidate['hook']['record']['target']))
    return dict(status='associated' if observations else 'unavailable', credit='none',
                observations=observations, argv=argv, reader=reader,
                trace_identity=trace_identity(trace), capture=package['capture'],
                caveat='source-root and collector/caller integrity review still required')


class CodeSites:
    """Host snapshot of the actual syscall instruction's mapped file image.

    Supports only Linux/x86-64 syscall opcodes; the tracer rejects other ABIs.
    This is an image association, not a compiler proof or language call stack.
    Node JS/wrapper/C-source claims require additional exact evidence.
    """
    def __init__(self, observer, capture, *, max_image_bytes):
        if type(max_image_bytes) is not int or max_image_bytes <= 0:
            raise ValueError('explicit code-image budget required')
        self.observer, self.capture, self.limit = observer, capture, max_image_bytes
        self.sites, self.cache = {}, {}

    def __call__(self, event, pid, tasks):
        self.observer(event, pid, tasks)
        if not any(r['sequence'] == event['sequence'] for r in self.capture.records):
            return
        ip = event.get('instruction_pointer')
        if type(ip) is not int or ip < 2:
            return
        try:
            with open('/proc/%d/maps' % pid) as stream:
                mappings = stream.read().splitlines()
            for line in mappings:
                fields = line.split(maxsplit=5)
                low, high = (int(x, 16) for x in fields[0].split('-'))
                if not (low <= ip - 2 < ip <= high and 'x' in fields[1] and len(fields) == 6):
                    continue
                path = fields[5]
                if not os.path.isabs(path) or path.endswith(' (deleted)'):
                    return
                offset = int(fields[2], 16) + ip - 2 - low
                fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
                with os.fdopen(fd, 'rb') as image:
                    info = os.fstat(image.fileno())
                    device = tuple(int(x, 16) for x in fields[3].split(':'))
                    if (not stat.S_ISREG(info.st_mode) or info.st_size > self.limit
                            or info.st_ino != int(fields[4])
                            or (os.major(info.st_dev), os.minor(info.st_dev)) != device):
                        return
                    key = (path, info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)
                    digest = self.cache.get(key)
                    if digest is None:
                        data = image.read(self.limit + 1)
                        after = os.fstat(image.fileno())
                        if (len(data) != info.st_size
                                or (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns)
                                != (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)):
                            return
                        digest = hashlib.sha256(data).hexdigest()
                        self.cache[key] = digest
                    image.seek(offset)
                    code = image.read(2)
                actual = self.capture.memory(pid, ip - 2, 2)
                if code != b'\x0f\x05' or actual != code:
                    return
                self.sites[event['sequence']] = dict(path=path, sha256=digest, offset=offset,
                                                     instruction_pointer=ip, syscall_bytes=actual.hex(),
                                                     task=event['identity'])
                return
        except OSError:
            return  # no site/source inference from a missing or transient mapping


def native_context(trace, capture, sites, expected_image_sha256, *, max_capture_bytes, max_events, language):
    schema = load('schema')
    schema.shape(expected_image_sha256, 'sha')
    if capture['status'] != 'captured' or trace['status'] != 'observed':
        return unavailable('native/Node byte capture unavailable; target remains unresolved')
    if language != 'native-image':
        return unavailable('exact Node/wrapper/C-source runtime or compile/copy witness unavailable')
    executions = [e for e in trace['events'] if e['kind'] == 'exec']
    if len(executions) != 1 or executions[0]['executable']['sha256'] != expected_image_sha256:
        return unavailable('native image identity/exec chain mismatch')
    replay = schema.replay_capture(capture, trace['events'], max_capture_bytes=max_capture_bytes, max_events=max_events)
    if replay['status'] != 'replayed':
        return unavailable('native whole-byte replay unavailable')
    sequences = {x['event_sequence'] for t in replay['targets'] for x in t['intervals']}
    if not sequences or not sequences <= sites.keys():
        return unavailable('actual mapped syscall-site evidence unavailable')
    for sequence in sequences:
        event, site = trace['events'][sequence], sites[sequence]
        schema.require(site['task'] == event['identity'] and site['instruction_pointer'] == event['instruction_pointer']
                       and site['syscall_bytes'] == '0f05', 'native syscall site mismatch')
    return dict(status='image-associated', credit='none', observations=[dict(sequence=x, site=sites[x]) for x in sorted(sequences)],
                caveat='executable identity only; no inferred C/Node/wrapper source read, source root or proof')


def install_failure_hook():
    """Capture real uncaught CLI traceback frames without changing the traceback."""
    import itertools
    import json
    import sys
    import threading
    python = load('python')
    primitives = python.collector()
    root = Path(os.environ['X1_READ_ROOT']).resolve()
    manifest = json.loads(Path(os.environ['X1_READ_MANIFEST']).read_bytes())['files']
    original, serial, exceptions = sys.excepthook, itertools.count(1), {}
    log = os.open(os.environ['X1_READ_LOG'], os.O_WRONLY | os.O_APPEND)
    def raised(frame, event, argument):
        filename = frame.f_code.co_filename
        prefix = str(root) + os.sep
        if not filename.startswith(prefix):
            return None
        path = filename[len(prefix):]
        if path not in manifest:
            return None
        if event == 'exception':
            value = argument[1]
            token = id(value)
            if token not in exceptions:
                if len(exceptions) >= 256:
                    return None  # no claim without a retained, unambiguous object identity
                fingerprint = primitives['code_fingerprint'](frame.f_code)
                if fingerprint not in manifest[path].get('code_hashes', ()):
                    return None
                marker = 'ORIGINHOOK:%d:%d' % (threading.get_native_id(), next(serial))
                exceptions[token] = (value, marker)  # retain object to prevent id reuse
                record = dict(kind='exception-origin', event_id=marker, path=path,
                              blob=manifest[path]['blob'], line=frame.f_lineno,
                              code_sha256=fingerprint)
                os.write(log, (json.dumps(record, separators=(',', ':')) + '\n').encode())
        return raised
    if sys.gettrace() is not None:
        raise ValueError('existing tracer makes failure-origin observation unavailable')
    sys.settrace(raised)
    def failed(kind, value, traceback):
        try:
            frames = []
            current = traceback
            while current is not None:
                code = current.tb_frame.f_code
                try:
                    path = str(Path(code.co_filename).resolve().relative_to(root))
                except (OSError, ValueError):
                    current = current.tb_next
                    continue
                if path not in manifest:
                    return
                fingerprint = primitives['code_fingerprint'](code)
                if fingerprint not in manifest[path].get('code_hashes', ()):
                    return
                frames.append(dict(path=path, blob=manifest[path]['blob'], line=current.tb_lineno,
                                   qualname=code.co_qualname, code_firstlineno=code.co_firstlineno,
                                   code_sha256=fingerprint))
                current = current.tb_next
            if frames:
                record = dict(kind='failure', event_id='FAILHOOK:%d:%d' % (threading.get_native_id(), next(serial)),
                              frames=frames, exception_type=kind.__module__ + '.' + kind.__qualname__,
                              origin_token=exceptions.get(id(value), (None, None))[1])
                os.write(log, (json.dumps(record, separators=(',', ':')) + '\n').encode())
        except (OSError, ValueError, TypeError):
            pass  # unsupported failure metadata never supplies context evidence
        finally:
            original(kind, value, traceback)
    sys.excepthook = failed


class FailureEvents(load('python').PythonEvents):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.failures, self.origins = [], []

    def __call__(self, event, pid, tasks):
        import json
        data = self.pending.get(event.get('enter_sequence')) if event['kind'] == 'leave' else None
        if data is not None and json.loads(data).get('kind') in ('failure', 'exception-origin'):
            self.capture(event, pid, tasks)
            record = json.loads(self.pending.pop(event['enter_sequence']))
            prefix = 'FAILHOOK:' if record['kind'] == 'failure' else 'ORIGINHOOK:'
            if event['result'] != len(data) or not record['event_id'].startswith(prefix + '%d:' % pid):
                raise ValueError('failure write/task mismatch')
            destination = self.failures if record['kind'] == 'failure' else self.origins
            destination.append(dict(sequence=event['sequence'], task=event['identity'], record=record))
            return
        super().__call__(event, pid, tasks)


def producer_sources():
    root = Path(__file__).resolve().parent
    paths = [root / ('read-observation-' + n + '.py') for n in ('schema', 'native', 'python', 'context')]
    paths.append(root.parent / 'check-tests-used-trace.py')
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}


def paired_cli(association, trace, failures, ordinary, root, manifest, *, max_log_bytes, max_capture_bytes, max_events,
               ordinary_invocation=None, origins=()):
    """Match existing draft outcome shape and real entered failure context.

    Ordinary-log custody and collector/caller integrity still require review.
    This yields no passing, proof, source-root or consumer registration credit.
    """
    schema, python = load('schema'), load('python')
    schema.shape(ordinary, 'outcome')
    schema.outcome(ordinary)
    schema.require(type(max_log_bytes) is int and max_log_bytes > 0, 'ordinary log budget')
    if association['status'] != 'associated' or trace['status'] != 'observed':
        return unavailable('CLI reached-read association unavailable')
    if (trace.get('measured_revision') != manifest['measured_revision']
            or trace.get('producer_sources') != producer_sources()):
        return unavailable('observed revision or complete producer source identity unavailable/stale')
    import subprocess
    current_revision = subprocess.check_output(['git', '-C', str(root), 'rev-parse', 'HEAD'], text=True).strip()
    if ordinary_invocation is None or trace.get('invocation') is None:
        return unavailable('exact ordinary/instrumented invocation descriptor missing')
    schema.shape(ordinary_invocation, 'invocation')
    schema.shape(trace['invocation'], 'invocation')
    expected = dict(ordinary_invocation)
    baseline_env = {x['name']: x['value'] for x in ordinary_invocation['env']}
    overrides = trace.get('instrumentation_overrides', {})
    if set(overrides) != {'X1_READ_ROOT', 'X1_READ_MANIFEST', 'X1_READ_LOG', 'PYTHONPATH', 'PYTHONDONTWRITEBYTECODE'}:
        return unavailable('unreviewed instrumentation environment changes')
    baseline_env.update(overrides)
    expected['env'] = sorted((dict(name=k, value=v) for k, v in baseline_env.items()), key=lambda x: x['name'])
    measured = dict(trace['invocation'])
    measured['env'] = sorted(measured['env'], key=lambda x: x['name'])
    for invocation in (ordinary_invocation, measured):
        schema.distinct(invocation['env'], lambda x: x['name'], 'environment name')
    if expected != measured or measured['argv'] != trace['command'] or measured['cwd'] != str(Path(root).resolve()):
        return unavailable('ordinary/instrumented invocation mismatch')
    if association.get('trace_identity') != trace_identity(trace) or association.get('argv') != trace['command']:
        return unavailable('association belongs to a different trace/invocation')
    replay = schema.replay_capture(association['capture'], trace['events'],
                                   max_capture_bytes=max_capture_bytes, max_events=max_events)
    if replay['status'] != 'replayed':
        return unavailable('linked CLI byte replay unavailable')
    targets = {x['event_sequence']: t['path'] for t in replay['targets'] for x in t['intervals']}
    images = [e for e in trace['events'] if e['kind'] == 'exec']
    if (len(images) != 1 or measured['tools'][0]['sha256'] != images[0]['executable']['sha256']
            or str(Path(measured['tools'][0]['path']).resolve()) != str(Path(trace['command'][0]).resolve())):
        return unavailable('ordinary/instrumented executable identity mismatch')
    actual = trace['result']
    if actual is None or actual['exit'] == 0 or ordinary['exit'] != actual['exit'] or ordinary['signal'] != actual['signal']:
        return unavailable('ordinary/instrumented nonpassing outcome mismatch')
    log = ordinary['log']
    if log['bytes'] > max_log_bytes or len(trace['stdout']) > max_log_bytes:
        return unavailable('ordinary/instrumented log budget exceeded')
    try:
        fd = os.open(log['path'], os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        with os.fdopen(fd, 'rb') as stream:
            info = os.fstat(stream.fileno())
            if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
                return unavailable('ordinary log is not owned regular bytes')
            data = stream.read(max_log_bytes + 1)
        verified = python.collector()['verify_inputs'](root, manifest)
    except (OSError, ValueError):
        return unavailable('ordinary bytes or current CLI source unavailable')
    if (len(data) != log['bytes'] or hashlib.sha256(data).hexdigest() != log['sha256']
            or data != trace['stdout']):
        return unavailable('ordinary/instrumented diagnostics differ')
    observations = []
    for failure in failures:
        sequence = failure['sequence']
        schema.shape(sequence, 'uint')
        schema.require(sequence < len(trace['events']), 'failure event out of range')
        event, record = trace['events'][sequence], failure['record']
        schema.require(event['kind'] == 'leave' and event.get('number') == 1 and event['result'] > 0
                       and event['identity'] == failure['task']
                       and record['event_id'].startswith('FAILHOOK:%d:' % event['tid']), 'failure event identity')
        frames = record['frames']
        schema.require(type(frames) is list and bool(frames) and frames[0]['path'] == association['reader'], 'failure entered source')
        for frame in frames:
            path = frame['path']
            schema.require(path in verified['files'] and frame['blob'] == verified['files'][path]['blob'], 'failure source drift')
            schema.shape(frame['line'], 'positive')
            schema.shape(frame['code_firstlineno'], 'positive')
            known = frame_codes(python.collector(), (Path(root) / path).read_bytes())
            schema.require(frame['code_sha256'] in known, 'failure code identity')
            qualname, first, lines = known[frame['code_sha256']]
            schema.require((frame['qualname'], frame['code_firstlineno']) == (qualname, first)
                           and frame['line'] in lines, 'failure context mismatch')
        if ordinary['phase'] != frames[-1]['qualname']:
            continue
        origin = next((o for o in origins if o['record']['event_id'] == record.get('origin_token')
                       and o['task'] == failure['task']), None)
        if origin is None:
            continue
        origin_sequence = origin['sequence']
        schema.shape(origin_sequence, 'uint')
        schema.require(origin_sequence < sequence, 'exception-origin order')
        origin_record = origin['record']
        schema.require(any(f['path'] == origin_record['path'] and f['blob'] == origin_record['blob']
                           and f['code_sha256'] == origin_record['code_sha256'] and f['line'] == origin_record['line'] for f in frames), 'exception-origin source')
        schema.shape(origin_record['line'], 'positive')
        origin_event = trace['events'][origin_sequence]
        schema.require(origin_event['kind'] == 'leave' and origin_event.get('number') == 1
                       and origin_event['identity'] == failure['task'], 'exception-origin event')
        for read in association['observations']:
            schema.require(read['read_sequence'] in targets
                           and str((Path(root) / read['target']).resolve()) == targets[read['read_sequence']], 'linked read target')
            if read['read_sequence'] < origin_sequence and trace['events'][read['read_sequence']]['identity'] == failure['task']:
                observations.append(dict(read=read, failure_sequence=sequence, failure_frames=frames,
                                         outcome='nonpassing', historical=manifest['measured_revision'] != current_revision,
                                         observed_revision=manifest['measured_revision'], current_revision=current_revision))
    return dict(status='nonpassing-paired' if observations else 'unavailable', credit='none', observations=observations,
                caveat='exact reviewed historical/current context and source-root custody still required')


def bounded_metadata(path, limit, expected_sha256=None):
    import json
    schema = load('schema')
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, 'rb') as stream:
        info = os.fstat(stream.fileno())
        schema.require(stat.S_ISREG(info.st_mode) and info.st_nlink == 1 and info.st_size <= limit, 'metadata file bound/type')
        data = stream.read(limit + 1)
    schema.require(len(data) <= limit, 'metadata growth')
    if expected_sha256 is not None:
        schema.shape(expected_sha256, 'sha')
        schema.require(hashlib.sha256(data).hexdigest() == expected_sha256, 'metadata SHA256 mismatch')
    return json.loads(data.decode('utf-8'), object_pairs_hook=schema.unique,
                      parse_int=schema.bounded_integer, parse_float=schema.reject_float, parse_constant=schema.reject_float)


def executable_snapshot(path, limit):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, 'rb') as stream:
        before = os.fstat(stream.fileno())
        if not stat.S_ISREG(before.st_mode) or not before.st_mode & 0o111 or before.st_size > limit:
            raise ValueError('executable must be a bounded regular executable file')
        data = stream.read(limit + 1)
        after = os.fstat(stream.fileno())
    fields = ('st_dev', 'st_ino', 'st_size', 'st_mtime_ns', 'st_ctime_ns')
    if len(data) != before.st_size or any(getattr(before, k) != getattr(after, k) for k in fields):
        raise ValueError('executable changed during bounded snapshot')
    return hashlib.sha256(data).hexdigest()


class OwnedOutput:
    def __init__(self, path):
        self.path = path
        path.mkdir(mode=0o700, parents=True, exist_ok=False)
        self.fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        self.identity = os.fstat(self.fd)

    def __enter__(self):
        return self

    def __exit__(self, *unused):
        os.close(self.fd)

    def write(self, name, data):
        current = self.path.lstat()
        if (not stat.S_ISDIR(current.st_mode)
                or (current.st_dev, current.st_ino) != (self.identity.st_dev, self.identity.st_ino)):
            raise ValueError('owned output directory replaced')
        if Path(name).name != name:
            raise ValueError('artifact name must be a single path component')
        fd = os.open(name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_NONBLOCK,
                     0o600, dir_fd=self.fd)
        with os.fdopen(fd, 'wb') as stream:
            stream.write(data)


def collect_observation(command, scratch, manifest_path, output, targets, *, mode, timeout, limits,
                        ordinary_path=None, ordinary_sha256=None):
    """Explicit bridge: raw private evidence only, never a classifier fragment.

    The legacy collector file and all its default contracts remain byte-identical.
    The containing job must enforce the unchanged memory/VM limits; this is not
    an execution sandbox. No ordinary run is fabricated: absent pinned evidence leaves pairing unavailable.
    """
    import json
    import subprocess
    import sys
    schema, python, native = load('schema'), load('python'), load('native')
    root, output = Path(scratch).resolve(), Path(output).resolve()
    tool_root = Path(__file__).resolve().parents[2]
    schema.require(root != tool_root and not root.is_relative_to(tool_root), 'isolated scratch checkout required')
    schema.require(not output.is_relative_to(root) and not output.is_relative_to(tool_root), 'external output required')
    required = {'max_events', 'max_capture_bytes', 'max_output_bytes', 'max_hook_bytes', 'max_image_bytes'}
    schema.require(set(limits) == required and all(type(x) is int and x > 0 for x in limits.values()), 'explicit producer budgets')
    schema.require(type(timeout) is int and timeout > 0, 'explicit integer timeout')
    schema.require(mode in ('python', 'native', 'node', 'wrapper'), 'observation mode')
    schema.require(command and os.path.isabs(command[0]), 'exact absolute executable required')
    schema.require(targets and len(targets) == len(set(targets)), 'explicit distinct target list')
    manifest = bounded_metadata(manifest_path, limits['max_capture_bytes'])
    head = subprocess.check_output(['git', '-C', str(root), 'rev-parse', 'HEAD'], text=True).strip()
    schema.require(head == manifest['measured_revision'], 'scratch revision differs from manifest')
    python.collector()['verify_inputs'](root, manifest)
    for target in targets:
        path = Path(target)
        schema.require(not path.is_absolute() and '..' not in path.parts and str(path) == target
                       and target in manifest['files'], 'target outside measured regular files')
    sources = producer_sources()
    image_digest = executable_snapshot(command[0], limits['max_image_bytes'])
    with OwnedOutput(output) as owned:
        environment = dict(os.environ)
        invocation = dict(argv=command, cwd=str(root), env=[dict(name=k, value=v) for k, v in sorted(environment.items())],
                          tools=[dict(path=command[0], sha256='', version='unavailable')],
                          inputs=[dict(path=n, blob=manifest['files'][n]['blob'], sha256=manifest['files'][n]['sha256'],
                                       bytes=(root / n).stat().st_size, revision=head) for n in sorted(manifest['files'])],
                          external_inputs=[], external_outputs=[], timeout_seconds=timeout)
        invocation['tools'][0]['sha256'] = image_digest
        if Path(command[0]).resolve() == Path(sys.executable).resolve():
            invocation['tools'][0]['version'] = sys.version.split()[0]
        overrides = {}
        capture = native.ByteCapture([str(root / name) for name in targets], max_capture_bytes=limits['max_capture_bytes'])
        if mode == 'python':
            overrides = python.prepare(root, manifest, output / 'hook')
            environment.update(overrides)
            site = output / 'hook/sitecustomize.py'
            with site.open('a') as stream:
                stream.write('runpy.run_path(' + repr(str(Path(__file__).resolve()))
                             + ',run_name="failure_hook")["install_failure_hook"]()\n')
            observer = FailureEvents(capture, root, overrides['X1_READ_LOG'], max_hook_bytes=limits['max_hook_bytes'])
        else:
            observer = CodeSites(capture, capture, max_image_bytes=limits['max_image_bytes'])
        trace = native.trace(command, str(root), environment, timeout=timeout, max_events=limits['max_events'],
                             max_output_bytes=limits['max_output_bytes'], observer=observer)
        trace.update(measured_revision=head, producer_sources=sources,
                     invocation=dict(invocation, env=[dict(name=k, value=v) for k, v in sorted(environment.items())]),
                     instrumentation_overrides=overrides)
        if mode == 'python':
            package = observer.candidates(trace)
            association = python_context(package, trace, root, manifest,
                                         max_capture_bytes=limits['max_capture_bytes'], max_events=limits['max_events'])
        else:
            raw = capture.finish(trace)
            association = native_context(trace, raw, observer.sites, invocation['tools'][0]['sha256'],
                                         max_capture_bytes=limits['max_capture_bytes'], max_events=limits['max_events'],
                                         language='native-image' if mode == 'native' else mode)
            package = dict(capture=raw)
        pairing = unavailable('pinned ordinary outcome/invocation not supplied')
        if mode == 'python' and ordinary_path is not None:
            schema.require(ordinary_sha256 is not None, 'ordinary artifact requires published SHA256')
            ordinary = bounded_metadata(ordinary_path, schema.MAX_METADATA_BYTES, ordinary_sha256)
            schema.require(set(ordinary) == {'outcome', 'invocation'}, 'ordinary descriptor keys')
            pairing = paired_cli(association, trace, observer.failures, ordinary['outcome'], root, manifest,
                                 ordinary_invocation=ordinary['invocation'], origins=observer.origins,
                                 max_log_bytes=limits['max_output_bytes'], max_capture_bytes=limits['max_capture_bytes'],
                                 max_events=limits['max_events'])
        if producer_sources() != sources:
            association, pairing = unavailable('producer source changed'), unavailable('producer source changed')
        stdout = trace.pop('stdout')
        owned.write('stdout.bin', stdout)
        trace['stdout_artifact'] = dict(path=str(output / 'stdout.bin'), bytes=len(stdout), sha256=hashlib.sha256(stdout).hexdigest())
        bundle = dict(kind='h145-private-raw-observation-package', schema_adopted=False, credit='none',
                      admission='unavailable; no checker or row authorization', trace=trace, package=package,
                      association=association, pairing=pairing, limits=limits, producer_sources=sources,
                      remaining='Node/runtime/copy/compile witnesses and collector/caller/source-root custody remain separate')
        data = (json.dumps(bundle, sort_keys=True, indent=2) + '\n').encode()
        path = output / 'observation.json'
        owned.write('observation.json', data)
        return dict(collection_status=trace['status'], program_outcome=trace['result'], credit='none',
                    admission='unavailable', artifact=dict(path=str(path), bytes=len(data), sha256=hashlib.sha256(data).hexdigest()))


def observation_main():
    import argparse
    import json
    parser = argparse.ArgumentParser(description='Explicit private byte/context observations; no census credit')
    parser.add_argument('--observe-exact-bytes', action='store_true')
    for name in ('scratch', 'manifest', 'output', 'mode', 'ordinary', 'ordinary-sha256'):
        parser.add_argument('--' + name)
    parser.add_argument('--target', action='append')
    parser.add_argument('--timeout', type=int)
    names = ('events', 'capture-bytes', 'output-bytes', 'hook-bytes', 'image-bytes')
    for name in names:
        parser.add_argument('--max-' + name, type=int)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if not args.observe_exact_bytes:
        parser.error('observations require explicit --observe-exact-bytes')
    if not all((args.scratch, args.manifest, args.output, args.mode, args.target, args.timeout)):
        parser.error('scratch, manifest, output, mode, targets and timeout are required')
    limits = {'max_' + name.replace('-', '_'): getattr(args, 'max_' + name.replace('-', '_')) for name in names}
    command = args.command[1:] if args.command[:1] == ['--'] else args.command
    try:
        result = collect_observation(command, args.scratch, args.manifest, args.output, args.target, mode=args.mode,
                                     timeout=args.timeout, limits=limits, ordinary_path=args.ordinary,
                                     ordinary_sha256=args.ordinary_sha256)
        print(json.dumps(result, sort_keys=True))
        return 0 if result['collection_status'] == 'observed' else 1
    except (OSError, ValueError, RuntimeError) as error:
        parser.exit(1, str(error) + '\n')


if __name__ == '__main__':
    raise SystemExit(observation_main())
