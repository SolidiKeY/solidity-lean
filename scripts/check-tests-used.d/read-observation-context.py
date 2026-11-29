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
