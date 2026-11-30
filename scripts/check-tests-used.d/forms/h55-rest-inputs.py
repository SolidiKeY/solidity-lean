# H2614 (gh#2536): opt-in source roles, loaded only through registry.py.
# Row: {kind, path, source_blob, input_revision, command: ['python3','-B',READER],
#       reader: {path, blob, line}, purpose}. Command is an entry prefix, not a run.
# Reviewed separately at 40113d0d588aff6769eb82053ab0eb41a7568e41:
# bounded.py/bounded_h82.py require a mode before the module-level list and TOML
# reads. premise-tools.main parses required arguments before MANIFEST and reads
# POLICY only on count. The existing kept entry supplies source provenance only.
# Like handoff-witness-role, positions do not establish an actual invocation.
# No execution, pass, helper, output, proof, runtime or read-anchor credit.
# External archives, ownership and logs remain UNVERIFIABLE (H151/H30), never
# reconstructed. No manifest rows installed; the waiting lane applies them.
# All five targets are reviewed; runtime.toml has two alternative reader tuples.
# Changed objects are stale historically, refused currently. Defaults untouched.
H55_INPUT_SOURCE_KIND = 'h55-rest-input-role'
H55_INPUT_SOURCE_PREFIX = 'h55-rest-input:'
_H55_IP = 'tests/h55/interface-pairs/'
_H55_GP = 'tests/h55/g49-final-theorem/'
_H55_B = 'scripts/h55/interface-pairs/bounded.py'
_H55_H = 'scripts/h55/interface-pairs/bounded_h82.py'
_H55_P = 'scripts/h55/g49-final-theorem/premise-tools.py'
# target, target blob, reader, reader blob, read line
H55_INPUT_SOURCE_REVIEWED = frozenset({
    (_H55_IP + 'input-modules.txt', 'ca3a2c8187eae1b326df931ea1ffc90d89c193c7',
     _H55_B, 'b4e5bcc01500a8e3c3a98a5b01750d594d274223', 56),
    (_H55_IP + 'h82-input-modules.txt', '0e183cb6f68b58228406e948a5f602433a4f8d66',
     _H55_H, 'e60394a07668ac1978e6a2926108a0b4f70f9343', 59),
    (_H55_IP + 'runtime.toml', '201528a75ebc0e4712c683f680f5087d6be7ba25',
     _H55_B, 'b4e5bcc01500a8e3c3a98a5b01750d594d274223', 58),
    (_H55_IP + 'runtime.toml', '201528a75ebc0e4712c683f680f5087d6be7ba25',
     _H55_H, 'e60394a07668ac1978e6a2926108a0b4f70f9343', 61),
    (_H55_GP + 'staging-manifest.json', '385dcee7fe4028c5f9d0559af91838862cbf83b8',
     _H55_P, '51d874832f7df462ab428e23c37964b16d6ca61f', 139),
    (_H55_GP + 'pass-chain-premises.json', '9b00ab3c95d8af0e929bdc34d61b0b204b6bd6c2',
     _H55_P, '51d874832f7df462ab428e23c37964b16d6ca61f', 145),
})


def _h55_shared(name): return globals()[name]


def h55_rest_input_root(classifier, graph, catalog, entry, reviewed=None):
    """Keep one exact reviewed input with kept entry source provenance."""
    reviewed = H55_INPUT_SOURCE_REVIEWED if reviewed is None else reviewed
    reader = entry.get('reader')
    if (set(entry) != {'kind', 'path', 'source_blob', 'input_revision', 'command', 'reader', 'purpose'}
            or entry['kind'] != H55_INPUT_SOURCE_KIND
            or not all(isinstance(entry[k], str) for k in ('path', 'source_blob', 'purpose'))
            or not entry['purpose'].strip() or not isinstance(reader, dict)
            or set(reader) != {'path', 'blob', 'line'}
            or not all(isinstance(reader[k], str) for k in ('path', 'blob'))
            or type(reader['line']) is not int):
        raise ValueError('invalid H55 rest input role')
    p, blob, revision = entry['path'], entry['source_blob'], entry['input_revision']
    if not isinstance(revision, str) or not classifier['hex_pin'](revision, 40):
        raise ValueError('H55 rest input requires a full commit revision')
    if entry['command'] != ['python3', '-B', reader['path']]:
        raise ValueError('unsupported H55 rest input entry prefix')
    if (p, blob, reader['path'], reader['blob'], reader['line']) not in reviewed:
        raise ValueError('unreviewed H55 rest input role: ' + p)
    if any(e is not entry and e.get('path') == p and e.get('input_revision') == revision
           for e in catalog['standalone']):
        raise ValueError('conflicting standalone definitions: ' + p)
    repo = graph.repo
    if not _h55_shared('_role_current')(classifier, repo, catalog, entry,
            [(p, blob), (reader['path'], reader['blob'])]): return
    if any(repo.tree[q][0] not in ('100644', '100755') for q in (p, reader['path'])):
        raise ValueError('unsupported H55 rest input object mode')
    _h55_shared('_check_lines')(repo, [reader])
    if classifier['excluded'](p) or classifier['excluded'](reader['path']): return
    if not _h55_shared('_entry_root')(graph, reader['path'], reader['blob']):
        if revision == repo.ref: raise ValueError('H55 rest input lacks kept entry source')
        return
    if any(root['path'] == p for root in graph.roots.values()): return
    identity = H55_INPUT_SOURCE_PREFIX + p
    graph.root(p, 'reviewed H55 input source role', _h55_shared('shlex').join(entry['command']),
               reader['path'], reader['line'], root_id=identity)
    if identity not in graph.roots: return
    graph.roots[identity].update(source_only=True, source_blob=blob, program_role=H55_INPUT_SOURCE_KIND,
        purpose=entry['purpose'], reader=dict(reader), source_declaration_revision=revision,
        validation_at_measured_revision={'status': 'unavailable', 'command': entry['command'],
            'reason': 'Exact input and reader source only; entry prefix is not a demonstrated invocation. '
                      'No execution, pass, helper, output, proof or runtime credit.'})


def h55_rest_input_controls(env):
    """Positive and adversarial controls for the opt-in source-only role."""
    global H55_INPUT_SOURCE_REVIEWED
    commit, run, rejected, blob = (env[k] for k in ('commit', 'run', 'rejected', 'blob'))
    assert len(H55_INPUT_SOURCE_REVIEWED) == 6 and len({r[0] for r in H55_INPUT_SOURCE_REVIEWED}) == 5
    p, target, other = 'tests/h55rest.py', 'tests/h55rest.txt', 'tests/h55rest-other.txt'
    text = 'from pathlib import Path\nprint(Path("tests/h55rest.txt").read_text())\n'
    repo = commit({p: text, target: 'input\n', other: 'other\n'}, 'H55 input role control')
    role = {'kind': H55_INPUT_SOURCE_KIND, 'path': target, 'source_blob': blob(repo, target),
            'input_revision': repo.ref, 'command': ['python3', '-B', p],
            'reader': {'path': p, 'blob': blob(repo, p), 'line': 2}, 'purpose': 'Synthetic input source.'}
    source = {'kind': _h55_shared('SOURCE_ONLY_KIND'), 'path': p, 'input_revision': repo.ref,
              'source_blob': blob(repo, p), 'command': ['python3', '-B', p], 'entry_line': 2,
              'purpose': 'Synthetic entry source.'}
    saved = H55_INPUT_SOURCE_REVIEWED
    try:
        H55_INPUT_SOURCE_REVIEWED = frozenset({(target, blob(repo, target), p, blob(repo, p), 2)})
        base_model, base = run(repo, standalone=[source])
        model, rows = run(repo, standalone=[source, role])
        root = model['entry_points'][H55_INPUT_SOURCE_PREFIX + target]
        assert rows[target]['class'] == 'keep' and root['source_only']
        assert root['validation_at_measured_revision']['status'] == 'unavailable'
        assert root['program_role'] == H55_INPUT_SOURCE_KIND and 'derived_from' not in root
        graph = type('H55ControlGraph', (), {'roots': model['entry_points']})()
        frame = [{'path': target, 'blob': blob(repo, target), 'line': 1}]
        assert _h55_shared('_anchor_root')(graph, H55_INPUT_SOURCE_PREFIX + target, frame) == (None, None)
        assert all(_h55_shared('canonical')(r) == _h55_shared('canonical')(base[q])
                   for q, r in rows.items() if q != target)
        assert {k: v for k, v in model['entry_points'].items() if k != H55_INPUT_SOURCE_PREFIX + target} == base_model['entry_points']
        for change, message in (({'extra': True}, 'invalid H55'), ({'purpose': ' '}, 'invalid H55'),
                ({'command': ['python3', p]}, 'unsupported H55'), ({'path': other}, 'unreviewed H55'),
                ({'input_revision': repo.ref[:12]}, 'full commit revision'),
                ({'reader': dict(role['reader'], line=True)}, 'invalid H55'),
                ({'reader': dict(role['reader'], line=1)}, 'unreviewed H55'),
                ({'reader': dict(role['reader'], blob='0' * 40)}, 'unreviewed H55')):
            rejected(repo, message, standalone=[source, dict(role, **change)])
        rejected(repo, 'lacks kept entry source', standalone=[role])
        later = commit({other: 'later\n'}, 'H55 input later')
        assert run(later, standalone=[role])[1][target]['class'] != 'keep'
        assert run(later, standalone=[source, role])[1][target]['class'] == 'keep'
        for path, value in ((target, 'changed\n'), (p, text + '# changed\n')):
            changed = commit({path: value}, 'H55 input changed')
            assert run(changed, standalone=[source, role])[1][target]['class'] != 'keep'
            rejected(changed, 'source mismatch', standalone=[dict(role, input_revision=changed.ref)])
            commit({path: 'input\n' if path == target else text}, 'H55 input restored')
        H55_INPUT_SOURCE_REVIEWED = frozenset()
        rejected(repo, 'unreviewed H55', standalone=[source, role])
    finally: H55_INPUT_SOURCE_REVIEWED = saved


_h55_shared('register_source_role')(H55_INPUT_SOURCE_KIND, h55_rest_input_root, late=True)
_h55_shared('FORM_CONTROLS').append(h55_rest_input_controls)
