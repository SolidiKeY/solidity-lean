# H3013: opt-in source retention for individually reviewed bounded native-loop
# inputs. Loaded only through registry.py. No production bindings are admitted
# until x1e publishes its authoritative remaining-candidate handoff and each path passes review.
#
# Row: kind, path, source_blob, input_revision (full commit), command (exact reviewed
# driver entry words), operation (exact reviewed source use), driver {path, blob, line}, bindings
# (ordered {path, blob, line} invocation/import provenance), purpose.
# The reviewed tuple pins every source and provenance location. A kept driver
# entry establishes source identity only; guards, external inputs, environment,
# prerequisites and success are NOT evaluated or certified by this role.
# Changed historical objects are stale; changed current claims are refused.
# No execution, pass, read-anchor, helper, import, output, proof or runtime credit.
# No fragment rows, default roots, exclusions, guards or caps are changed.
H62_NATIVE_REMAINING_KIND = 'h62-native-remaining-input-role'
H62_NATIVE_REMAINING_PREFIX = 'h62-native-remaining-input:'
# (target, blob, driver, driver blob, line, command tuple, operation,
#  ordered provenance frame tuples)
H62_NATIVE_REMAINING_REVIEWED = frozenset()


def _h62_remaining_shared(name): return globals()[name]


def _h62_remaining_key(entry):
    driver = entry['driver']
    return (entry['path'], entry['source_blob'], driver['path'], driver['blob'], driver['line'], tuple(entry['command']), entry['operation'],
            tuple((f['path'], f['blob'], f['line']) for f in entry['bindings']))


def _h62_remaining_driver_root(graph, entry):
    """Match the reviewed entry words; dependency roots cannot supply a driver."""
    driver = entry['driver']
    command = _h62_remaining_shared('shlex').join(entry['command'])
    return any(r['path'] == driver['path'] and r['command'] == command
               and 'derived_from' not in r and r.get('source_blob', driver['blob']) == driver['blob']
               and not any(r.get(k) for k in ('python_import_role', 'program_form_role',
                           'source_dependency_role', 'documentation_reference_role'))
               for r in graph.roots.values())


def h62_native_remaining_root(classifier, graph, catalog, entry):
    """Retain only an exact reviewed source/provenance tuple, without a run."""
    required = {'kind', 'path', 'source_blob', 'input_revision', 'command', 'driver', 'bindings', 'operation', 'purpose'}
    if (set(entry) != required or entry['kind'] != H62_NATIVE_REMAINING_KIND
            or not all(isinstance(entry[k], str) for k in ('path', 'source_blob', 'operation', 'purpose'))
            or not entry['path'].endswith('.lean') or not entry['purpose'].strip() or not entry['operation'].strip()
            or not isinstance(entry['driver'], dict) or not isinstance(entry['bindings'], list)):
        raise ValueError('invalid H62 native remaining input role')
    frames = [entry['driver']] + entry['bindings']
    if any(not isinstance(f, dict) or set(f) != {'path', 'blob', 'line'}
           or not all(isinstance(f[k], str) for k in ('path', 'blob'))
           or not classifier['hex_pin'](f['blob'], 40)
           or type(f['line']) is not int or f['line'] < 1 for f in frames):
        raise ValueError('invalid H62 native remaining provenance')
    p, revision, driver = entry['path'], entry['input_revision'], entry['driver']
    if not isinstance(revision, str) or not classifier['hex_pin'](revision, 40):
        raise ValueError('H62 native remaining requires a full commit revision')
    if (not isinstance(entry['command'], list) or not entry['command']
            or not all(isinstance(word, str) and word and '\0' not in word for word in entry['command'])):
        raise ValueError('unsupported H62 native remaining entry prefix')
    if _h62_remaining_key(entry) not in H62_NATIVE_REMAINING_REVIEWED:
        raise ValueError('unreviewed H62 native remaining input: ' + p)
    if any(e is not entry and e.get('path') == p and e.get('input_revision') == revision
           for e in catalog['standalone']):
        raise ValueError('conflicting standalone definitions: ' + p)
    pins = [(p, entry['source_blob'])] + [(f['path'], f['blob']) for f in frames]
    repo = graph.repo
    if not _h62_remaining_shared('_role_current')(classifier, repo, catalog, entry, pins): return
    if any(repo.tree[q][0] not in ('100644', '100755') for q, _ in pins):
        raise ValueError('unsupported H62 native remaining object mode')
    _h62_remaining_shared('_check_lines')(repo, frames)
    if any(classifier['excluded'](q) for q, _ in pins): return
    if not _h62_remaining_driver_root(graph, entry):
        if revision == repo.ref: raise ValueError('H62 native remaining lacks kept driver source')
        return
    if any(root['path'] == p for root in graph.roots.values()): return
    identity = H62_NATIVE_REMAINING_PREFIX + p
    graph.root(p, 'reviewed H62 native remaining input source role',
               _h62_remaining_shared('shlex').join(entry['command']), driver['path'], driver['line'], root_id=identity)
    if identity not in graph.roots: return
    graph.roots[identity].update(source_only=True, source_blob=entry['source_blob'],
        program_role=H62_NATIVE_REMAINING_KIND, source_declaration_revision=revision,
        operation=entry['operation'], driver=dict(driver), bindings=[dict(f) for f in entry['bindings']], purpose=entry['purpose'],
        validation_at_measured_revision={'status': 'unavailable', 'command': entry['command'],
            'reason': 'Exact source and invocation/import provenance only; no demonstrated invocation. '
                      'No execution, pass, read-anchor, helper, import, output, proof or runtime credit.'})


def h62_native_remaining_controls(env):
    """Synthetic role controls; never populate or infer production bindings."""
    global H62_NATIVE_REMAINING_REVIEWED
    commit, run, rejected, blob = (env[k] for k in ('commit', 'run', 'rejected', 'blob'))
    driver, target, helper = 'tests/h3013control.py', 'tests/H3013Control.lean', 'tests/H3013Helper.lean'
    text, lean = 'print("source only")\n', 'import tests.H3013Helper\n#eval IO.FS.readFile "tests/h3013data.txt"\n'
    repo = commit({driver: text, target: lean, helper: '#eval 1\n', 'tests/h3013data.txt': 'data\n'}, 'H62 native remaining controls')
    frame = lambda p: {'path': p, 'blob': blob(repo, p), 'line': 1}
    role = {'kind': H62_NATIVE_REMAINING_KIND, 'path': target, 'source_blob': blob(repo, target),
            'input_revision': repo.ref, 'command': ['python3', '-B', driver],
            'driver': frame(driver), 'bindings': [frame(helper)], 'operation': 'synthetic diagnostic input', 'purpose': 'Synthetic source retention.'}
    source = {'kind': _h62_remaining_shared('SOURCE_ONLY_KIND'), 'path': driver, 'input_revision': repo.ref,
              'source_blob': blob(repo, driver), 'command': ['python3', '-B', driver], 'entry_line': 1,
              'purpose': 'Synthetic driver source.'}
    # Exact Bash entry words work as well as Python; a derived or mismatched
    # entry never authenticates an invocation, even with the same path.
    shell_role = dict(role, command=['bash', 'tests/check.sh', '/evidence'],
                      driver={'path': 'tests/check.sh', 'blob': 'a' * 40, 'line': 1})
    shell_root = {'path': 'tests/check.sh', 'command': 'bash tests/check.sh /evidence',
                  'source_blob': 'a' * 40}
    shell_graph = type('H62RemainingShellGraph', (), {'roots': {'shell': shell_root}})()
    assert _h62_remaining_driver_root(shell_graph, shell_role)
    for change in ({'command': 'bash tests/check.sh'}, {'source_blob': 'b' * 40},
                   {'derived_from': 'other'}, {'python_import_role': True},
                   {'program_form_role': True}, {'source_dependency_role': True},
                   {'documentation_reference_role': True}):
        shell_graph.roots = {'shell': dict(shell_root, **change)}
        assert not _h62_remaining_driver_root(shell_graph, shell_role)
    saved = H62_NATIVE_REMAINING_REVIEWED
    try:
        H62_NATIVE_REMAINING_REVIEWED = frozenset({_h62_remaining_key(role)})
        base_model, base = run(repo, standalone=[source])
        model, rows = run(repo, standalone=[source, role])
        identity = H62_NATIVE_REMAINING_PREFIX + target
        root = model['entry_points'][identity]
        assert rows[target]['class'] == 'keep' and root['source_only']
        assert root['validation_at_measured_revision']['status'] == 'unavailable'
        assert 'derived_from' not in root and root['program_role'] == H62_NATIVE_REMAINING_KIND
        assert {k: v for k, v in model['entry_points'].items() if k != identity} == base_model['entry_points']
        assert all(_h62_remaining_shared('canonical')(r) == _h62_remaining_shared('canonical')(base[q])
                   for q, r in rows.items() if q != target)
        graph = type('H62RemainingControlGraph', (), {'roots': model['entry_points']})()
        assert _h62_remaining_shared('_anchor_root')(graph, identity, [frame(target)]) == (None, None)
        for change, message in (({'extra': True}, 'invalid H62'), ({'purpose': ' '}, 'invalid H62'),
                ({'command': ['python3', driver]}, 'unreviewed H62'),
                ({'command': 'python3'}, 'unsupported H62'),
                ({'command': []}, 'unsupported H62'),
                ({'operation': 'execute'}, 'unreviewed H62'),
                ({'operation': ' '}, 'invalid H62'),
                ({'path': helper}, 'unreviewed H62'), ({'source_blob': '0' * 40}, 'unreviewed H62'),
                ({'input_revision': 'HEAD'}, 'full commit revision'),
                ({'driver': dict(role['driver'], line=True)}, 'invalid H62'),
                ({'driver': dict(role['driver'], line=2)}, 'unreviewed H62'),
                ({'driver': dict(role['driver'], blob='0' * 40)}, 'unreviewed H62'),
                ({'bindings': []}, 'unreviewed H62'),
                ({'bindings': [dict(frame(helper), line=2)]}, 'unreviewed H62'),
                ({'bindings': [dict(frame(helper), extra=True)]}, 'invalid H62')):
            rejected(repo, message, standalone=[source, dict(role, **change)])
        rejected(repo, 'conflicting standalone', standalone=[source, role, dict(role, purpose='Other')])
        rejected(repo, 'lacks kept driver source', standalone=[role])
        later = commit({'tests/h3013later.txt': 'later\n'}, 'H3013 later')
        assert run(later, standalone=[role])[1][target]['class'] != 'keep'
        assert run(later, standalone=[source, role])[1][target]['class'] == 'keep'
        for path, value, original in ((target, '#eval 2\n', lean),
                                      (driver, text + '# changed\n', text), (helper, '#eval 2\n', '#eval 1\n')):
            changed = commit({path: value}, 'H3013 changed binding')
            assert run(changed, standalone=[source, role])[1][target]['class'] != 'keep'
            rejected(changed, 'source mismatch', standalone=[dict(role, input_revision=changed.ref)])
            commit({path: original}, 'H3013 restored binding')
        H62_NATIVE_REMAINING_REVIEWED = frozenset()
        rejected(repo, 'unreviewed H62', standalone=[source, role])
    finally: H62_NATIVE_REMAINING_REVIEWED = saved
    if not saved:
        rejected(repo, 'unreviewed H62', standalone=[source, role])


_h62_remaining_shared('register_source_role')(H62_NATIVE_REMAINING_KIND, h62_native_remaining_root, late=True)
_h62_remaining_shared('FORM_CONTROLS').append(h62_native_remaining_controls)
