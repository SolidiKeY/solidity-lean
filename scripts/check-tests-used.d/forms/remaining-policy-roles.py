# H3049 / Q-H62-REFUSED-POLICY-04: source-retention-only policy scaffold.
# The x1e manifest, cited SHA256, evidence location and fixed REV are pending.
# No production binding is reviewed or admitted here. Never infer one from a
# filename, archive member name, generic Git rule or toolchain file alone.
# A future reviewed tuple must pin the target, entry prefix and every ordered
# invocation/import/policy binding. Registry-only integration; no consumer edges.
RP_KIND = 'remaining-policy-source-role'
RP_PREFIX = 'remaining-policy-source:'
RP_REVIEWED = frozenset()


def _rp_shared(name): return globals()[name]


def _rp_key(row):
    return (row['path'], row['source_blob'], tuple(row['command']), row['operation'],
            tuple((f['path'], f['blob'], f['line']) for f in row['bindings']))


def _rp_schema(classifier, row):
    fields = {'kind', 'path', 'source_blob', 'input_revision', 'command', 'bindings', 'operation', 'purpose'}
    if (not isinstance(row, dict) or set(row) != fields or row['kind'] != RP_KIND
            or not all(isinstance(row[k], str) and row[k].strip()
                       for k in ('path', 'source_blob', 'input_revision', 'operation', 'purpose'))
            or not classifier['hex_pin'](row['source_blob'], 40)
            or not isinstance(row['bindings'], list) or not row['bindings']):
        raise ValueError('invalid remaining policy schema')
    if not classifier['hex_pin'](row['input_revision'], 40):
        raise ValueError('remaining policy requires full revision')
    for frame in row['bindings']:
        if (not isinstance(frame, dict) or set(frame) != {'path', 'blob', 'line'}
                or not isinstance(frame['path'], str) or not frame['path']
                or not isinstance(frame['blob'], str) or not classifier['hex_pin'](frame['blob'], 40)
                or type(frame['line']) is not int or frame['line'] < 1):
            raise ValueError('invalid remaining policy binding')
    driver = row['bindings'][0]['path']
    if row['command'] not in (['python3', '-B', driver], ['bash', driver]):
        raise ValueError('unsupported remaining policy entry prefix')
    if _rp_key(row) not in RP_REVIEWED:
        raise ValueError('unreviewed remaining policy source: ' + row['path'])


def _rp_entry(graph, row):
    driver = row['bindings'][0]
    return any(root['path'] == driver['path']
               and root['command'] == _rp_shared('shlex').join(row['command'])
               and root.get('source_blob') == driver['blob'] and 'derived_from' not in root
               and not any(root.get(k) for k in ('python_import_role', 'program_form_role',
                                                'source_dependency_role', 'documentation_reference_role'))
               for root in graph.roots.values())


def remaining_policy_root(classifier, graph, catalog, row):
    """Retain reviewed bytes only; no execution, policy application or proof claim."""
    _rp_schema(classifier, row)
    path, revision = row['path'], row['input_revision']
    if any(other is not row and other.get('path') == path and other.get('input_revision') == revision
           for other in catalog['standalone']):
        raise ValueError('conflicting standalone definitions: ' + path)
    pins = [(path, row['source_blob'])] + [(f['path'], f['blob']) for f in row['bindings']]
    if not _rp_shared('_role_current')(classifier, graph.repo, catalog, row, pins): return
    if any(graph.repo.tree[p][0] not in ('100644', '100755') for p, _ in pins):
        raise ValueError('unsupported remaining policy object mode')
    _rp_shared('_check_lines')(graph.repo, row['bindings'])
    if any(classifier['excluded'](p) for p, _ in pins): return
    if not _rp_entry(graph, row):
        if revision == graph.repo.ref: raise ValueError('remaining policy lacks kept entry source')
        return
    if any(root['path'] == path for root in graph.roots.values()): return
    driver = row['bindings'][0]; identity = RP_PREFIX + path
    graph.root(path, 'reviewed policy source retention', _rp_shared('shlex').join(row['command']),
               driver['path'], driver['line'], root_id=identity)
    if identity in graph.roots:
        graph.roots[identity].update(source_only=True, source_blob=row['source_blob'], program_role=RP_KIND,
            source_declaration_revision=revision, bindings=[dict(f) for f in row['bindings']],
            operation=row['operation'], purpose=row['purpose'],
            validation_at_measured_revision={'status': 'unavailable', 'command': list(row['command']),
                'reason': 'Reviewed source retention only; no execution, policy application, pass, proof, '
                          'runtime, read-anchor, import, helper or output credit.'})


def remaining_policy_controls(env):
    """Synthetic positive twin plus malformed, unreviewed and stale-source attacks."""
    global RP_REVIEWED
    commit, run, rejected, blob = (env[k] for k in ('commit', 'run', 'rejected', 'blob'))
    driver, target, helper = ('tests/policy_scaffold_driver.py', 'tests/policy_scaffold.txt',
                              'tests/policy_scaffold_helper.txt')
    texts = {driver: 'print("source")\n', target: 'policy\n', helper: 'binding\n'}
    repo = commit(texts, 'remaining policy synthetic controls')
    frame = lambda p: {'path': p, 'blob': blob(repo, p), 'line': 1}
    row = dict(kind=RP_KIND, path=target, source_blob=blob(repo, target), input_revision=repo.ref,
               command=['python3', '-B', driver], bindings=[frame(driver), frame(helper)],
               operation='synthetic-policy-binding', purpose='Synthetic source retention only.')
    source = dict(kind=_rp_shared('SOURCE_ONLY_KIND'), path=driver, source_blob=blob(repo, driver),
                  input_revision=repo.ref, command=row['command'], entry_line=1, purpose='Synthetic entry source.')
    saved = RP_REVIEWED
    try:
        # Empty production table must not admit even a well-formed claim.
        RP_REVIEWED = frozenset()
        rejected(repo, 'unreviewed remaining policy', standalone=[source, row])
        RP_REVIEWED = frozenset({_rp_key(row)})
        base_model, base_rows = run(repo, standalone=[source])
        model, rows = run(repo, standalone=[source, row])
        identity = RP_PREFIX + target
        root = model['entry_points'][identity]
        assert rows[target]['class'] == 'keep' and root['source_only']
        assert root['validation_at_measured_revision']['status'] == 'unavailable'
        assert {k: v for k, v in model['entry_points'].items() if k != identity} == base_model['entry_points']
        assert all(r == base_rows[p] for p, r in rows.items() if p != target)
        graph = env['classifier']['Graph'](repo)
        graph.roots.update(model['entry_points'])
        graph.edge(target, helper, 1, 'no dependency propagation')
        assert helper not in graph.chains()
        assert _rp_shared('_anchor_root')(graph, identity, [frame(target)]) == (None, None)
        mutations = [({'extra': 1}, 'schema'), ({'purpose': ' '}, 'schema'),
            ({'source_blob': 'bad'}, 'schema'), ({'input_revision': 'HEAD'}, 'full revision'),
            ({'bindings': []}, 'schema'), ({'bindings': [dict(frame(driver), line=True)]}, 'binding'),
            ({'bindings': [dict(frame(driver), extra=1)]}, 'binding'),
            ({'command': ['python3', driver]}, 'entry prefix'),
            ({'path': helper}, 'unreviewed'), ({'source_blob': '0' * 40}, 'unreviewed'),
            ({'operation': 'other'}, 'unreviewed'),
            ({'bindings': list(reversed(row['bindings'])), 'command': ['python3', '-B', helper]}, 'unreviewed'),
            ({'bindings': [frame(driver)]}, 'unreviewed'),
            ({'bindings': [dict(frame(driver), line=2), frame(helper)]}, 'unreviewed')]
        for changes, message in mutations:
            rejected(repo, message, standalone=[source, dict(row, **changes)])
        rejected(repo, 'conflicting standalone', standalone=[source, row, dict(row, purpose='Duplicate')])
        rejected(repo, 'lacks kept entry', standalone=[row])
        for change in ({'derived_from': 'other'}, {'source_blob': '0' * 40},
                       {'python_import_role': True}, {'program_form_role': True},
                       {'source_dependency_role': True}, {'documentation_reference_role': True},
                       {'command': 'python3 ' + driver}):
            changed_graph = type('PolicyEntryControl', (), {'roots': {'entry': dict(
                path=driver, command='python3 -B ' + driver, source_blob=blob(repo, driver))}})()
            changed_graph.roots['entry'].update(change)
            assert not _rp_entry(changed_graph, row)
        later = commit({'tests/policy_scaffold_later.txt': 'later\n'}, 'later policy revision')
        assert run(later, standalone=[source, row])[1][target]['class'] == 'keep'
        assert run(later, standalone=[row])[1][target]['class'] != 'keep'
        for path, original in texts.items():
            changed = commit({path: original + '# changed\n'}, 'changed policy pin')
            assert run(changed, standalone=[source, row])[1][target]['class'] != 'keep'
            rejected(changed, 'source mismatch', standalone=[dict(row, input_revision=changed.ref)])
            commit({path: original}, 'restore policy pin')
    finally:
        RP_REVIEWED = saved


_rp_shared('register_source_role')(RP_KIND, remaining_policy_root, late=True)
_rp_shared('FORM_CONTROLS').append(remaining_policy_controls)
