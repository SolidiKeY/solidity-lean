"""H3099: additive, explicit non-native H62 source-retention contracts.

A case number opts into an immutable, individually reviewed source/operation
binding below. Nothing runs. A direct kept driver is required at the post-root
consumer phase; an import, mention, receipt or arbitrary caller-selected input
is not a contract. No execution, pass, read-anchor, dependency, generated-output,
proof or runtime credit is granted. The frozen v1 forms are not modified.
"""
H62_LSDV2_SECTION = 'lean_source_data_inputs_v2'
H62_LSDV2_KIND = 'h62-lean-source-data-input-role-v2'
H62_LSDV2_PREFIX = 'h62-lean-source-data-v2:'
# Stable case numbers refer to the sorted H3099 337-path review set. Only
# accepted contracts enter this table; gaps are refusals, never implicit roles.
H62_LSDV2_REVIEWED = {}


def _lsdv2_shared(name): return globals()[name]


def _lsdv2_contract(entry):
    required = {'kind', 'path', 'source_blob', 'input_revision', 'command', 'driver', 'bindings', 'operation', 'purpose'}
    if (not isinstance(entry, dict) or set(entry) != required or entry['kind'] != H62_LSDV2_KIND
            or not all(isinstance(entry[k], str) and entry[k].strip()
                       for k in ('path', 'source_blob', 'input_revision', 'operation', 'purpose'))
            or not isinstance(entry['driver'], dict) or not isinstance(entry['bindings'], list)):
        raise ValueError('invalid H62 source-data v2 contract')
    for key in ('source_blob', 'input_revision'):
        if not _lsdv2_shared('re').fullmatch('[0-9a-f]{40}', entry[key]):
            raise ValueError('invalid H62 source-data v2 pin')
    for frame in [entry['driver']] + entry['bindings']:
        if (not isinstance(frame, dict) or set(frame) != {'path', 'blob', 'line'}
                or not isinstance(frame['path'], str) or not isinstance(frame['blob'], str)
                or not _lsdv2_shared('re').fullmatch('[0-9a-f]{40}', frame['blob'])
                or type(frame['line']) is not int or frame['line'] < 1):
            raise ValueError('invalid H62 source-data v2 frame')
    if entry['command'] != _lsdv2_shared('_h62_data_command')(entry['driver']['path']):
        raise ValueError('unsupported H62 source-data v2 command')


def _lsdv2_root(classifier, graph, catalog, entry):
    _lsdv2_contract(entry)
    p, revision, driver = entry['path'], entry['input_revision'], entry['driver']
    frames = [driver] + entry['bindings']
    pins = [(p, entry['source_blob'])] + [(f['path'], f['blob']) for f in frames]
    repo = graph.repo
    if not _lsdv2_shared('_role_current')(classifier, repo, catalog, entry, pins): return
    if any(repo.tree[q][0] not in ('100644', '100755') for q, _ in pins):
        raise ValueError('unsupported H62 source-data v2 object mode')
    _lsdv2_shared('_check_lines')(repo, frames)
    if any(classifier['excluded'](q) for q, _ in pins): return
    if not _lsdv2_shared('_h62_data_entry_root')(graph, driver['path'], driver['blob']):
        if revision == repo.ref: raise ValueError('H62 source-data v2 lacks kept direct driver')
        return
    if any(root['path'] == p for root in graph.roots.values()): return
    identity = H62_LSDV2_PREFIX + p
    graph.root(p, 'reviewed H62 non-native source-data v2 role',
               _lsdv2_shared('shlex').join(entry['command']), driver['path'], driver['line'], root_id=identity)
    if identity not in graph.roots: return
    graph.roots[identity].update(source_only=True, source_blob=entry['source_blob'],
        program_role=H62_LSDV2_KIND, source_declaration_revision=revision,
        driver=dict(driver), bindings=[dict(f) for f in entry['bindings']],
        operation=entry['operation'], purpose=entry['purpose'],
        validation_at_measured_revision={'status': 'unavailable', 'command': list(entry['command']),
            'reason': 'Reviewed non-native source contract only; no demonstrated invocation. '
                      'No execution, pass, read-anchor, dependency, helper, import, generated-output, proof or runtime credit.'})


def _lsdv2_inputs(classifier, graph, catalog, rows):
    rows = _lsdv2_shared('merge_fragment_entries')(H62_LSDV2_SECTION, [], rows)
    entries = []
    for row in rows:
        if (set(row) != {'version', 'cases'} or type(row['version']) is not int or row['version'] != 2
                or not isinstance(row['cases'], list) or not row['cases']
                or any(type(case) is not int or case < 1 for case in row['cases'])
                or row['cases'] != sorted(set(row['cases']))):
            raise ValueError('invalid H62 source-data v2 selection')
        for case in row['cases']:
            if case not in H62_LSDV2_REVIEWED:
                raise ValueError('unreviewed H62 source-data v2 case')
            entry = H62_LSDV2_REVIEWED[case]
            _lsdv2_contract(entry)
            entries.append(entry)
    if len({entry['path'] for entry in entries}) != len(entries):
        raise ValueError('conflicting H62 source-data v2 targets')
    if any(e['path'] == old.get('path') for e in entries for old in catalog['standalone']):
        raise ValueError('conflicting standalone and H62 source-data v2 definitions')
    local = dict(catalog, standalone=catalog['standalone'] + entries)
    for entry in entries: _lsdv2_root(classifier, graph, local, entry)


def _lsdv2_controls(env):
    """Synthetic actual source reads test opt-in, pins, roots and non-propagation."""
    global H62_LSDV2_REVIEWED
    commit, run, rejected, blob = (env[k] for k in ('commit', 'run', 'rejected', 'blob'))
    driver, target, child = 'tests/lsdv2_driver.py', 'tests/lsdv2_input.lean', 'tests/lsdv2_child.lean'
    text = ('from pathlib import Path\n'
            'print(Path("tests/lsdv2_input.lean").read_text())\n')
    repo = commit({driver: text, target: '#eval 1\n', child: '#eval 2\n'}, 'H3099 source-data v2 controls')
    frame = lambda p, n: dict(path=p, blob=blob(repo, p), line=n)
    entry = dict(kind=H62_LSDV2_KIND, path=target, source_blob=blob(repo, target), input_revision=repo.ref,
                 command=['python3', '-B', driver], driver=frame(driver, 2), bindings=[frame(driver, 1)],
                 operation='literal-read-text', purpose='Synthetic literal source read only.')
    source = dict(kind=_lsdv2_shared('SOURCE_ONLY_KIND'), path=driver, input_revision=repo.ref,
                  source_blob=blob(repo, driver), command=['python3', '-B', driver], entry_line=2,
                  purpose='Synthetic direct driver source.')
    route = lambda cases: {H62_LSDV2_SECTION: [dict(version=2, cases=cases)]}
    saved = H62_LSDV2_REVIEWED
    try:
        H62_LSDV2_REVIEWED = {1: entry}
        baseline, base_rows = run(repo, standalone=[source])
        assert base_rows[target]['class'] != 'keep'
        model, rows = run(repo, route([1]), standalone=[source])
        identity = H62_LSDV2_PREFIX + target
        root = model['entry_points'][identity]
        assert rows[target]['class'] == 'keep' and root['source_only']
        assert root['validation_at_measured_revision']['status'] == 'unavailable'
        assert root['program_role'] == H62_LSDV2_KIND and 'derived_from' not in root
        assert {k: v for k, v in model['entry_points'].items() if k != identity} == baseline['entry_points']
        assert all(_lsdv2_shared('canonical')(row) == _lsdv2_shared('canonical')(base_rows[path])
                   for path, row in rows.items() if path != target)
        graph = env['classifier']['Graph'](repo); graph.roots.update(model['entry_points'])
        assert _lsdv2_shared('_anchor_root')(graph, identity, [frame(target, 1)]) == (None, None)
        graph.edge(target, child, 1, 'must not propagate source-only credit')
        assert child not in graph.chains()
        for selection in ([], [True], [0], [-1], [2], [1, 1], ['1'], [2, 1]):
            rejected(repo, 'H62 source-data v2', route(selection), standalone=[source])
        for row in (dict(version=True, cases=[1]), dict(version=1, cases=[1]),
                    dict(version=2, cases=[1], extra=True), dict(version=2, cases='1')):
            rejected(repo, 'H62 source-data v2', {H62_LSDV2_SECTION: [row]}, standalone=[source])
        rejected(repo, 'lacks kept direct driver', route([1]))
        try: _lsdv2_inputs(env['classifier'], None, {'standalone': [dict(entry)]}, route([1])[H62_LSDV2_SECTION])
        except ValueError as error: assert 'conflicting standalone' in str(error)
        else: raise AssertionError('v2 accepted conflicting standalone declaration')
        later = commit({'tests/lsdv2_later.txt': 'later\n'}, 'H3099 later unchanged pins')
        assert run(later, route([1]), standalone=[source])[1][target]['class'] == 'keep'
        assert run(later, route([1]))[1][target]['class'] != 'keep'
        for path, value, original in ((target, '#eval 3\n', '#eval 1\n'),
                                      (driver, text + '# changed\n', text)):
            changed = commit({path: value}, 'H3099 changed pinned input')
            assert run(changed, route([1]), standalone=[source])[1][target]['class'] != 'keep'
            H62_LSDV2_REVIEWED = {1: dict(entry, input_revision=changed.ref)}
            rejected(changed, 'source mismatch', route([1]), standalone=[source])
            H62_LSDV2_REVIEWED = {1: entry}
            commit({path: original}, 'H3099 restore source')
        for change in ({'derived_from': 'other'}, {'python_import_role': True}, {'program_form_role': True},
                       {'source_dependency_role': True}, {'documentation_reference_role': True},
                       {'command': 'python3 ' + driver}, {'source_blob': '0' * 40}):
            graph = env['classifier']['Graph'](repo)
            graph.roots['driver'] = dict(path=driver, command='python3 -B ' + driver,
                                         source_blob=entry['driver']['blob'])
            graph.roots['driver'].update(change)
            try: _lsdv2_inputs(env['classifier'], graph, {'standalone': []}, route([1])[H62_LSDV2_SECTION])
            except ValueError as error: assert 'lacks kept direct driver' in str(error)
            else: raise AssertionError('v2 promoted an indirect or stale driver')
        H62_LSDV2_REVIEWED = {}
        rejected(repo, 'unreviewed H62 source-data v2', route([1]), standalone=[source])
    finally: H62_LSDV2_REVIEWED = saved


_lsdv2_shared('register_consumer_section')(H62_LSDV2_SECTION, ('version',), False, _lsdv2_inputs)
_lsdv2_shared('FORM_CONTROLS').append(_lsdv2_controls)
