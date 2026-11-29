# H2614: opt-in H28 source roles. Loaded only by registry.py; no fragment rows.
# Existing H997 guards cover the three reviewed Node entry programs. Their CLI
# prefixes need arguments or use task-local defaults; none is a passing runner.
# The new kind covers only the exact reviewed POSIX sh sources and computed
# source-data reads below. An interface pins the complete driver blob, line,
# and literal line text, not an assertion that the line ran. The source and
# driver must be the recorded objects at both revisions. No execution, pass,
# helper, output, proof, runtime or downstream read-anchor credit is granted.
# External compiler/tool paths in statement-grammar/runtime.py:75/79 are not
# recovered or certified. Its two target names establish source invocation
# intent only. mcp_server.py:17 sets PATH to bin; final_policy.py:32 sets PATH
# to final-bin. Neither establishes that an external Lake/LSP used a wrapper.
# The wrappers are reviewed as standalone POSIX sh sources, not child runs.
# contextual-revert-solc.mjs:9 binds fixtureDir beside import.meta.url and :19
# reads its manifest. final_policy.py:7 binds area beside __file__ and :17
# consumes runtime.toml. Only these exact objects are reviewed here.

H28_REST_NONPY = frozenset({
    ('tests/h28-sol/non-vacuity/prepare-pin-proposal.mjs', 'fab17abdbb6261d9c73301c4e0ebd1751164984f', 'b2654f236a98df53a4daa58c4aa3ed86edd672dd'),
    ('tests/h28-sol/statement-grammar/solc-fixtures.mjs', '1a95fdb97a2391d9f3f7b7230dff64c63f43bbb9', '661311b08474ee6af539ab39f11af7e06e1c0855'),
    ('tests/h28-sol/statement-grammar/contextual-revert-solc.mjs', 'b6d81b9dec15ad08e70c58fbca15fec6699f1c33', '9650a95ab6e4aefc07fdf7b9ae730205a9f502c4'),
})
REVIEW_TABLE_PARTS['nonpy'].append(('H2614', H28_REST_NONPY, ('tests/h28-sol/',)))
H28_REST_KIND = 'h28-rest-source-role'
H28_REST_PREFIX = 'h28-rest-source:'
# (source, blob, introducing commit, command, driver, driver blob, line).
# command is a source interface, never a recorded execution or passing argv.
H28_REST_REVIEWED = frozenset({
    ('tests/h28-sol/type-grammar/bin/lake', '7891e7fb38ecb8cffe4df259e368c1b13172610f', '05b3f3f3a0bbb708eb00e86025811aee3eee15b3',
     ('sh', 'tests/h28-sol/type-grammar/bin/lake'), 'tests/h28-sol/type-grammar/mcp_server.py', '6f46a6a6d434cc0cba4c594020ee85ef7223905e', 17),
    ('tests/h28-sol/type-grammar/final-bin/lake', '04c1bc6e8de0a49688da1d510392ff26a6e3d03d', '05b3f3f3a0bbb708eb00e86025811aee3eee15b3',
     ('sh', 'tests/h28-sol/type-grammar/final-bin/lake'), 'tests/h28-sol/type-grammar/final_policy.py', 'cf9e50df0cbbd85814b2640fca2e64e422c3b53e', 32),
    ('tests/h28-sol/type-grammar/runtime.toml', 'ab76ecbd5095c4f14a4373c17aa460df9fd7bcd7', '05b3f3f3a0bbb708eb00e86025811aee3eee15b3',
     ('python3', '-B', 'tests/h28-sol/type-grammar/final_policy.py'), 'tests/h28-sol/type-grammar/final_policy.py', 'cf9e50df0cbbd85814b2640fca2e64e422c3b53e', 17),
    ('tests/h28-sol/statement-grammar/contextual-revert-fixtures/manifest.json', 'b9e86fbdd4488b739f1b38edc8f7251026c5c8d3', '9650a95ab6e4aefc07fdf7b9ae730205a9f502c4',
     ('node', 'tests/h28-sol/statement-grammar/contextual-revert-solc.mjs'), 'tests/h28-sol/statement-grammar/contextual-revert-solc.mjs', 'b6d81b9dec15ad08e70c58fbca15fec6699f1c33', 19),
})


def h28_rest_source_root(classifier, graph, catalog, entry):
    """Exact reviewed source/consumption intent, with unchanged role guards."""
    required = {'path', 'input_revision', 'source_blob', 'command', 'kind', 'interface', 'provenance', 'purpose'}
    _role_schema(classifier, catalog, entry, required, 'H28 rest source role')
    face = entry['interface']; doc = entry['provenance']; p = entry['path']
    if (set(face) != {'path', 'blob', 'line', 'text'} or not isinstance(face['path'], str)
            or not isinstance(face['blob'], str) or type(face['line']) is not int or face['line'] < 1
            or not isinstance(face['text'], str) or not isinstance(entry['command'], list)
            or not all(isinstance(a, str) for a in entry['command'])):
        raise ValueError('invalid H28 rest source interface: ' + p)
    key = (p, entry['source_blob'], doc['commit'], tuple(entry['command']), face['path'], face['blob'], face['line'])
    if doc['path'] != p or doc['blob'] != entry['source_blob'] or key not in H28_REST_REVIEWED:
        raise ValueError('unreviewed H28 rest source role: ' + p)
    repo = graph.repo
    if not _role_current(classifier, repo, catalog, entry, [(p, entry['source_blob']), (face['path'], face['blob'])]): return
    if any(repo.tree[q][0] not in ('100644', '100755') or q not in repo.texts for q in (p, face['path'])):
        raise ValueError('unsupported H28 rest source object: ' + p)
    lines = repo.texts[face['path']].splitlines()
    if face['line'] > len(lines) or lines[face['line'] - 1] != face['text']:
        raise ValueError('H28 rest source driver line mismatch: ' + p)
    if not _introduced(classifier, repo, doc['commit'], p, entry['source_blob']):
        raise ValueError('H28 rest source lacks introducing provenance: ' + p)
    identity = H28_REST_PREFIX + p
    graph.root(p, 'source-only reviewed H28 source', shlex.join(entry['command']), p, 1, root_id=identity)
    if identity not in graph.roots: return
    graph.roots[identity].update({'source_only': True, 'source_blob': entry['source_blob'],
        'purpose': entry['purpose'], 'interface': face, 'provenance': doc,
        'source_declaration_revision': entry['input_revision'],
        'validation_at_measured_revision': {'status': 'unavailable', 'command': entry['command'],
            'reason': 'Exact reviewed source/consumption intent only. Never run or certified to pass; no read anchor, execution, helper, child, output, proof or runtime credit.'}})


register_source_role(H28_REST_KIND, h28_rest_source_root)


def h28_rest_controls(env):
    """Opt-in, exact objects/argv/line/provenance, stale and adversarial controls."""
    global H28_REST_REVIEWED, REVIEWED_NONPY_ENTRIES
    commit, run, rejected, blob = (env[k] for k in ('commit', 'run', 'rejected', 'blob'))
    assert H28_REST_NONPY <= REVIEWED_NONPY_ENTRIES and len(H28_REST_NONPY) == 3
    assert len(H28_REST_REVIEWED) == 4
    saved = H28_REST_REVIEWED
    P, D = 'tests/h28-control/lake', 'tests/h28-control/driver.py'
    files = {P: '#!/bin/sh\nexec /external/lake "$@"\n', D: 'print("source intent")\n'}
    first = commit(files, 'h28 source controls'); C = first.ref
    later = commit({'tests/h28-control/other.txt': 'other\n'}, 'h28 source later')
    role = {'kind': H28_REST_KIND, 'path': P, 'source_blob': blob(first, P), 'input_revision': C,
            'command': ['sh', P], 'purpose': 'Synthetic source only.',
            'provenance': {'path': P, 'blob': blob(first, P), 'commit': C},
            'interface': {'path': D, 'blob': blob(first, D), 'line': 1, 'text': files[D].strip()}}
    key = (P, blob(first, P), C, ('sh', P), D, blob(first, D), 1)
    try:
        rejected(first, 'unreviewed H28', standalone=[role])
        H28_REST_REVIEWED = frozenset({key})
        base_model, base = run(later)
        model, rows = run(later, standalone=[role]); root = model['entry_points'][H28_REST_PREFIX + P]
        assert rows[P]['class'] == 'keep' and root['source_only']
        assert root['validation_at_measured_revision']['status'] == 'unavailable'
        assert sorted(p for p in rows if canonical(rows[p]) != canonical(base[p])) == [P]
        assert H28_REST_PREFIX + P not in base_model['entry_points']
        for change, message in (({'command': ['bash', P]}, 'unreviewed H28'),
                                ({'command': ['sh', P, 'build']}, 'unreviewed H28'),
                                ({'interface': dict(role['interface'], line=True)}, 'invalid H28'),
                                ({'interface': dict(role['interface'], line=2)}, 'unreviewed H28'),
                                ({'interface': dict(role['interface'], text='comment')}, 'driver line mismatch'),
                                ({'interface': dict(role['interface'], extra=1)}, 'invalid H28'),
                                ({'extra': 1}, 'invalid H28'),
                                ({'purpose': ''}, 'invalid H28'),
                                ({'input_revision': C[:12]}, 'full commit revision')):
            rejected(first, message, standalone=[dict(role, **change)])
        wrong = dict(role, provenance=dict(role['provenance'], commit=later.ref))
        H28_REST_REVIEWED = frozenset({(P, blob(first, P), later.ref, *key[3:])})
        rejected(first, 'introducing provenance', standalone=[wrong])
        H28_REST_REVIEWED = frozenset({key})
        for path in (P, D):
            edited = commit({path: files[path] + '\n'}, 'h28 changed object')
            assert H28_REST_PREFIX + P not in run(edited, standalone=[role])[0]['entry_points']
            rejected(edited, 'source mismatch', standalone=[dict(role, input_revision=edited.ref)])
            commit({path: files[path]}, 'h28 restored object')
        # No transitive credit: a source-only root is not a static read anchor.
        assert run(later, standalone=[role])[1][D]['class'] != 'keep'
    finally: H28_REST_REVIEWED = saved
    # Every production object is exercised in a disposable committed-byte tree.
    # Only its introducing commit is replaced by that tree's genuine introduction.
    repo_root = Path(__file__).resolve().parents[2]
    git = classifier_git = env['classifier']['git']
    def text_at(path, source_blob, introduction=None):
        if introduction is not None:
            assert git(repo_root, 'rev-parse', introduction + ':' + path).decode().strip() == source_blob
            parents = git(repo_root, 'rev-list', '--parents', '-n', '1', introduction).decode().split()[1:]
            for parent in parents:
                held = git(repo_root, 'cat-file', '--batch-check', data=(parent + ':' + path + '\n').encode()).decode().split()
                assert held[0] != source_blob
        return classifier_git(repo_root, 'cat-file', 'blob', source_blob).decode('utf-8', 'surrogateescape')
    actual = {}
    for path, source_blob, intro in H28_REST_NONPY:
        actual[path] = text_at(path, source_blob, intro)
        assert nonpython_entry_interface(path, actual[path]) == {
            'interpreter': 'node', 'shebang': '#!/usr/bin/env node' if actual[path].startswith('#!') else None, 'entry_line': 8}
        assert nonpython_entry_interface(path, 'export const noEntry = 1;\n') is None
    for path, source_blob, intro, command, driver, driver_blob, line in saved:
        actual[path] = text_at(path, source_blob, intro)
        actual[driver] = text_at(driver, driver_blob)
        assert len(actual[driver].splitlines()) >= line
    copied = commit(actual, 'h28 reviewed source bytes'); C = copied.ref
    nonpy_saved = REVIEWED_NONPY_ENTRIES
    try:
        REVIEWED_NONPY_ENTRIES = nonpy_saved | frozenset((p, b, C) for p, b, _ in H28_REST_NONPY)
        for path, source_blob, _ in H28_REST_NONPY:
            role = {'kind': NONPY_ENTRY_KIND, 'path': path, 'source_blob': source_blob, 'input_revision': C,
                    'command': ['node', path], 'purpose': 'Reviewed H28 Node source.',
                    'interface': nonpython_entry_interface(path, actual[path]),
                    'provenance': {'path': path, 'blob': source_blob, 'commit': C}}
            model, rows = run(copied, standalone=[role])
            assert rows[path]['class'] == 'keep' and model['entry_points'][NONPY_ENTRY_PREFIX + path]['source_only']
            rejected(copied, 'unsupported non-Python', standalone=[dict(role, command=['node', path, 'external'])])
            rejected(copied, 'interface mismatch', standalone=[dict(role, interface=dict(role['interface'], entry_line=9))])
        H28_REST_REVIEWED = frozenset((p, b, C, *rest) for p, b, _, *rest in saved)
        _, baseline = run(copied)
        for path, source_blob, _, command, driver, driver_blob, line in saved:
            role = {'kind': H28_REST_KIND, 'path': path, 'source_blob': source_blob, 'input_revision': C,
                    'command': list(command), 'purpose': 'Reviewed H28 source intent.',
                    'interface': {'path': driver, 'blob': driver_blob, 'line': line, 'text': actual[driver].splitlines()[line - 1]},
                    'provenance': {'path': path, 'blob': source_blob, 'commit': C}}
            model, rows = run(copied, standalone=[role])
            assert rows[path]['class'] == 'keep' and model['entry_points'][H28_REST_PREFIX + path]['source_only']
            assert sorted(p for p in rows if canonical(rows[p]) != canonical(baseline[p])) == [path]
            for bad in (dict(role, command=list(command) + ['external']),
                        dict(role, interface=dict(role['interface'], path=path)),
                        dict(role, source_blob=driver_blob)):
                rejected(copied, 'unreviewed H28', standalone=[bad])
            rejected(copied, 'driver line mismatch', standalone=[dict(role, interface=dict(role['interface'], text='not the line'))])
            # Even an explicit consumer route cannot use this source-only root.
            route = {'runner': H28_REST_PREFIX + path, 'form': 'node-readFileSync',
                     'frames': [{'path': path, 'blob': source_blob, 'line': 1}],
                     'target': driver, 'target_blob': driver_blob, 'purpose': 'Attempted forbidden anchor.'}
            assert canonical(run(copied, {'static_routes': [route]}, standalone=[role])[1][driver]) == canonical(rows[driver])
    finally:
        H28_REST_REVIEWED = saved
        REVIEWED_NONPY_ENTRIES = nonpy_saved


FORM_CONTROLS.append(h28_rest_controls)
