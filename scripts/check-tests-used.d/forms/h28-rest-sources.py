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
    global H28_REST_REVIEWED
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


FORM_CONTROLS.append(h28_rest_controls)
