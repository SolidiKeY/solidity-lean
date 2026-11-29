# H2614 (gh#2536): opt-in source provenance for the reviewed H28 historical inputs.
# Loaded only by registry.py's forms loader. No shared registry or fragment edits.
#
# Standalone row schema (all keys required): kind = 'h28-rest-input-role', path,
# source_blob, input_revision (full commit), command = ['python3', '-B', READER],
# reader = {path, blob, line, entry_line, call_line}, operation, bindings, purpose.
# bindings is a list of exact {path, blob, line} selector/caller/helper records;
# line always names a line within that binding file, never within the reader.
# The command is the reader's bare entry interface, NOT an observed invocation:
# dispositions/probe require arguments, and the accept/verify programs depend on
# unavailable historical/external inputs. No claim that any branch or read ran.
# The exact audited tuple below is mandatory, as are unchanged ordinary blobs at
# both revisions and a kept entry root of that exact reader. Stale rows grant
# nothing. No automatic walk of manifest paths, receipts, patches or pin contents.
#
# Review, at 40113d0d588aff6769eb82053ab0eb41a7568e41:
# packet: __file__.parent binds packet; main reads the two JSONs at 66/67;
# 75 passes the patch to git apply --check. Its 20 external evidence files remain
# UNVERIFIABLE when absent (H151/H30); patch dry-run is no application or proof.
# ports: __file__.parents[3] binds root, p = root / lane. pin's exact two rules
# bind clause + '.key' at 16; their bodies and hashes select the two local files.
# 41/43/46/47 read literal local files. 68 reads trust-ledger only on the nonstatic
# path; earlier branch/scope/external evidence assertions may prevent that path.
# mutation: verify_candidate_inventory.verify reads literal bulk-data at 21;
# main binds repo by git rev-parse --show-toplevel at 61 and calls verify at 62. The archive
# and dependency pack it names are external, never reconstructed or credited.
# probe main binds literal guard-cases at 149; probe reads its cases_path at 38.
# dispositions.main binds lane by __file__.parents[1] and reads draft at 30;
# its argv manifest/run inputs are NOT bound by this role.
#
# Selected suite: selected_accounting.verify:15 calls selection_ledger.build
# with the literal manifest. build reads it at 146 and reads its inventory
# field at 159; its exact manifest blob and bulk_inputs.read helper are pinned.
# The caller has no default entry: this is a source binding, NOT a claim that
# the ledger CLI used that manifest or that verify_accounting ran. The reader
# entry identity is still required; all selector/caller/helper blobs must match.
#
# These are source roles, not consumer routes. No execution, pass, helper,
# output, proof, read-anchor or runtime credit. Existing roots are preserved.
# Unresolved paths and their individual reasons are below; none get a role.
import shlex

HISTORICAL_REST_INPUTS_KIND = 'h28-rest-input-role'
HISTORICAL_REST_INPUTS_PREFIX = 'h28-rest-input:'
# (target, blob, reader, reader blob, read line, entry line, call line, operation, bindings)
HISTORICAL_REST_INPUTS_REVIEWED = frozenset({
    ('tests/h28-sol/automation-benchmark/h82-static-handoff-v1/API-only.unvalidated.patch', '09700c3dd75edeb34e311c03aad854a9d90dccb5', 'tests/h28-sol/automation-benchmark/h82-static-handoff-v1/verify.py', '36c83e104991a2a799e79fc7213eb2411af6436e', 75, 88, 89, 'patch-check', ()),
    ('tests/h28-sol/automation-benchmark/h82-static-handoff-v1/evidence-manifest.json', 'fbb3c8f1b400737ccb7758d6c3863c9ab7d078a6', 'tests/h28-sol/automation-benchmark/h82-static-handoff-v1/verify.py', '36c83e104991a2a799e79fc7213eb2411af6436e', 66, 88, 89, 'read-text', ()),
    ('tests/h28-sol/automation-benchmark/h82-static-handoff-v1/reconciliation.json', '4554716af6e37e91802c88c22ea492372336d006', 'tests/h28-sol/automation-benchmark/h82-static-handoff-v1/verify.py', '36c83e104991a2a799e79fc7213eb2411af6436e', 67, 88, 89, 'read-text', ()),
    ('tests/h28-sol/mutation-testing/bulk-data.json', '740af8ce167a80f3ee2be3e519aeaffbcb639324', 'tests/h28-sol/mutation-testing/tools/verify_candidate_inventory.py', '1999f8623ab7abfe4216d06574e1a3adb69c484c', 21, 60, 62, 'read-json', (('tests/h28-sol/mutation-testing/tools/archive_io.py', 'ee0b49470f5ed8a2e60d5e7123f48bb4086a421f', 17), ('tests/h28-sol/mutation-testing/tools/bulk_inputs.py', '2d36256b0def09f09a71b020f2c1fe87d1f2f092', 24))),
    ('tests/h28-sol/mutation-testing/guard-cases.draft.json', '76c8691e0157983c369fa08077f7e79896c4f616', 'tests/h28-sol/mutation-testing/tools/probe_cases.py', 'd19eec4adb24c9bb5414a7147cc604b6e8422a32', 38, 145, 149, 'read-text', ()),
    ('tests/h28-sol/mutation-testing/inventory.draft.json', '316bd6b836d0bfa1e5115164ea3651e9d5d32576', 'tests/h28-sol/mutation-testing/tools/dispositions.py', 'c1c4a0caa0595a129cc115dd6bec5f5253416247', 30, 80, 81, 'read-text', ()),
    ('tests/h28-sol/mutation-testing/inventory.selected-suite.json', '4d6008d33fdbf776d284dea5d9a679048becb425', 'tests/h28-sol/mutation-testing/tools/selection_ledger.py', 'bd9c68dba548ebd66009f48f8f9f2cb5b528c647', 159, 169, 173, 'read-committed', (('tests/h28-sol/mutation-testing/tools/selected_accounting.py', '585c80fd909f44f89c526c3c9b9d999457374b82', 15), ('tests/h28-sol/mutation-testing/tools/bulk_inputs.py', '2d36256b0def09f09a71b020f2c1fe87d1f2f092', 24), ('tests/h28-sol/mutation-testing/manifests/selected-suite.json', '9d8682839fe1757ff644866118e946e00314255d', 7))),
    ('tests/h28-sol/mutation-testing/manifests/selected-suite.json', '9d8682839fe1757ff644866118e946e00314255d', 'tests/h28-sol/mutation-testing/tools/selection_ledger.py', 'bd9c68dba548ebd66009f48f8f9f2cb5b528c647', 146, 169, 173, 'read-committed', (('tests/h28-sol/mutation-testing/tools/selected_accounting.py', '585c80fd909f44f89c526c3c9b9d999457374b82', 15), ('tests/h28-sol/mutation-testing/tools/bulk_inputs.py', '2d36256b0def09f09a71b020f2c1fe87d1f2f092', 24))),
    ('tests/h28-sol/solkey-ports/coverage.json', '4ea0a75ee1d6c1b0a92bbcdb9673abd66e22c6b0', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 41, 10, 10, 'read-text', ()),
    ('tests/h28-sol/solkey-ports/declarations.json', 'f8676b444eda9f01a3f3d80c1057cb47fb2c1da4', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 43, 10, 10, 'read-text', ()),
    ('tests/h28-sol/solkey-ports/newFromCopySt.key', 'af286d3d262901a04f570f358dad43de29551683', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 16, 10, 10, 'read-bytes', (('tests/h28-sol/solkey-ports/pin.json', '8b316d0f49bb7d5b10a91398824641cdf39c6a75', 14),)),
    ('tests/h28-sol/solkey-ports/newFromWrite.key', '54d0b7afe2db934bee54b50495acc3b98f9a6448', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 16, 10, 10, 'read-bytes', (('tests/h28-sol/solkey-ports/pin.json', '8b316d0f49bb7d5b10a91398824641cdf39c6a75', 6),)),
    ('tests/h28-sol/solkey-ports/pin.json', '8b316d0f49bb7d5b10a91398824641cdf39c6a75', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 9, 10, 10, 'read-text', ()),
    ('tests/h28-sol/solkey-ports/registration.allow', 'cda126c77af4ce144211fa84f7a8e4e97da0d48a', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 47, 10, 10, 'read-text', ()),
    ('tests/h28-sol/solkey-ports/registration.json', '91a41a3252f556a0b98a84e7467e149ad2f41a57', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 46, 10, 10, 'read-text', ()),
    ('tests/h28-sol/solkey-ports/trust-ledger.json', '182d5a5c474c895319cc4daa0b0b5ebe3e08fb07', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 68, 10, 10, 'read-text', ()),
})

# No exact final-run argv binds the argparse run argument of seal.py/accept.py.
# A matching digest in seal.json is not invocation provenance. measure.c is
# enumerated and hashed by seal.files (33-34 -> sha at 27), not executed here.
HISTORICAL_REST_INPUTS_UNRESOLVED = {
    'inventory.extended.draft.json': 'selection_ledger reads composition cases, not their inventory fields',
    'inventory.frame-selected.json': 'selection_ledger reads composition cases, not their inventory fields',
    'runs/final-8fad7b13/acceptance.json': 'no exact final-run argument provenance for seal.py:80',
    'runs/final-8fad7b13/seal.json': 'no exact final-run --verify invocation provenance for seal.py:73',
    'runs/final-8fad7b13/summary.json': 'no exact final-run argument provenance for seal.py:41/83 or accept.py:45',
    'tools/measure.c': 'seal enumeration is bound to an unbound run argument; no execution claim',
}


def h28_rest_input_root(classifier, graph, catalog, entry):
    """A reviewed source input, never an observed consumption or passing check."""
    role = 'H28 rest input role'
    required = {'kind', 'path', 'source_blob', 'input_revision', 'command', 'reader', 'operation', 'bindings', 'purpose'}
    reader = entry.get('reader')
    if (set(entry) != required or entry.get('kind') != HISTORICAL_REST_INPUTS_KIND
            or not all(isinstance(entry[k], str) for k in ('path', 'source_blob', 'input_revision', 'operation', 'purpose'))
            or not entry['purpose'].strip() or not classifier['hex_pin'](entry['input_revision'], 40)
            or not isinstance(reader, dict) or set(reader) != {'path', 'blob', 'line', 'entry_line', 'call_line'}
            or not all(isinstance(reader[k], str) for k in ('path', 'blob'))
            or not all(type(reader[k]) is int and reader[k] > 0 for k in ('line', 'entry_line', 'call_line'))):
        raise ValueError('invalid ' + role)
    bindings = entry['bindings']
    if (not isinstance(bindings, list) or any(not isinstance(x, dict) or set(x) != {'path', 'blob', 'line'}
            or not isinstance(x['path'], str) or not isinstance(x['blob'], str) or type(x['line']) is not int or x['line'] <= 0 for x in bindings)):
        raise ValueError('invalid ' + role + ' bindings')
    p, b, revision = entry['path'], entry['source_blob'], entry['input_revision']
    rp, rb = reader['path'], reader['blob']
    if entry['command'] != ['python3', '-B', rp] or p == rp:
        raise ValueError('unsupported ' + role + ' command')
    claim = (p, b, rp, rb, reader['line'], reader['entry_line'], reader['call_line'], entry['operation'], tuple((x['path'], x['blob'], x['line']) for x in bindings))
    if claim not in HISTORICAL_REST_INPUTS_REVIEWED: raise ValueError('unreviewed ' + role + ': ' + p)
    if any(x is not entry and x.get('path') == p and x.get('input_revision') == revision for x in catalog['standalone']):
        raise ValueError('conflicting standalone definitions: ' + p)
    repo = graph.repo
    pins = [(p, b), (rp, rb)] + [(x['path'], x['blob']) for x in bindings]
    if not globals()['_role_current'](classifier, repo, catalog, entry, pins): return
    if any(repo.tree[q][0] not in ('100644', '100755') for q, _ in pins):
        raise ValueError('unsupported ' + role + ' file mode')
    if reader['entry_line'] not in classifier['entrypoint_lines'](repo.bytes(rp)):
        raise ValueError('unsupported ' + role + ' entry')
    if any(x['line'] > len(repo.bytes(x['path']).splitlines()) for x in bindings):
        raise ValueError('unsupported ' + role + ' binding line')
    # A frozen source blob is the audited syntax: changing any line changes rb.
    # No broad path/substring recognizer can admit an unreviewed source shape.
    if not globals()['_entry_root'](graph, rp, rb):
        if revision == repo.ref: raise ValueError(role + ' lacks its reader entry root')
        return
    if any(r['path'] == p for r in graph.roots.values()): return
    identity = HISTORICAL_REST_INPUTS_PREFIX + p
    graph.root(p, 'reviewed historical input source role', shlex.join(entry['command']), rp, reader['line'], root_id=identity)
    if identity not in graph.roots: return
    graph.roots[identity].update({
        'source_only': True, 'h28_rest_input_role': True, 'source_blob': b,
        'program_role': HISTORICAL_REST_INPUTS_KIND, 'purpose': entry['purpose'], 'reader': reader,
        'operation': entry['operation'], 'bindings': bindings, 'source_declaration_revision': revision,
        'validation_at_measured_revision': {
            'status': 'unavailable', 'command': entry['command'],
            'reason': 'Exact reviewed source provenance only. No observed invocation or consumption, execution, pass, '
                      'helper, output, read anchor, proof or runtime credit. Missing historical/external bytes remain UNVERIFIABLE.'}})


register_source_role(HISTORICAL_REST_INPUTS_KIND, h28_rest_input_root, late=True)


def h28_rest_input_controls(env):
    """Opt-in, exact-blob and adversarial controls for the single new role."""
    global HISTORICAL_REST_INPUTS_REVIEWED
    commit, run, rejected, blob = (env[k] for k in ('commit', 'run', 'rejected', 'blob'))
    canonical = globals()['canonical']
    p, reader = 'tests/h28-rest/pin.json', 'tests/h28-rest/read.py'
    selector = 'tests/h28-rest/selector.json'
    source = 'from pathlib import Path; import json\np = Path(__file__).with_name(json.loads(Path(__file__).with_name("selector.json").read_text())["file"])\nprint(p.read_text())\n'
    added = commit({p: '{}\n', reader: source, selector: '{"file":"pin.json"}\n'}, 'H28 input control')
    later = commit({'tests/h28-rest/unrelated.txt': 'later\n'}, 'H28 input later')
    cli = {'kind': 'runnable-entrypoint', 'path': reader, 'input_revision': added.ref,
           'source_blob': blob(added, reader), 'command': ['python3', '-B', reader],
           'entry_line': 3, 'input_scope': [], 'other_reads': 'unresolved', 'purpose': 'Synthetic reader.'}
    row = {'kind': HISTORICAL_REST_INPUTS_KIND, 'path': p, 'input_revision': added.ref,
           'source_blob': blob(added, p), 'command': ['python3', '-B', reader],
           'reader': {'path': reader, 'blob': blob(added, reader), 'line': 3, 'entry_line': 3, 'call_line': 3},
           'operation': 'read-text', 'bindings': [{'path': selector, 'blob': blob(added, selector), 'line': 1}], 'purpose': 'Synthetic source provenance.'}
    saved = HISTORICAL_REST_INPUTS_REVIEWED
    assert len(saved) == 16 and len({r[0] for r in saved}) == 16
    assert len(HISTORICAL_REST_INPUTS_UNRESOLVED) == 6
    # Check the immutable review table on real held blobs as well as synthetic
    # acceptance below. Missing historical objects remain unverifiable, not made up.
    checkout = __import__('pathlib').Path(env['classifier']['__file__']).resolve().parents[1]
    for target, target_blob, rp, rb, read_line, entry_line, call_line, operation, deps in saved:
        try:
            raw = env['classifier']['git'](checkout, 'cat-file', 'blob', rb)
            data = env['classifier']['git'](checkout, 'cat-file', 'blob', target_blob)
            held = [(x, env['classifier']['git'](checkout, 'cat-file', 'blob', x[1])) for x in deps]
        except ValueError: continue
        assert data and read_line <= len(raw.splitlines()) and call_line <= len(raw.splitlines()), target
        assert entry_line in env['classifier']['entrypoint_lines'](raw), rp
        assert all(0 < x[2] <= len(content.splitlines()) for x, content in held), target
        assert operation in {'read-text', 'read-bytes', 'read-json', 'patch-check', 'read-committed'}
    try:
        HISTORICAL_REST_INPUTS_REVIEWED = frozenset({(p, blob(added, p), reader, blob(added, reader), 3, 3, 3, 'read-text', ((selector, blob(added, selector), 1),))})
        base_model, base = run(later, standalone=[cli])
        model, rows = run(later, standalone=[cli, row])
        assert base[p]['class'] != 'keep' and rows[p]['class'] == 'keep'
        chain = rows[p]['runner_chain']; root = chain['entry']
        assert chain['edges'] == [] and root['source_only'] and root['validation_at_measured_revision']['status'] == 'unavailable'
        assert root['command'] != shlex.join(['python3', '-B', p])
        assert all(canonical(v) == canonical(base[q]) for q, v in rows.items() if q != p)
        assert set(model['entry_points']) - set(base_model['entry_points']) == {HISTORICAL_REST_INPUTS_PREFIX + p}
        _, missing = run(later, standalone=[row]); assert missing[p]['class'] != 'keep'
        for change in ({'operation': 'executed'}, {'source_blob': '0' * 40},
                       {'reader': dict(row['reader'], line=2)}, {'reader': dict(row['reader'], call_line=2)},
                       {'reader': dict(row['reader'], blob='0' * 40)}, {'bindings': []},
                       {'bindings': [dict(row['bindings'][0], blob='0' * 40)]},
                       {'bindings': [dict(row['bindings'][0], line=2)]}, {'path': 'tests/h28-rest/unrelated.txt'}):
            rejected(later, 'unreviewed H28 rest input role', standalone=[cli, dict(row, **change)])
        for change in ({'extra': True}, {'purpose': ''}, {'input_revision': 'HEAD'},
                       {'reader': dict(row['reader'], line=True)}):
            rejected(later, 'invalid H28 rest input role', standalone=[cli, dict(row, **change)])
        rejected(later, 'unsupported H28 rest input role command', standalone=[cli, dict(row, command=['python3', reader])])
        rejected(later, 'conflicting', standalone=[cli, row, dict(row, purpose='Other claim.')])
        changed = commit({selector: '{"file":"other.json"}\n'}, 'H28 selector changed')
        assert run(changed, standalone=[cli, row])[1][p]['class'] != 'keep'
        commit({selector: '{"file":"pin.json"}\n'}, 'H28 selector restored')
        changed = commit({p: '{"changed":true}\n'}, 'H28 target changed')
        assert run(changed, standalone=[cli, row])[1][p]['class'] != 'keep'
        changed = commit({p: '{}\n', reader: source + '# changed\n'}, 'H28 reader changed')
        assert run(changed, standalone=[row])[1][p]['class'] != 'keep'
        HISTORICAL_REST_INPUTS_REVIEWED = frozenset()
        rejected(later, 'unreviewed H28 rest input role', standalone=[cli, row])
    finally: HISTORICAL_REST_INPUTS_REVIEWED = saved


FORM_CONTROLS.append(h28_rest_input_controls)
