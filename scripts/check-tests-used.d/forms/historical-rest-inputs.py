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
# H2893 below resolves the six initial source-binding refusals with exact conditional contracts.
import shlex
import hashlib, json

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
    ('tests/h28-sol/mutation-testing/inventory.extended.draft.json', 'b021751c904b3f0e68a08749d9c0567f75dd7cfb', 'tests/h28-sol/mutation-testing/tools/verify_bulk.py', 'd22d851195d9e9d8015204d06baa2b6242d94a29', 155, 169, 176, 'pinned-local-inventory', (('tests/h28-sol/mutation-testing/bulk-data.json', '740af8ce167a80f3ee2be3e519aeaffbcb639324', 252), ('tests/h28-sol/mutation-testing/manifests/combined-pilot.json', 'ffe35aeafb00c027bb0221cc46a6d71311e3c6f6', 7), ('tests/h28-sol/mutation-testing/manifests/rollback-pilot.json', 'e15c0d2f51913fc4d44dfd953dddd36d817b90f5', 7), ('tests/h28-sol/mutation-testing/tools/bulk_inputs.py', '2d36256b0def09f09a71b020f2c1fe87d1f2f092', 12))),
    ('tests/h28-sol/mutation-testing/inventory.frame-selected.json', '6bf0449d69733f44b35f86b9ba750680a50c0304', 'tests/h28-sol/mutation-testing/tools/runner.py', '7fad642144fd1d2d2afc519e5deaa87a643ff0db', 86, 89, 95, 'pilot-inventory', (('tests/h28-sol/mutation-testing/tools/engine.py', 'c1578c4b34c88c7e16ed09d1091b223a0406033e', 133), ('tests/h28-sol/mutation-testing/tools/bulk_inputs.py', '2d36256b0def09f09a71b020f2c1fe87d1f2f092', 24), ('tests/h28-sol/mutation-testing/manifests/frame-pilot.json', 'baa23e1690bc1aedb2c47a0335587d0ec3ef3aef', 7))),
    ('tests/h28-sol/mutation-testing/inventory.selected-suite.json', '4d6008d33fdbf776d284dea5d9a679048becb425', 'tests/h28-sol/mutation-testing/tools/selection_ledger.py', 'bd9c68dba548ebd66009f48f8f9f2cb5b528c647', 159, 169, 173, 'read-committed', (('tests/h28-sol/mutation-testing/tools/selected_accounting.py', '585c80fd909f44f89c526c3c9b9d999457374b82', 15), ('tests/h28-sol/mutation-testing/tools/bulk_inputs.py', '2d36256b0def09f09a71b020f2c1fe87d1f2f092', 24), ('tests/h28-sol/mutation-testing/manifests/selected-suite.json', '9d8682839fe1757ff644866118e946e00314255d', 7))),
    ('tests/h28-sol/mutation-testing/manifests/selected-suite.json', '9d8682839fe1757ff644866118e946e00314255d', 'tests/h28-sol/mutation-testing/tools/selection_ledger.py', 'bd9c68dba548ebd66009f48f8f9f2cb5b528c647', 146, 169, 173, 'read-committed', (('tests/h28-sol/mutation-testing/tools/selected_accounting.py', '585c80fd909f44f89c526c3c9b9d999457374b82', 15), ('tests/h28-sol/mutation-testing/tools/bulk_inputs.py', '2d36256b0def09f09a71b020f2c1fe87d1f2f092', 24))),
    ('tests/h28-sol/mutation-testing/runs/final-8fad7b13/acceptance.json', 'ea98d7f21b2cae76747d226637284260b0c36bba', 'tests/h28-sol/mutation-testing/tools/seal.py', '5d8c24048d89a45eb660d58a8543f8e54a17da8a', 89, 110, 111, 'retained-run-json', (('tests/h28-sol/mutation-testing/tools/bulk.py', 'f6f3b09c5a88aff594c187f6fb7f643d44d08985', 43), ('tests/h28-sol/mutation-testing/runs/BULK.json', '2ad31ad0faaac3a8530d07522208cbcaaefa8791', 4), ('tests/h28-sol/mutation-testing/runs/final-8fad7b13/seal.json', 'bf7888d42d7ce4abbf2e824356ea88a20b281240', 196))),
    ('tests/h28-sol/mutation-testing/runs/final-8fad7b13/seal.json', 'bf7888d42d7ce4abbf2e824356ea88a20b281240', 'tests/h28-sol/mutation-testing/tools/seal.py', '5d8c24048d89a45eb660d58a8543f8e54a17da8a', 73, 110, 111, 'retained-run-json', (('tests/h28-sol/mutation-testing/tools/bulk.py', 'f6f3b09c5a88aff594c187f6fb7f643d44d08985', 43), ('tests/h28-sol/mutation-testing/runs/BULK.json', '2ad31ad0faaac3a8530d07522208cbcaaefa8791', 4))),
    ('tests/h28-sol/mutation-testing/runs/final-8fad7b13/summary.json', '4e0978e46cd866e027e14f9cc5efd99ff0676de7', 'tests/h28-sol/mutation-testing/tools/seal.py', '5d8c24048d89a45eb660d58a8543f8e54a17da8a', 92, 110, 111, 'retained-run-json', (('tests/h28-sol/mutation-testing/tools/bulk.py', 'f6f3b09c5a88aff594c187f6fb7f643d44d08985', 43), ('tests/h28-sol/mutation-testing/runs/BULK.json', '2ad31ad0faaac3a8530d07522208cbcaaefa8791', 4), ('tests/h28-sol/mutation-testing/runs/final-8fad7b13/seal.json', 'bf7888d42d7ce4abbf2e824356ea88a20b281240', 195))),
    ('tests/h28-sol/mutation-testing/tools/measure.c', 'cf2dca877f2ad83d8b68defa149280ac0c1d41a7', 'tests/h28-sol/mutation-testing/tools/seal.py', '5d8c24048d89a45eb660d58a8543f8e54a17da8a', 83, 110, 111, 'sealed-tool-bytes', (('tests/h28-sol/mutation-testing/tools/bulk.py', 'f6f3b09c5a88aff594c187f6fb7f643d44d08985', 43), ('tests/h28-sol/mutation-testing/runs/BULK.json', '2ad31ad0faaac3a8530d07522208cbcaaefa8791', 4), ('tests/h28-sol/mutation-testing/runs/final-8fad7b13/seal.json', 'bf7888d42d7ce4abbf2e824356ea88a20b281240', 87), ('tests/h28-sol/mutation-testing/tools/seal.py', '5d8c24048d89a45eb660d58a8543f8e54a17da8a', 27))),
    ('tests/h28-sol/solkey-ports/coverage.json', '4ea0a75ee1d6c1b0a92bbcdb9673abd66e22c6b0', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 41, 10, 10, 'read-text', ()),
    ('tests/h28-sol/solkey-ports/declarations.json', 'f8676b444eda9f01a3f3d80c1057cb47fb2c1da4', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 43, 10, 10, 'read-text', ()),
    ('tests/h28-sol/solkey-ports/newFromCopySt.key', 'af286d3d262901a04f570f358dad43de29551683', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 16, 10, 10, 'read-bytes', (('tests/h28-sol/solkey-ports/pin.json', '8b316d0f49bb7d5b10a91398824641cdf39c6a75', 14),)),
    ('tests/h28-sol/solkey-ports/newFromWrite.key', '54d0b7afe2db934bee54b50495acc3b98f9a6448', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 16, 10, 10, 'read-bytes', (('tests/h28-sol/solkey-ports/pin.json', '8b316d0f49bb7d5b10a91398824641cdf39c6a75', 6),)),
    ('tests/h28-sol/solkey-ports/pin.json', '8b316d0f49bb7d5b10a91398824641cdf39c6a75', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 9, 10, 10, 'read-text', ()),
    ('tests/h28-sol/solkey-ports/registration.allow', 'cda126c77af4ce144211fa84f7a8e4e97da0d48a', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 47, 10, 10, 'read-text', ()),
    ('tests/h28-sol/solkey-ports/registration.json', '91a41a3252f556a0b98a84e7467e149ad2f41a57', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 46, 10, 10, 'read-text', ()),
    ('tests/h28-sol/solkey-ports/trust-ledger.json', '182d5a5c474c895319cc4daa0b0b5ebe3e08fb07', 'tests/h28-sol/solkey-ports/accept.py', '01af61bb913858679cfb09f5bb047aba68bb4f56', 68, 10, 10, 'read-text', ()),
})

# H2893 (H2614/H2625): individually reviewed conditional source bindings for
# the six former unresolved paths. No claim that argv selected these inputs.
# Extended: verify_bulk.verify_local reads committed bulk-data, checks its
# frozen_manifest_inputs against combined/rollback manifests, and reads bytes
# at 155. Its local-only result exits 3, NEVER pass. External archives remain
# UNVERIFIABLE. Frame: runner.run:86 -> engine.run_frozen:252 -> validate:133;
# frame-pilot selects and hashes the exact inventory. Branch/cache/write-scope
# guards may prevent any read; none is bypassed or evaluated here.
# Final bundle: BULK.json final_run and bulk.py FINAL/keep preserve the three
# final JSON files together with the H44 restored-verification inputs. bulk.py
# NEVER invokes seal.py or accept.py. Conditional seal reads are 73/89/92;
# the SHA table at seal.json:87 names measure.c, read by seal.py:83 -> sha:27.
# This is source/pin provenance ONLY, not a concrete argv, restored bundle,
# successful verification, execution, pass, helper, anchor, proof or runtime.
# Nothing in this form restores, regenerates, retires or executes H44 data.
HISTORICAL_REST_INPUTS_UNRESOLVED = {}
HISTORICAL_REST_INPUTS_BOUND_OPERATIONS = frozenset({
    'pinned-local-inventory', 'pilot-inventory', 'retained-run-json', 'sealed-tool-bytes'})


def historical_rest_input_binding_contract(operation, target, data, bindings):
    """Check only static selector/hash relations in already blob-pinned data."""
    lane = 'tests/h28-sol/mutation-testing/'
    digest = hashlib.sha256(data).hexdigest()
    try:
        if operation == 'pinned-local-inventory':
            if target != lane + 'inventory.extended.draft.json': return False
            bulk = json.loads(bindings[lane + 'bulk-data.json'])
            profiles = (lane + 'manifests/combined-pilot.json', lane + 'manifests/rollback-pilot.json')
            for profile in profiles:
                manifest = json.loads(bindings[profile])
                if manifest['inventory'] != target or manifest['inventory_sha256'] != digest: return False
                pins = bulk['frozen_manifest_inputs'][profile]
                if not any(pin['role'] == 'inventory' and pin['path'] == target and pin['sha256'] == digest
                           and pin['bytes'] == len(data) for pin in pins): return False
            return True
        if operation == 'pilot-inventory':
            manifest = json.loads(bindings[lane + 'manifests/frame-pilot.json'])
            return (target == lane + 'inventory.frame-selected.json' and manifest['inventory'] == target
                    and manifest['inventory_sha256'] == digest)
        if operation not in ('retained-run-json', 'sealed-tool-bytes'): return False
        bulk = json.loads(bindings[lane + 'runs/BULK.json'])
        run = bulk['final_run']
        if run != 'final-8fad7b13' or lane + 'tools/bulk.py' not in bindings: return False
        prefix = lane + 'runs/' + run + '/'
        if operation == 'retained-run-json' and target == prefix + 'seal.json':
            seal = json.loads(data)
        else: seal = json.loads(bindings[prefix + 'seal.json'])
        if seal['run'] != run: return False
        if operation == 'retained-run-json':
            if target == prefix + 'seal.json': return True
            if target not in (prefix + 'acceptance.json', prefix + 'summary.json'): return False
        elif target != lane + 'tools/measure.c': return False
        return seal['sha256'][target] == digest
    except (KeyError, TypeError, ValueError, AttributeError): return False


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
    if entry['operation'] in HISTORICAL_REST_INPUTS_BOUND_OPERATIONS:
        held = {x['path']: repo.bytes(x['path']) for x in bindings}
        if not historical_rest_input_binding_contract(entry['operation'], p, repo.bytes(p), held):
            raise ValueError(role + ' conditional selector or digest mismatch')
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
    assert len(saved) == 22 and len({r[0] for r in saved}) == 22
    assert not HISTORICAL_REST_INPUTS_UNRESOLVED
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
        assert operation in {'read-text', 'read-bytes', 'read-json', 'patch-check', 'read-committed'} | HISTORICAL_REST_INPUTS_BOUND_OPERATIONS
        if operation in HISTORICAL_REST_INPUTS_BOUND_OPERATIONS:
            assert historical_rest_input_binding_contract(operation, target, data, {x[0]: content for x, content in held}), target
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



def historical_rest_input_bound_controls(env):
    """Positive and adversarial selector controls for every H2893 operation."""
    lane = 'tests/h28-sol/mutation-testing/'
    data = b'synthetic source bytes\n'
    digest = hashlib.sha256(data).hexdigest()
    encoded = lambda value: json.dumps(value).encode()
    extended = lane + 'inventory.extended.draft.json'
    frame = lane + 'inventory.frame-selected.json'
    run = lane + 'runs/final-8fad7b13/'
    bulk_path = lane + 'bulk-data.json'
    frame_path = lane + 'manifests/frame-pilot.json'
    profiles = (lane + 'manifests/combined-pilot.json', lane + 'manifests/rollback-pilot.json')
    pins = {p: [{'role': 'inventory', 'path': extended, 'bytes': len(data), 'sha256': digest}] for p in profiles}
    deps = {bulk_path: encoded({'frozen_manifest_inputs': pins})}
    deps.update({p: encoded({'inventory': extended, 'inventory_sha256': digest}) for p in profiles})
    frame_deps = {frame_path: encoded({'inventory': frame, 'inventory_sha256': digest})}
    bundle = {lane + 'runs/BULK.json': encoded({'final_run': 'final-8fad7b13'}), lane + 'tools/bulk.py': b'pinned source'}
    seal = {'run': 'final-8fad7b13', 'sha256': {run + n: digest for n in ('acceptance.json', 'summary.json')}}
    seal['sha256'][lane + 'tools/measure.c'] = digest
    bundle[run + 'seal.json'] = encoded(seal)
    positives = [('pinned-local-inventory', extended, data, deps), ('pilot-inventory', frame, data, frame_deps),
                 ('retained-run-json', run + 'seal.json', encoded(seal), bundle),
                 ('retained-run-json', run + 'acceptance.json', data, bundle),
                 ('retained-run-json', run + 'summary.json', data, bundle),
                 ('sealed-tool-bytes', lane + 'tools/measure.c', data, bundle)]
    for operation, target, raw, bindings in positives:
        assert historical_rest_input_binding_contract(operation, target, raw, bindings)
        assert not historical_rest_input_binding_contract(operation, target + '.other', raw, bindings)
        assert not historical_rest_input_binding_contract(operation, target, raw, {})
        assert not historical_rest_input_binding_contract('executed', target, raw, bindings)
        if not target.endswith('/seal.json'):
            assert not historical_rest_input_binding_contract(operation, target, raw + b'changed', bindings)
    assert not historical_rest_input_binding_contract('pilot-inventory', frame, data,
        {frame_path: encoded({'inventory': extended, 'inventory_sha256': digest})})
    assert not historical_rest_input_binding_contract('pinned-local-inventory', extended, data,
        {**deps, bulk_path: encoded({'frozen_manifest_inputs': {}})})
    for operation, target in (('retained-run-json', run + 'seal.json'), ('sealed-tool-bytes', lane + 'tools/measure.c')):
        assert not historical_rest_input_binding_contract(operation, target, encoded(seal) if target.endswith('/seal.json') else data,
            {**bundle, lane + 'runs/BULK.json': encoded({'final_run': 'other-run'})})
    assert not historical_rest_input_binding_contract('retained-run-json', run + 'seal.json',
        encoded({**seal, 'run': 'other-run'}), bundle)


FORM_CONTROLS.append(historical_rest_input_bound_controls)
