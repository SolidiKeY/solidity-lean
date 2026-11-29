# H2579/H2586 route A, owned by this lane under H635: an additive H938-style
# persisted read of the committed bytecode witness runner. Existing forms and
# their rules are unchanged. Opt-in consumer section: bytecode_witness_reads.
#
# A row has runner, input_revision, bindings, frames, target, target_blob,
# operation and purpose. bindings pins the shell runner, verifier, its local
# census helper and lean-toolchain. frames starts with the reviewed shell exec
# location, followed by the observed Python read stack in verify.py; the shell
# location is provenance, not a claimed Python stack frame.
#
# Every row must match a separately reviewed tuple from a COMPLETE passing
# ordinary run plus observed reads, using the wrapper's default roots, pinned
# toolchain and fresh external evidence. Check/write never executes the runner.
# No production tuple is admitted yet: the current frozen-source failure is
# NOT a demonstration. After that blocker is resolved, review pins and census
# rows together; never use the failed run to populate this table.
#
# Credit is only the named source read while all objects are unchanged now and
# at the recorded revision. Frames grant no helper/child credit. There is no
# current validation, successful elaboration, output, proof or runtime claim.
BW_READ_SECTION = 'bytecode_witness_reads'
BW_READ_OPERATION = 'reviewed persisted bytecode witness source read'
BW_RUNNER = 'scripts/ci/bytecode-selection-witnesses.sh'
BW_VERIFIER = 'scripts/h62/item2/audit-bytecode-selection/verify.py'
BW_BINDINGS = frozenset({BW_RUNNER, BW_VERIFIER,
                         'scripts/h62/item2/audit-bytecode-selection/census.py', 'lean-toolchain'})
BW_TARGETS = frozenset('tests/h62/item2/audit-bytecode-selection/' + name + '.lean' for name in (
    'Witnesses', 'LiteralSuccess', 'RuntimePremiseWitness', 'ValueGateSuccess',
    'HypothesisDomains', 'BoolBindingSuccess', 'FailurePathsWitnesses'))
# (revision, sorted (path, blob) bindings, target, target_blob, ordered frame tuples)
BW_REVIEWED_READS = frozenset()


def _bw_review_key(row):
    return (row['input_revision'], tuple(sorted(row['bindings'].items())), row['target'], row['target_blob'],
            tuple((f['path'], f['blob'], f['line']) for f in row['frames']))


def bytecode_witness_reads(classifier, graph, catalog, rows):
    for row in rows:
        if not isinstance(row, dict) or set(row) != {
                'runner', 'input_revision', 'bindings', 'frames', 'target', 'target_blob', 'operation', 'purpose'}:
            raise ValueError('invalid bytecode witness read row')
        pins, frames = row['bindings'], row['frames']
        if (row['runner'] != BW_RUNNER or row['operation'] != BW_READ_OPERATION
                or not isinstance(row['target'], str) or row['target'] not in BW_TARGETS
                or not isinstance(row['purpose'], str) or not row['purpose'].strip()
                or not isinstance(row['input_revision'], str) or not classifier['hex_pin'](row['input_revision'], 40)
                or not isinstance(row['target_blob'], str) or not classifier['hex_pin'](row['target_blob'], 40)
                or not isinstance(pins, dict) or set(pins) != BW_BINDINGS
                or any(not isinstance(b, str) or not classifier['hex_pin'](b, 40) for b in pins.values())):
            raise ValueError('invalid bytecode witness read binding')
        if (not isinstance(frames, list) or len(frames) < 2 or any(
                not isinstance(f, dict) or set(f) != {'path', 'blob', 'line'}
                or f['path'] != (BW_RUNNER if i == 0 else BW_VERIFIER)
                or f['blob'] != pins[BW_RUNNER if i == 0 else BW_VERIFIER]
                or type(f['line']) is not int or f['line'] < 1 for i, f in enumerate(frames))):
            raise ValueError('invalid bytecode witness read frame')
        if _bw_review_key(row) not in BW_REVIEWED_READS:
            raise ValueError('unreviewed bytecode witness read')
        objects = sorted(list(pins.items()) + [(row['target'], row['target_blob'])])
        if not all(_current(graph.repo, p, b) for p, b in objects): continue
        _check_lines(graph.repo, frames)
        if not _historical_objects(classifier, graph.repo, row['input_revision'], objects):
            raise ValueError('bytecode witness objects differ at recorded revision')
        if any(classifier['excluded'](p) for p, _ in objects): continue
        identity = 'bytecode-witness:' + hashlib.sha256(canonical(row)).hexdigest()
        entry = {'kind': 'reviewed committed bytecode witness runner', 'path': BW_RUNNER,
                 'command': 'bash ' + BW_RUNNER, 'location': BW_RUNNER + ':' + str(frames[0]['line']),
                 'cwd': '.', 'source_only': True, 'source_blob': pins[BW_RUNNER],
                 'validation_at_measured_revision': {'status': 'unavailable',
                     'reason': 'Historical source-read provenance only; this census does not execute or certify the checker.'},
                 'consumer_route': {'kind': 'persisted-read', 'observed_revision': row['input_revision'],
                     'bindings': pins, 'purpose': row['purpose'],
                     'credit': 'Named source read only; no helper, child, output, current pass, proof or runtime credit.'}}
        graph.roots[identity] = entry
        edges = [{'source': a['path'], 'target': b['path'], 'line': a['line'],
                  'operation': 'Reviewed historical invocation/read-stack provenance',
                  'kind': 'executes', 'validated_for': identity} for a, b in zip(frames, frames[1:])]
        edges.append({'source': BW_VERIFIER, 'target': row['target'], 'line': frames[-1]['line'],
                      'operation': BW_READ_OPERATION, 'kind': 'consumes', 'validated_for': identity})
        graph.observed.append((row['target'], {'root': identity, 'entry': entry, 'edges': edges}))


register_consumer_section(BW_READ_SECTION, ('runner', 'input_revision', 'target', 'frames'), True,
                          bytecode_witness_reads)


def bytecode_witness_read_controls(env):
    """Synthetic reviewed tuples exercise the form, never claim a production run."""
    import copy
    global BW_REVIEWED_READS
    commit, run, rejected, blob = (env[k] for k in ('commit', 'run', 'rejected', 'blob'))
    saved = BW_REVIEWED_READS
    target = 'tests/h62/item2/audit-bytecode-selection/Witnesses.lean'
    helper = 'tests/bytecode-helper.lean'
    files = {p: '# synthetic reviewed input\n' for p in BW_BINDINGS}
    files[BW_RUNNER] = '#!/bin/sh\n# synthetic invocation\n'
    files[BW_VERIFIER] = '# synthetic entry\n# synthetic read\n'
    files.update({p: 'def witness : Nat := 1\n' for p in BW_TARGETS})
    files[target] = 'import tests.«bytecode-helper»\ndef witness : Nat := 1\n'
    files[helper] = 'def helper : Nat := 2\n'
    original = commit(files, 'synthetic bytecode witness read')
    pins = {p: blob(original, p) for p in BW_BINDINGS}
    row = {'runner': BW_RUNNER, 'input_revision': original.ref, 'bindings': pins,
           'frames': [{'path': BW_RUNNER, 'blob': pins[BW_RUNNER], 'line': 2},
                      {'path': BW_VERIFIER, 'blob': pins[BW_VERIFIER], 'line': 2}],
           'target': target, 'target_blob': blob(original, target), 'operation': BW_READ_OPERATION,
           'purpose': 'Synthetic default witness read.'}
    consumers = lambda r=row: {BW_READ_SECTION: [r]}
    try:
        assert not saved  # No passing production demonstration has been reviewed yet.
        rejected(original, 'unreviewed bytecode witness', consumers())
        BW_REVIEWED_READS = frozenset({_bw_review_key(row)})
        later = commit({'tests/bytecode-unrelated.txt': 'later\n'}, 'later bytecode revision')
        for repo in (original, later):
            baseline_model, baseline = run(repo)
            model, records = run(repo, consumers())
            assert records[target]['class'] == 'keep'
            chain = records[target]['runner_chain']
            assert chain['entry']['source_only'] and chain['edges'][-1]['operation'] == BW_READ_OPERATION
            assert chain['entry']['validation_at_measured_revision']['status'] == 'unavailable'
            assert all(canonical(records[p]) == canonical(r) for p, r in baseline.items() if p != target)
            assert canonical(run(repo, {BW_READ_SECTION: [row, copy.deepcopy(row)]})) == canonical((model, records))
        rejected(later, 'conflicting', {BW_READ_SECTION: [row, dict(row, purpose='different')]})
        for altered in (dict(row, extra=True), dict(row, target=helper), dict(row, operation='read'),
                        dict(row, bindings={p: b for p, b in pins.items() if p != 'lean-toolchain'}),
                        dict(row, input_revision='HEAD')):
            rejected(later, 'invalid bytecode witness', consumers(altered))
        bad = copy.deepcopy(row); bad['frames'][1]['line'] = True
        rejected(later, 'invalid bytecode witness read frame', consumers(bad))
        bad = copy.deepcopy(row); bad['frames'][1]['line'] = 1
        rejected(later, 'unreviewed bytecode witness', consumers(bad))
        bad = copy.deepcopy(row); bad['frames'][1]['line'] = 999
        BW_REVIEWED_READS = frozenset({_bw_review_key(bad)})
        rejected(later, 'location mismatch', consumers(bad))
        bad = dict(row, input_revision=env['first'].ref)
        BW_REVIEWED_READS = frozenset({_bw_review_key(bad)})
        rejected(later, 'differ at recorded revision', consumers(bad))
        BW_REVIEWED_READS = frozenset({_bw_review_key(row)})
        # Each input independently invalidates the read, not just the verifier.
        for path in sorted(BW_BINDINGS | {target}):
            edited = commit({path: files[path] + '# changed\n'}, 'stale bytecode binding')
            assert canonical(run(edited, consumers())) == canonical(run(edited))
            commit({path: files[path]}, 'restore synthetic bytecode binding')
    finally:
        BW_REVIEWED_READS = saved


FORM_CONTROLS.append(bytecode_witness_read_controls)
