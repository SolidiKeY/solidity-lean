# H2612: opt-in source-only roles for two fixture lists and one conditional
# patch input. Standalone row: {kind: H55_REST_KIND, path, input_revision,
# source_blob, command: [python3, -B, reader], reader: {path, blob, line},
# purpose}. Exact reviewed target and reader blobs and the current entry root
# are required. The generators read the lists at top level before consuming
# their output-directory argument. The three tests use the patch only when an
# external coordinator snapshot is present. That snapshot is unverifiable: no
# claim is made about its bytes or behavior. Nothing runs here. This grants no
# read-anchor, execution, pass, helper, output, proof or runtime credit.
import ast
import shlex

H55_REST_KIND = 'h55-rest-fixture-source'
H55_REST_PREFIX = 'h55-rest-fixture:'
# (input, input blob, reader, reader blob, source line)
H55_REST_REVIEWED = frozenset({
    ('tests/h55/shared-fixtures/backend-remaining-modules.txt', '9c4a0d859d55ff4e8634255d0d87884fd2b96c9f',
     'scripts/h55/shared-fixtures/generate_backend_remaining_audits.py', '36588e518f149d5601a967d52814a99425f9bccd', 8),
    ('tests/h55/shared-fixtures/g19-exec-modules.txt', 'cd3cdabcd21416a50de1a7f463fbd58825e0e136',
     'scripts/h55/shared-fixtures/generate_g19_exec_audits.py', 'd596cfc08ad447d7cc1742d06cdfac4b2d6e25c0', 8),
    ('scripts/h55/result-size-cache/poll.py.patch', '8db521d46e806cd0575d97905a204a3712ed3ae8',
     'tests/h55/result-size-cache/test_validate_result.py', '47138faa8717d5a4f8fabcb3bb51625430e5d8f2', 202),
})


def h55_rest_literal_read(text, target, line):
    """Match the reviewed unconditional top-level ROOT-relative read."""
    try:
        tree = ast.parse(text)
        expected = ast.dump(ast.parse("modules = (ROOT / %r).read_text().splitlines()" % target).body[0])
    except (SyntaxError, ValueError, RecursionError):
        return False
    return any(n.lineno == line and ast.dump(n) == expected for n in tree.body)


def h55_rest_conditional_patch(text, target, line):
    """Recognize all three conditional tests on the reviewed exact test blob.

    The patch is passed to the patch utility only after checking for an
    external snapshot. No property of that external snapshot is inferred.
    """
    if line != 202:
        return False
    try:
        tree = ast.parse(text)
        expected_path = ast.dump(ast.parse("patch = ROOT / %r" % target).body[0])
        expected_original = ast.dump(ast.parse(
            'original = Path("/workspace/h55-coordinator-inputs/coordinator-originals/poll.py")').body[0])
        expected_guard = ast.dump(ast.parse(
            'if not original.is_file(): self.skipTest("coordinator snapshot unavailable")').body[0])
        expected_call = ast.dump(ast.parse(
            'subprocess.run(["patch", "-p1", "-i", str(patch)], cwd=root, check=True, capture_output=True)').body[0])
    except (SyntaxError, ValueError, RecursionError):
        return False
    tests = {n.name: n for c in tree.body if isinstance(c, ast.ClassDef) for n in c.body if isinstance(n, ast.FunctionDef)}
    names = ('test_legacy_producer_and_strict_turn_association', 'test_full_poller_reports_exact_validation_error',
             'test_legacy_poller_can_start_without_validator_install')
    for name, nline in zip(names, (202, 266, 307)):
        if name not in tests:
            return False
        body = tests[name].body
        if len(body) < 3 or ast.dump(body[0]) != expected_original or ast.dump(body[1]) != expected_guard:
            return False
        blocks = [n.body for n in body[2:] if isinstance(n, ast.With)]
        if not any(any(isinstance(n, ast.Assign) and n.lineno == nline and ast.dump(n) == expected_path
                       and any(ast.dump(later) == expected_call for later in block[i + 1:])
                       for i, n in enumerate(block)) for block in blocks):
            return False
    return True


def h55_rest_root(classifier, graph, catalog, entry, reviewed=None):
    repo = graph.repo
    reviewed = H55_REST_REVIEWED if reviewed is None else reviewed
    fields = {'kind', 'path', 'input_revision', 'source_blob', 'command', 'reader', 'purpose'}
    reader = entry.get('reader')
    if (set(entry) != fields or not isinstance(reader, dict) or set(reader) != {'path', 'blob', 'line'}
            or not all(isinstance(entry[k], str) for k in ('path', 'input_revision', 'source_blob', 'purpose'))
            or not entry['purpose'].strip() or not all(isinstance(reader[k], str) for k in ('path', 'blob'))
            or type(reader['line']) is not int):
        raise ValueError('invalid h55 fixture source role')
    p, b, r, rb, line = entry['path'], entry['source_blob'], reader['path'], reader['blob'], reader['line']
    if not classifier['hex_pin'](entry['input_revision'], 40):
        raise ValueError('h55 fixture source requires a full commit revision')
    if any(x is not entry and x.get('path') == p and x.get('input_revision') == entry['input_revision'] for x in catalog['standalone']):
        raise ValueError('conflicting standalone definitions: ' + p)
    if entry['command'] != ['python3', '-B', r] or globals()['_clean'](p) != p or not r.endswith('.py'):
        raise ValueError('unsupported h55 fixture source invocation: ' + p)
    if (p, b, r, rb, line) not in reviewed:
        raise ValueError('unreviewed h55 fixture source: ' + p)
    if not globals()['_role_current'](classifier, repo, catalog, entry, [(p, b), (r, rb)]): return
    if (p not in repo.tree or r not in repo.texts or any(repo.tree[q][0] not in ('100644', '100755') for q in (p, r))
            or not (h55_rest_literal_read(repo.texts[r], p, line) or h55_rest_conditional_patch(repo.texts[r], p, line))):
        raise ValueError('invalid h55 fixture source read: ' + p)
    if not globals()['_entry_root'](graph, r, rb):
        if entry['input_revision'] == repo.ref: raise ValueError('h55 fixture reader is not a current entry root: ' + r)
        return
    if any(x['path'] == p for x in graph.roots.values()): return
    identity = H55_REST_PREFIX + p
    graph.root(p, 'reviewed H55 fixture source role', shlex.join(entry['command']), r, line, root_id=identity)
    if identity not in graph.roots: return
    graph.roots[identity].update({'source_only': True, 'source_blob': b, 'purpose': entry['purpose'],
        'program_role': H55_REST_KIND, 'reader': reader, 'source_declaration_revision': entry['input_revision'],
        'validation_at_measured_revision': {'status': 'unavailable', 'command': entry['command'],
            'reason': 'Reviewed source binding only; conditional tests may skip. No execution, read-anchor, pass, output, proof or runtime credit.'}})


def h55_rest_controls(env):
    assert len(H55_REST_REVIEWED) == 3
    sample = "modules = (ROOT / 'tests/h55/shared-fixtures/a.txt').read_text().splitlines()\n"
    target = 'tests/h55/shared-fixtures/a.txt'
    assert h55_rest_literal_read(sample, target, 1)
    assert not h55_rest_literal_read(sample, target, 2)
    assert not h55_rest_literal_read(sample, target + 'x', 1)
    assert not h55_rest_literal_read('if False:\n    ' + sample, target, 2)
    assert not h55_rest_literal_read(sample.replace('ROOT', 'OTHER'), target, 1)
    assert not h55_rest_literal_read(sample.replace('read_text()', 'write_text("x")'), target, 1)
    assert not h55_rest_literal_read('def bad(:\n', target, 1)
    patch = 'scripts/h55/result-size-cache/poll.py.patch'
    lines = ['import unittest', 'class T(unittest.TestCase):']
    names = ('test_legacy_producer_and_strict_turn_association', 'test_full_poller_reports_exact_validation_error',
             'test_legacy_poller_can_start_without_validator_install')
    for name, nline in zip(names, (202, 266, 307)):
        lines += ['    def ' + name + '(self):',
                  '        original = Path("/workspace/h55-coordinator-inputs/coordinator-originals/poll.py")',
                  '        if not original.is_file(): self.skipTest("coordinator snapshot unavailable")',
                  '        with tempfile.TemporaryDirectory() as tmp:']
        lines += [''] * (nline - 1 - len(lines))
        lines += ["            patch = ROOT / 'scripts/h55/result-size-cache/poll.py.patch'",
                  '            subprocess.run(["patch", "-p1", "-i", str(patch)], cwd=root, check=True, capture_output=True)']
    synthetic = '\n'.join(lines) + "\nif __name__ == '__main__': unittest.main()\n"
    assert h55_rest_conditional_patch(synthetic, patch, 202)
    assert not h55_rest_conditional_patch(synthetic.replace('if not original.is_file():', 'if False:'), patch, 202)
    assert not h55_rest_conditional_patch(synthetic.replace('original = Path(', 'other = Path(', 1), patch, 202)
    assert not h55_rest_conditional_patch(synthetic.replace('            subprocess.run(', '            if False: subprocess.run(', 1), patch, 202)
    git = env['classifier']['git']
    try: text = git(Path(env['classifier']['__file__']).resolve().parents[1], 'cat-file', 'blob',
                    '47138faa8717d5a4f8fabcb3bb51625430e5d8f2').decode()
    except ValueError: text = None
    home = Path(env['classifier']['__file__']).resolve().parents[1]
    for fixture, _, reader, reader_blob, line in sorted(H55_REST_REVIEWED):
        if reader == 'tests/h55/result-size-cache/test_validate_result.py':
            continue
        try: reader_text = git(home, 'cat-file', 'blob', reader_blob).decode()
        except ValueError: continue
        assert h55_rest_literal_read(reader_text, fixture, line)
        assert not h55_rest_literal_read(reader_text, fixture + '.bad', line)
    if text is not None:
        assert h55_rest_conditional_patch(text, patch, 202)
        assert not h55_rest_conditional_patch(text, patch, 203)
        assert not h55_rest_conditional_patch(text, patch + '.bad', 202)
        assert not h55_rest_conditional_patch(text.replace('self.skipTest', 'self.assertTrue', 1), patch, 202)
        assert not h55_rest_conditional_patch(text.replace('"patch", "-p1"', '"other", "-p1"', 1), patch, 202)
    h55_rest_role_controls(env, synthetic, patch)


def h55_rest_role_controls(env, synthetic, patch):
    """Exercise role activation, refusal, stale pins, and source-only limits."""
    global H55_REST_REVIEWED
    commit, run, rejected, blob = (env[k] for k in ('commit', 'run', 'rejected', 'blob'))
    classifier, root = env['classifier'], env['root']
    target, reader = 'tests/rest-control/data.txt', 'tests/rest-control/reader.py'
    text = ("from pathlib import Path\nROOT = Path(__file__).resolve().parents[2]\n"
            "modules = (ROOT / 'tests/rest-control/data.txt').read_text().splitlines()\n"
            "print(modules)\n")
    repo = commit({target: 'item\n', reader: text}, 'rest source control')
    later = commit({'tests/rest-control/later.txt': 'later\n'}, 'rest source later')
    entry = {'kind': globals()['SOURCE_ONLY_KIND'], 'path': reader, 'input_revision': repo.ref,
             'source_blob': blob(repo, reader), 'command': ['python3', '-B', reader],
             'entry_line': max(classifier['entrypoint_lines'](text.encode())), 'purpose': 'Synthetic source entry.'}
    role = {'kind': H55_REST_KIND, 'path': target, 'input_revision': repo.ref,
            'source_blob': blob(repo, target), 'command': ['python3', '-B', reader],
            'reader': {'path': reader, 'blob': blob(repo, reader), 'line': 3}, 'purpose': 'Synthetic source role.'}
    saved = H55_REST_REVIEWED
    H55_REST_REVIEWED = frozenset({(target, role['source_blob'], reader, role['reader']['blob'], 3)})
    try:
        base_model, base = run(later, standalone=[entry])
        model, rows = run(later, standalone=[entry, role])
        assert base[target]['class'] != 'keep' and rows[target]['class'] == 'keep'
        result = model['entry_points'][H55_REST_PREFIX + target]
        assert result['source_only'] and result['validation_at_measured_revision']['status'] == 'unavailable'
        assert rows[target]['runner_chain']['edges'] == []
        assert set(model['entry_points']) - set(base_model['entry_points']) == {H55_REST_PREFIX + target}
        rejected(repo, 'unreviewed h55 fixture source', standalone=[entry, dict(role, source_blob='0' * 40)])
        rejected(repo, 'unsupported h55 fixture source invocation', standalone=[entry, dict(role, command=['python3', reader])])
        rejected(repo, 'entry root', standalone=[role])
        rejected(repo, 'invalid h55 fixture source role', standalone=[entry, dict(role, extra=True)])
        edited = commit({target: 'changed\n'}, 'rest source stale')
        assert H55_REST_PREFIX + target not in run(edited, standalone=[entry, role])[0]['entry_points']
        rejected(edited, 'source mismatch', standalone=[entry, dict(role, input_revision=edited.ref)])
        # The conditional branch is activated in the graph without ever
        # executing the test or requiring the external coordinator snapshot.
        patch_target = 'tests/rest-control/poll.patch'
        patch_reader = 'tests/rest-control/test_patch.py'
        patch_text = synthetic.replace(patch, patch_target)
        patch_repo = commit({patch_target: 'synthetic patch\n', patch_reader: patch_text}, 'conditional patch source')
        unit = {'kind': 'unittest', 'path': patch_reader, 'input_revision': patch_repo.ref,
                'source_blob': blob(patch_repo, patch_reader), 'command': ['python3', '-B', patch_reader]}
        patch_role = {'kind': H55_REST_KIND, 'path': patch_target, 'input_revision': patch_repo.ref,
                      'source_blob': blob(patch_repo, patch_target), 'command': ['python3', '-B', patch_reader],
                      'reader': {'path': patch_reader, 'blob': blob(patch_repo, patch_reader), 'line': 202},
                      'purpose': 'Synthetic conditional input.'}
        H55_REST_REVIEWED = H55_REST_REVIEWED | {(patch_target, patch_role['source_blob'], patch_reader,
                                                  patch_role['reader']['blob'], 202)}
        before = run(patch_repo, standalone=[unit])[1]
        model, after = run(patch_repo, standalone=[unit, patch_role])
        assert before[patch_target]['class'] != 'keep' and after[patch_target]['class'] == 'keep'
        assert model['entry_points'][H55_REST_PREFIX + patch_target]['source_only']
        assert after[patch_target]['runner_chain']['edges'] == []
        rejected(patch_repo, 'entry root', standalone=[patch_role])
        wrong = dict(patch_role, reader=dict(patch_role['reader'], line=203))
        rejected(patch_repo, 'unreviewed h55 fixture source', standalone=[unit, wrong])
        patch_changed = commit({patch_target: 'other patch\n'}, 'conditional patch stale')
        assert H55_REST_PREFIX + patch_target not in run(patch_changed, standalone=[unit, patch_role])[0]['entry_points']
    finally:
        H55_REST_REVIEWED = saved
        classifier['git'](root, 'rm', '-q', '-r', '--ignore-unmatch', '--', 'tests/rest-control')
        classifier['git'](root, '-c', 'user.name=Control', '-c', 'user.email=control@example.invalid',
                          'commit', '-qm', 'rest source controls removed')


globals()['register_source_role'](H55_REST_KIND, h55_rest_root, late=True)
globals()['FORM_CONTROLS'].append(h55_rest_controls)
