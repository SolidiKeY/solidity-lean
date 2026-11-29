# H2612: source-only roles for two reviewed H55 fixture lists.
# Opt-in per exact tuple: the literal read and the source entry root must hold.
# This grants no execution, read-anchor, pass, output, proof or runtime credit.
import ast
import shlex

H55_REST_KIND = 'h55-rest-fixture-source'
H55_REST_PREFIX = 'h55-rest-fixture:'
# (fixture, fixture blob, reader, reader blob, read line)
H55_REST_REVIEWED = frozenset({
    ('tests/h55/shared-fixtures/backend-remaining-modules.txt', '9c4a0d859d55ff4e8634255d0d87884fd2b96c9f',
     'scripts/h55/shared-fixtures/generate_backend_remaining_audits.py', '36588e518f149d5601a967d52814a99425f9bccd', 8),
    ('tests/h55/shared-fixtures/g19-exec-modules.txt', 'cd3cdabcd21416a50de1a7f463fbd58825e0e136',
     'scripts/h55/shared-fixtures/generate_g19_exec_audits.py', 'd596cfc08ad447d7cc1742d06cdfac4b2d6e25c0', 8),
})


def h55_rest_literal_read(text, target, line):
    """Match the reviewed unconditional top-level ROOT-relative read."""
    try:
        tree = ast.parse(text)
        expected = ast.dump(ast.parse("modules = (ROOT / %r).read_text().splitlines()" % target).body[0])
    except (SyntaxError, ValueError, RecursionError):
        return False
    return any(n.lineno == line and ast.dump(n) == expected for n in tree.body)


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
            or not h55_rest_literal_read(repo.texts[r], p, line)):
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
            'reason': 'Reviewed source binding only; no execution, read-anchor, pass, output, proof or runtime credit.'}})


def h55_rest_controls(env):
    assert len(H55_REST_REVIEWED) == 2
    sample = "modules = (ROOT / 'tests/h55/shared-fixtures/a.txt').read_text().splitlines()\n"
    target = 'tests/h55/shared-fixtures/a.txt'
    assert h55_rest_literal_read(sample, target, 1)
    assert not h55_rest_literal_read(sample, target, 2)
    assert not h55_rest_literal_read(sample, target + 'x', 1)
    assert not h55_rest_literal_read('if False:\n    ' + sample, target, 2)
    assert not h55_rest_literal_read(sample.replace('ROOT', 'OTHER'), target, 1)
    assert not h55_rest_literal_read(sample.replace('read_text()', 'write_text("x")'), target, 1)
    assert not h55_rest_literal_read('def bad(:\n', target, 1)


globals()['register_source_role'](H55_REST_KIND, h55_rest_root, late=True)
globals()['FORM_CONTROLS'].append(h55_rest_controls)
