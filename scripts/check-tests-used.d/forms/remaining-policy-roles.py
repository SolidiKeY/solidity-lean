# H3049 / Q-H62-REFUSED-POLICY-04. Source-retention only; no execution/pass/proof credit.
# Owner manifest SHA256 a48f9d4ac0f2d993c881433aad839fd4015ecd036fa0aa545325fb27f8bbce90,
# x1e checkpoint 991c67eafcab82712d9a0a66525c2eb13301fa9f, fixed census REV
# 296a622f08ed0d6dfde8a634993baadc0741a4a1. Reviewed against assigned base 361a787e8bec027bdcee5786c5cd8611e781af3a.
# Five accepted source bindings, independently reviewed:
# - Three adjacent toolchain pins: exact existing declared Lake package root,
#   cwd/command/module and toolchain metadata, plus exact config/module blobs.
#   Declared commands are not demonstrated invocations or successful elaboration.
# - Retry policy: diagnostic's exact default project, permitted-project guard,
#   freshness artifact paths, MCP project/build and expected .olean binding.
#   Only its /.lake/ rule is justified; overrides and MCP success are not certified.
# - Precompiles policy: unittest entry imports ROOT through successor_acceptance
#   and census, then names successor-evidence and creates a temporary directory
#   there. Prerequisites, import-time checks and external receipts stay unevaluated.
#   Only /successor-evidence/ is justified, not /successor-delivery/.
# Nine remain unresolved, not non-use findings:
# - closure-project/.gitignore: declared package alone supplies no exact output
#   writer; retry's diagnostic allowed-project set excludes this older project.
# - audit-evm-compiler/.gitignore: check_memory_premises emits artifacts beneath
#   external evidence and rejects repository-local evidence; imports target scripts.
# - g52-differential/.gitignore: test imports target scripts, not tests siblings;
#   no bytecode-enabled tests-directory producer was bound.
# - migrate-backend/.gitignore: proposed Lean output paths are unbound CLI inputs;
#   named rules alone establish no writer; Python imports target scripts.
# - migrate-corpus/.gitignore: InterfaceProbe output argument is unbound.
# - migrate-frontend, migrate-solkey, migrate-testsuite .gitignore: kept tests
#   use -B and import scripts modules; no tests-directory cache producer bound.
# - audit-language/resume.json: optional --continuation-state has no default;
#   continuation/resume.json is an archive member name, not an input binding.
# No defaults, exclusions, guards, caps, fragment rows or shared files changed.
# Tuple: target, blob, command, operation, ordered (path, blob, line) bindings.
RP_KIND = 'remaining-policy-source-role'
RP_PREFIX = 'remaining-policy-source:'
RP_SECTION = 'remaining_policy_sources'
RP_REVIEWED = frozenset([('tests/h62/item1/packet-panic/closure-project/lean-toolchain',
  'a6aff065db2882c535684f8c5bcd4f16e9a23915',
  ('LEAN_NUM_THREADS=1', 'lake', 'build', 'PanicBytes'),
  'declared-project-toolchain',
  (('tests/h62/item1/packet-panic/closure-project/lakefile.toml', '29ec34b8e120636df55b04c718c0e8ceb68ee20f', 12),
   ('tests/h62/item1/packet-panic/PanicBytes.lean', '73e17508eea91c1b7ad528b793259b123357a968', 1))),
 ('tests/h62/item1/packet-panic/closure-project-retry/lean-toolchain',
  'a6aff065db2882c535684f8c5bcd4f16e9a23915',
  ('LEAN_NUM_THREADS=1', 'lake', 'build', 'PanicBytes'),
  'declared-project-toolchain',
  (('tests/h62/item1/packet-panic/closure-project-retry/lakefile.toml',
    '29ec34b8e120636df55b04c718c0e8ceb68ee20f',
    12),
   ('tests/h62/item1/packet-panic/PanicBytes.lean', '73e17508eea91c1b7ad528b793259b123357a968', 1))),
 ('tests/h62/item4/generic-p10/lean-toolchain',
  'c00a53503cc3cc776c290056ed21ce7e5d80b083',
  ('LEAN_NUM_THREADS=1', 'lake', 'build', 'GenericP10'),
  'declared-project-toolchain',
  (('tests/h62/item4/generic-p10/lakefile.toml', '338f28a5037a5e873c0287730586a1ea5401fff9', 12),
   ('tests/h62/item4/generic-p10/GenericP10.lean', '88d1de197b5066278aa538c9c1b1300d1d569904', 1))),
 ('tests/h62/item1/packet-panic/closure-project-retry/.gitignore',
  '47e7243480aa13a5a4fa0087b6abef92928e8d3b',
  ('python3', '-B', 'scripts/h62/item1/packet-panic/mcp_serial_diagnostic.py'),
  'conditional-default-project-git-policy',
  (('scripts/h62/item1/packet-panic/mcp_serial_diagnostic.py', '105adcb31443cb82afdb5e9cb8797278c733a248', 21),
   ('scripts/h62/item1/packet-panic/mcp_serial_diagnostic.py', '105adcb31443cb82afdb5e9cb8797278c733a248', 24),
   ('scripts/h62/item1/packet-panic/mcp_serial_diagnostic.py', '105adcb31443cb82afdb5e9cb8797278c733a248', 26),
   ('scripts/h62/item1/packet-panic/mcp_serial_diagnostic.py', '105adcb31443cb82afdb5e9cb8797278c733a248', 17),
   ('scripts/h62/item1/packet-panic/diagnostic_policy.py', '201ee352f143a3881e52e0544ffdcd93cb403664', 14),
   ('scripts/h62/item1/packet-panic/diagnostic_policy.py', '201ee352f143a3881e52e0544ffdcd93cb403664', 15),
   ('scripts/h62/item1/packet-panic/mcp_serial_diagnostic.py', '105adcb31443cb82afdb5e9cb8797278c733a248', 37),
   ('scripts/h62/item1/packet-panic/mcp_serial_diagnostic.py', '105adcb31443cb82afdb5e9cb8797278c733a248', 87),
   ('scripts/h62/item1/packet-panic/mcp_serial_diagnostic.py', '105adcb31443cb82afdb5e9cb8797278c733a248', 93),
   ('scripts/h62/item1/packet-panic/mcp_serial_diagnostic.py', '105adcb31443cb82afdb5e9cb8797278c733a248', 102))),
 ('tests/h62/item2/audit-precompiles/.gitignore',
  '2e6fae61582ca0c651a15e263acebb7a474a3c95',
  ('python3', '-B', 'scripts/h62/item2/audit-precompiles/test_successor_acceptance.py'),
  'conditional-temporary-directory-git-policy',
  (('scripts/h62/item2/audit-precompiles/test_successor_acceptance.py',
    'a44c21052e9734018f922ff4dc7d9c68f4dafa87',
    78),
   ('scripts/h62/item2/audit-precompiles/test_successor_acceptance.py',
    'a44c21052e9734018f922ff4dc7d9c68f4dafa87',
    4),
   ('scripts/h62/item2/audit-precompiles/successor_acceptance.py', 'd3c1b15e0e63f6455fea83b6bf6bccfe8637d09d', 4),
   ('scripts/h62/item2/audit-precompiles/census.py', 'f85a629ef472f0557fd1231a3f0b9aafe0a29de6', 16),
   ('scripts/h62/item2/audit-precompiles/test_successor_acceptance.py',
    'a44c21052e9734018f922ff4dc7d9c68f4dafa87',
    5),
   ('scripts/h62/item2/audit-precompiles/test_successor_acceptance.py',
    'a44c21052e9734018f922ff4dc7d9c68f4dafa87',
    8),
   ('scripts/h62/item2/audit-precompiles/test_successor_acceptance.py',
    'a44c21052e9734018f922ff4dc7d9c68f4dafa87',
    10)))])
RP_PROJECTS = {'tests/h62/item1/packet-panic/closure-project-retry/lean-toolchain': ('tests/h62/item1/packet-panic/closure-project-retry',
                                                                       'PanicBytes',
                                                                       'tests/h62/item1/packet-panic/PanicBytes.lean',
                                                                       'leanprover/lean4:v4.35.0'),
 'tests/h62/item1/packet-panic/closure-project/lean-toolchain': ('tests/h62/item1/packet-panic/closure-project',
                                                                 'PanicBytes',
                                                                 'tests/h62/item1/packet-panic/PanicBytes.lean',
                                                                 'leanprover/lean4:v4.35.0'),
 'tests/h62/item4/generic-p10/lean-toolchain': ('tests/h62/item4/generic-p10',
                                                'GenericP10',
                                                'tests/h62/item4/generic-p10/GenericP10.lean',
                                                'leanprover/lean4:v4.24.0')}
RP_GIT_MATCHES = {
    'tests/h62/item1/packet-panic/closure-project-retry/.gitignore':
        (1, '/.lake/', '.lake/build/lib/lean/PanicBytes.olean'),
    'tests/h62/item2/audit-precompiles/.gitignore':
        (1, '/successor-evidence/', 'successor-evidence/acceptance-source-role-control/receipt.json'),
}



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
    if (row['command'] not in (['python3', '-B', driver], ['bash', driver])
            and not (row['operation'] == 'declared-project-toolchain'
                     and isinstance(row['command'], list) and len(row['command']) == 4
                     and row['command'][:3] == ['LEAN_NUM_THREADS=1', 'lake', 'build']
                     and isinstance(row['command'][3], str))):
        raise ValueError('unsupported remaining policy entry prefix')
    if _rp_key(row) not in RP_REVIEWED:
        raise ValueError('unreviewed remaining policy source: ' + row['path'])


def _rp_entry(graph, row):
    if row['operation'] == 'declared-project-toolchain': return _rp_project_entry(graph, row)
    driver = row['bindings'][0]
    return any(root['path'] == driver['path']
               and root['command'] == _rp_shared('shlex').join(row['command'])
               and root.get('source_blob') == driver['blob'] and 'derived_from' not in root
               and not any(root.get(k) for k in ('python_import_role', 'program_form_role',
                                                'source_dependency_role', 'documentation_reference_role'))
               for root in graph.roots.values())


def _rp_project_entry(graph, row):
    reviewed = RP_PROJECTS.get(row['path'])
    if reviewed is None: return False
    directory, name, module, pin = reviewed
    config = directory + '/lakefile.toml'
    identity = 'lake-package:' + config + ':' + name + ':' + name
    root = graph.roots.get(identity, {})
    return (root.get('path') == config and root.get('kind') == 'Lean root'
            and root.get('location') == config + ':' + str(row['bindings'][0]['line'])
            and root.get('command') == _rp_shared('shlex').join(row['command'])
            and root.get('cwd') == directory and root.get('lake_package') == config
            and root.get('declared_module') == name and 'derived_from' not in root
            and not root.get('source_only') and row['bindings'][1]['path'] == module
            and root.get('toolchain') == {'path': row['path'], 'blob': row['source_blob'], 'pin': pin})


def _rp_git_match(classifier, graph, row):
    if row['path'] not in RP_GIT_MATCHES: return
    line, pattern, output = RP_GIT_MATCHES[row['path']]
    directory = row['path'].rsplit('/', 1)[0]; full = directory + '/' + output
    if full in graph.repo.tree or any(p.startswith(full + '/') for p in graph.repo.tree):
        raise ValueError('remaining policy output is tracked')
    if classifier['excluded'](full): raise ValueError('remaining policy output excluded')
    if _rp_shared('_ignored_by')(graph.repo, directory, output) != (row['path'], line, pattern):
        raise ValueError('remaining policy Git match differs')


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
    _rp_git_match(classifier, graph, row)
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


def remaining_policy_sources(classifier, graph, catalog, rows):
    # Runs after declared unittest and Lake roots; no new execution/read edges.
    local = dict(catalog, standalone=list(catalog['standalone']) + list(rows))
    for row in rows:
        remaining_policy_root(classifier, graph, local, row)


def _rp_control_runner(env):
    def run(repo, standalone=()):
        policies = [row for row in standalone if row.get('kind') == RP_KIND]
        entries = [row for row in standalone if row.get('kind') != RP_KIND]
        return env['run'](repo, consumers={RP_SECTION: policies}, standalone=entries)
    def rejected(repo, message, standalone=()):
        try: run(repo, standalone)
        except ValueError as error: assert message in str(error), (message, str(error))
        else: raise AssertionError('accepted remaining policy: ' + message)
    return run, rejected


def remaining_policy_controls(env):
    """Synthetic positive twin plus malformed, unreviewed and stale-source attacks."""
    global RP_REVIEWED
    commit, blob = env['commit'], env['blob']
    run, rejected = _rp_control_runner(env)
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
        rejected(repo, 'conflicting remaining_policy_sources', standalone=[source, row, dict(row, purpose='Duplicate')])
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


def remaining_policy_specific_controls(env):
    """Each production binding fails closed; native Git and package twins are exercised."""
    global RP_REVIEWED, RP_PROJECTS, RP_GIT_MATCHES
    classifier = env['classifier']
    for path, source_blob, command, operation, bindings in RP_REVIEWED:
        claim = dict(kind=RP_KIND, path=path, source_blob=source_blob, command=list(command),
                     operation=operation, input_revision='a' * 40, purpose='Mutation control',
                     bindings=[dict(path=p, blob=b, line=n) for p, b, n in bindings])
        for change in (dict(path=path + '.other'), dict(source_blob='0' * 40),
                       dict(operation=operation + '-other'), dict(bindings=claim['bindings'][:-1])):
            try: _rp_schema(classifier, dict(claim, **change))
            except ValueError: pass
            else: raise AssertionError('modified production policy admitted')
    commit, blob = env['commit'], env['blob']
    run, rejected = _rp_control_runner(env)
    saved = RP_REVIEWED, RP_PROJECTS, RP_GIT_MATCHES
    directory = 'tests/policy_declared_project'; config = directory + '/lakefile.toml'
    target = directory + '/lean-toolchain'; module = directory + '/PolicyControl.lean'
    try:
        repo = commit({config: 'name = "policy"\n[[lean_lib]]\nname = "PolicyControl"\n',
                       target: 'leanprover/lean4:v4.24.0\n', module: 'def x := 1\n'}, 'policy package control')
        frame = lambda p, n: dict(path=p, blob=blob(repo, p), line=n)
        row = dict(kind=RP_KIND, path=target, source_blob=blob(repo, target), input_revision=repo.ref,
                   command=['LEAN_NUM_THREADS=1', 'lake', 'build', 'PolicyControl'],
                   bindings=[frame(config, 3), frame(module, 1)], operation='declared-project-toolchain',
                   purpose='Synthetic declared project only.')
        RP_REVIEWED = frozenset({_rp_key(row)})
        RP_PROJECTS = {target: (directory, 'PolicyControl', module, 'leanprover/lean4:v4.24.0')}
        baseline, before = run(repo)
        model, rows = run(repo, standalone=[row])
        identity = RP_PREFIX + target
        assert rows[target]['class'] == 'keep' and model['entry_points'][identity]['source_only']
        assert model['entry_points'][identity]['validation_at_measured_revision']['status'] == 'unavailable'
        assert {k: v for k, v in model['entry_points'].items() if k != identity} == baseline['entry_points']
        assert all(r == before[p] for p, r in rows.items() if p != target)
        root_id = 'lake-package:' + config + ':PolicyControl:PolicyControl'
        root = model['entry_points'][root_id]
        for mutation in ({'cwd': '.'}, {'declared_module': 'Other'}, {'lake_package': 'other'},
                         {'toolchain': dict(root['toolchain'], blob='0' * 40)}, {'toolchain': {}},
                         {'location': config + ':1'}, {'source_only': True}, {'derived_from': 'x'},
                         {'command': 'lake build PolicyControl'}, {'kind': 'other'}, {'path': module}):
            graph = type('PolicyProjectControl', (), {'roots': {root_id: dict(root, **mutation)}})()
            assert not _rp_project_entry(graph, row)
        # A missing declared module cannot leave a usable toolchain declaration.
        changed = commit({config: 'name = "policy"\n'}, 'remove package target')
        assert run(changed, standalone=[row])[1][target]['class'] != 'keep'
        rejected(changed, 'source mismatch', standalone=[dict(row, input_revision=changed.ref)])
        # Git's isolated tree must select the exact reviewed positive rule.
        directory = 'tests/policy_git_control'; target = directory + '/.gitignore'
        driver = directory + '/driver.py'; output = 'cache/output.txt'
        repo = commit({target: '/cache/\n', driver: 'print("source")\n'}, 'policy Git control')
        row = dict(kind=RP_KIND, path=target, source_blob=blob(repo, target), input_revision=repo.ref,
                   command=['python3', '-B', driver], bindings=[frame(driver, 1)],
                   operation='synthetic-git-policy', purpose='Synthetic Git source retention.')
        source = dict(kind=_rp_shared('SOURCE_ONLY_KIND'), path=driver, source_blob=blob(repo, driver),
                      input_revision=repo.ref, command=row['command'], entry_line=1, purpose='Synthetic entry.')
        RP_REVIEWED = frozenset({_rp_key(row)}); RP_GIT_MATCHES = {target: (1, '/cache/', output)}
        model, rows = run(repo, standalone=[source, row])
        assert rows[target]['class'] == 'keep' and model['entry_points'][RP_PREFIX + target]['source_only']
        for match in ((2, '/cache/', output), (1, '/other/', output), (1, '/cache/', 'other/output.txt')):
            RP_GIT_MATCHES = {target: match}
            rejected(repo, 'Git match differs', standalone=[source, row])
        RP_GIT_MATCHES = {target: (1, '/cache/', output)}
        tracked = commit({directory + '/' + output: 'tracked\n'}, 'tracked policy output')
        rejected(tracked, 'output is tracked', standalone=[source, row])
        # Negation and an unmatched rule cannot count as use of this policy.
        for text in ('!/cache/\n', '/other/\n'):
            changed = commit({target: text}, 'changed policy rule')
            altered = dict(row, source_blob=blob(changed, target), input_revision=changed.ref)
            RP_REVIEWED = frozenset({_rp_key(altered)})
            RP_GIT_MATCHES = {target: (1, text.strip(), 'cache/untracked.txt')}
            rejected(changed, 'Git match differs', standalone=[source, altered])
        ancestor = repo.texts.get('tests/.gitignore', '')
        suppressed = commit({target: '/cache/\n', 'tests/.gitignore': ancestor + '\n/policy_git_control/\n'},
                            'ancestor suppresses child policy')
        RP_REVIEWED = frozenset({_rp_key(row)})
        RP_GIT_MATCHES = {target: (1, '/cache/', 'cache/untracked.txt')}
        rejected(suppressed, 'Git match differs', standalone=[source, row])
        commit({'tests/.gitignore': ancestor}, 'restore ancestor policy')
    finally:
        RP_REVIEWED, RP_PROJECTS, RP_GIT_MATCHES = saved


_rp_shared('register_consumer_section')(RP_SECTION, ('path', 'input_revision'), False, remaining_policy_sources)
_rp_shared('FORM_CONTROLS').append(remaining_policy_controls)
_rp_shared('FORM_CONTROLS').append(remaining_policy_specific_controls)
