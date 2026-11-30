# H3009: opt-in source retention for individually reviewed bounded native-loop
# inputs. Loaded only through registry.py. Fifteen test sources reviewed
# individually from x1e's published H3009 handoff; the sixteenth loop input is
# production Solidity/Frontend/Static/Closure.lean, not admitted as a new root.
#
# Row: kind, path, source_blob, input_revision (full commit), command (the
# driver's bare python3 -B entry prefix), driver {path, blob, line}, bindings
# (ordered {path, blob, line} invocation/import provenance), purpose.
# The reviewed tuple pins every source and provenance location. A kept driver
# entry establishes source identity only; guards, external inputs, environment,
# prerequisites and success are NOT evaluated or certified by this role.
# Changed historical objects are stale; changed current claims are refused.
# No execution, pass, read-anchor, helper, import, output, proof or runtime credit.
# No fragment rows, default roots, exclusions, guards or caps are changed.
H62_NATIVE_AUDIT_KIND = 'h62-native-audit-input-role'
H62_NATIVE_AUDIT_PREFIX = 'h62-native-audit-input:'
# Reviewed at 929a4c1997a2ecb12c9abac6bcac14867642ae7c against x1e handoff
# f957a9666cfd300795ed7a068557c8ef758cc9f8 (coordinator evidence commit
# 0e6ae4f247a14bcf707b7d9571e8bc02335851a4, checkpoint/native-audit-typing-bindings.json).
# check_closure.py:198 enters main; ROOT:17 fixes cwd, TESTS:21 fixes the test
# prefix. The explicit list:65 passes each path unchanged through command:71
# to Popen:76, cwd=ROOT, env:63. No subprocess is launched here. Lean executable,
# -j1/--memory=11000/--tstack=131072, isolated -o, prerequisite/hash/version
# assertions, 4 GiB reserve and 120-second stop remain unchanged. Earlier guards
# and external artifacts can prevent all execution. No successful run assumed.
# Direct invocation, not import reachability, justifies each source below.
# Imports identify source context only: this role grants none of their credit.
H62_NATIVE_AUDIT_DRIVER = 'scripts/h62/item2/audit-typing/check_closure.py'
H62_NATIVE_AUDIT_DRIVER_BLOB = '20dc7fe5dcc3476f863f15c003d6b7456976a0b9'
H62_NATIVE_AUDIT_BINDINGS = tuple((H62_NATIVE_AUDIT_DRIVER, H62_NATIVE_AUDIT_DRIVER_BLOB, n)
                                 for n in (198, 71, 76))
# Per-case (test filename, exact source blob). All are literal inputs at line65.
H62_NATIVE_AUDIT_SOURCES = (
    # Reflection commands; imports Lean, no theorem/pass claim from reflection.
    ('DeclarationCensus', 'e30c8b629cb56f132b5a5dfecd2d223d7ac3e80a'),
    # Closure premise witnesses; imports the production Closure boundary.
    ('ClosureWitnesses', '14499dd00086e1b4447e43b7abf3b0d33edf84a1'),
    # Module census; imports Closure and DeclarationCensus, invokes #audit_module.
    ('ClosureCensus', '925e7b811138636d6b19468ad1b8a80aed12b0ca'),
    # Witness/axiom reports and negative fidelity control; imports DeclarationCensus/ClosureWitnesses.
    ('ClosureFidelity', 'abe043a2a8c7f6815eec9eaeec1c883a10144442'),
    # List premise bundles; imports Solidity.Typing.Values.
    ('ValuesListsWitnesses', 'd5eb97f2732dc10227a6736cce05b8c4bb6118ac'),
    # List census/fidelity and refusal control; imports Closure/DeclarationCensus/ValuesListsWitnesses.
    ('ValuesListsFidelity', 'd0ed9a7df8f7a2530a5c4fbae7df684e914d6a10'),
    # Default/rank bundles and infeasibility boundary; imports Solidity.Typing.Values.
    ('ValuesDefaultsWitnesses', 'af178d60efe27f47cce26a495688e8cce3ac6cf5'),
    # Default fidelity and negative premise control; imports DeclarationCensus/ValuesDefaultsWitnesses.
    ('ValuesDefaultsFidelity', 'ed6a730cb80dd59a0352bb8c14e8a6e168ff2152'),
    # Supported static units and rejection boundaries; imports Certificates/UnitsExamples.
    ('UnitsSuccess', 'a49fa73f02744c0f116bd508da66a08c19939b68'),
    # Units full-input/axiom reports; imports DeclarationCensus/UnitsSuccess.
    ('UnitsSuccessFidelity', '8c7277decd4d376f2dbffffb562ec13f3ad79fe0'),
    # Monotonicity/decision bundles and infeasible inputs; imports ValuesDefaultsWitnesses.
    ('ValuesHeredWitnesses', 'cd688bf1209d72fe8108092c7c29d3abd8a330d2'),
    # Hereditary fidelity/reports and negative bundle control; imports DeclarationCensus/ValuesHeredWitnesses.
    ('ValuesHeredFidelity', '1a2d1ba14c56eacabd29e5a67d341f8f20e5077a'),
    # Strip/delete/overlay bundles and rejection boundary; imports ValuesDefaultsWitnesses.
    ('ValuesOpsWitnesses', '70b67ff82783695629193b5126b007c8a1023f2b'),
    # Operation fidelity/reports and negative bundle control; imports DeclarationCensus/ValuesOpsWitnesses.
    ('ValuesOpsFidelity', 'b75491689787ef7b826b44851964b8bff656ff67'),
    # Committed generated census, directly consumed; imports DeclarationCensus plus sixteen
    # named Solidity frontend/typing modules. No regeneration or imported-module credit.
    ('ProvisionedCensus', 'abee62f5a449142448863a96b542456cee0eaf32'),
)
# (target, blob, driver, driver blob, loop line, ordered invocation provenance)
H62_NATIVE_AUDIT_REVIEWED = frozenset(
    ('tests/h62/item2/audit-typing/' + name + '.lean', blob,
     H62_NATIVE_AUDIT_DRIVER, H62_NATIVE_AUDIT_DRIVER_BLOB, 65, H62_NATIVE_AUDIT_BINDINGS)
    for name, blob in H62_NATIVE_AUDIT_SOURCES)


def _h62_audit_shared(name): return globals()[name]


def _h62_audit_key(entry):
    driver = entry['driver']
    return (entry['path'], entry['source_blob'], driver['path'], driver['blob'], driver['line'],
            tuple((f['path'], f['blob'], f['line']) for f in entry['bindings']))


def h62_native_audit_root(classifier, graph, catalog, entry):
    """Retain only an exact reviewed source/provenance tuple, without a run."""
    required = {'kind', 'path', 'source_blob', 'input_revision', 'command', 'driver', 'bindings', 'purpose'}
    if (set(entry) != required or entry['kind'] != H62_NATIVE_AUDIT_KIND
            or not all(isinstance(entry[k], str) for k in ('path', 'source_blob', 'purpose'))
            or not entry['path'].endswith('.lean') or not entry['purpose'].strip()
            or not isinstance(entry['driver'], dict) or not isinstance(entry['bindings'], list)):
        raise ValueError('invalid H62 native audit input role')
    frames = [entry['driver']] + entry['bindings']
    if any(not isinstance(f, dict) or set(f) != {'path', 'blob', 'line'}
           or not all(isinstance(f[k], str) for k in ('path', 'blob'))
           or not classifier['hex_pin'](f['blob'], 40)
           or type(f['line']) is not int or f['line'] < 1 for f in frames):
        raise ValueError('invalid H62 native audit provenance')
    p, revision, driver = entry['path'], entry['input_revision'], entry['driver']
    if not isinstance(revision, str) or not classifier['hex_pin'](revision, 40):
        raise ValueError('H62 native audit requires a full commit revision')
    if entry['command'] != ['python3', '-B', driver['path']]:
        raise ValueError('unsupported H62 native audit entry prefix')
    if _h62_audit_key(entry) not in H62_NATIVE_AUDIT_REVIEWED:
        raise ValueError('unreviewed H62 native audit input: ' + p)
    if any(e is not entry and e.get('path') == p and e.get('input_revision') == revision
           for e in catalog['standalone']):
        raise ValueError('conflicting standalone definitions: ' + p)
    pins = [(p, entry['source_blob'])] + [(f['path'], f['blob']) for f in frames]
    repo = graph.repo
    if not _h62_audit_shared('_role_current')(classifier, repo, catalog, entry, pins): return
    if any(repo.tree[q][0] not in ('100644', '100755') for q, _ in pins):
        raise ValueError('unsupported H62 native audit object mode')
    _h62_audit_shared('_check_lines')(repo, frames)
    if any(classifier['excluded'](q) for q, _ in pins): return
    if not _h62_audit_shared('_entry_root')(graph, driver['path'], driver['blob']):
        if revision == repo.ref: raise ValueError('H62 native audit lacks kept driver source')
        return
    if any(root['path'] == p for root in graph.roots.values()): return
    identity = H62_NATIVE_AUDIT_PREFIX + p
    graph.root(p, 'reviewed H62 native audit input source role',
               _h62_audit_shared('shlex').join(entry['command']), driver['path'], driver['line'], root_id=identity)
    if identity not in graph.roots: return
    graph.roots[identity].update(source_only=True, source_blob=entry['source_blob'],
        program_role=H62_NATIVE_AUDIT_KIND, source_declaration_revision=revision,
        driver=dict(driver), bindings=[dict(f) for f in entry['bindings']], purpose=entry['purpose'],
        validation_at_measured_revision={'status': 'unavailable', 'command': entry['command'],
            'reason': 'Exact source and invocation/import provenance only; no demonstrated invocation. '
                      'No execution, pass, read-anchor, helper, import, output, proof or runtime credit.'})


def h62_native_audit_controls(env):
    """Synthetic role controls; never populate or infer production bindings."""
    global H62_NATIVE_AUDIT_REVIEWED
    commit, run, rejected, blob = (env[k] for k in ('commit', 'run', 'rejected', 'blob'))
    driver, target, helper = 'tests/h62control.py', 'tests/H62Control.lean', 'tests/H62Helper.lean'
    text, lean = 'print("source only")\n', '#eval 1\n'
    repo = commit({driver: text, target: lean, helper: lean}, 'H62 native audit controls')
    frame = lambda p: {'path': p, 'blob': blob(repo, p), 'line': 1}
    role = {'kind': H62_NATIVE_AUDIT_KIND, 'path': target, 'source_blob': blob(repo, target),
            'input_revision': repo.ref, 'command': ['python3', '-B', driver],
            'driver': frame(driver), 'bindings': [frame(helper)], 'purpose': 'Synthetic source retention.'}
    source = {'kind': _h62_audit_shared('SOURCE_ONLY_KIND'), 'path': driver, 'input_revision': repo.ref,
              'source_blob': blob(repo, driver), 'command': ['python3', '-B', driver], 'entry_line': 1,
              'purpose': 'Synthetic driver source.'}
    saved = H62_NATIVE_AUDIT_REVIEWED
    assert len(saved) == len(H62_NATIVE_AUDIT_SOURCES) == 15
    assert all(r[0].startswith('tests/h62/item2/audit-typing/') for r in saved)
    try:
        H62_NATIVE_AUDIT_REVIEWED = frozenset({_h62_audit_key(role)})
        base_model, base = run(repo, standalone=[source])
        model, rows = run(repo, standalone=[source, role])
        identity = H62_NATIVE_AUDIT_PREFIX + target
        root = model['entry_points'][identity]
        assert rows[target]['class'] == 'keep' and root['source_only']
        assert root['validation_at_measured_revision']['status'] == 'unavailable'
        assert 'derived_from' not in root and root['program_role'] == H62_NATIVE_AUDIT_KIND
        assert {k: v for k, v in model['entry_points'].items() if k != identity} == base_model['entry_points']
        assert all(_h62_audit_shared('canonical')(r) == _h62_audit_shared('canonical')(base[q])
                   for q, r in rows.items() if q != target)
        graph = type('H62AuditControlGraph', (), {'roots': model['entry_points']})()
        assert _h62_audit_shared('_anchor_root')(graph, identity, [frame(target)]) == (None, None)
        for change, message in (({'extra': True}, 'invalid H62'), ({'purpose': ' '}, 'invalid H62'),
                ({'command': ['python3', driver]}, 'unsupported H62'),
                ({'path': helper}, 'unreviewed H62'), ({'source_blob': '0' * 40}, 'unreviewed H62'),
                ({'input_revision': 'HEAD'}, 'full commit revision'),
                ({'driver': dict(role['driver'], line=True)}, 'invalid H62'),
                ({'driver': dict(role['driver'], line=2)}, 'unreviewed H62'),
                ({'driver': dict(role['driver'], blob='0' * 40)}, 'unreviewed H62'),
                ({'bindings': []}, 'unreviewed H62'),
                ({'bindings': [dict(frame(helper), line=2)]}, 'unreviewed H62'),
                ({'bindings': [dict(frame(helper), extra=True)]}, 'invalid H62')):
            rejected(repo, message, standalone=[source, dict(role, **change)])
        rejected(repo, 'conflicting standalone', standalone=[source, role, dict(role, purpose='Other')])
        rejected(repo, 'lacks kept driver source', standalone=[role])
        later = commit({'tests/h62later.txt': 'later\n'}, 'H62 audit later')
        assert run(later, standalone=[role])[1][target]['class'] != 'keep'
        assert run(later, standalone=[source, role])[1][target]['class'] == 'keep'
        for path, value, original in ((target, '#eval 2\n', lean),
                                      (driver, text + '# changed\n', text), (helper, '#eval 2\n', lean)):
            changed = commit({path: value}, 'H62 audit changed binding')
            assert run(changed, standalone=[source, role])[1][target]['class'] != 'keep'
            rejected(changed, 'source mismatch', standalone=[dict(role, input_revision=changed.ref)])
            commit({path: original}, 'H62 audit restored binding')
        H62_NATIVE_AUDIT_REVIEWED = frozenset()
        rejected(repo, 'unreviewed H62', standalone=[source, role])
    finally: H62_NATIVE_AUDIT_REVIEWED = saved
    rejected(repo, 'unreviewed H62', standalone=[source, role])


_h62_audit_shared('register_source_role')(H62_NATIVE_AUDIT_KIND, h62_native_audit_root, late=True)
_h62_audit_shared('FORM_CONTROLS').append(h62_native_audit_controls)
