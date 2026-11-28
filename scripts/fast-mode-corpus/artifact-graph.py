#!/usr/bin/env python3
"""Independently derive verify-build's selectedArtifacts and buildInputs.

Usage: python fm-artifact-derivation.py --self-test
       python fm-artifact-derivation.py ROOT INPUT_LEAN LEAN_PREFIX
The real mode invokes lake setup-file and query; hold the repository writer lock.
"""
import hashlib, json, os, pathlib, shutil, subprocess, sys, unittest
from unittest.mock import patch


def digest(path):
    h = hashlib.sha256()
    with pathlib.Path(path).open('rb') as f:
        for data in iter(lambda: f.read(1024 * 1024), b''):
            h.update(data)
    return h.hexdigest()


def resolve_path(path):
    return str(pathlib.Path(path).resolve())


def roles(paths):
    result = {}
    for item in paths:
        path = resolve_path(item)
        role = pathlib.Path(path).name.partition('.')[2]
        if not role or role in result:
            raise ValueError('ambiguous native import artifact role')
        result[role] = path
    return result


def derive_selected(runtime, queries, read_bytes=None, hash_file=digest):
    """queries maps module to [queried C, queried olean]."""
    read_bytes = read_bytes or (lambda p: pathlib.Path(p).read_bytes())
    if not runtime or set(runtime) != set(queries):
        raise ValueError('native runtime import closure differs')
    selected = {}
    frozen = {resolve_path(pair[1]): hash_file(resolve_path(pair[1]))
              for pair in queries.values() if isinstance(pair, list) and len(pair) == 2}
    for module in sorted(runtime):
        if not module.startswith('Solidity.'):
            raise ValueError('unexpected module')
        pair = queries[module]
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError('expected paired C and olean facets')
        cpath, opath = map(resolve_path, pair)
        if not cpath.endswith('.c'):
            raise ValueError('C artifact is not C')
        for path in (cpath, opath):
            selected[path] = hash_file(path)
        expected = roles([opath])
        actual = roles(runtime[module])
        if set(expected) != set(actual):
            raise ValueError('native runtime artifact roles differ')
        for role, path in actual.items():
            raw = read_bytes(path)
            if hashlib.sha256(raw).hexdigest() != frozen[expected[role]]:
                raise ValueError('native runtime artifact contents differ')
            selected[path] = hashlib.sha256(raw).hexdigest()
    if any(hash_file(path) != expected for path, expected in selected.items()):
        raise ValueError('selected artifacts changed during discovery')
    return selected


def derive_build_inputs(root, prefix, cc=None, hash_file=digest):
    root, prefix = pathlib.Path(root).resolve(), pathlib.Path(prefix).resolve()
    cc = cc if cc is not None else shutil.which(os.environ.get('CC', 'cc'))
    if not cc:
        raise ValueError('C compiler not found')
    paths = [root / p for p in ('scripts/verify-build.py', 'scripts/verify_artifacts.py',
        'scripts/direct-runtime-closure.py', 'web/browser/direct-bridge.c',
        'lean-toolchain', 'lakefile.toml')]
    # The builder uses Path(cc), without resolving a possible symlink.
    paths += [pathlib.Path(cc)]
    paths += [prefix / 'bin' / n for n in ('lean', 'lake', 'leanc', 'clang', 'ld.lld', 'llvm-ar')]
    paths += sorted((prefix / 'include').rglob('*.h'))
    paths += sorted((prefix / 'lib').rglob('*.a'))
    return {str(path): hash_file(path) for path in sorted(set(paths))}


def derive_from_lake(root, input_lean, prefix):
    root, prefix = pathlib.Path(root).resolve(), pathlib.Path(prefix).resolve()
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    for override in ('LEAN_CC', 'LEAN_SYSROOT', 'CPATH', 'C_INCLUDE_PATH',
                     'CPLUS_INCLUDE_PATH', 'LIBRARY_PATH', 'COMPILER_PATH'):
        if env.get(override):
            raise ValueError('unapproved compiler override: ' + override)
    lake = str(prefix / 'bin/lake')
    def call(args):
        return subprocess.check_output([lake, '--quiet', *args], cwd=root, env=env, text=True, timeout=1800, stderr=subprocess.PIPE)
    setup = json.loads(call(['setup-file', str(pathlib.Path(input_lean).resolve())]))
    runtime = setup['importArts']
    modules = sorted(runtime)
    if not modules or any(not m.startswith('Solidity.') for m in modules):
        raise ValueError('unexpected ordinary native import closure')
    args = [m + ':' + facet for m in modules for facet in ('c', 'olean')]
    outputs = call(['query', *args]).splitlines()
    if len(outputs) != len(args):
        raise ValueError('unexpected artifact query count')
    queries = {m: outputs[2*i:2*i+2] for i, m in enumerate(modules)}
    return {'selectedArtifacts': derive_selected(runtime, queries),
            'buildInputs': derive_build_inputs(root, prefix),
            'modules': modules, 'cPaths': {m: resolve_path(queries[m][0]) for m in modules},
            'oleanPaths': {m: resolve_path(queries[m][1]) for m in modules},
            'importArts': {m: sorted(resolve_path(p) for p in runtime[m]) for m in modules},
            'compilerCommand': shutil.which(env.get('CC', 'cc'))}


class SelfTest(unittest.TestCase):
    def test_aliases_and_hashes(self):
        blobs = {'/tmp/fm-a/Mod.c': b'C', '/tmp/fm-a/Mod.olean': b'O',
                 '/tmp/fm-b/Mod.olean': b'O'}
        h = lambda p: hashlib.sha256(blobs[str(p)]).hexdigest()
        selected = derive_selected({'Solidity.X': ['/tmp/fm-b/Mod.olean']},
                                   {'Solidity.X': ['/tmp/fm-a/Mod.c', '/tmp/fm-a/Mod.olean']},
                                   read_bytes=blobs.__getitem__, hash_file=h)
        self.assertEqual(set(selected), set(blobs))
        self.assertEqual(selected['/tmp/fm-b/Mod.olean'], hashlib.sha256(b'O').hexdigest())
        blobs['/tmp/fm-b/Mod.olean'] = b'wrong'
        with self.assertRaisesRegex(ValueError, 'contents differ'):
            derive_selected({'Solidity.X': ['/tmp/fm-b/Mod.olean']},
                            {'Solidity.X': ['/tmp/fm-a/Mod.c', '/tmp/fm-a/Mod.olean']},
                            read_bytes=blobs.__getitem__, hash_file=h)

    def test_missing_extra_roles_and_modules(self):
        with self.assertRaisesRegex(ValueError, 'closure differs'):
            derive_selected({'Solidity.X': []}, {}, read_bytes=lambda p: b'', hash_file=lambda p: '')
        with self.assertRaisesRegex(ValueError, 'roles differ'):
            derive_selected({'Solidity.X': ['/tmp/fm-b/Mod.olean.private']},
                            {'Solidity.X': ['/tmp/fm-a/Mod.c', '/tmp/fm-a/Mod.olean']},
                            read_bytes=lambda p: b'', hash_file=lambda p: '')
        with self.assertRaisesRegex(ValueError, 'ambiguous'):
            roles(['/tmp/fm-a/Mod.olean', '/tmp/fm-b/Mod.olean'])


if __name__ == '__main__':
    if sys.argv[1:] == ['--self-test']:
        unittest.main(argv=[sys.argv[0]])
    elif len(sys.argv) == 4:
        print(json.dumps(derive_from_lake(*sys.argv[1:]), indent=2, sort_keys=True))
    else:
        raise SystemExit('usage: fm-artifact-derivation.py --self-test | ROOT INPUT_LEAN LEAN_PREFIX')
