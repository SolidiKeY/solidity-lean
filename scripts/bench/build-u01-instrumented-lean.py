#!/usr/bin/env python3
"""Stage a separate, pinned U01 observer SDK; never modify the stock SDK.

check verifies a pristine full upstream Git checkout. stage clones that exact
checkout into a NEW destination, checks hashes before transforms, and records an
immutable source/build descriptor. build is explicit, serial and writer-locked.
The 12GiB address-space cap is PER PROCESS, not aggregate process-tree RSS;
H232 host pre-gate remains the aggregate resource enforcement boundary.
Neither staging nor a successful build establishes U01 measurement acceptance.
Binary hashes/symbol and loaded-library checks belong in a separate build receipt;
they MUST NOT enter the source descriptor used as the compiled SDK identity.

Use a pristine upstream checkout at PIN and matching stock SDK. Put CMake, make,
cc and c++ explicitly on PATH. First run check --source PATH, then stage with
--source PATH --output NEW_PATH --observer scripts/bench/native --bootstrap-sdk
STOCK_PATH --mimalloc-source PINNED_MIMALLOC_PATH. inspect --output NEW_PATH verifies the staged descriptor and shows
exact commands. build --output NEW_PATH --timeout-seconds LIMIT uses the approved
build time limit; it does not select the resulting SDK for existing verifiers.

The compile-time option defaults OFF. Runtime opt-in requires
SOLKEY_U01_TELEMETRY, SOLKEY_U01_KERNEL_DIR and SOLKEY_U01_KERNEL_CONTEXT_SHA256.
The separate build uses direct src/STAGE=1 with a clean mimalloc v2.2.3 checkout
pinned by both tag object and peeled commit, and the hashed stock cadical binary.
It does not fetch build dependencies. Where libuv development files are absent,
--libuv-source supplies pristine v1.48.0 headers (the pinned SDK distribution recipe)
with the existing hashed stock lib/libuv.a through a checked stage-local .pc file.
This optional route records PKG_CONFIG_LIBDIR and uses an absolute static archive;
it never selects -luv or adds inherited pkg-config paths. Generated leanc retains
that absolute archive dependency. Version agreement is not archive provenance or
ABI/PIC/runtime validation; those remain explicit follow-up checks. The build subprocess environment is a
recorded PATH/HOME/LANG/LC_ALL whitelist plus fixed concurrency and hashed bash.
This is not a hermetic system-library/compiler build; actual binary and loaded
library receipts remain required. Native Linux x86_64/aarch64 only. Each worker touches its fixed3149824-byte sidecar
before READY, within existing RSS budgets. No slot growth or silent loss.

Required follow-up validation includes symbol uniqueness, loaded SDK identity,
Lean/runtime behavior, complete process/phase/clock/RSS supervision and all frozen
suite admission/oracles. Reject native-worker descendants unless independently
proven to have no pre-exec observation: fresh READY after exec can hide loss.
Neither OS exit nor valid sidecars establishes complete coverage. Stock SDK,
selected sources, skip annotations, statements, verdicts and budgets are unchanged.
"""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import resource
import re
import shutil
import signal
import subprocess
import time

PIN = '797c613eb9b6d4ec95db23e3e00af9ac6657f24b'
MIMALLOC_COMMIT = '94036de6fe20bfd8a73d4a6d142fcf532ea604d9'
MIMALLOC_TAG = 'd8791e5336c6c31966c8514b22a890fa01754a4a'
MIMALLOC_REL = 'build/mimalloc/src/mimalloc'
LIBUV_COMMIT = 'e9f29cb984231524e3931aa0ae2c5dae1a32884e'
LIBUV_TAG = '2afed16f6d377e22d1b1bbc6d209ee63a35eb3e0'
LIBUV_REL = 'dependencies/libuv'
HASHES = {
 'src/kernel/environment.cpp':'7dfa720bd86b5c7c3de2d5ae3ede19885e136cc1dcd5dd268dea5d56c67556f9',
 'src/kernel/CMakeLists.txt':'805030783f9117f935ee8a2d6ecea4f3fd3d5501f2483f903812c6fbb37ce507',
 'src/runtime/init_module.cpp':'c0efd8a649cf9aa0363622717e076e68ebd9e0a8b7dcf5491f135c3f58f75ccb',
 'src/runtime/CMakeLists.txt':'e6392297265658af5796dc3ec588420aca39047b04608d84903899403f49d32d',
}
OBSERVER = ('u01_kernel_observer.cpp','u01_kernel_observer.h')
LOCK = Path('/tmp/solidity-lean-feature-groups-20261025/writer.lock')


def require(ok, message):
    if not ok: raise ValueError(message)


def digest(data): return hashlib.sha256(data).hexdigest()
def digest_file(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as handle:
        for block in iter(lambda:handle.read(1024*1024),b''):h.update(block)
    return h.hexdigest()

def canonical(value): return json.dumps(value, sort_keys=True, separators=(',',':')).encode()
def run(args, **kw): return subprocess.check_output(args, **kw).decode().strip()
def git(source, *args): return run(['git','--no-optional-locks','-C',str(source),*args])


def once(text, old, new):
    require(text.count(old) == 1, 'pinned transform anchor is not unique')
    return text.replace(old, new, 1)


CMAKE_CONFIG = '''
# U01 observer: explicit OFF default; no non-native Linux fallback.
option(SOLKEY_U01_KERNEL_OBSERVER "Build bounded U01 admission observer" OFF)
if(SOLKEY_U01_KERNEL_OBSERVER)
  if(NOT CMAKE_SYSTEM_NAME STREQUAL "Linux" OR CMAKE_CROSSCOMPILING)
    message(FATAL_ERROR "U01 observer requires native Linux")
  endif()
  if(NOT CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|amd64|AMD64|aarch64|arm64)$")
    message(FATAL_ERROR "U01 observer architecture unsupported")
  endif()
  string(LENGTH "${SOLKEY_U01_SDK_ID}" U01_ID_LENGTH)
  if(NOT U01_ID_LENGTH EQUAL 64 OR NOT SOLKEY_U01_SDK_ID MATCHES "^[0-9a-f]+$")
    message(FATAL_ERROR "U01 observer requires its source descriptor SHA256")
  endif()
endif()
'''


def transform(path, data):
    require(path in HASHES and digest(data) == HASHES[path], 'upstream source hash mismatch: '+path)
    text = data.decode()
    if path == 'src/kernel/environment.cpp':
        text = once(text, '#include "kernel/quot.h"', '#include "kernel/quot.h"\n#include "runtime/u01_kernel_observer.h"')
        start = 'environment environment::add(declaration const & d, bool check) const {\n'
        prefix = '''#if defined(SOLKEY_U01_KERNEL_OBSERVER) && SOLKEY_U01_KERNEL_OBSERVER
    u01_kernel_observer_ensure_initialized();
    auto const u01_token = u01_kernel_observer_begin(check, static_cast<std::uint8_t>(d.kind()));
    try {
        environment u01_result = [&]() -> environment {
#endif
'''
        text = once(text, start, start+prefix)
        suffix = '''#if defined(SOLKEY_U01_KERNEL_OBSERVER) && SOLKEY_U01_KERNEL_OBSERVER
        }();
        u01_kernel_observer_end(u01_token, true);
        return u01_result;
    } catch (...) {
        u01_kernel_observer_end(u01_token, false);
        throw;
    }
#endif
'''
        anchor = '    lean_unreachable();\n}\n/*\naddDeclCore'
        text = once(text, anchor, '    lean_unreachable();\n'+suffix+'}\n/*\naddDeclCore')
    elif path == 'src/runtime/init_module.cpp':
        text = once(text, '#include "runtime/libuv.h"', '#include "runtime/libuv.h"\n#include "runtime/u01_kernel_observer.h"')
        anchor = 'extern "C" LEAN_EXPORT void lean_initialize_runtime_module() {\n'
        text = once(text, anchor, anchor+'    u01_kernel_observer_ensure_initialized();\n')
    elif path == 'src/kernel/CMakeLists.txt':
        text = CMAKE_CONFIG + text + '''
if(SOLKEY_U01_KERNEL_OBSERVER)
  target_compile_definitions(kernel PRIVATE SOLKEY_U01_KERNEL_OBSERVER=1)
endif()
'''
    else:
        text = CMAKE_CONFIG + text
        text = once(text, 'if (USE_MIMALLOC)', '''if(SOLKEY_U01_KERNEL_OBSERVER)
  list(APPEND RUNTIME_OBJS u01_kernel_observer.cpp)
endif()
if (USE_MIMALLOC)''')
        text += '''
if(SOLKEY_U01_KERNEL_OBSERVER)
  foreach(U01_RUNTIME_TARGET leanrt leanrt_initial-exec)
    target_compile_definitions(${U01_RUNTIME_TARGET} PRIVATE
      SOLKEY_U01_KERNEL_OBSERVER=1 SOLKEY_U01_SDK_ID="${SOLKEY_U01_SDK_ID}")
  endforeach()
endif()
'''
    return text.encode()


def verify_pristine(source):
    source = source.resolve(strict=True)
    require(git(source,'rev-parse','HEAD') == PIN, 'source HEAD is not pinned upstream commit')
    require(git(source,'status','--porcelain','--untracked-files=all','--ignored=matching') == '', 'source must be pristine')
    for path, sha in HASHES.items():
        require(digest((source/path).read_bytes()) == sha, 'source hash mismatch: '+path)
    return source


def file_identity(path):
    invocation = path.absolute()
    resolved = invocation.resolve(strict=True)
    require(resolved.is_file(), 'identity needs a regular file')
    return {'path':str(invocation),'resolvedPath':str(resolved),'sha256':digest_file(resolved)}


def dependency_identity(source):
    require(git(source,'rev-parse','HEAD') == MIMALLOC_COMMIT, 'mimalloc commit mismatch')
    require(git(source,'rev-parse','refs/tags/v2.2.3') == MIMALLOC_TAG, 'mimalloc tag object mismatch')
    require(git(source,'rev-parse','refs/tags/v2.2.3^{}') == MIMALLOC_COMMIT, 'mimalloc tag target mismatch')
    require(git(source,'status','--porcelain','--untracked-files=all','--ignored=matching') == '', 'mimalloc must be pristine')
    files = subprocess.check_output(['git','-C',str(source),'ls-files','-z']).split(b'\0')
    hashes = {}
    for raw in files:
        if not raw: continue
        name = os.fsdecode(raw)
        path = source/name
        hashes[name] = digest(os.fsencode(os.readlink(path))) if path.is_symlink() else digest_file(path)
    return {'repository':'https://github.com/microsoft/mimalloc.git','tag':'v2.2.3',
            'tagObject':MIMALLOC_TAG,'commit':MIMALLOC_COMMIT,'tree':git(source,'rev-parse','HEAD^{tree}'),
            'files':hashes}


def libuv_identity(source):
    source = source.resolve(strict=True)
    require(git(source, 'rev-parse', 'HEAD') == LIBUV_COMMIT, 'libuv commit mismatch')
    require(git(source, 'rev-parse', 'refs/tags/v1.48.0') == LIBUV_TAG, 'libuv tag object mismatch')
    require(git(source, 'rev-parse', 'refs/tags/v1.48.0^{}') == LIBUV_COMMIT, 'libuv peeled tag mismatch')
    require(not git(source, 'status', '--porcelain', '--untracked-files=all', '--ignored=matching'), 'libuv source is not pristine')
    headers = {}
    for path in sorted((source/'include').rglob('*')):
        require(not path.is_symlink(), 'libuv header symlink')
        if path.is_file(): headers[str(path.relative_to(source))] = digest_file(path)
        else: require(path.is_dir(), 'libuv special header file')
    require('include/uv.h' in headers and 'include/uv/version.h' in headers, 'libuv public headers missing')
    return {'repository':'https://github.com/libuv/libuv.git', 'tag':'v1.48.0',
            'tagObject':LIBUV_TAG, 'commit':LIBUV_COMMIT,
            'tree':git(source, 'rev-parse', 'HEAD^{tree}'), 'headers':headers}


def libuv_pc(output, config):
    archive = config['libuvArchive']['path']
    include = str(output/LIBUV_REL/'include')
    for value in (archive, include, str(output/'pkgconfig')):
        require(re.fullmatch(r'[A-Za-z0-9_./:+-]+', value), 'unsupported pkg-config path characters')
    return ('Name: libuv\nDescription: observed stock static archive with pinned source headers\n'
            'Version: 1.48.0\nLibs: '+archive+' -lpthread -ldl -lrt\nCflags: -I'+include+'\n').encode()


def reject_build_overrides(environ):
    exact = {'CC','CXX','CFLAGS','CXXFLAGS','CPPFLAGS','LDFLAGS','MAKEFILES','MAKEOVERRIDES',
             'MAKEFLAGS','MFLAGS','GNUMAKEFLAGS','CPATH','C_INCLUDE_PATH','CPLUS_INCLUDE_PATH',
             'LIBRARY_PATH','COMPILER_PATH','GCC_EXEC_PREFIX','BASH_ENV','ENV','SHELLOPTS','CDPATH'}
    prefixes = ('LAKE_','LEAN_','CMAKE_','PKG_CONFIG_','LD_','DYLD_','CCACHE_')
    normalized = {'LEAN_NUM_THREADS','CMAKE_BUILD_PARALLEL_LEVEL'}
    for key,value in environ.items():
        if key not in normalized and value and (key in exact or key.startswith(prefixes)):
            raise ValueError('unrecorded build override: '+key)


def stage(args):
    reject_build_overrides(os.environ)
    source = verify_pristine(args.source)
    mimalloc = dependency_identity(args.mimalloc_source)
    output = args.output.resolve()
    require(not output.exists() and not output.is_symlink(), 'stage destination must not exist')
    bootstrap = args.bootstrap_sdk.resolve(strict=True)
    require(run([str(bootstrap/'bin/lean'),'--githash']) == PIN, 'bootstrap SDK revision mismatch')
    observer = {name:(args.observer/name).read_bytes() for name in OBSERVER}
    patches = {path:transform(path,(source/path).read_bytes()) for path in HASHES}
    tools = {name:file_identity(Path(shutil.which(name) or '/nonexistent/'+name)) for name in ('cmake','make','cc','c++','pkg-config','bash')}
    config = {'generator':'Unix Makefiles','buildType':'Release','cxxStandard':14,
              'target':'all','stage':1,'jobs':1,'observer':True,'useMimalloc':True,'ccache':False,
              'bootstrapSdk':str(bootstrap),'sourceStageForwarding':'direct src with STAGE=1 and pinned PREV_STAGE',
              'environment':{'PATH':os.environ.get('PATH',''),'HOME':os.environ.get('HOME',''),'LANG':'C','LC_ALL':'C'},
              'cadical':file_identity(bootstrap/'bin/cadical'),
              'bootstrapLean':file_identity(bootstrap/'bin/lean'),'bootstrapLake':file_identity(bootstrap/'bin/lake'),
              'bootstrapLibraryInputs':{str(p.relative_to(bootstrap)):digest_file(p)
                for p in sorted((bootstrap/'lib').rglob('*')) if p.is_file()},
              'tools':tools}
    descriptor = {'schemaVersion':1,'kind':'u01-instrumented-sdk-source','upstreamCommit':PIN,
                  'builderSha256':digest(Path(__file__).read_bytes()),'originalSources':HASHES,'dependencies':{'mimalloc':mimalloc},
                  'patchedSources':{path:digest(data) for path,data in patches.items()},
                  'observerSources':{name:digest(data) for name,data in observer.items()},'buildConfig':config}
    libuv_source = getattr(args, 'libuv_source', None)
    if libuv_source is not None:
        descriptor['dependencies']['libuv'] = libuv_identity(libuv_source)
        config['libuvArchive'] = file_identity(bootstrap/'lib/libuv.a')
        config['environment']['PKG_CONFIG_LIBDIR'] = str(output/'pkgconfig')
        config['libuvPkgConfigSha256'] = digest(libuv_pc(output, config))
    sdk_id = digest(canonical(descriptor))
    output.mkdir(parents=True)
    # --no-local copies objects without hardlinks or source-repository alternates.
    subprocess.run(['git','clone','--no-local','--no-checkout',str(source),str(output/'source')],check=True)
    subprocess.run(['git','-C',str(output/'source'),'checkout','--detach',PIN],check=True)
    verify_pristine(output/'source')
    target = output/MIMALLOC_REL
    target.parent.mkdir(parents=True)
    subprocess.run(['git','clone','--no-local','--no-checkout',str(args.mimalloc_source.resolve()),str(target)],check=True)
    subprocess.run(['git','-C',str(target),'checkout','--detach',MIMALLOC_COMMIT],check=True)
    require(dependency_identity(target) == mimalloc, 'staged mimalloc identity mismatch')
    if libuv_source is not None:
        target = output/LIBUV_REL
        target.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(['git','clone','--no-local','--no-checkout',str(libuv_source.resolve()),str(target)],check=True)
        subprocess.run(['git','-C',str(target),'checkout','--detach',LIBUV_COMMIT],check=True)
        require(libuv_identity(target) == descriptor['dependencies']['libuv'], 'staged libuv identity mismatch')
        (output/'pkgconfig').mkdir()
        (output/'pkgconfig/libuv.pc').write_bytes(libuv_pc(output, config))
    for path,data in patches.items(): (output/'source'/path).write_bytes(data)
    for name,data in observer.items(): (output/'source/src/runtime'/name).write_bytes(data)
    (output/'descriptor.json').write_bytes(canonical(descriptor)+b'\n')
    (output/'sdk-id').write_text(sdk_id+'\n')
    print(json.dumps({'stage':str(output),'sdkId':sdk_id,'status':'STAGED_NOT_BUILT'}))


def verify_stage(output):
    output = output.resolve(strict=True)
    descriptor = json.loads((output/'descriptor.json').read_bytes())
    sdk_id = digest(canonical(descriptor))
    require((output/'sdk-id').read_text().strip() == sdk_id, 'descriptor identity mismatch')
    require(set(descriptor['dependencies']) in ({'mimalloc'}, {'mimalloc','libuv'}), 'exact dependency set required')
    cfg = descriptor['buildConfig']
    if 'libuv' in descriptor['dependencies']:
        require(libuv_identity(output/LIBUV_REL) == descriptor['dependencies']['libuv'], 'libuv headers changed')
        require(file_identity(Path(cfg['libuvArchive']['path'])) == cfg['libuvArchive'], 'stock libuv archive changed')
        require(cfg['libuvArchive']['path'] == str(Path(cfg['bootstrapSdk'])/'lib/libuv.a'), 'unexpected libuv archive')
        require(cfg['environment']['PKG_CONFIG_LIBDIR'] == str(output/'pkgconfig'), 'unexpected pkg-config directory')
        pc = libuv_pc(output, cfg)
        require(digest(pc) == cfg['libuvPkgConfigSha256'] and (output/'pkgconfig/libuv.pc').read_bytes() == pc, 'libuv pkg-config changed')
        require(sorted(p.name for p in (output/'pkgconfig').iterdir()) == ['libuv.pc'], 'unexpected pkg-config input')
    else:
        require('PKG_CONFIG_LIBDIR' not in cfg['environment'] and 'libuvArchive' not in cfg, 'unbound libuv configuration')
    require(dependency_identity(output/MIMALLOC_REL) == descriptor['dependencies']['mimalloc'], 'dependency changed')
    require(set(descriptor['patchedSources']) == set(HASHES), 'exact patched source set required')
    require(set(descriptor['observerSources']) == set(OBSERVER), 'exact observer source set required')
    require(descriptor['upstreamCommit'] == PIN and descriptor['originalSources'] == HASHES, 'unpinned descriptor')
    require(descriptor['builderSha256'] == digest(Path(__file__).read_bytes()), 'builder changed since staging')
    source = output/'source'
    require(git(source,'rev-parse','HEAD') == PIN, 'staged source revision changed')
    changed = set(git(source,'diff','HEAD','--name-only').splitlines())
    require(changed == set(HASHES), 'unexpected staged tracked changes')
    untracked = set(git(source,'ls-files','--others').splitlines())
    require(untracked == {'src/runtime/'+name for name in OBSERVER}, 'unexpected staged untracked files')
    for path,expected in descriptor['patchedSources'].items():
        require(digest((source/path).read_bytes()) == expected, 'patched source changed: '+path)
        require((source/path).read_bytes() == transform(path,subprocess.check_output(['git','-C',str(source),'show',PIN+':'+path])), 'patch no longer reproducible')
    for name,expected in descriptor['observerSources'].items():
        require(digest((source/'src/runtime'/name).read_bytes()) == expected, 'observer changed')
    return descriptor,sdk_id


def commands(output, descriptor, sdk_id):
    cfg = descriptor['buildConfig']
    # Direct stage1 configuration avoids root ExternalProject mutable tag fetches.
    # runtime/CMakeLists and config.h copy both require ../mimalloc/src/mimalloc.
    return [
      [cfg['tools']['cmake']['path'],'-S',str(output/'source/src'),'-B',str(output/'build/stage1'),'-G','Unix Makefiles',
       '-DSTAGE=1','-DPREV_STAGE='+cfg['bootstrapSdk'],'-DUSE_MIMALLOC=ON','-DCCACHE=OFF',
       '-DLEAN_STANDALONE=OFF','-DPKG_CONFIG_USE_CMAKE_PREFIX_PATH=FALSE',
       '-DCADICAL='+cfg['cadical']['path'],'-DPKG_CONFIG_EXECUTABLE='+cfg['tools']['pkg-config']['path'],
       '-DCMAKE_BUILD_TYPE=Release','-DCMAKE_CXX_STANDARD=14','-DCMAKE_CXX_STANDARD_REQUIRED=ON',
       '-DSOLKEY_U01_KERNEL_OBSERVER=ON','-DSOLKEY_U01_SDK_ID='+sdk_id,
       '-DCMAKE_MAKE_PROGRAM='+cfg['tools']['make']['path'],
       '-DCMAKE_C_COMPILER='+cfg['tools']['cc']['path'],'-DCMAKE_CXX_COMPILER='+cfg['tools']['c++']['path']],
      [cfg['tools']['cmake']['path'],'--build',str(output/'build/stage1'),'--parallel','1']]


def build_environment(config):
    # Deliberate whitelist: no network dependency fetch, shell startup, or observer config.
    require(set(config['environment']) in ({'PATH','HOME','LANG','LC_ALL'}, {'PATH','HOME','LANG','LC_ALL','PKG_CONFIG_LIBDIR'}), 'unexpected build environment keys')
    return dict(config['environment'],LEAN_NUM_THREADS='1',CMAKE_BUILD_PARALLEL_LEVEL='1',MAKEFLAGS='-j1',MFLAGS='-j1',
                LEAN_BASH=config['tools']['bash']['path'])


def execute_build_commands(build_commands, env, deadline, limit):
    # A flag (rather than an exception in the handler) also covers a signal
    # arriving between Popen returning and assignment of the child handle.
    terminated = False
    def terminate(signum, frame):
        nonlocal terminated
        terminated = True
    previous = signal.signal(signal.SIGTERM, terminate)
    try:
        for command in build_commands:
            if terminated:
                raise SystemExit(128 + signal.SIGTERM)
            if time.monotonic() >= deadline:
                raise subprocess.TimeoutExpired(command, 0)
            child = subprocess.Popen(command, env=env, preexec_fn=limit, start_new_session=True)
            try:
                while True:
                    if terminated:
                        raise SystemExit(128 + signal.SIGTERM)
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        raise subprocess.TimeoutExpired(command, 0)
                    try:
                        status = child.wait(timeout=min(remaining, 0.2))
                    except subprocess.TimeoutExpired:
                        continue
                    require(status == 0, 'SDK build command failed')
                    break
            except BaseException:
                # Repeated SIGTERM only sets the flag, so it cannot interrupt
                # process-group cleanup or release the writer lock prematurely.
                try: os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError: pass
                child.wait()
                raise
        if terminated:
            raise SystemExit(128 + signal.SIGTERM)
    finally:
        signal.signal(signal.SIGTERM, previous)


def build(args):
    LOCK.parent.mkdir(parents=True, exist_ok=True)
    with LOCK.open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        # Validate under the same lock held through execution, not before it.
        output = args.output.resolve(strict=True)
        descriptor,sdk_id = verify_stage(output)
        require(platform.system() == 'Linux' and platform.machine() in ('x86_64','aarch64'), 'native Linux required')
        require(args.timeout_seconds > 0, 'explicit positive build timeout required')
        stage1 = output/'build/stage1'
        require(not stage1.exists() and not stage1.is_symlink(), 'stage1 build directory exists; preserve it and stage a fresh build')
        reject_build_overrides(os.environ)
        cfg=descriptor['buildConfig']
        for item in [*cfg['tools'].values(),cfg['bootstrapLean'],cfg['bootstrapLake'],cfg['cadical']]:
            require(file_identity(Path(item['path'])) == item, 'build tool identity changed')
        for executable, key in (('lean','bootstrapLean'),('lake','bootstrapLake'),('cadical','cadical')):
            require(file_identity(Path(cfg['bootstrapSdk'])/'bin'/executable) == cfg[key], 'bootstrap invocation changed')
        bootstrap=Path(cfg['bootstrapSdk'])
        actual={str(p.relative_to(bootstrap)):digest_file(p) for p in sorted((bootstrap/'lib').rglob('*')) if p.is_file()}
        require(actual == cfg['bootstrapLibraryInputs'], 'bootstrap library changed')
        require(len(Path('/proc/swaps').read_text().splitlines()) == 1, 'swap must be disabled')
        meminfo={line.split(':')[0]:int(line.split()[1]) for line in Path('/proc/meminfo').read_text().splitlines()}
        require(meminfo['MemAvailable'] >= 14*1024*1024, 'need 12GiB cap plus 2GiB available OS headroom')
        env=build_environment(cfg)
        def limit(): resource.setrlimit(resource.RLIMIT_AS,(12*1024**3,12*1024**3))
        deadline=time.monotonic()+args.timeout_seconds
        execute_build_commands(commands(output,descriptor,sdk_id), env, deadline, limit)
    print(json.dumps({'status':'BUILT_REQUIRES_SYMBOL_RUNTIME_AND_BEHAVIOR_VALIDATION','sdkId':sdk_id,
                      'sdk':str(output/'build/stage1'),'descriptor':str(output/'descriptor.json')}))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest='operation',required=True)
    check=sub.add_parser('check');check.add_argument('--source',type=Path,required=True)
    st=sub.add_parser('stage')
    for name in ('source','output','observer','bootstrap-sdk','mimalloc-source'):st.add_argument('--'+name,type=Path,required=True)
    st.add_argument('--libuv-source',type=Path,help='optional pristine v1.48.0 headers paired with the hashed stock static archive')
    inspect=sub.add_parser('inspect');inspect.add_argument('--output',type=Path,required=True)
    b=sub.add_parser('build');b.add_argument('--output',type=Path,required=True);b.add_argument('--timeout-seconds',type=int,required=True)
    args=parser.parse_args()
    if args.operation=='check': print(json.dumps({'status':'PINNED_SOURCE_CHECK_PASS','source':str(verify_pristine(args.source))}))
    elif args.operation=='stage':stage(args)
    elif args.operation=='inspect':
        descriptor,sdk_id=verify_stage(args.output);print(json.dumps({'sdkId':sdk_id,'commands':commands(args.output.resolve(),descriptor,sdk_id)}))
    else:build(args)

if __name__=='__main__':main()
