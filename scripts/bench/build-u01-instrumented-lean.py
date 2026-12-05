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
exact commands. Mutually exclusive stage --generated-c-o2 (H6483) and
--generated-c-o0 (H6930) bind an opt-in profile: only generated C gets its final
-O2 or -O0; C/C++ Release settings and compiler identities stay
unchanged. Its configured TOML/CMake and complete executed compiler/Lean traces
are checked; missing/fetched evidence rejects the build. Default behavior is unchanged.
Each opt-in build has an independent private supervisor retaining the writer lock
through controller-death/deadline cleanup, including validation. This assumes
the supervisor itself survives; it cannot force an uninterruptible kernel task
to exit. Cleanup retains the lock until children are reaped, and deadline failure
never establishes a completed SDK. No extra build time is granted.
build --output NEW_PATH --timeout-seconds LIMIT uses the approved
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
import ctypes
import fcntl
import hashlib
import json
import multiprocessing
import os
from pathlib import Path
import platform
import resource
import re
import shutil
import signal
import select
import sys
import shlex
import tomllib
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
O2_CMAKE = '-DLEAN_EXTRA_LAKEFILE_TOML=moreLeancArgs = ["-O2"]'
O0_CMAKE = '-DLEAN_EXTRA_LAKEFILE_TOML=moreLeancArgs = ["-O0"]'
PROFILE_CMAKE = {'O2':O2_CMAKE, 'O0':O0_CMAKE}
PROFILE_FIELDS = {'generatedCOptimization', 'generatedCMakeOption', 'useLake'}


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


def generated_c_profile(config):
    present = PROFILE_FIELDS.intersection(config)
    if not present:
        return None
    require(present == PROFILE_FIELDS and config['generatedCOptimization'] in PROFILE_CMAKE
            and config['generatedCMakeOption'] == PROFILE_CMAKE[config['generatedCOptimization']]
            and config['useLake'] is True, 'unknown or inconsistent generated-C profile')
    return config['generatedCOptimization']


def cmake_cache(path):
    result = {}
    for line in path.read_text().splitlines():
        if not line or line.startswith(('#', '//')):
            continue
        match = re.fullmatch(r'([^:=]+):[^=]+=(.*)', line)
        require(match is not None, 'malformed CMake cache entry')
        key, value = match.groups()
        require(key not in result, 'duplicate CMake cache entry: '+key)
        result[key] = value
    return result


def validate_generated_c_configuration(output, config, *, before_build):
    profile = generated_c_profile(config)
    require(profile is not None, 'generated-C configuration requires its descriptor profile')
    stage1 = output/'build/stage1'
    cache = cmake_cache(stage1/'CMakeCache.txt')
    expected = {'USE_LAKE':'ON', 'CCACHE':'OFF', 'CMAKE_BUILD_TYPE':'Release',
                'CMAKE_C_COMPILER':config['tools']['cc']['path'],
                'CMAKE_CXX_COMPILER':config['tools']['c++']['path'],
                'LEANC_CC':config['tools']['cc']['path'],
                'CMAKE_C_FLAGS':'', 'CMAKE_CXX_FLAGS':'',
                'CMAKE_C_FLAGS_RELEASE':'-O3 -DNDEBUG', 'CMAKE_CXX_FLAGS_RELEASE':'-O3 -DNDEBUG',
                'LEAN_EXTRA_LAKEFILE_TOML':PROFILE_CMAKE[profile].split('=', 1)[1]}
    for key, value in expected.items():
        require(cache.get(key) == value, 'configured generated-C profile mismatch: '+key)
    package = tomllib.loads((stage1/'lakefile.toml').read_text())
    targets = ['Init', 'Std', 'Lean', 'Lake', 'LakeMain', 'Leanc']
    require(package.get('name') == 'lean4' and package.get('bootstrap') is True
            and package.get('defaultTargets') == targets
            and package.get('moreLeancArgs') == ['-'+profile], 'generated Lake package/profile mismatch')
    require(package.get('buildDir') == str(stage1) and package.get('srcDir') == str(output/'source/src')
            and package.get('irDir') == 'lib/temp' and package.get('leanLibDir') == 'lib/lean'
            and package.get('nativeLibDir') == 'lib/lean', 'generated Lake output/source paths changed')
    libraries = package.get('lean_lib', [])
    require([lib.get('name') for lib in libraries] == targets, 'generated Lake target set changed')
    require('buildType' not in package and 'weakLeancArgs' not in package,
            'unexpected Lake build flags')
    for lib in libraries:
        require(not {'moreLeancArgs', 'weakLeancArgs', 'buildType'}.intersection(lib),
                'library overrides generated-C profile')
    def no_cache(value):
        if isinstance(value, dict):
            require('enableArtifactCache' not in value, 'unexpected artifact-cache configuration')
            for child in value.values(): no_cache(child)
        elif isinstance(value, list):
            for child in value: no_cache(child)
    no_cache(package)  # pinned stage1 template has no override; environment default is disabled
    for relative in ('kernel/CMakeFiles/kernel.dir/flags.make',
                     'runtime/CMakeFiles/leanrt.dir/flags.make',
                     'runtime/CMakeFiles/leanrt_initial-exec.dir/flags.make'):
        text = (stage1/relative).read_text()
        require('# compile CXX with '+config['tools']['c++']['path']+'\n' in text,
                'configured C++ compiler changed')
        rows = [line.split('=', 1)[1] for line in text.splitlines() if line.startswith('CXX_FLAGS =')]
        require(len(rows) == 1, 'missing or ambiguous C++ flags')
        flags = shlex.split(rows[0])
        require([f for f in flags if f.startswith('-O')] == ['-O3']
                and {'-DNDEBUG', '-fPIC', '-fvisibility=hidden', '-fvisibility-inlines-hidden'}.issubset(flags),
                'kernel/runtime C++ Release or protection flags changed')
    if before_build:
        for directory in (stage1/'lib/temp', stage1/'lib/lean'):
            require(not directory.exists() or not any(p.is_file() for p in directory.rglob('*')),
                    'fresh candidate output already populated before compilation')
    return {'cmakeCacheSha256':digest_file(stage1/'CMakeCache.txt'),
            'lakefileSha256':digest_file(stage1/'lakefile.toml')}


def executed_trace(path):
    record = json.loads(path.read_text())
    require(record.get('synthetic') is False and isinstance(record.get('log'), list),
            'missing executed trace: '+str(path))
    commands = []
    for entry in record['log']:
        message = entry.get('message')
        require(isinstance(message, str), 'malformed trace message')
        require(not re.search(r'(?i)\b(?:fetch(?:ed|ing)?|download(?:ed|ing)?|restor(?:ed|ing))\b.*\b(?:artifact|cache)\b|\b(?:cache hit|artifact cache)\b', message),
                'trace indicates fetched/cached output: '+str(path))
        if message.startswith('.> '): commands.append(shlex.split(message[3:]))
    require(len(commands) == 1, 'missing or ambiguous executed compiler command: '+str(path))
    return commands[0]


def flag_value(args, flag):
    require(args.count(flag) == 1 and args.index(flag)+1 < len(args), 'missing or ambiguous command flag: '+flag)
    return args[args.index(flag)+1]


def validate_generated_c_traces(output, config):
    configuration = validate_generated_c_configuration(output, config, before_build=False)
    optimization = '-'+generated_c_profile(config)
    stage1 = output/'build/stage1'
    objects = sorted([*stage1.glob('lib/temp/**/*.c.o'), *stage1.glob('lib/temp/**/*.c.o.export')])
    oleans = sorted(stage1.glob('lib/lean/**/*.olean'))
    require(objects and oleans, 'missing generated-C or Lean build outputs')
    # Pinned stdlib.make.in creates this zero-byte shared-library linker
    # input with `touch`. It is not generated from a Lean module and has no
    # module object/trace; no other auxiliary C input is admitted here.
    helper = stage1/'lib/temp/empty.c'
    require(helper.is_file() and not helper.is_symlink() and helper.read_bytes() == b'',
            'missing or changed pinned empty linker helper')
    helper_identity = {'path':str(helper.relative_to(stage1)), 'sha256':digest(b''), 'byteLength':0}
    generated = set(stage1.glob('lib/temp/**/*.c')) - {helper}
    lean_generated = {stage1/'lib/temp'/p.relative_to(stage1/'lib/lean').with_suffix('.c') for p in oleans}
    compiled = {Path(str(p).removesuffix('.export').removesuffix('.o')) for p in objects}
    require(generated == lean_generated == compiled,
            'generated-C, Lean and compiled-output coverage differ')
    expected_traces = {str(p)+'.trace' for p in objects}
    actual_traces = {str(p) for p in stage1.glob('lib/temp/**/*.c.o*.trace')}
    require(actual_traces == expected_traces, 'missing or unexpected generated-C trace')
    records = []
    for obj in objects:
        require(obj.is_file() and not obj.is_symlink(), 'nonregular generated-C output')
        trace = Path(str(obj)+'.trace')
        args = executed_trace(trace)
        require(args[0] == config['tools']['cc']['path'], 'generated-C compiler identity changed')
        require('-DNDEBUG' in args and [a for a in args if a.startswith('-O')] == ['-O3', optimization]
                and args.index('-O3') < args.index('-DNDEBUG') < args.index(optimization),
                'generated-C effective optimization ordering changed')
        require({'-fstack-clash-protection', '-fwrapv', '-fPIC', '-fvisibility=hidden',
                 '-Wno-unused-command-line-argument', '-DNDEBUG'}.issubset(args), 'generated-C protection flags changed')
        require('-c' in args and flag_value(args, '-o') == str(obj)
                and flag_value(args, '-I') == str(stage1/'include'), 'generated-C output/include mismatch')
        source = str(obj).removesuffix('.export').removesuffix('.o')
        require(args.count(source) == 1 and Path(source).is_file(), 'generated-C source mismatch')
        if str(obj).endswith('.export'):
            require('-DLEAN_EXPORTING' in args, 'exporting object lost its compile marker')
        records.append([str(trace.relative_to(stage1)), digest_file(trace)])
    for olean in oleans:
        require(not olean.is_symlink(), 'symlinked Lean output')
        trace = olean.with_suffix('.trace')
        args = executed_trace(trace)
        require(args and args[0] == 'LEAN_PATH='+str(stage1/'lib/lean'), 'Lean trace search path changed')
        args = args[1:]
        require(args and args[0] == config['bootstrapLean']['path'], 'Lean trace bootstrap identity changed')
        require(flag_value(args, '-o') == str(olean), 'Lean trace output mismatch')
        generated = stage1/'lib/temp'/olean.relative_to(stage1/'lib/lean').with_suffix('.c')
        require(flag_value(args, '-c') == str(generated) and generated.is_file(), 'Lean generated-C output missing')
        sources = [Path(arg) for arg in args[1:] if arg.endswith('.lean')]
        require(len(sources) == 1 and sources[0].is_file()
                and (sources[0].is_relative_to(output/'source/src') or sources[0].is_relative_to(stage1/'leanc')),
                'Lean trace source is outside the fresh stage')
        records.append([str(trace.relative_to(stage1)), digest_file(trace)])
    for key in ('cc', 'c++'):
        require(file_identity(Path(config['tools'][key]['path'])) == config['tools'][key], 'compiler changed during build')
    require(file_identity(Path(config['bootstrapLean']['path'])) == config['bootstrapLean'], 'bootstrap Lean changed during build')
    return dict(configuration, generatedCTraceCount=len(objects), leanTraceCount=len(oleans),
                linkerHelper=helper_identity, traceIndexSha256=digest(canonical(sorted(records))))


def stage(args):
    reject_build_overrides(os.environ)
    o2 = getattr(args, 'generated_c_o2', False)
    o0 = getattr(args, 'generated_c_o0', False)
    require(type(o2) is bool and type(o0) is bool, 'generated-C profile flags must be Boolean')
    require(not (o2 and o0), 'generated-C profiles are mutually exclusive')
    profile = 'O2' if o2 else ('O0' if o0 else None)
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
    if profile is not None:
        config.update(generatedCOptimization=profile, generatedCMakeOption=PROFILE_CMAKE[profile], useLake=True)
    generated_c_profile(config)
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
    generated_c_profile(cfg)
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
    profile = generated_c_profile(cfg)
    result = [
      [cfg['tools']['cmake']['path'],'-S',str(output/'source/src'),'-B',str(output/'build/stage1'),'-G','Unix Makefiles',
       '-DSTAGE=1','-DPREV_STAGE='+cfg['bootstrapSdk'],'-DUSE_MIMALLOC=ON','-DCCACHE=OFF',
       '-DLEAN_STANDALONE=OFF','-DPKG_CONFIG_USE_CMAKE_PREFIX_PATH=FALSE',
       '-DCADICAL='+cfg['cadical']['path'],'-DPKG_CONFIG_EXECUTABLE='+cfg['tools']['pkg-config']['path'],
       '-DCMAKE_BUILD_TYPE=Release','-DCMAKE_CXX_STANDARD=14','-DCMAKE_CXX_STANDARD_REQUIRED=ON',
       '-DSOLKEY_U01_KERNEL_OBSERVER=ON','-DSOLKEY_U01_SDK_ID='+sdk_id,
       '-DCMAKE_MAKE_PROGRAM='+cfg['tools']['make']['path'],
       '-DCMAKE_C_COMPILER='+cfg['tools']['cc']['path'],'-DCMAKE_CXX_COMPILER='+cfg['tools']['c++']['path']],
      [cfg['tools']['cmake']['path'],'--build',str(output/'build/stage1'),'--parallel','1']]
    if profile:
        result[0].extend(['-DUSE_LAKE=ON', cfg['generatedCMakeOption']])
    return result


def build_environment(config):
    # Deliberate whitelist: no network dependency fetch, shell startup, or observer config.
    require(set(config['environment']) in ({'PATH','HOME','LANG','LC_ALL'}, {'PATH','HOME','LANG','LC_ALL','PKG_CONFIG_LIBDIR'}), 'unexpected build environment keys')
    return dict(config['environment'],LEAN_NUM_THREADS='1',CMAKE_BUILD_PARALLEL_LEVEL='1',MAKEFLAGS='-j1',MFLAGS='-j1',
                LEAN_BASH=config['tools']['bash']['path'])


def bounded_validation(callback, index, deadline, limit, cancelled):
    # Validation reads thousands of traces and hashes. Isolate it so even a
    # stalled filesystem read cannot outlive the shared deadline or SIGTERM.
    context = multiprocessing.get_context('fork')
    receiver, sender = context.Pipe(duplex=False)
    def validate():
        receiver.close()
        try:
            if limit is not None: limit()
            callback(index)
            sender.send(None)
        except BaseException as error:
            sender.send(type(error).__name__+': '+str(error))
        finally:
            sender.close()
    child = context.Process(target=validate)
    try:
        if cancelled(): raise SystemExit(128+signal.SIGTERM)
        if time.monotonic() >= deadline: raise subprocess.TimeoutExpired('generated-C validation', 0)
        child.start()
        sender.close()
        while True:
            if cancelled(): raise SystemExit(128+signal.SIGTERM)
            remaining = deadline-time.monotonic()
            if remaining <= 0: raise subprocess.TimeoutExpired('generated-C validation', 0)
            child.join(timeout=min(remaining, 0.2))
            if not child.is_alive(): break
        if cancelled(): raise SystemExit(128+signal.SIGTERM)
        if time.monotonic() >= deadline: raise subprocess.TimeoutExpired('generated-C validation', 0)
        require(child.exitcode == 0 and receiver.poll(), 'generated-C validation worker failed')
        error = receiver.recv()
        require(error is None, 'generated-C validation failed: '+str(error))
    finally:
        if child.pid is not None:
            if child.is_alive(): child.kill()
            child.join()
            child.close()
        receiver.close()
        sender.close()


def execute_build_commands(build_commands, env, deadline, limit, after_command=None):
    # A flag (rather than an exception in the handler) also covers a signal
    # arriving between Popen returning and assignment of the child handle.
    terminated = False
    def terminate(signum, frame):
        nonlocal terminated
        terminated = True
    previous = signal.signal(signal.SIGTERM, terminate)
    try:
        for index, command in enumerate(build_commands):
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
            if after_command is not None:
                bounded_validation(after_command, index, deadline, limit, lambda: terminated)
        if terminated:
            raise SystemExit(128 + signal.SIGTERM)
    finally:
        signal.signal(signal.SIGTERM, previous)


def direct_children(pid):
    # Some VM proc mounts expose empty task/children files. PPid is also
    # available in stat; tolerate exits during the bounded per-process reads.
    result = []
    for path in Path('/proc').glob('[0-9]*/stat'):
        try:
            fields = path.read_text().rsplit(')', 1)[1].split()
            if int(fields[1]) == pid: result.append(int(path.parent.name))
        except (FileNotFoundError, ProcessLookupError, PermissionError): pass
    return result


def validation_config(config):
    # Full bootstrap library accounting remains descriptor-verified in build().
    # The reader needs only these identities; do not copy >1MiB of unrelated
    # bootstrapLibraryInputs into the lifetime-control pipe.
    return {**{key:config[key] for key in PROFILE_FIELDS},
            'tools':{key:config['tools'][key] for key in ('cc','c++')},
            'bootstrapLean':config['bootstrapLean']}


def supervisor_cleanup(child):
    # The private Linux supervisor is a subreaper. Retain its inherited lock
    # until the command group and all adopted descendants have been killed/reaped.
    if child is not None:
        try: os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError: pass
        child.wait()
    while True:
        try:
            while os.waitpid(-1, os.WNOHANG)[0]: pass
        except ChildProcessError:
            return
        children = direct_children(os.getpid())
        for pid in children:
            try: os.kill(int(pid), signal.SIGKILL)
            except ProcessLookupError: pass
        time.sleep(0.01)


def private_supervisor(lock_fd, deadline):
    # Internal entry point, not an SDK/profile interface. stdin is the sole
    # controller-owned lifetime pipe; command stdin is /dev/null, never this pipe.
    os.fstat(lock_fd)
    fcntl.flock(lock_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    libc = ctypes.CDLL(None, use_errno=True)
    require(libc.prctl(36, 1, 0, 0, 0) == 0, 'cannot enable private supervisor subreaper')
    stopped = False
    def stop(signum, frame):
        nonlocal stopped
        stopped = True
    signal.signal(signal.SIGTERM, stop)
    def cancelled():
        if stopped: return True
        if select.select([0], [], [], 0)[0]:
            require(os.read(0, 1) == b'', 'unexpected controller pipe data')
            return True
        return False
    def check():
        if cancelled(): raise SystemExit(128+signal.SIGTERM)
        if time.monotonic() >= deadline: raise subprocess.TimeoutExpired('generated-C supervisor', 0)
    # Read a bounded payload without buffered read-ahead or an unbounded readline.
    payload = bytearray()
    while True:
        if stopped: raise SystemExit(128+signal.SIGTERM)
        remaining = deadline-time.monotonic()
        if remaining <= 0: raise subprocess.TimeoutExpired('generated-C supervisor payload', 0)
        if not select.select([0], [], [], min(remaining, 0.1))[0]: continue
        byte = os.read(0, 1)
        require(byte, 'controller disappeared before supervisor payload')
        if byte == b'\n': break
        payload.extend(byte)
        require(len(payload) <= 1024*1024, 'supervisor payload too large')
    data = json.loads(payload)
    def limit(): resource.setrlimit(resource.RLIMIT_AS,(12*1024**3,12*1024**3))
    child = None
    try:
        for index, command in enumerate(data['commands']):
            check()
            child = subprocess.Popen(command, env=data['environment'], stdin=subprocess.DEVNULL,
                                     preexec_fn=limit, start_new_session=True, close_fds=True)
            while True:
                check()
                try: status = child.wait(timeout=min(deadline-time.monotonic(), 0.1))
                except subprocess.TimeoutExpired: continue
                check()
                require(status == 0, 'SDK build command failed')
                break
            supervisor_cleanup(child)
            child = None
            if data.get('validation') is not None:
                def validate(index):
                    output = Path(data['validation']['output'])
                    config = data['validation']['config']
                    result = (validate_generated_c_configuration(output, config, before_build=True) if index == 0
                              else validate_generated_c_traces(output, config))
                    print(json.dumps({'status':generated_c_profile(config)+('_CONFIG_VALIDATED' if index == 0 else '_TRACES_VALIDATED'), **result}), flush=True)
                bounded_validation(validate, index, deadline, limit, cancelled)
            check()
    finally:
        supervisor_cleanup(child)
        os.close(lock_fd)


def execute_profile_commands(build_commands, env, deadline, lock_fd, validation):
    require(time.monotonic() < deadline, 'generated-C build budget exhausted before supervisor launch')
    if validation is not None:
        validation = {'output':validation['output'], 'config':validation_config(validation['config'])}
    payload = json.dumps({'commands':build_commands, 'environment':env, 'validation':validation}).encode()+b'\n'
    require(len(payload) <= 1024*1024, 'supervisor payload too large')
    terminated = False
    def terminate(signum, frame):
        nonlocal terminated
        terminated = True
    previous = signal.signal(signal.SIGTERM, terminate)
    child = None
    def limit(): resource.setrlimit(resource.RLIMIT_AS,(12*1024**3,12*1024**3))
    try:
        if terminated: raise SystemExit(128+signal.SIGTERM)
        child = subprocess.Popen([sys.executable, '-B', str(Path(__file__).resolve()),
                                  '_u01-supervisor', str(lock_fd), repr(deadline)],
                                 stdin=subprocess.PIPE, pass_fds=(lock_fd,), start_new_session=True, preexec_fn=limit)
        os.set_blocking(child.stdin.fileno(), False)
        sent = 0
        while sent < len(payload):
            if terminated: raise SystemExit(128+signal.SIGTERM)
            require(time.monotonic() < deadline, 'generated-C supervisor payload deadline exhausted')
            if not select.select([], [child.stdin.fileno()], [], 0.1)[1]: continue
            try: sent += os.write(child.stdin.fileno(), payload[sent:sent+65536])
            except BlockingIOError: pass
        while True:
            if terminated:
                child.stdin.close()  # EOF orders cleanup; never kill the lock-owning guard first.
                child.wait()
                raise SystemExit(128+signal.SIGTERM)
            try: status = child.wait(timeout=0.1)
            except subprocess.TimeoutExpired: continue
            require(status == 0, 'generated-C private supervisor failed; build is incomplete')
            require(time.monotonic() < deadline, 'generated-C build/validation budget exhausted')
            break
    finally:
        if child is not None:
            try:
                if not child.stdin.closed: child.stdin.close()
            except BrokenPipeError: pass
            child.wait()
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
        profile = generated_c_profile(cfg)
        if profile:
            require(args.timeout_seconds == 3600, 'generated-C profile requires the approved 3600-second build budget')
            require(len(os.sched_getaffinity(0)) == 1, 'generated-C profile requires one CPU affinity')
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
        if profile:
            print(json.dumps({'status':profile+'_FRESH_BUILD_START', 'candidateStageInitiallyAbsent':True,
                              'childEnvironmentKeys':sorted(env), 'cpuAffinity':sorted(os.sched_getaffinity(0))}), flush=True)
            execute_profile_commands(commands(output,descriptor,sdk_id), env, deadline, lock.fileno(),
                                     {'output':str(output), 'config':cfg})
        else:
            execute_build_commands(commands(output,descriptor,sdk_id), env, deadline, limit)
    print(json.dumps({'status':'BUILT_REQUIRES_SYMBOL_RUNTIME_AND_BEHAVIOR_VALIDATION','sdkId':sdk_id,
                      'sdk':str(output/'build/stage1'),'descriptor':str(output/'descriptor.json')}))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest='operation',required=True)
    check=sub.add_parser('check');check.add_argument('--source',type=Path,required=True)
    st=sub.add_parser('stage')
    for name in ('source','output','observer','bootstrap-sdk','mimalloc-source'):st.add_argument('--'+name,type=Path,required=True)
    profiles = st.add_mutually_exclusive_group()
    profiles.add_argument('--generated-c-o2', action='store_true', help='H6483 opt-in generated-C-only O2 profile; default remains unchanged')
    profiles.add_argument('--generated-c-o0', action='store_true', help='H6930 opt-in generated-C-only O0 profile; default remains unchanged')
    st.add_argument('--libuv-source',type=Path,help='optional pristine v1.48.0 headers paired with the hashed stock static archive')
    inspect=sub.add_parser('inspect');inspect.add_argument('--output',type=Path,required=True)
    b=sub.add_parser('build');b.add_argument('--output',type=Path,required=True);b.add_argument('--timeout-seconds',type=int,required=True)
    args=parser.parse_args()
    if args.operation=='check': print(json.dumps({'status':'PINNED_SOURCE_CHECK_PASS','source':str(verify_pristine(args.source))}))
    elif args.operation=='stage':stage(args)
    elif args.operation=='inspect':
        descriptor,sdk_id=verify_stage(args.output);print(json.dumps({'sdkId':sdk_id,'commands':commands(args.output.resolve(),descriptor,sdk_id)}))
    else:build(args)

if __name__=='__main__':
    if len(sys.argv) == 4 and sys.argv[1] == '_u01-supervisor':
        private_supervisor(int(sys.argv[2]), float(sys.argv[3]))
    else: main()
