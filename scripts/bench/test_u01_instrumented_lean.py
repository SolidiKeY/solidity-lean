import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

ROOT=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('builder',ROOT/'build-u01-instrumented-lean.py')
b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)


class Transforms(unittest.TestCase):
    def test_hashes_and_dispatch_unchanged(self):
        originals={p:(ROOT/'fixtures/u01-lean-upstream'/p).read_bytes() for p in b.HASHES}
        outputs={p:b.transform(p,data) for p,data in originals.items()}
        for p,data in originals.items():
            with self.assertRaisesRegex(ValueError,'hash mismatch'):b.transform(p,data+b' ')
            with self.assertRaisesRegex(ValueError,'hash mismatch'):b.transform(p,outputs[p])
        old=originals['src/kernel/environment.cpp'].decode()
        new=outputs['src/kernel/environment.cpp'].decode()
        start=old.index('    switch (d.kind())',old.index('environment environment::add(declaration'))
        end=old.index('    lean_unreachable();',start)+len('    lean_unreachable();')
        self.assertEqual(new.count(old[start:end]),1)
        self.assertEqual(new.count('u01_kernel_observer_begin('),1)
        self.assertIn('u01_kernel_observer_end(u01_token, false);\n        throw;',new)
        self.assertIn('auto const u01_token',new) # no C++17 std::uncaught_exceptions
        self.assertNotIn('uncaught_exceptions',new)
        runtime=outputs['src/runtime/CMakeLists.txt'].decode()
        kernel=outputs['src/kernel/CMakeLists.txt'].decode()
        self.assertEqual(runtime.count('list(APPEND RUNTIME_OBJS u01_kernel_observer.cpp)'),1)
        self.assertNotIn('u01_kernel_observer.cpp',kernel)
        for cmake in (runtime,kernel):
            self.assertIn('observer" OFF)',cmake)
            self.assertIn('OR CMAKE_CROSSCOMPILING',cmake)
            self.assertIn('SOLKEY_U01_KERNEL_OBSERVER=1',cmake)
        init=outputs['src/runtime/init_module.cpp'].decode()
        self.assertLess(init.index('    u01_kernel_observer_ensure_initialized();'),init.index('    initialize_alloc();'))

    def test_command_resource_and_identity_options(self):
        cfg={'bootstrapSdk':'/stock','cadical':{'path':'/stock/bin/cadical'},'tools':{name:{'path':'/tools/'+name} for name in ('cmake','make','cc','c++','pkg-config','bash')}}
        commands=b.commands(Path('/stage'),{'buildConfig':cfg},'a'*64)
        self.assertIn('-DCMAKE_CXX_STANDARD=14',commands[0])
        self.assertIn('-DPREV_STAGE=/stock',commands[0])
        self.assertIn('-DSTAGE=1',commands[0])
        self.assertIn('/stage/source/src',commands[0])
        self.assertIn('-DUSE_MIMALLOC=ON',commands[0])
        self.assertIn('-DCADICAL=/stock/bin/cadical',commands[0])
        self.assertIn('-DSOLKEY_U01_KERNEL_OBSERVER=ON',commands[0])
        self.assertEqual(commands[1][-2:],['--parallel','1'])
        self.assertIn('/stage/build/stage1',commands[1])
        self.assertNotIn('/stock',commands[1])

    def test_stage_descriptor_excludes_outputs_and_does_not_modify_source(self):
        # Lightweight staging integration: mock only Git transport and pinned Git
        # identity, preserving real transforms, hashes and filesystem isolation.
        from types import SimpleNamespace
        import shutil
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp);source=root/'upstream';shutil.copytree(ROOT/'fixtures/u01-lean-upstream',source)
            observer=root/'observer';observer.mkdir()
            for name in b.OBSERVER:(observer/name).write_text('// observer fixture\n')
            stock=root/'stock';(stock/'bin').mkdir(parents=True);(stock/'lib').mkdir()
            for name in ('lean','lake','cadical'):(stock/'bin'/name).write_text('fixture')
            (stock/'lib'/'input.a').write_text('bootstrap artifact')
            tools=root/'tools';tools.mkdir()
            for name in ('cmake','make','cc','c++','pkg-config','bash'):(tools/name).write_text('build tool fixture')
            originals={p:(source/p).read_bytes() for p in b.HASHES}
            output=root/'stage'
            def fake_run(command,check):
                if 'clone' in command:shutil.copytree(Path(command[-2]),Path(command[-1]))
            with patch.object(b,'dependency_identity',return_value={'commit':b.MIMALLOC_COMMIT}),patch.object(b,'verify_pristine',side_effect=lambda x:x),patch.object(b,'run',return_value=b.PIN),patch.object(b.subprocess,'run',side_effect=fake_run),patch.object(b.shutil,'which',side_effect=lambda name:str(tools/name)):
                b.stage(SimpleNamespace(source=source,output=output,observer=observer,bootstrap_sdk=stock,mimalloc_source=source))
            descriptor=json.loads((output/'descriptor.json').read_bytes())
            self.assertEqual((output/'sdk-id').read_text().strip(),b.digest(b.canonical(descriptor)))
            self.assertNotIn('output',descriptor)
            self.assertNotIn('binaries',descriptor)
            self.assertEqual(descriptor['upstreamCommit'],b.PIN)
            self.assertEqual(set(descriptor['patchedSources']),set(b.HASHES))
            self.assertEqual(set(descriptor['dependencies']),{'mimalloc'})
            self.assertEqual(descriptor['buildConfig']['cadical'],b.file_identity(stock/'bin/cadical'))
            self.assertTrue((output/b.MIMALLOC_REL).is_dir())
            for p in b.HASHES:self.assertEqual((source/p).read_bytes(),originals[p])
            self.assertEqual((stock/'lib'/'input.a').read_text(),'bootstrap artifact')
            with patch.object(b,'dependency_identity',return_value={'commit':b.MIMALLOC_COMMIT}),patch.object(b,'verify_pristine',side_effect=lambda x:x),self.assertRaisesRegex(ValueError,'must not exist'):
                b.stage(SimpleNamespace(source=source,output=output,observer=observer,bootstrap_sdk=stock,mimalloc_source=source))

class BuildIdentity(unittest.TestCase):
    def test_build_overrides_and_whitelist(self):
        for key in ('LAKE_EXTRA_ARGS','LEAN_BASH','MAKEFILES','MAKEOVERRIDES','CMAKE_PREFIX_PATH','PKG_CONFIG_PATH',
                    'GNUMAKEFLAGS','LEAN_PATH','LEAN_SRC_PATH','LEAN_OPTS','CMAKE_GENERATOR_TOOLSET','BASH_ENV','CXXFLAGS'):
            with self.subTest(key=key),self.assertRaisesRegex(ValueError,key):b.reject_build_overrides({key:'untracked'})
        b.reject_build_overrides({'LEAN_NUM_THREADS':'4','CMAKE_BUILD_PARALLEL_LEVEL':'8','PATH':'/tools'})
        cfg={'environment':{'PATH':'/tools','HOME':'/home','LANG':'C','LC_ALL':'C'},'tools':{'bash':{'path':'/tools/bash'}}}
        with patch.dict(b.os.environ,{'NOT_A_BUILD_INPUT':'secret','MAKEFILES':'evil'}):
            env=b.build_environment(cfg)
        self.assertNotIn('NOT_A_BUILD_INPUT',env);self.assertNotIn('MAKEFILES',env)
        self.assertEqual(env['LEAN_NUM_THREADS'],'1');self.assertEqual(env['LEAN_BASH'],'/tools/bash')
        cfg['environment']['MAKEFILES']='evil'
        with self.assertRaises(ValueError):b.build_environment(cfg)

    def test_retargeted_invocation_detected(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            for name in ('old','new'):(root/name).write_text('same bytes')
            tool=root/'lean';tool.symlink_to(root/'old')
            before=b.file_identity(tool);tool.unlink();tool.symlink_to(root/'new')
            after=b.file_identity(tool)
            self.assertEqual(before['sha256'],after['sha256'])
            self.assertEqual(before['path'],after['path'])
            self.assertNotEqual(before,after)

    def test_exact_mimalloc_tag_and_full_tree(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp);(root/'source.c').write_text('original')
            answers={('rev-parse','HEAD'):b.MIMALLOC_COMMIT,('rev-parse','refs/tags/v2.2.3'):b.MIMALLOC_TAG,
                     ('rev-parse','refs/tags/v2.2.3^{}'):b.MIMALLOC_COMMIT,('rev-parse','HEAD^{tree}'):'tree',
                     ('status','--porcelain','--untracked-files=all','--ignored=matching'):''}
            with patch.object(b,'git',side_effect=lambda _,*args:answers[args]),patch.object(b.subprocess,'check_output',return_value=b'source.c\0'):
                before=b.dependency_identity(root)
                self.assertEqual(set(before['files']),{'source.c'})
                (root/'source.c').write_text('changed')
                self.assertNotEqual(before,b.dependency_identity(root))
                answers[('rev-parse','refs/tags/v2.2.3')]='different tag'
                with self.assertRaisesRegex(ValueError,'tag object'):b.dependency_identity(root)

class LibuvDependency(unittest.TestCase):
    def test_pinned_public_headers_reject_drift_and_symlinks(self):
        with tempfile.TemporaryDirectory() as temp:
            source=Path(temp);(source/'include/uv').mkdir(parents=True)
            (source/'include/uv.h').write_text('header')
            (source/'include/uv/version.h').write_text('version')
            answers={('rev-parse','HEAD'):b.LIBUV_COMMIT,
                     ('rev-parse','refs/tags/v1.48.0'):b.LIBUV_TAG,
                     ('rev-parse','refs/tags/v1.48.0^{}'):b.LIBUV_COMMIT,
                     ('rev-parse','HEAD^{tree}'):'tree',
                     ('status','--porcelain','--untracked-files=all','--ignored=matching'):''}
            with patch.object(b,'git',side_effect=lambda _,*args:answers[args]):
                before=b.libuv_identity(source)
                (source/'include/uv/version.h').write_text('changed')
                self.assertNotEqual(before,b.libuv_identity(source))
                (source/'include/escape.h').symlink_to(source/'include/uv.h')
                with self.assertRaisesRegex(ValueError,'symlink'):b.libuv_identity(source)
                (source/'include/escape.h').unlink()
                answers[('rev-parse','refs/tags/v1.48.0')]='wrong tag'
                with self.assertRaisesRegex(ValueError,'tag object'):b.libuv_identity(source)

    def test_actual_pkg_config_selects_only_absolute_static_archive(self):
        import os,subprocess,shlex
        with tempfile.TemporaryDirectory() as temp:
            out=Path(temp);(out/'pkgconfig').mkdir()
            archive=out/'stock/libuv.a';archive.parent.mkdir();archive.write_bytes(b'archive fixture')
            cfg={'libuvArchive':{'path':str(archive)},
                 'environment':{'PATH':os.environ['PATH'],'HOME':temp,'LANG':'C','LC_ALL':'C',
                                'PKG_CONFIG_LIBDIR':str(out/'pkgconfig')},
                 'tools':{'bash':{'path':'/bin/bash'}}}
            (out/'pkgconfig/libuv.pc').write_bytes(b.libuv_pc(out,cfg))
            with patch.dict(os.environ,{'PKG_CONFIG_PATH':'/untrusted','PKG_CONFIG_SYSROOT_DIR':'/untrusted'}):
                env=b.build_environment(cfg)
            self.assertNotIn('PKG_CONFIG_PATH',env);self.assertNotIn('PKG_CONFIG_SYSROOT_DIR',env)
            flags=shlex.split(subprocess.check_output(['pkg-config','--cflags','--libs','libuv'],env=env,text=True))
            self.assertIn(str(archive),flags)
            self.assertIn('-I'+str(out/b.LIBUV_REL/'include'),flags)
            self.assertTrue({'-lpthread','-ldl','-lrt'}.issubset(flags))
            self.assertNotIn('-luv',flags)
            cfg['libuvArchive']['path']='/bad path/libuv.a'
            with self.assertRaisesRegex(ValueError,'path characters'):b.libuv_pc(out,cfg)

class BuildLifecycle(unittest.TestCase):
    def test_expired_budget_never_launches(self):
        with patch.object(b.time, 'monotonic', return_value=2), patch.object(b.subprocess, 'Popen') as launch:
            with self.assertRaises(b.subprocess.TimeoutExpired):
                b.execute_build_commands([['unused']], {}, 1, None)
            launch.assert_not_called()

    def test_failure_and_timeout_kill_and_reap(self):
        from unittest.mock import Mock
        for status in (7, None):
            child=Mock(pid=123);child.wait.return_value=status
            clock=[0, 0] if status else [0, 2]
            error=ValueError if status else b.subprocess.TimeoutExpired
            with patch.object(b.time, 'monotonic', side_effect=clock), patch.object(b.subprocess, 'Popen', return_value=child), patch.object(b.os, 'killpg') as kill:
                with self.assertRaises(error):
                    b.execute_build_commands([['unused']], {}, 1, None)
                kill.assert_called_once_with(123, b.signal.SIGKILL)
                self.assertEqual(child.wait.call_args.args, ())
                self.assertEqual(child.wait.call_args.kwargs, {})

    def test_validation_holds_writer_lock(self):
        from types import SimpleNamespace
        class Checked(Exception): pass
        with tempfile.TemporaryDirectory() as temp:
            lock=Path(temp)/'writer.lock'
            def check(output):
                with lock.open('a') as other:
                    with self.assertRaises(BlockingIOError):
                        b.fcntl.flock(other, b.fcntl.LOCK_EX | b.fcntl.LOCK_NB)
                raise Checked()
            with patch.object(b, 'LOCK', lock), patch.object(b, 'verify_stage', side_effect=check):
                with self.assertRaises(Checked):
                    b.build(SimpleNamespace(output=Path(temp), timeout_seconds=1))

    def test_dangling_stage_is_not_fresh(self):
        from types import SimpleNamespace
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp);(root/'build').mkdir();(root/'build/stage1').symlink_to(root/'missing')
            with patch.object(b, 'LOCK', root/'writer.lock'), patch.object(b, 'verify_stage', return_value=({}, 'a'*64)):
                with self.assertRaisesRegex(ValueError, 'stage1 build directory exists'):
                    b.build(SimpleNamespace(output=root, timeout_seconds=1))

    def test_sigterm_reaps_real_child_and_restores_handler(self):
        import os, signal, subprocess, sys, time
        with tempfile.TemporaryDirectory() as temp:
            pidfile=Path(temp)/'child.pid'
            child_code=("import os,time;from pathlib import Path;p=Path("+repr(str(pidfile))+ ");t=p.with_suffix('.tmp');t.write_text(str(os.getpid()));t.replace(p);time.sleep(30)")
            worker=("import importlib.util,os,time;from pathlib import Path;"
                    "s=importlib.util.spec_from_file_location('builder',"+repr(str(ROOT/'build-u01-instrumented-lean.py'))+");"
                    "b=importlib.util.module_from_spec(s);s.loader.exec_module(b);"
                    "b.execute_build_commands("+repr([[sys.executable,'-c',child_code]])+",dict(os.environ),time.monotonic()+10,None)")
            supervisor=subprocess.Popen([sys.executable, '-B', '-c', worker])
            child_pid=None
            try:
                deadline=time.monotonic()+5
                while not pidfile.exists() and time.monotonic()<deadline:
                    time.sleep(0.01)
                self.assertTrue(pidfile.exists(), 'child did not start')
                child_pid=int(pidfile.read_text())
                supervisor.send_signal(signal.SIGTERM)
                self.assertEqual(supervisor.wait(timeout=5), 128+signal.SIGTERM)
                with self.assertRaises(ProcessLookupError):os.kill(child_pid, 0)
            finally:
                if supervisor.poll() is None:
                    supervisor.terminate()
                    try:supervisor.wait(timeout=5)
                    except subprocess.TimeoutExpired:supervisor.kill();supervisor.wait()
                if child_pid:
                    try:os.killpg(child_pid, signal.SIGKILL)
                    except ProcessLookupError:pass
            previous=signal.getsignal(signal.SIGTERM)
            b.execute_build_commands([], {}, time.monotonic()+1, None)
            self.assertEqual(signal.getsignal(signal.SIGTERM), previous)

if __name__=='__main__':unittest.main()
