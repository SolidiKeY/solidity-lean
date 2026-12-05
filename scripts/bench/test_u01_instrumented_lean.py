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
            self.assertFalse(b.generated_c_profile(descriptor['buildConfig']))
            with patch.object(b,'dependency_identity',return_value={'commit':b.MIMALLOC_COMMIT}),patch.object(b,'verify_pristine',side_effect=lambda x:x),patch.object(b,'run',return_value=b.PIN),patch.object(b.subprocess,'run',side_effect=fake_run),patch.object(b.shutil,'which',side_effect=lambda name:str(tools/name)):
                b.stage(SimpleNamespace(source=source,output=root/'o2-stage',observer=observer,bootstrap_sdk=stock,mimalloc_source=source,generated_c_o2=True))
            optin=json.loads((root/'o2-stage/descriptor.json').read_bytes())
            self.assertTrue(b.generated_c_profile(optin['buildConfig']))
            self.assertNotEqual(b.digest(b.canonical(descriptor)),b.digest(b.canonical(optin)))
            without_profile=dict(optin['buildConfig'])
            for key in b.PROFILE_FIELDS:without_profile.pop(key)
            self.assertEqual(without_profile,descriptor['buildConfig'])
            with patch.object(b,'dependency_identity',return_value={'commit':b.MIMALLOC_COMMIT}),patch.object(b,'verify_pristine',side_effect=lambda x:x),patch.object(b,'run',return_value=b.PIN),patch.object(b.subprocess,'run',side_effect=fake_run),patch.object(b.shutil,'which',side_effect=lambda name:str(tools/name)):
                b.stage(SimpleNamespace(source=source,output=root/'o0-stage',observer=observer,bootstrap_sdk=stock,mimalloc_source=source,generated_c_o0=True))
            o0=json.loads((root/'o0-stage/descriptor.json').read_bytes())
            self.assertEqual(b.generated_c_profile(o0['buildConfig']),'O0')
            self.assertEqual(o0['buildConfig'],dict(optin['buildConfig'],generatedCOptimization='O0',generatedCMakeOption=b.O0_CMAKE))
            self.assertEqual((root/'o0-stage/sdk-id').read_text().strip(),b.digest(b.canonical(o0)))
            self.assertEqual(len({b.digest(b.canonical(d)) for d in (descriptor,optin,o0)}),3)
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

class GeneratedCO2(unittest.TestCase):
    def fixture(self, root, profile='O2'):
        stage=root/'build/stage1';stage.mkdir(parents=True)
        tools=root/'tools';tools.mkdir()
        for name in ('cc','c++','lean'):(tools/name).write_text(name)
        cfg={'generatedCOptimization':profile,'generatedCMakeOption':b.PROFILE_CMAKE[profile],'useLake':True,
             'tools':{name:b.file_identity(tools/name) for name in ('cc','c++')},
             'bootstrapLean':b.file_identity(tools/'lean')}
        cache={'USE_LAKE':'ON','CCACHE':'OFF','CMAKE_BUILD_TYPE':'Release',
               'CMAKE_C_COMPILER':str(tools/'cc'),'CMAKE_CXX_COMPILER':str(tools/'c++'),
               'LEANC_CC':str(tools/'cc'),'CMAKE_C_FLAGS':'','CMAKE_CXX_FLAGS':'',
               'CMAKE_C_FLAGS_RELEASE':'-O3 -DNDEBUG','CMAKE_CXX_FLAGS_RELEASE':'-O3 -DNDEBUG',
               'LEAN_EXTRA_LAKEFILE_TOML':b.PROFILE_CMAKE[profile].split('=',1)[1]}
        (stage/'CMakeCache.txt').write_text(''.join(k+':STRING='+v+'\n' for k,v in cache.items()))
        targets=['Init','Std','Lean','Lake','LakeMain','Leanc']
        package={'name':'lean4','bootstrap':True,'defaultTargets':targets,'moreLeancArgs':['-'+profile],
                 'buildDir':str(stage),'srcDir':str(root/'source/src'),'irDir':'lib/temp',
                 'leanLibDir':'lib/lean','nativeLibDir':'lib/lean'}
        toml=''.join(k+' = '+json.dumps(v)+'\n' for k,v in package.items())
        toml+=''.join('\n[[lean_lib]]\nname = '+json.dumps(t)+'\n' for t in targets)
        (stage/'lakefile.toml').write_text(toml)
        for rel in ('kernel/CMakeFiles/kernel.dir/flags.make','runtime/CMakeFiles/leanrt.dir/flags.make',
                    'runtime/CMakeFiles/leanrt_initial-exec.dir/flags.make'):
            path=stage/rel;path.parent.mkdir(parents=True)
            path.write_text('# compile CXX with '+str(tools/'c++')+'\nCXX_FLAGS = -fPIC -fvisibility=hidden -fvisibility-inlines-hidden -O3 -DNDEBUG\n')
        return cfg

    def outputs(self, root, cfg):
        import shlex
        stage=root/'build/stage1';source=root/'source/src/Init.lean';source.parent.mkdir(parents=True)
        source.write_text('-- source');generated=stage/'lib/temp/Init.c';generated.parent.mkdir(parents=True)
        generated.write_text('// generated');obj=Path(str(generated)+'.o.export');obj.write_bytes(b'object')
        (stage/'lib/temp/empty.c').write_bytes(b'')
        olean=stage/'lib/lean/Init.olean';olean.parent.mkdir(parents=True);olean.write_bytes(b'olean')
        cargs=[cfg['tools']['cc']['path'],'-c','-o',str(obj),str(generated),'-I',str(stage/'include'),
               '-fstack-clash-protection','-fwrapv','-fPIC','-fvisibility=hidden','-Wno-unused-command-line-argument',
               '-O3','-DNDEBUG','-'+cfg['generatedCOptimization'],'-DLEAN_EXPORTING']
        leanargs=['LEAN_PATH='+str(stage/'lib/lean'),cfg['bootstrapLean']['path'],str(source),'-o',str(olean),'-c',str(generated)]
        traces=[Path(str(obj)+'.trace'),olean.with_suffix('.trace')]
        for path,args in zip(traces,(cargs,leanargs)):
            path.write_text(json.dumps({'synthetic':False,'log':[{'message':'.> '+shlex.join(args)}]}))
        return traces,cargs

    def test_default_and_exact_profile_commands(self):
        cfg={'bootstrapSdk':'/stock','cadical':{'path':'/stock/bin/cadical'},'tools':{n:{'path':'/tools/'+n} for n in ('cmake','make','cc','c++','pkg-config','bash')}}
        before=b.commands(Path('/stage'),{'buildConfig':cfg},'a'*64)
        self.assertFalse(b.generated_c_profile(cfg))
        self.assertFalse(any('USE_LAKE' in arg or 'LEAN_EXTRA_LAKEFILE' in arg for arg in before[0]))
        cfg.update(generatedCOptimization='O2',generatedCMakeOption=b.O2_CMAKE,useLake=True)
        after=b.commands(Path('/stage'),{'buildConfig':cfg},'a'*64)
        self.assertEqual(after[0],before[0]+['-DUSE_LAKE=ON',b.O2_CMAKE]);self.assertEqual(after[1],before[1])
        for key in b.PROFILE_FIELDS:
            broken=dict(cfg);broken.pop(key)
            with self.assertRaisesRegex(ValueError,'profile'):b.generated_c_profile(broken)
        for key,value in [('generatedCOptimization','O3'),('generatedCMakeOption',b.O2_CMAKE+' '),('useLake',1)]:
            with self.assertRaisesRegex(ValueError,'profile'):b.generated_c_profile(dict(cfg,**{key:value}))

    def test_configuration_rejects_effective_overrides(self):
        mutations=[('CMakeCache.txt','USE_LAKE:STRING=ON','USE_LAKE:STRING=OFF'),
                   ('CMakeCache.txt','CMAKE_CXX_FLAGS_RELEASE:STRING=-O3','CMAKE_CXX_FLAGS_RELEASE:STRING=-O2'),
                   ('CMakeCache.txt','LEANC_CC:STRING=','LEANC_CC:STRING=/wrong'),
                   ('lakefile.toml','moreLeancArgs = ["-O2"]','moreLeancArgs = ["-O3"]'),
                   ('lakefile.toml','name = "Init"','name = "Init"\nmoreLeancArgs = ["-O0"]'),
                   ('lakefile.toml','name = "lean4"','name = "lean4"\nenableArtifactCache = true'),
                   ('kernel/CMakeFiles/kernel.dir/flags.make','-O3','-O2')]
        for rel,old,new in mutations:
            with self.subTest(rel=rel,old=old),tempfile.TemporaryDirectory() as temp:
                root=Path(temp);cfg=self.fixture(root)
                b.validate_generated_c_configuration(root,cfg,before_build=True)
                path=root/'build/stage1'/rel;text=path.read_text();self.assertIn(old,text);path.write_text(text.replace(old,new))
                with self.assertRaises(ValueError):b.validate_generated_c_configuration(root,cfg,before_build=True)

    def test_executed_traces_and_freshness(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp);cfg=self.fixture(root);self.outputs(root,cfg)
            with self.assertRaisesRegex(ValueError,'already populated'):b.validate_generated_c_configuration(root,cfg,before_build=True)
            record=b.validate_generated_c_traces(root,cfg)
            self.assertEqual(record['generatedCTraceCount'],1);self.assertEqual(record['leanTraceCount'],1)
            self.assertEqual(len(record['traceIndexSha256']),64)
            self.assertEqual(record['linkerHelper'],{'path':'lib/temp/empty.c','sha256':b.digest(b''),'byteLength':0})
            (root/'tools/cc').write_text('changed')
            with self.assertRaisesRegex(ValueError,'compiler changed'):b.validate_generated_c_traces(root,cfg)

    def test_linker_helper_rejects_nonempty_missing_symlink_and_unknown(self):
        for kind in ('nonempty','missing','symlink','unknown'):
            with self.subTest(kind=kind),tempfile.TemporaryDirectory() as temp:
                root=Path(temp);cfg=self.fixture(root);self.outputs(root,cfg)
                helper=root/'build/stage1/lib/temp/empty.c'
                if kind == 'nonempty':helper.write_bytes(b' ')
                elif kind == 'missing':helper.unlink()
                elif kind == 'symlink':
                    helper.unlink();target=root/'empty-target';target.write_bytes(b'');helper.symlink_to(target)
                else:(helper.parent/'other-empty.c').write_bytes(b'')
                with self.assertRaisesRegex(ValueError,'helper|coverage differ'):b.validate_generated_c_traces(root,cfg)

    def test_missing_compiled_member_is_not_complete(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp);cfg=self.fixture(root);self.outputs(root,cfg)
            (root/'build/stage1/lib/temp/Uncompiled.c').write_text('// missing output')
            with self.assertRaisesRegex(ValueError,'coverage differ'):b.validate_generated_c_traces(root,cfg)

    def test_trace_failures_do_not_accept_requested_flags(self):
        mutations=[lambda r:r.update(synthetic=True),
                   lambda r:r['log'].append({'message':'fetched artifact from cache'}),
                   lambda r:r['log'].clear(),
                   lambda r:r['log'][0].update(message=r['log'][0]['message'].replace('-O3 -DNDEBUG -O2','-O2 -DNDEBUG -O3')),
                   lambda r:r['log'][0].update(message=r['log'][0]['message']+' -O0'),
                   lambda r:r['log'][0].update(message=r['log'][0]['message'].replace('-fPIC','')),
                   lambda r:r['log'][0].update(message=r['log'][0]['message'].replace('/tools/cc','/tools/other'))]
        for mutate in mutations:
            with self.subTest(mutation=mutate),tempfile.TemporaryDirectory() as temp:
                root=Path(temp);cfg=self.fixture(root);traces,_=self.outputs(root,cfg)
                record=json.loads(traces[0].read_text());mutate(record);traces[0].write_text(json.dumps(record))
                with self.assertRaises(ValueError):b.validate_generated_c_traces(root,cfg)
        for which in (0,1):
            with tempfile.TemporaryDirectory() as temp:
                root=Path(temp);cfg=self.fixture(root);traces,_=self.outputs(root,cfg);traces[which].unlink()
                with self.assertRaises((ValueError,FileNotFoundError)):b.validate_generated_c_traces(root,cfg)

    def test_validation_deadline_kills_stalled_reader(self):
        import os,time
        with tempfile.TemporaryDirectory() as temp:
            pidfile=Path(temp)/'validator.pid'
            def stall(index):
                pidfile.write_text(str(os.getpid()))
                time.sleep(20)
            started=time.monotonic()
            with self.assertRaises(b.subprocess.TimeoutExpired):
                b.bounded_validation(stall,0,started+0.3,None,lambda:False)
            self.assertLess(time.monotonic()-started,3)
            self.assertTrue(pidfile.exists())
            with self.assertRaises(ProcessLookupError):os.kill(int(pidfile.read_text()),0)

    def test_validation_cancellation_kills_stalled_reader(self):
        import os,time
        with tempfile.TemporaryDirectory() as temp:
            pidfile=Path(temp)/'validator.pid'
            def stall(index):
                pidfile.write_text(str(os.getpid()))
                time.sleep(20)
            with self.assertRaises(SystemExit) as result:
                b.bounded_validation(stall,0,time.monotonic()+10,None,pidfile.exists)
            self.assertEqual(result.exception.code,128+b.signal.SIGTERM)
            with self.assertRaises(ProcessLookupError):os.kill(int(pidfile.read_text()),0)

    def test_configuration_failure_prevents_build_command(self):
        from unittest.mock import Mock
        child=Mock(pid=123);child.wait.return_value=0
        def refuse(index):
            self.assertEqual(index,0)
            raise ValueError('invalid configured profile')
        with patch.object(b.time,'monotonic',return_value=0),patch.object(b.subprocess,'Popen',return_value=child) as launch:
            with self.assertRaisesRegex(ValueError,'invalid configured profile'):
                b.execute_build_commands([['configure'],['build']],{},10,None,refuse)
            self.assertEqual(launch.call_count,1)

class GeneratedCO0(unittest.TestCase):
    def test_exact_o0_commands_preserve_default_and_o2(self):
        cfg={'bootstrapSdk':'/stock','cadical':{'path':'/stock/bin/cadical'},'tools':{n:{'path':'/tools/'+n} for n in ('cmake','make','cc','c++','pkg-config','bash')}}
        default=b.commands(Path('/stage'),{'buildConfig':cfg},'a'*64)
        for profile in ('O2','O0'):
            bound=dict(cfg,generatedCOptimization=profile,generatedCMakeOption=b.PROFILE_CMAKE[profile],useLake=True)
            actual=b.commands(Path('/stage'),{'buildConfig':bound},'a'*64)
            self.assertEqual(actual,[default[0]+['-DUSE_LAKE=ON',b.PROFILE_CMAKE[profile]],default[1]])
            crossed=dict(bound,generatedCMakeOption=b.PROFILE_CMAKE['O0' if profile=='O2' else 'O2'])
            with self.assertRaisesRegex(ValueError,'profile'):b.commands(Path('/stage'),{'buildConfig':crossed},'a'*64)

    def test_actual_o0_configuration_trace_and_cross_profile_rejection(self):
        fixture=GeneratedCO2()
        for profile in ('O0','O2'):
            with self.subTest(profile=profile),tempfile.TemporaryDirectory() as temp:
                root=Path(temp);cfg=fixture.fixture(root,profile)
                b.validate_generated_c_configuration(root,cfg,before_build=True)
                traces,_=fixture.outputs(root,cfg)
                self.assertEqual(b.validate_generated_c_traces(root,cfg)['generatedCTraceCount'],1)
                other='O2' if profile=='O0' else 'O0'
                crossed=dict(cfg,generatedCOptimization=other,generatedCMakeOption=b.PROFILE_CMAKE[other])
                with self.assertRaisesRegex(ValueError,'profile mismatch'):b.validate_generated_c_configuration(root,crossed,before_build=False)
                original=traces[0].read_text()
                for mutation in (original.replace('-'+profile,'-'+other),
                                 original.replace('-O3 -DNDEBUG -'+profile,'-'+profile+' -DNDEBUG -O3'),
                                 original.replace('-DLEAN_EXPORTING','-DLEAN_EXPORTING -O1')):
                    traces[0].write_text(mutation)
                    with self.assertRaisesRegex(ValueError,'optimization ordering'):b.validate_generated_c_traces(root,cfg)
                traces[0].write_text(original)
                flags=root/'build/stage1/runtime/CMakeFiles/leanrt.dir/flags.make'
                flags.write_text(flags.read_text().replace('-O3','-O0'))
                with self.assertRaisesRegex(ValueError,'C.. Release'):b.validate_generated_c_traces(root,cfg)

    def test_cli_and_direct_stage_reject_mixed_profiles(self):
        import subprocess,sys
        from types import SimpleNamespace
        with patch.object(b,'verify_pristine') as verify:
            with self.assertRaisesRegex(ValueError,'mutually exclusive'):
                b.stage(SimpleNamespace(generated_c_o0=True,generated_c_o2=True))
            verify.assert_not_called()
        command=[sys.executable,'-B',str(ROOT/'build-u01-instrumented-lean.py'),'stage']
        for name in ('source','output','observer','bootstrap-sdk','mimalloc-source'):
            command.extend(['--'+name,'/must-not-read'])
        result=subprocess.run(command+['--generated-c-o0','--generated-c-o2'],capture_output=True,text=True)
        self.assertEqual(result.returncode,2)
        self.assertIn('not allowed with argument',result.stderr)

class IndependentSupervisor(unittest.TestCase):
    def test_large_descriptor_projects_only_required_validation_inputs(self):
        with tempfile.TemporaryDirectory() as temp:
            config=GeneratedCO2().fixture(Path(temp))
            config['bootstrapLibraryInputs']={'large.a':'x'*(1100*1024)}
            self.assertGreater(len(json.dumps(config)),1024*1024)
            projected=b.validation_config(config)
            self.assertEqual(set(projected),b.PROFILE_FIELDS|{'tools','bootstrapLean'})
            self.assertLess(len(json.dumps(projected)),4096)
            b.validate_generated_c_configuration(Path(temp),projected,before_build=True)
            GeneratedCO2().outputs(Path(temp),config)
            self.assertEqual(b.validate_generated_c_traces(Path(temp),projected),b.validate_generated_c_traces(Path(temp),config))

    def test_expired_budget_does_not_launch(self):
        with patch.object(b.subprocess,'Popen') as launch:
            with self.assertRaisesRegex(ValueError,'before supervisor launch'):
                b.execute_profile_commands([['unused']],{},b.time.monotonic()-1,0,None)
            launch.assert_not_called()

    def test_normal_and_failed_command(self):
        import sys,time,os
        with tempfile.TemporaryDirectory() as temp:
            with (Path(temp)/'lock').open('a') as lock:
                b.fcntl.flock(lock,b.fcntl.LOCK_EX)
                b.execute_profile_commands([[sys.executable,'-c','pass']],dict(os.environ),time.monotonic()+5,lock.fileno(),None)
                with self.assertRaisesRegex(ValueError,'incomplete'):
                    b.execute_profile_commands([[sys.executable,'-c','raise SystemExit(7)']],dict(os.environ),time.monotonic()+5,lock.fileno(),None)

    def test_partial_payload_deadline_and_eof_never_launch(self):
        import subprocess,sys,time
        for close in (False,True):
            with self.subTest(close=close),tempfile.TemporaryDirectory() as temp:
                with (Path(temp)/'lock').open('a') as lock:
                    b.fcntl.flock(lock,b.fcntl.LOCK_EX)
                    guard=subprocess.Popen([sys.executable,'-B',str(ROOT/'build-u01-instrumented-lean.py'),
                                            '_u01-supervisor',str(lock.fileno()),str(time.monotonic()+0.3)],
                                           stdin=subprocess.PIPE,pass_fds=(lock.fileno(),),stderr=subprocess.DEVNULL)
                    try:
                        guard.stdin.write(b'{');guard.stdin.flush()
                        if close:guard.stdin.close()
                        self.assertNotEqual(guard.wait(timeout=3),0)
                    finally:
                        if not guard.stdin.closed:guard.stdin.close()
                        if guard.poll() is None:guard.kill();guard.wait()

    def test_controller_death_during_blocked_validation(self):
        import os,signal,subprocess,sys,time
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp);cfg=GeneratedCO2().fixture(root)
            cache=root/'build/stage1/CMakeCache.txt';cache.unlink();os.mkfifo(cache)
            lockpath=root/'lock'
            controller=("import importlib.util,os,time;from pathlib import Path;"
                        "s=importlib.util.spec_from_file_location('b',"+repr(str(ROOT/'build-u01-instrumented-lean.py'))+");"
                        "b=importlib.util.module_from_spec(s);s.loader.exec_module(b);"
                        "lock=Path("+repr(str(lockpath))+").open('a');b.fcntl.flock(lock,b.fcntl.LOCK_EX);"
                        "b.execute_profile_commands("+repr([[sys.executable,'-c','pass']])+",dict(os.environ),time.monotonic()+10,lock.fileno(),"+repr({'output':str(root),'config':cfg})+")")
            parent=subprocess.Popen([sys.executable,'-B','-c',controller],stderr=subprocess.DEVNULL)
            guard=reader=None
            children=b.direct_children
            try:
                until=time.monotonic()+5
                while time.monotonic()<until:
                    guards=children(parent.pid)
                    if guards:
                        guard=guards[0];readers=children(guard)
                        if readers:
                            # Reader has the Python supervisor command line;
                            # the preceding short command has a separate argv.
                            candidate=readers[0]
                            if b'_u01-supervisor' in Path('/proc/'+str(candidate)+'/cmdline').read_bytes():
                                reader=candidate;break
                    time.sleep(0.01)
                self.assertIsNotNone(reader)
                parent.kill();parent.wait(timeout=3)
                until=time.monotonic()+3
                while Path('/proc/'+str(reader)).exists() and time.monotonic()<until:time.sleep(0.01)
                with self.assertRaises(ProcessLookupError):os.kill(reader,0)
                with lockpath.open('a') as probe:b.fcntl.flock(probe,b.fcntl.LOCK_EX|b.fcntl.LOCK_NB)
            finally:
                if parent.poll() is None:parent.kill();parent.wait()
                for pid in (reader,guard):
                    if pid:
                        try:os.kill(pid,signal.SIGKILL)
                        except ProcessLookupError:pass

    def test_controller_death_cancel_and_deadline_reap_tree(self):
        import os,signal,subprocess,sys,time
        for mode in ('kill','cancel','deadline'):
            with self.subTest(mode=mode),tempfile.TemporaryDirectory() as temp:
                root=Path(temp);lockpath=root/'lock';pidfile=root/'pids'
                code=("import os,subprocess,sys,time,json;from pathlib import Path;"
                      "g=subprocess.Popen([sys.executable,'-c','import time;time.sleep(30)']);"
                      "p=Path("+repr(str(pidfile))+");q=p.with_suffix('.tmp');q.write_text(json.dumps([os.getppid(),os.getpid(),g.pid]));q.replace(p);time.sleep(30)")
                controller=("import importlib.util,os,time;from pathlib import Path;"
                            "s=importlib.util.spec_from_file_location('b',"+repr(str(ROOT/'build-u01-instrumented-lean.py'))+");"
                            "b=importlib.util.module_from_spec(s);s.loader.exec_module(b);"
                            "lock=Path("+repr(str(lockpath))+").open('a');b.fcntl.flock(lock,b.fcntl.LOCK_EX);"
                            "b.execute_profile_commands("+repr([[sys.executable,'-c',code]])+",dict(os.environ),time.monotonic()+"+('0.8' if mode=='deadline' else '10')+",lock.fileno(),None)")
                parent=subprocess.Popen([sys.executable,'-B','-c',controller],stderr=subprocess.DEVNULL)
                pids=[]
                try:
                    until=time.monotonic()+5
                    while not pidfile.exists() and time.monotonic()<until:time.sleep(0.01)
                    self.assertTrue(pidfile.exists())
                    pids=json.loads(pidfile.read_text());guard,child,grandchild=pids
                    if mode=='kill':
                        os.kill(guard,signal.SIGSTOP)
                        parent.kill();parent.wait(timeout=3)
                        # Controller is gone; the independent guard still owns
                        # the same lock while its command tree awaits cleanup.
                        with lockpath.open('a') as probe:
                            with self.assertRaises(BlockingIOError):b.fcntl.flock(probe,b.fcntl.LOCK_EX|b.fcntl.LOCK_NB)
                        os.kill(guard,signal.SIGCONT)
                    elif mode=='cancel':parent.terminate()
                    if mode!='kill':self.assertNotEqual(parent.wait(timeout=5),0)
                    until=time.monotonic()+5
                    while time.monotonic()<until:
                        if not any(Path('/proc/'+str(pid)).exists() for pid in (child,grandchild)):break
                        time.sleep(0.01)
                    for pid in (child,grandchild):
                        with self.assertRaises(ProcessLookupError):os.kill(pid,0)
                    with lockpath.open('a') as probe:b.fcntl.flock(probe,b.fcntl.LOCK_EX|b.fcntl.LOCK_NB)
                finally:
                    if parent.poll() is None:parent.kill();parent.wait()
                    if pids:
                        try:os.kill(pids[0],signal.SIGCONT)
                        except ProcessLookupError:pass
                        for pid in pids:
                            try:os.kill(pid,signal.SIGKILL)
                            except ProcessLookupError:pass

if __name__=='__main__':unittest.main()
