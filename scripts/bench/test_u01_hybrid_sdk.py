import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('hybrid', ROOT / 'build-u01-hybrid-sdk.py')
h = importlib.util.module_from_spec(spec)
spec.loader.exec_module(h)


def elf(symbol='initialize_Lean', defined=True, info=0x12):
    strings = b'\0' + symbol.encode() + b'\0'
    data = bytearray(64)
    text_at = len(data)
    data += b'\xc3'
    strings_at = len(data)
    data += strings
    data += bytes((-len(data)) % 8)
    symbols_at = len(data)
    data += bytes(24)
    data += struct.pack('<IBBHQQ', 1, info, 0, 1 if defined else 0, 0, 1)
    sections_at = len(data)
    data += bytes(64)
    data += struct.pack('<IIQQQQIIQQ', 0, 1, 6, 0, text_at, 1, 0, 0, 1, 0)
    data += struct.pack('<IIQQQQIIQQ', 0, 3, 0, 0, strings_at, len(strings), 0, 0, 1, 0)
    data += struct.pack('<IIQQQQIIQQ', 0, 2, 0, 0, symbols_at, 48, 2, 1, 8, 24)
    data[:64] = struct.pack('<16sHHIQQQIHHHHHH',
        b'\x7fELF\x02\x01\x01' + bytes(9), 1, 62, 1, 0, 0, sections_at, 0,
        64, 0, 0, 64, 4, 0)
    return bytes(data)


def archive(members):
    data = bytearray(b'!<arch>\n')
    records = []
    for index, (name, body) in enumerate(members, 1):
        header_at = len(data)
        header = (name.ljust(16) + '0'.ljust(12) + '0'.ljust(6) +
                  '0'.ljust(6) + '100644'.ljust(8) + str(len(body)).ljust(10) + '`\n')
        assert len(header) == 60
        data += header.encode() + body
        if len(body) % 2:
            data += b'\n'
        records.append(dict(name=name.rstrip('/'), memberOrdinal=index,
            headerOffset=header_at, dataOffset=header_at + 60,
            bytes=len(body), sha256=hashlib.sha256(body).hexdigest(),
            definedGlobalFunction='initialize_Lean'))
    return bytes(data), records


class ArchiveContract(unittest.TestCase):
    def select(self, payload, expected):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / 'libLean.a'
            path.write_bytes(payload)
            return h.select_lean_root(path, expected)


    def root_fixture(self, members):
        payload, records = archive(members)
        expected = records[-1]
        return payload, expected

    def choose(self, payload, expected):
        with patch.object(h, 'ROOT_ARCHIVE', hashlib.sha256(payload).hexdigest()), \
             patch.object(h, 'ROOT_ARCHIVE_BYTES', len(payload)), \
             patch.object(h, 'ROOT_MEMBER_COUNT', len(h.archive_members(payload))), \
             patch.object(h, 'ROOT_MEMBER', expected):
            return self.select(payload, expected)

    def test_duplicate_names_select_unique_defined_root(self):
        root = elf()
        data, expected = self.root_fixture([('Lean.o/', elf('other')), ('Lean.o/', root)])
        self.assertEqual(self.choose(data, expected), root)

    def test_duplicate_or_non_global_root_is_rejected(self):
        for first, second in [(elf(), elf()), (elf('other'), elf(defined=False)),
                              (elf('other'), elf(info=0x02)), (elf('other'), elf(info=0x22)),
                              (elf('other'), elf(info=0x11))]:
            data, expected = self.root_fixture([('Lean.o/', first), ('Lean.o/', second)])
            with self.subTest(info=second), self.assertRaises(ValueError):
                self.choose(data, expected)

    def test_root_metadata_is_binding(self):
        data, expected = self.root_fixture([('Lean.o/', elf())])
        for key, wrong in [('memberOrdinal', 2), ('headerOffset', 9), ('dataOffset', 69),
                           ('bytes', 1), ('sha256', '0'*64), ('name', 'wrong.o')]:
            with self.subTest(field=key), self.assertRaises(ValueError):
                self.choose(data, dict(expected, **{key: wrong}))

    def test_archive_rejects_malformed_headers_payloads_and_names(self):
        good, _ = archive([('x.o/', b'123')])
        long_bad, _ = archive([('/99', b'abc')])
        cases = [b'!<thin>\n', good[:-1], good[:-4], good+b'x',
                 good[:8]+bytes(60), good[:56]+b'-1        '+good[66:],
                 good[:56]+b'9999999999'+good[66:], long_bad]
        for data in cases:
            with self.subTest(data=data[:30]), self.assertRaises(ValueError):
                h.archive_members(data)

    def test_archive_long_name_requires_bounded_terminator(self):
        for names, reference in [(b'long.o', '/0'), (b'long.o/\n', '/99')]:
            data, _ = archive([('//', names), (reference, elf())])
            with self.assertRaises(ValueError):
                h.archive_members(data)

    def test_elf_rejects_invalid_layout_and_symbols(self):
        good = elf()
        sh = struct.unpack_from('<Q', good, 40)[0]
        mutations = [
            (18, '<H', 183), (40, '<Q', len(good)+1), (58, '<H', 1),
            (60, '<H', 65535), (sh+3*64+56, '<Q', 0),
            (sh+3*64+32, '<Q', 47), (sh+3*64+40, '<I', 20),
            (sh+2*64+24, '<Q', len(good)+1)]
        sym = struct.unpack_from('<Q', good, sh+3*64+24)[0]+24
        mutations += [(sym, '<I', 9999), (sym+6, '<H', 7)]
        for offset, fmt, value in mutations:
            data = bytearray(good)
            struct.pack_into(fmt, data, offset, value)
            with self.subTest(offset=offset, value=value), self.assertRaises(ValueError):
                h.elf_symbols(bytes(data))
        strings = struct.unpack_from('<Q', good, sh+2*64+24)[0]
        length = struct.unpack_from('<Q', good, sh+2*64+32)[0]
        data = bytearray(good)
        data[strings+length-1] = 65
        with self.assertRaises(ValueError):
            h.elf_symbols(bytes(data))


class IdentityContract(unittest.TestCase):
    def test_helper_bytes_checked_before_import(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            (path/'build-u01-instrumented-lean.py').write_text('raise RuntimeError("executed")')
            with patch.object(h, 'HERE', path), \
                 patch.object(h.importlib.util, 'spec_from_file_location') as execute:
                with self.assertRaisesRegex(ValueError, 'before import'):
                    h.load_helper('build-u01-instrumented-lean.py')
                execute.assert_not_called()

    def test_unapproved_stock_sets_and_symlinks_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            stock = Path(temp)
            root = stock/'lib/lean'
            root.mkdir(parents=True)
            (root/'Init.olean').write_bytes(b'wrong')
            with self.assertRaisesRegex(ValueError, 'stock'):
                h.stock_inputs(stock)
            (root/'Init.olean').unlink()
            (root/'Init.olean').symlink_to('/dev/null')
            with self.assertRaisesRegex(ValueError, 'symlink'):
                h.stock_inputs(stock)

    def test_old_descriptor_kind_cannot_be_accepted(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            descriptor = {'kind': 'u01-instrumented-sdk-source', 'schemaVersion': 1}
            (root/'descriptor.json').write_bytes(h.canonical(descriptor))
            (root/'sdk-id').write_text(h.sha(h.canonical(descriptor))+'\n')
            with self.assertRaisesRegex(ValueError, 'kind'):
                h.read_descriptor(root)

    def test_hybrid_commands_have_no_default_build_or_retry(self):
        commands = h.hybrid_commands(Path('/fresh'), {'python': {'path': '/python'}}, 'SDK_ID')
        self.assertEqual([cmd[-2] for cmd in commands], list(h.PHASES))
        self.assertTrue(all(cmd[:2] == ['/python', '-B'] and cmd[-1] == 'SDK_ID' for cmd in commands))
        self.assertTrue(all('_step' in cmd for cmd in commands))


class BuildContract(unittest.TestCase):
    def descriptor(self):
        cfg = {'bootstrapLean': {'path': '/stock/bin/lean'},
               'tools': {x: {'path': '/tools/'+x} for x in ('cmake', 'bash')}}
        return {'nativeDescriptor': {'buildConfig': cfg},
                'extraTools': {'ar': {'path': '/tools/ar'}},
                'python': {'path': '/python'}}

    def test_link_order_survives_canonical_json(self):
        descriptor = self.descriptor()
        recipe = json.loads(h.canonical(h.recipe(Path('/fresh'), descriptor)))
        self.assertEqual(set(recipe['links']), set(h.LINK_ORDER))
        self.assertNotEqual(list(recipe['links']), list(h.LINK_ORDER))
        self.assertLess(h.LINK_ORDER.index('lib/lean/libleanshared.so'),
                        h.LINK_ORDER.index('lib/lean/libLake_shared.so'))
        self.assertLess(h.LINK_ORDER.index('lib/lean/libLake_shared.so'),
                        h.LINK_ORDER.index('bin/lake'))
        self.assertEqual(recipe['native'][-len(h.NATIVE_TARGETS):], list(h.NATIVE_TARGETS))
        self.assertNotIn('make_stdlib', recipe['native'])
        for command in recipe['links'].values():
            self.assertNotIn('/stock/lib/lean/libleanshared.so', command)

    def test_fresh_entrypoint_set_is_exact(self):
        files = h.expected_entry_files()
        for suffix in h.MODULE_SUFFIXES:
            self.assertIn('lib/lean/LakeMain'+suffix, files)
        self.assertIn('lib/lean/Leanc.olean', files)
        self.assertIn('lib/lean/Leanc.ilean', files)
        self.assertNotIn('lib/lean/Leanc.ir', files)
        self.assertIn('lib/lean/libLeanc.a', files)

    def test_stage_rejects_input_overlap_and_symlink_before_mutation(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            stock = root/'stock'
            stock.mkdir()
            for output in (stock/'new', root, stock):
                with self.subTest(output=output), self.assertRaises(ValueError):
                    h.validate_output_location(output, [stock])
            (root/'alias').symlink_to(stock, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, 'symlink'):
                h.validate_output_location(root/'alias/new', [stock])
            self.assertEqual(h.validate_output_location(root/'fresh', [stock]), root/'fresh')

    def test_failed_attempt_cannot_resume_and_preserves_original_deadline(self):
        from types import SimpleNamespace
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            output = root/'stage'
            output.mkdir()
            (output/'receipts').mkdir()
            desc = self.descriptor()
            captured = []
            def failed(commands, environment, deadline, lockfd, validation):
                captured.append((commands, deadline, validation))
                raise ValueError('controlled failure')
            original_read = Path.read_text
            def read(path, *args, **kwargs):
                if str(path) == '/proc/swaps':
                    return 'Filename Type Size Used Priority\n'
                if str(path) == '/proc/meminfo':
                    return 'MemTotal: 20000000 kB\nMemAvailable: 18000000 kB\n'
                return original_read(path, *args, **kwargs)
            with patch.object(h.os, 'sched_getaffinity', return_value={0}), \
                 patch.object(h.old, 'LOCK', root/'lock'), \
                 patch.object(h.old, 'reject_build_overrides'), \
                 patch.object(h.old, 'build_environment', return_value={}), \
                 patch.object(h, 'read_descriptor', return_value=(desc, 'a'*64)), \
                 patch.object(h.old, 'execute_profile_commands', side_effect=failed), \
                 patch.object(Path, 'read_text', read):
                args = SimpleNamespace(output=output, timeout_seconds=3600)
                with self.assertRaisesRegex(ValueError, 'controlled failure'):
                    h.build(args)
                attempt = json.loads((output/'attempt.json').read_text())
                self.assertEqual(attempt['deadline']-attempt['startMonotonic'], 3600)
                self.assertEqual(captured[0][1], attempt['deadline'])
                self.assertIsNone(captured[0][2])
                with self.assertRaises(FileExistsError):
                    h.build(args)
                self.assertEqual(len(captured), 1)
                self.assertFalse((output/'receipts/phase-seal.json').exists())

    def test_dotted_receipt_label_and_path_escape(self):
        import sys
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            import time
            start=time.monotonic()
            (root/'attempt.json').write_text(json.dumps({'sdkId':h.sha(h.canonical({})), 'startMonotonic':start, 'deadline':start+3600}))
            log = h.run_command(root, {}, 'link-libleanshared.so', [sys.executable, '-c', 'pass'], env={})
            self.assertTrue(log.is_file())
            for label in ('../escape', '/absolute', '..', 'a/b', 'a..b'):
                with self.subTest(label=label), self.assertRaises(ValueError):
                    h.run_command(root, {}, label, [sys.executable, '-c', 'pass'], env={})

    def test_dependency_flags_normalize_only_exact_cmake_paths(self):
        directory=Path('/build/kernel');base=Path('/build')
        argv=['/usr/bin/c++','-O3','-o','CMakeFiles/kernel.dir/x.cpp.o','-c','/source/x.cpp']
        deps=['-MD','-MT','kernel/CMakeFiles/kernel.dir/x.cpp.o','-MF','CMakeFiles/kernel.dir/x.cpp.o.d']
        actual=argv[:2]+deps+argv[2:]
        self.assertEqual(h.normalize_native_argv(actual,directory,base),tuple(argv))
        self.assertEqual(h.normalize_native_argv(argv,directory,base),tuple(argv))
        for bad in (actual+['-MF','other'],actual[:4]+['wrong']+actual[5:],actual[:6]+['wrong']+actual[7:],argv+['-MT','x']):
            with self.assertRaises(ValueError):
                h.normalize_native_argv(bad,directory,base)
        changed=list(actual);changed[1]='-O0'
        self.assertNotEqual(h.normalize_native_argv(changed,directory,base),tuple(argv))

    def test_expired_command_never_launches(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp)
            (root/'attempt.json').write_text(json.dumps({'sdkId':h.sha(h.canonical({})), 'startMonotonic':0, 'deadline':3600}))
            with patch.object(h.time,'monotonic',return_value=3601), patch.object(h.subprocess,'run') as launch:
                with self.assertRaisesRegex(ValueError,'deadline'):
                    h.run_command(root,{},'after-deadline',['never'],env={})
                launch.assert_not_called()

    def test_unsupported_budget_rejected_before_launch(self):
        from types import SimpleNamespace
        with patch.object(h.old, 'execute_profile_commands') as launch:
            with self.assertRaisesRegex(ValueError, '3600'):
                h.build(SimpleNamespace(output=Path('/unused'), timeout_seconds=3601))
            launch.assert_not_called()



class LinkInputContract(unittest.TestCase):
    def test_needed_libraries_are_bound_and_artifact_specific(self):
        inputs={'files':{'libc':{'kind':'elf','soname':'libc.so.6'}}}
        libc=' 0x1 (NEEDED) Shared library: [libc.so.6]\n'
        self.assertEqual(h.needed_policy('lib/lean/libInit_shared.so',libc,inputs),['libc.so.6'])
        for text in (libc+libc,libc.replace('libc.so.6','/tmp/libc.so.6'),libc.replace('libc.so.6','evil.so'),libc+' (AUDIT) [x]'):
            with self.assertRaises(ValueError):
                h.needed_policy('lib/lean/libInit_shared.so',text,inputs)
        with self.assertRaises(ValueError):
            h.needed_policy('bin/lake',libc,inputs)
        lake=libc+' (NEEDED) Shared library: [libLake_shared.so]\n'
        self.assertIn('libLake_shared.so',h.needed_policy('bin/lake',lake,inputs))

    def test_linker_script_grammar_rejects_unbound_directives(self):
        self.assertEqual(h.linker_script_operands(b'/* note */ GROUP ( libc.so.6 AS_NEEDED ( -lgcc ) )'),['libc.so.6','-lgcc'])
        for data in (b'INCLUDE evil',b'GROUP ( libc.so.6',b'GROUP ( libc.so.6 ) )',b'OUTPUT_FORMAT ( elf32-i386 ) GROUP ( x )'):
            with self.assertRaises(ValueError):
                h.linker_script_operands(data)

    def test_stub_map_requires_exact_compiler_assembler_correlation(self):
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp);empty=root/'empty.c';empty.write_bytes(b'')
            inputs={'tools':{name:{'resolvedPath':str(root/name)} for name in ('cc1','as','collect2')}}
            log=f'{root}/cc1 {empty} -o /tmp/ccABC.s\n{root}/as -o /tmp/ccABC.o /tmp/ccABC.s\n{root}/collect2 /tmp/ccABC.o\n'
            result=h.validate_link_map('lib/lean/libInit_shared.so','LOAD /tmp/ccABC.o\n',log,empty,inputs,{},set())
            self.assertFalse(result['runtimeClosureValidated'])
            self.assertFalse(result['ephemeral']['objectHashAvailable'])
            for mapping,trace in [('LOAD /tmp/other.o\n',log),('LOAD /tmp/ccABC.o\nLOAD /tmp/ccABC.o\n',log),('LOAD /tmp/ccABC.o\n',log.replace('/tmp/ccABC.s','/tmp/evil.s',1))]:
                with self.assertRaises((ValueError,FileNotFoundError)):
                    h.validate_link_map('lib/lean/libInit_shared.so',mapping,trace,empty,inputs,{},set())
            empty.write_bytes(b'int unexpected;')
            with self.assertRaises(ValueError):
                h.ephemeral_stub_object('lib/lean/libInit_shared.so',log,empty,inputs['tools'])

    def test_elf_interpreter_is_exact_and_not_allowed_on_shared_library(self):
        with tempfile.TemporaryDirectory() as temp:
            loader=Path(temp)/'loader';loader.write_bytes(b'fixture')
            other=Path(temp)/'other';other.write_bytes(b'fixture')
            inputs={'files':{'ld-linux-x86-64.so.2':{'resolvedPath':str(loader)}}}
            text=f'[Requesting program interpreter: {loader}]'
            h.interpreter_policy('bin/lean',text,inputs)
            for name,value in [('bin/lean',''),('bin/lean',text+text),('bin/lean',text.replace(str(loader),str(other))),('lib/lean/libInit_shared.so',text)]:
                with self.assertRaises(ValueError):
                    h.interpreter_policy(name,value,inputs)

if __name__ == '__main__':
    unittest.main()
