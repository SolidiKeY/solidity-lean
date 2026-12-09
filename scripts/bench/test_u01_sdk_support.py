"""Packaging controls only; no real SDK build or measurement acceptance."""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location('support', Path(__file__).with_name('package-u01-sdk.py'))
support = importlib.util.module_from_spec(spec)
spec.loader.exec_module(support)


class Packaging(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.stock, self.sdk = self.root/'stock', self.root/'built'
        self.receipt = self.root/'receipt.json'
        for tree in (self.stock, self.sdk):
            (tree/'bin').mkdir(parents=True)
            (tree/'lib/lean').mkdir(parents=True)
            (tree/'include/lean').mkdir(parents=True)
            (tree/'bin/lean').write_bytes(b'Lean sentinel')
            (tree/'bin/leanc').write_bytes(b'generated compiler sentinel')
            (tree/'lib/lean/runtime.a').write_bytes(b'rebuilt runtime sentinel')
            (tree/'include/lean/lean.h').write_bytes(b'rebuilt header sentinel')
        for name in support.TOOLS:
            (self.stock/'bin'/name).write_bytes(name.encode())
            (self.stock/'bin'/name).chmod(0o755)
        (self.stock/'include/clang').mkdir()
        (self.stock/'include/clang/stdint.h').write_bytes(b'compiler header')
        (self.stock/'lib/libc++.so').write_bytes(b'INPUT(libc++.so.1 -lc++abi -lunwind)')
        (self.stock/'lib/libc++.so.1').write_bytes(b'support library')
        (self.stock/'lib/alias.so').symlink_to('libc++.so.1')

    def package(self):
        return support.package(self.stock, self.sdk, self.receipt)

    def test_exact_support_and_rebuilt_files_untouched(self):
        sentinels = {p.relative_to(self.sdk):p.read_bytes() for p in self.sdk.rglob('*') if p.is_file()}
        result = self.package()
        self.assertEqual(len(result['files']), 7)
        self.assertFalse(result['measurementAccepted'])
        self.assertFalse(result['observerValidated'])
        self.assertEqual(json.loads(self.receipt.read_text()), result)
        for path, data in sentinels.items():
            self.assertEqual((self.sdk/path).read_bytes(), data)
            self.assertNotIn(str(path), result['files'])
        self.assertFalse((self.sdk/'lib/alias.so').is_symlink())
        self.assertEqual((self.sdk/'lib/alias.so').read_bytes(), b'support library')
        self.assertEqual((self.sdk/'bin/clang').stat().st_mode & 0o777, 0o755)

    def test_collision_preflight_writes_nothing(self):
        (self.sdk/'lib/alias.so').write_bytes(b'keep')
        with self.assertRaisesRegex(ValueError, 'collision'):
            self.package()
        self.assertFalse((self.sdk/'bin/clang').exists())
        self.assertEqual((self.sdk/'lib/alias.so').read_bytes(), b'keep')
        self.assertFalse(self.receipt.exists())

    def test_destination_symlink_ancestor_rejected(self):
        (self.sdk/'include/clang').symlink_to(self.stock/'include/clang', target_is_directory=True)
        with self.assertRaisesRegex(ValueError, 'collision|ancestor symlink'):
            self.package()
        self.assertFalse((self.sdk/'bin/clang').exists())

    def test_source_symlink_escape_and_lean_alias_rejected(self):
        for target in (self.root/'outside', self.stock/'lib/lean/runtime.a'):
            target.write_bytes(b'untouched')
            alias = self.stock/'lib/alias.so'
            alias.unlink()
            alias.symlink_to(target)
            with self.assertRaisesRegex(ValueError, 'escapes selected'):
                self.package()
        self.assertFalse(self.receipt.exists())

    def test_source_directory_link_and_special_bits_rejected(self):
        alias = self.stock/'lib/alias.so'
        alias.unlink()
        alias.symlink_to(self.stock/'include/clang', target_is_directory=True)
        with self.assertRaisesRegex(ValueError, 'directory symlink'):
            self.package()
        alias.unlink()
        (self.stock/'bin/clang').chmod(0o4755)
        with self.assertRaisesRegex(ValueError, 'special permission'):
            self.package()

    def test_required_tools_cannot_be_directories_or_nonexecutables(self):
        tool = self.stock/'bin/clang'
        tool.unlink()
        tool.mkdir()
        with self.assertRaisesRegex(ValueError, 'required compiler tool'):
            self.package()
        tool.rmdir()
        tool.write_bytes(b'clang')
        tool.chmod(0o644)
        with self.assertRaisesRegex(ValueError, 'not executable'):
            self.package()
        self.assertFalse(self.receipt.exists())

    def test_receipt_collision_overlap_and_rerun_rejected(self):
        with self.assertRaisesRegex(ValueError, 'overlap'):
            support.package(self.stock, self.stock/'lib', self.receipt)
        self.receipt.write_text('preserve')
        with self.assertRaisesRegex(ValueError, 'receipt must be new'):
            self.package()
        self.assertEqual(self.receipt.read_text(), 'preserve')
        self.receipt.unlink()
        self.package()
        self.receipt.unlink()
        with self.assertRaisesRegex(ValueError, 'collision'):
            self.package()


if __name__ == '__main__':
    unittest.main()
