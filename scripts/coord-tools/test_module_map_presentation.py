#!/usr/bin/env python3
"""Regression checks for canonical area-map presentation (no Lean server)."""
import importlib.util
import os
import re
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


fragments = load('fragments', ROOT / 'scripts/coord-tools/fragments.py')
navigation = load('navigation', ROOT / 'scripts/check-doc-navigation.py')
admission = load('admission', ROOT / 'scripts/coord-tools/module-map.py')


class Presentation(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.old = Path.cwd()
        os.chdir(self.temp.name)
        self.git('init', '-q')
        self.git('config', 'user.email', 'test@example.invalid')
        self.git('config', 'user.name', 'Test')
        self.directory = 'docs/module-map/sample.d'
        self.output = 'docs/module-map/sample.md'
        self.inputs = {
            self.directory + '/00-base.md': '# Sample\n\n| Modules | Purpose |\n|---|---|\n'
                '| `KeySort.lean`, `KeySort.lean` | Exact first description [source](../../source.md). |\n'
                '| `B/{C,D}.lean` | Second description with `Signature.lean` mentioned. |\n',
            self.directory + '/nested/z.md': '| `F/*.lean` | Third description. |\n',
            self.directory + '/a.md': 'A canonical paragraph with no rows.\n',
        }
        for path, text in self.inputs.items():
            Path(path).parent.mkdir(parents=True, exist_ok=True)
            Path(path).write_text(text)
        legacy = fragments.generate(fragments.Tree(), self.output, self.directory, 'md', [], project=False)
        Path(self.output).write_text(legacy)
        self.git('add', '.')
        self.git('commit', '-qm', 'canonical fixtures and legacy aggregate')

    def tearDown(self):
        os.chdir(self.old)
        self.temp.cleanup()

    def git(self, *args):
        return subprocess.check_output(['git', *args], stderr=subprocess.STDOUT).decode()

    def run_generator(self, *args):
        return subprocess.run(['python3', str(ROOT / 'scripts/coord-tools/fragments.py'), *args],
                              capture_output=True, text=True)

    def test_projection_preserves_canonical_content_and_row_inventory(self):
        self.assertEqual(self.run_generator().returncode, 0)
        projected = Path(self.output).read_text()
        for path, original in self.inputs.items():
            self.assertEqual(Path(path).read_text(), original)
            self.assertIn(path, set(navigation.links(self.output, projected, set(self.inputs))))
        before = [line.split('|', 2)[1].strip() for text in self.inputs.values()
                  for line in text.splitlines() if line.startswith('|') and '`' in line.split('|', 2)[1]]
        after = [line.split('|', 2)[1].strip() for line in projected.splitlines()
                 if line.startswith('|') and '`' in line.split('|', 2)[1]]
        self.assertCountEqual(before, after)
        self.assertEqual(projected.count('`KeySort.lean`'), 2)
        self.assertNotIn('Exact first description', projected)
        before_urls = [url for text in self.inputs.values()
                       for url in re.findall(r'\]\(([^)]+)\)', text)]
        after_urls = [url for url in re.findall(r'\]\(([^)]+)\)', projected)
                      if not url.startswith('sample.d/')]
        self.assertCountEqual(before_urls, after_urls)
        self.assertIn('[source](../../source.md)', projected)
        # Admission continues to read the complete canonical input, including names in prose.
        original_names = admission.named(''.join(self.inputs.values()))
        combined_names = admission.named(projected + ''.join(Path(p).read_text() for p in self.inputs))
        self.assertEqual(original_names, combined_names)
        for module in ('KeySort', 'B/C', 'B/D', 'Signature', 'F/G'):
            self.assertTrue(admission.covered(module, combined_names))

    def test_admission_delimiter_runs_do_not_shift_later_rows(self):
        path = self.directory + '/a.md'
        Path(path).write_text(
            '| ``Theory/GovernanceLeaves/Snapshots.lean``, '
            '``Examples/GovernanceLeaves/ModelLeaves.lean`` | Canonical description. |\n'
            '| `Examples/Tactics/OpenLoops/RowsNine.lean` | Keep this row. |\n'
            '| `Examples/Tactics/OpenLoops/RowsNine/{Checkpoint,Stage1}.lean` | Keep both. |\n'
            '| ``Source/State.lean`` | A malformed ` prose span. |\n'
            '| ```Source/World.lean``` | Keep this row too. |\n')
        canonical = ''.join(Path(p).read_text() for p in sorted(self.inputs))
        legacy = fragments.generate(fragments.Tree(), self.output, self.directory,
                                    'md', [], project=False) + canonical
        before = admission.named(legacy)
        self.assertEqual(self.run_generator().returncode, 0)
        projected = Path(self.output).read_text() + canonical
        self.assertEqual(admission.named(projected), before)
        for name in ('Theory/GovernanceLeaves/Snapshots',
                     'Examples/GovernanceLeaves/ModelLeaves',
                     'Examples/Tactics/OpenLoops/RowsNine',
                     'Examples/Tactics/OpenLoops/RowsNine/Checkpoint',
                     'Examples/Tactics/OpenLoops/RowsNine/Stage1',
                     'Source/State', 'Source/World'):
            self.assertTrue(admission.covered(name, before), name)
        self.assertNotIn('fake', admission.named('``embedded `fake` text``'))

    def test_only_visible_source_links_are_projected_once(self):
        path = self.directory + '/a.md'
        Path(path).write_text('`new T[](n)` <!-- [hidden](hidden.md) -->\n'
                             '```\n[example](example.md)\n```\n'
                             '| [`KeySort.lean`](../../KeySort.lean) | Description. |\n')
        self.assertEqual(self.run_generator().returncode, 0)
        projected = Path(self.output).read_text()
        self.assertNotIn('[](n)', projected)
        self.assertNotIn('(hidden.md)', projected)
        self.assertNotIn('(example.md)', projected)
        self.assertEqual(projected.count('(../../KeySort.lean)'), 1)

    def test_code_source_labels_remain_clickable(self):
        path = self.directory + '/a.md'
        source = '[`tests/source.json`](../../tests/source(nested).json)'
        Path(path).write_text('Read ' + source + '. ` [example](fake.md) `\n')
        self.assertEqual(self.run_generator().returncode, 0)
        projected = Path(self.output).read_text()
        self.assertIn(source, projected)
        self.assertNotIn('(fake.md)', projected)
        self.assertNotIn('[](../../tests/source.json)', projected)

    def test_brackets_inside_code_link_labels(self):
        for source in ('[`arr[]`](real.md)', '[`[example](fake.md)`](real.md)'):
            self.assertEqual(navigation.source_links(source), [source])
            self.assertEqual(navigation.source_links('``' + source + '``'), [])

    def test_determinism_idempotence_and_stale_check(self):
        self.assertEqual(self.run_generator('--check').returncode, 1)
        self.assertEqual(self.run_generator().returncode, 0)
        first = Path(self.output).read_bytes()
        self.assertEqual(self.run_generator().returncode, 0)
        self.assertEqual(Path(self.output).read_bytes(), first)
        self.assertEqual(self.run_generator('--check').returncode, 0)
        tree = fragments.Tree()
        errors = []
        self.assertEqual(fragments.generate(tree, self.output, self.directory, 'md', errors).encode(), first)
        self.assertEqual(errors, [])
        Path(self.directory + '/a.md').write_text('| `Semantics.lean` | New canonical description. |\n')
        self.assertEqual(self.run_generator('--check').returncode, 1)
        self.assertEqual(Path(self.output).read_bytes(), first)
        self.assertEqual(self.run_generator().returncode, 0)
        self.assertIn('`Semantics.lean`', Path(self.output).read_text())

    def test_reject_direct_aggregate_edits(self):
        for projected in (False, True):
            if projected:
                Path(self.output).write_text(fragments.generate(fragments.Tree(), self.output, self.directory, 'md', []))
                self.git('add', self.output)
                self.git('commit', '-qm', 'projected aggregate')
            with Path(self.output).open('a') as handle:
                handle.write('Unauthorized aggregate description.\n')
            result = self.run_generator()
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn('direct edit', result.stdout)
            self.assertIn('Unauthorized', Path(self.output).read_text())
            self.git('checkout', '--', self.output)

    def test_missing_and_hidden_fragment_links(self):
        self.assertEqual(self.run_generator().returncode, 0)
        paths = set(self.inputs) | {self.output}
        text = Path(self.output).read_text()
        graph = {self.output: set(navigation.links(self.output, text, paths))}
        self.assertEqual(navigation.area_fragment_errors(paths, graph), [])
        target = next(iter(self.inputs))
        graph[self.output].remove(target)
        self.assertIn(target, navigation.area_fragment_errors(paths, graph)[0])
        hidden = '<!-- [hidden](sample.d/00-base.md) -->\n```\n[x](sample.d/a.md)\n```\n'
        self.assertEqual(set(navigation.links(self.output, hidden, paths)), set())
        dangling = text + '[missing](sample.d/missing.md)\n'
        self.assertIn('missing indexed canonical fragment', navigation.area_fragment_errors(
            paths, {self.output: set(self.inputs)}, {self.output: dangling})[0])

    def commit_all(self, message):
        self.git('add', '.')
        self.git('commit', '-qm', message)

    def merge(self, branch):
        return subprocess.run(['git', 'merge', '--no-ff', '--no-edit', branch],
                              capture_output=True, text=True)

    def test_resolve_stale_projected_side_preserves_canonical_inputs(self):
        self.assertEqual(self.run_generator().returncode, 0)
        self.commit_all('projection')
        main = self.git('branch', '--show-current').strip()
        self.git('checkout', '-qb', 'side')
        path = self.directory + '/00-base.md'
        changed = self.inputs[path].replace('`KeySort.lean`', '`Source/World.lean`')
        Path(path).write_text(changed)
        self.commit_all('canonical change with stale projected output')
        self.git('checkout', main)
        extra = self.directory + '/extra.md'
        Path(extra).write_text('| `Source/State.lean` | Independent canonical description. |\n')
        self.commit_all('independent canonical addition')
        self.assertEqual(self.merge('side').returncode, 0)
        canonical = {str(p): p.read_bytes() for p in Path(self.directory).rglob('*.md')}
        result = self.run_generator('--resolve', '--lane', 'side', '--ours-lane', 'main')
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(canonical, {str(p): p.read_bytes() for p in Path(self.directory).rglob('*.md')})
        self.assertIn('`Source/World.lean`', Path(self.output).read_text())
        self.assertEqual(self.run_generator('--check').returncode, 0)

    def test_resolve_mixed_legacy_projection_and_direct_edit(self):
        main = self.git('branch', '--show-current').strip()
        self.git('checkout', '-qb', 'legacy')
        with Path(self.output).open('a') as handle:
            handle.write('| `Source/Typing.lean` | Recover this direct description verbatim. |\n')
        self.commit_all('legacy direct edit')
        self.git('checkout', main)
        self.assertEqual(self.run_generator().returncode, 0)
        self.commit_all('projection')
        self.merge('legacy')  # The generated aggregate may conflict; resolver owns it.
        original = {p: Path(p).read_bytes() for p in self.inputs}
        result = self.run_generator('--resolve', '--lane', 'legacy', '--ours-lane', 'main')
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for path, content in original.items():
            self.assertEqual(Path(path).read_bytes(), content)
        recovered_paths = list(Path(self.directory).rglob('legacy.md'))
        self.assertEqual(len(recovered_paths), 1)
        recovered = recovered_paths[0].read_text()
        self.assertEqual(recovered, '| `Source/Typing.lean` | Recover this direct description verbatim. |\n')
        self.assertEqual(self.run_generator('--check').returncode, 0)

    def test_resolve_refuses_conflicted_canonical_fragment(self):
        main = self.git('branch', '--show-current').strip()
        path = self.directory + '/a.md'
        self.git('checkout', '-qb', 'conflicting')
        Path(path).write_text('Side canonical description.\n')
        self.commit_all('side change')
        self.git('checkout', main)
        Path(path).write_text('Main canonical description.\n')
        self.commit_all('main change')
        self.assertNotEqual(self.merge('conflicting').returncode, 0)
        before = Path(path).read_bytes()
        result = self.run_generator('--resolve')
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn('a fragment under', result.stdout)
        self.assertEqual(Path(path).read_bytes(), before)

    def test_non_area_generation_unchanged(self):
        for output, directory in [('docs/README.md', 'docs/README.d'),
                                  ('TERRA-TODO.md', 'TERRA-TODO.d'),
                                  ('docs/module-map.md', 'docs/module-map.d')]:
            Path(directory).mkdir(parents=True, exist_ok=True)
            Path(directory + '/00-base.md').write_text('Unchanged description.\n')
            self.assertEqual(fragments.generate(fragments.Tree(), output, directory, 'md', []),
                             fragments.marker(directory) + 'Unchanged description.\n')


class GeneratedRoots(unittest.TestCase):
    def test_resolve_knows_every_file_register_writes(self):
        text = (ROOT / 'scripts/coord-tools/register.sh').read_text()
        named = set(re.findall(r'"([A-Za-z]+(?:/[A-Za-z]+)*\.lean)"', text))
        # The script also reads hand-written files; the ones it writes say so.
        written = {f for f in named if (ROOT / f).is_file()
                   and 'Generated by `scripts/coord-tools/register' in (ROOT / f).read_text()}
        self.assertIn('SolidityCompiler.lean', written)
        self.assertEqual(written | {'Solidity/Controls/ImportFingerprint.lean'},
                         set(fragments.ROOTS))


class CorpusAdmission(unittest.TestCase):
    def test_existing_module_coverage_survives_projection(self):
        # Exercise main()'s aggregate-plus-sorted-fragments construction on the
        # real corpus, including the double-backtick labels missed by fixtures.
        original = Path.cwd()
        try:
            os.chdir(ROOT)
            tree = fragments.Tree()
            modules = [admission.stem(p) for p in tree.files
                       if p.endswith('.lean') and
                       p.startswith(('Solidity/', 'Bridge/SolidityBridge/')) and
                       not p.startswith('Solidity/Scratch/')]
            before_all, after_all = set(), set()
            for output, directory, kind in fragments.specs(tree):
                if not fragments.area_directory(directory):
                    continue
                canonical = ''.join(p.read_text() for p in
                                    sorted(Path(directory).rglob('*.md')))
                legacy = fragments.generate(tree, output, directory, kind, [],
                                            project=False) + canonical
                projected = fragments.generate(tree, output, directory, kind, []) + canonical
                # Frozen pre-repair delimiter rule, with the unchanged naming
                # grammar applied to each capture, provides the old coverage.
                before = set().union(*(admission.named('`' + code + '`')
                                       for code in re.findall(r'`([^`]+)`', legacy)))
                after = admission.named(projected)
                # Coverage is a union of name patterns: only removed patterns
                # can cause a loss, so unchanged names need no repeated scans.
                removed = before - after
                lost = [m for m in modules if admission.covered(m, removed)
                        and not admission.covered(m, after)] if removed else []
                self.assertEqual(lost, [], output)
                self.assertEqual(admission.named(legacy), after, output)
                before_all.update(before)
                after_all.update(after)
            reported = ('Examples/Tactics/OpenLoops/RowsNine',
                        'Examples/Tactics/Recursion/CallbackMemoryAndNonlinear',
                        'Correctness/Lowering/Total/ExecutionObservation/SegmentEventHorizon',
                        'Examples/Lowering/Total/ExecutionObservation/SegmentEventHorizon')
            for module in reported:
                self.assertIn(module, modules)
                self.assertTrue(admission.covered(module, before_all), module)
                self.assertTrue(admission.covered(module, after_all), module)
            checkpoints = [m for m in modules if
                           m.startswith('Examples/Tactics/OpenLoops/RowsNine/')]
            self.assertTrue(checkpoints)
            for module in checkpoints:
                self.assertTrue(admission.covered(module, before_all), module)
                self.assertTrue(admission.covered(module, after_all), module)
        finally:
            os.chdir(original)


if __name__ == '__main__':
    unittest.main()
