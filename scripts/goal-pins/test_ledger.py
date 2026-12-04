"""Real Git histories test syntax/agreement, never authentic human approval."""
import copy
import json
import os
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from pathlib import Path

from ledger import LedgerError, check, parse_manifest, parse_pins
from trailers import PIN_PATH, TrailerError, pin_changes

LEDGER = "scripts/goal-pins/ledger.json"
GOAL = "Solidity.Goals.example"


def pin_source(byte=1, decision="H42", goal=GOAL):
    return f'#goal_pin {goal} "{decision}" gp_bytes ' + ' '.join([str(byte)] * 32) + ' end gp_fuel 48\n'


def manifest(byte=1, decision="H42", goal=GOAL):
    return {"sourceRevision": "fixture-revision-NOT-approval", "records": [
        {"pin": {"goal": goal, "digest": [byte] * 32, "decisionId": decision},
         "recordId": decision, "sourceDocument": "fixture-decisions"}]}


class SyntaxTests(unittest.TestCase):
    def test_actual_syntax_and_nested_comments(self):
        source = 'import Solidity.Goals.Example\n/- outer /- nested -/ -/\n' + pin_source()
        self.assertEqual(parse_pins(source)[GOAL].digest, (1,) * 32)
        self.assertEqual(parse_manifest(json.dumps(manifest()))[0], "fixture-revision-NOT-approval")

    def test_source_rejects_malformed_duplicate_and_unsupported(self):
        valid = pin_source()
        for source in (valid + valid, valid.replace('H42', 'H042'), valid.replace('1 ', '256 ', 1),
                       valid.replace('1 ', '', 1), valid.replace('gp_fuel 48', 'gp_fuel'),
                       valid + '#goal_pin broken', valid + 'def hidden := 1',
                       pin_source(goal='if'), pin_source(goal='by'), pin_source(goal='import'),
                       valid.replace('end', '0 end'), '/- unclosed',
                       valid.replace('"H42"', '"H42--bad"'), valid + 'junk'):
            with self.subTest(source=source), self.assertRaises((LedgerError, ValueError)):
                parse_pins(source)

    def test_only_lean_whitespace_separates_source_tokens(self):
        for whitespace in ('\t', '\r', '\v', '\f', '\x1c', '\x85', '\xa0', '\u2003'):
            with self.subTest(whitespace=repr(whitespace)):
                with self.assertRaises(LedgerError):
                    parse_pins(pin_source().replace('gp_bytes ', 'gp_bytes' + whitespace))
                with self.assertRaises(LedgerError):
                    parse_pins(whitespace)

    def test_crlf_imports_and_pins(self):
        source = 'import Solidity.Goals.Example\n' + pin_source()
        self.assertIn(GOAL, parse_pins(source.replace('\n', '\r\n')))

    def test_documentation_tokens_are_not_pin_whitespace(self):
        for doc in ('/-! module doc -/', '/-- declaration doc -/'):
            with self.subTest(doc=doc), self.assertRaises(LedgerError):
                parse_pins(pin_source().replace('gp_bytes ', 'gp_bytes ' + doc + ' '))
        self.assertIn(GOAL, parse_pins('/-! top-level module doc -/\n' + pin_source()))
        with self.assertRaises(LedgerError):
            parse_pins('/-- unsupported declaration doc -/\n' + pin_source())

    def test_imports_are_header_commands(self):
        with self.assertRaises(LedgerError):
            parse_pins(pin_source() + 'import Lean\n')

    def test_one_module_per_import_directive(self):
        with self.assertRaises(LedgerError):
            parse_pins('import Lean DefinitelyNotASecondImport\n')

    def test_unqualified_imports_are_only_supported_standard_roots(self):
        for module in ('Init', 'Lean', 'Std'):
            self.assertEqual(parse_pins('import ' + module + '\n'), {})
        for module in ('if', 'by', 'import', 'prelude', 'module', 'meta', 'public', 'all', 'Custom'):
            with self.subTest(module=module), self.assertRaises(LedgerError):
                parse_pins('import ' + module + '\n')

    def test_plain_comments_can_contain_tabs(self):
        self.assertIn(GOAL, parse_pins('/- ordinary\tcomment -/\n' + pin_source()))

    def test_manifest_strictness(self):
        cases = []
        def case(mutator):
            value = copy.deepcopy(manifest())
            mutator(value)
            cases.append(json.dumps(value))
        case(lambda v: v['records'].append(copy.deepcopy(v['records'][0])))
        case(lambda v: v.update(extra=True))
        case(lambda v: v.update(sourceRevision=''))
        case(lambda v: v.update(sourceRevision=12))
        case(lambda v: v.update(records={}))
        case(lambda v: v['records'][0].update(sourceDocument=' '))
        case(lambda v: v['records'][0].update(recordId='H9'))
        case(lambda v: v['records'][0]['pin'].update(digest=[1]*31))
        case(lambda v: v['records'][0]['pin'].update(digest=[True]*32))
        case(lambda v: v['records'][0]['pin'].update(digest='01'*32))
        case(lambda v: v['records'][0]['pin'].update(decisionId='H01'))
        case(lambda v: v['records'][0]['pin'].update(extra=1))
        cases.extend(['{}', 'null', '{"sourceRevision":"a","sourceRevision":"b","records":[]}'])
        for value in cases:
            with self.subTest(value=value), self.assertRaises(LedgerError):
                parse_manifest(value)


class HistoryTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name)
        self.git('init', '-q')
        self.git('config', 'user.name', 'Test')
        self.git('config', 'user.email', 'test@example.invalid')
        self.write('readme', 'initial')
        self.commit('initial')
        self.base = self.git('rev-parse', 'HEAD')

    def git(self, *args):
        return subprocess.check_output(['git', '-C', str(self.repo), *args], stderr=subprocess.PIPE).decode().strip()

    def write(self, path, text):
        target = self.repo / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)

    def commit(self, message):
        self.git('add', '.')
        self.git('commit', '-qm', message)
        return self.git('rev-parse', 'HEAD')

    def add_pin(self, byte=1, decision='H42', trailer='Goal-Change: H42'):
        self.write(PIN_PATH, pin_source(byte, decision))
        self.write(LEDGER, json.dumps(manifest(byte, decision)))
        return self.commit('pin change\n\n' + trailer)

    def run_check(self):
        return check(self.repo, self.base, 'HEAD', LEDGER)

    def test_valid_history_and_cli(self):
        self.add_pin()
        self.add_pin(2, 'H43', 'Goal-Change: H43')
        self.write('readme', 'unrelated')
        self.commit('no trailer required')
        self.assertEqual(self.run_check(), 2)
        cli = subprocess.run([sys.executable, str(Path(__file__).with_name('ledger.py')),
                              '--repo', str(self.repo), '--base', self.base,
                              '--head', 'HEAD', '--ledger', LEDGER], capture_output=True)
        self.assertEqual(cli.returncode, 0, cli.stderr)
        self.assertIn(b'approval provenance remains external', cli.stdout)

    def test_first_publication_does_not_require_retroactive_base_ledger(self):
        self.write(PIN_PATH, pin_source())
        self.base = self.commit('trusted pre-ledger base')
        self.write(LEDGER, json.dumps(manifest()))
        self.commit('first ledger publication')
        self.assertEqual(self.run_check(), 0)
        self.add_pin(2, 'H43', 'Goal-Change: H43')
        self.assertEqual(self.run_check(), 1)

    def test_source_only_edits_still_require_canonical_trailer(self):
        self.add_pin()
        self.write(PIN_PATH, pin_source().replace('gp_fuel 48', 'gp_fuel 96') + '-- comment\n')
        self.commit('budget/comment edit\n\nGoal-Change: H42')
        self.assertEqual(self.run_check(), 2)
        self.write(PIN_PATH, pin_source() + '-- another comment\n')
        self.commit('missing trailer')
        with self.assertRaises(TrailerError):
            self.run_check()

    def test_unrelated_history_root_is_compared_to_empty(self):
        main = self.git('branch', '--show-current')
        self.git('checkout', '-q', '--orphan', 'side')
        self.git('rm', '-q', '-rf', '.')
        self.add_pin()
        self.git('checkout', '-q', main)
        self.git('merge', '-q', '--allow-unrelated-histories', '--no-ff', 'side',
                 '-m', 'merge\n\nGoal-Change: H42')
        self.assertEqual(self.run_check(), 2)

    def test_symbolic_range_is_frozen_before_trailer_inspection(self):
        trusted = self.add_pin()
        moved = []

        def move_head_after_inspection(repo, base, head):
            changes = pin_changes(repo, base, head)
            # A different publisher moves HEAD after the reader finishes. Its
            # malformed tree is outside the range selected at check entry.
            self.write(LEDGER, '{invalid later publication')
            moved.append(self.commit('later publication'))
            return changes

        with patch('ledger.pin_changes', side_effect=move_head_after_inspection):
            self.assertEqual(self.run_check(), 1)
        self.assertNotEqual(self.git('rev-parse', 'HEAD'), trusted)
        with self.assertRaises(LedgerError):
            check(self.repo, self.base, moved[0], LEDGER)

    def test_non_lean_whitespace_in_committed_pin_is_rejected(self):
        for whitespace in ('\t', '\r', '\v'):
            with self.subTest(whitespace=repr(whitespace)):
                self.setUp()
                self.add_pin()
                self.write(PIN_PATH, pin_source().replace('gp_bytes ', 'gp_bytes' + whitespace))
                self.commit('invalid lexical separator\n\nGoal-Change: H42')
                with self.assertRaises(LedgerError):
                    self.run_check()

    def test_module_doc_cannot_hide_inside_a_committed_pin(self):
        self.add_pin()
        self.write(PIN_PATH, pin_source().replace('gp_bytes ', 'gp_bytes /-! doc -/ '))
        self.commit('invalid doc token\n\nGoal-Change: H42')
        with self.assertRaises(LedgerError):
            self.run_check()

    def test_malformed_import_in_committed_pin_source_is_rejected(self):
        self.add_pin()
        self.write(PIN_PATH, 'import Lean NotASecondImport\n' + pin_source())
        self.commit('malformed import\n\nGoal-Change: H42')
        with self.assertRaises(LedgerError):
            self.run_check()

    def test_reserved_import_in_committed_pin_source_is_rejected(self):
        self.add_pin()
        self.write(PIN_PATH, 'import if\n' + pin_source())
        self.commit('reserved import\n\nGoal-Change: H42')
        with self.assertRaises(LedgerError):
            self.run_check()

    def test_missing_duplicate_malformed_unrelated_trailer(self):
        for trailer in ('', 'Goal-Change: H42\nGoal-Change: H42', 'Goal-Change: H042',
                        'Goal-Change:H42', 'Goal-Change: H99'):
            with self.subTest(trailer=trailer):
                self.setUp()
                self.add_pin(trailer=trailer)
                with self.assertRaises((TrailerError, LedgerError)):
                    self.run_check()

    def test_contemporaneous_failure_cannot_be_repaired_at_head(self):
        self.add_pin()
        self.write(PIN_PATH, pin_source(2))
        self.commit('stale ledger\n\nGoal-Change: H42')
        self.write(LEDGER, json.dumps(manifest(2)))
        self.commit('repair')
        with self.assertRaisesRegex(LedgerError, 'manifest disagrees'):
            self.run_check()

    def test_bad_intermediate_trailer_cannot_be_hidden_by_revert(self):
        self.add_pin()
        self.add_pin(2, 'H43', 'Goal-Change: H99')
        self.add_pin()
        with self.assertRaisesRegex(LedgerError, 'every changed triple'):
            self.run_check()

    def test_digest_and_decision_changes_require_exact_new_binding(self):
        self.add_pin()
        self.add_pin(2, 'H43')
        with self.assertRaisesRegex(LedgerError, 'every changed triple'):
            self.run_check()

    def test_missing_extra_and_mismatched_records(self):
        for data in ({'sourceRevision': 'fixture', 'records': []}, manifest(2),
                     manifest(goal='Solidity.Goals.other')):
            with self.subTest(data=data):
                self.setUp()
                self.add_pin()
                self.write(LEDGER, json.dumps(data))
                self.commit('ledger-only corruption')
                with self.assertRaisesRegex(LedgerError, 'manifest disagrees'):
                    self.run_check()

    def test_missing_ledger_and_malformed_records(self):
        for value in (None, '{broken', json.dumps({'sourceRevision': '', 'records': []})):
            with self.subTest(value=value):
                self.setUp()
                self.add_pin()
                if value is None:
                    (self.repo / LEDGER).unlink()
                else:
                    self.write(LEDGER, value)
                self.commit('ledger-only corruption')
                with self.assertRaises(LedgerError):
                    self.run_check()

    def test_deletion_binds_removed_triple(self):
        self.add_pin()
        self.write(PIN_PATH, '')
        self.write(LEDGER, json.dumps({'sourceRevision': 'fixture', 'records': []}))
        self.commit('remove\n\nGoal-Change: H42')
        self.assertEqual(self.run_check(), 2)

    def test_multiple_changed_triples_cannot_use_unrelated_binding(self):
        self.add_pin()
        self.write(PIN_PATH, pin_source(2) + pin_source(1, 'H43', 'Solidity.Goals.other'))
        data = manifest(2)
        data['records'] += manifest(1, 'H43', 'Solidity.Goals.other')['records']
        self.write(LEDGER, json.dumps(data))
        self.commit('two\n\nGoal-Change: H42')
        with self.assertRaisesRegex(LedgerError, 'every changed triple'):
            self.run_check()

    def merge_history(self, trailer):
        main = self.git('branch', '--show-current')
        self.git('checkout', '-qb', 'side')
        self.add_pin()
        self.git('checkout', '-q', main)
        self.write('readme', 'main')
        self.commit('main')
        self.git('merge', '-q', '--no-ff', 'side', '-m', 'merge\n\n' + trailer)

    def test_valid_merge_checks_every_parent(self):
        self.merge_history('Goal-Change: H42')
        self.assertEqual(self.run_check(), 2)

    def test_merge_requires_trailer_and_exact_binding(self):
        for trailer in ('', 'Goal-Change: H99'):
            with self.subTest(trailer=trailer):
                self.setUp()
                self.merge_history(trailer)
                with self.assertRaises((TrailerError, LedgerError)):
                    self.run_check()

    def test_shallow_and_grafts_rejected(self):
        self.add_pin()
        with tempfile.TemporaryDirectory() as tmp:
            clone = Path(tmp) / 'clone'
            subprocess.check_call(['git', 'clone', '-q', '--depth', '1', self.repo.as_uri(), str(clone)])
            with self.assertRaisesRegex(TrailerError, 'shallow repository'):
                check(clone, 'HEAD', 'HEAD', LEDGER)
        graft = self.repo / self.git('rev-parse', '--git-path', 'info/grafts')
        graft.parent.mkdir(parents=True, exist_ok=True)
        graft.write_text(self.git('rev-parse', 'HEAD') + '\n')
        with self.assertRaisesRegex(TrailerError, 'legacy grafts'):
            self.run_check()

    def test_replacement_does_not_hide_bad_manifest(self):
        bad = self.add_pin()
        self.write(LEDGER, json.dumps(manifest(2)))
        bad = self.commit('bad manifest')
        good_tree = self.git('rev-parse', bad + '^1^{tree}')
        replacement = self.git('commit-tree', good_tree, '-p', self.base, '-m', 'replacement')
        self.git('replace', bad, replacement)
        with self.assertRaisesRegex(LedgerError, 'manifest disagrees'):
            check(self.repo, self.base, bad, LEDGER)

    def test_nonancestor_missing_refs_and_path_rejected(self):
        pin = self.add_pin()
        for base, head, path in ((pin, self.base, LEDGER), ('missing', 'HEAD', LEDGER),
                                 (self.base, 'HEAD', '../outside')):
            with self.subTest(base=base, head=head), self.assertRaises((TrailerError, LedgerError)):
                check(self.repo, base, head, path)

    def test_pin_symlink_rejected(self):
        self.add_pin()
        (self.repo / PIN_PATH).unlink()
        os.symlink('../../readme', self.repo / PIN_PATH)
        self.commit('symlink\n\nGoal-Change: H42')
        with self.assertRaises(LedgerError):
            self.run_check()


if __name__ == '__main__':
    unittest.main()
