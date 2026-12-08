"""Pure receipt/outcome checks and bounded transport tests; no SDK execution."""
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location('sdk_integration', Path(__file__).with_name('check-sdk-integration.py'))
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class IntegrationControls(unittest.TestCase):
    def records(self, name):
        rows = []
        inner_count = 1 if name == 'eval' else 3
        signatures = checker.TOTAL[name]
        for i, (checked, returned, kind) in enumerate(signatures):
            stamp = 20+i if i >= len(signatures)-inner_count else 1+i
            rows.append(SimpleNamespace(requested_check=checked,returned_normally=returned,
                declaration_kind=kind,start_ns=stamp,end_ns=stamp+1))
        return rows

    def test_exact_record_matrix_and_inner_boundaries(self):
        for name in checker.ROUTES:
            with self.subTest(name=name):
                rows = self.records(name)
                self.assertEqual(len(checker.check_records(name,rows,20,50)), 1 if name == 'eval' else 3)
                for changed in (rows[:-1], rows+rows[-1:], list(reversed(rows))):
                    # All eval outcomes are not identical: opaque kind3 must survive.
                    with self.assertRaises(ValueError):
                        checker.check_records(name,changed,20,50)
                rows[-1].start_ns = 0
                with self.assertRaisesRegex(ValueError,'inner'):
                    checker.check_records(name,rows,20,50)

    def test_eval_opaque_and_kernel_rejection_are_not_successes(self):
        rows = self.records('eval');rows[1].declaration_kind = 1
        with self.assertRaisesRegex(ValueError,'whole-run'):
            checker.check_records('eval',rows,20,50)
        rows = self.records('static');rows[1].returned_normally = True
        with self.assertRaisesRegex(ValueError,'whole-run'):
            checker.check_records('static',rows,20,50)

    def test_file_identity_and_duplicate_config_keys(self):
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp)/'input';file.write_bytes(b'original')
            binding = {str(file):checker.digest(file)}
            checker.bindings(binding)
            file.write_bytes(b'changed')
            with self.assertRaisesRegex(ValueError,'changed'):
                checker.bindings(binding)
        with self.assertRaisesRegex(ValueError,'duplicate'):
            json.loads('{"sdkId":1,"sdkId":2}',object_pairs_hook=checker.unique_pairs)

    def test_receipt_identity_and_seal_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            descriptor = {'schemaVersion':1,'kind':'u01-hybrid-sdk-source-v1','linkInputs':{'files':{}}}
            sdk_id = __import__('hashlib').sha256(checker.canonical(descriptor)).hexdigest()
            files = {'bin/lean':{'sha256':'a'*64}}
            seal = {'sdkId':sdk_id,'phase':'seal','detail':{'sdkId':sdk_id,'files':files,'status':'HYBRID_BUILT_NOT_ACCEPTED',
                'abiValidated':False,'measurementAccepted':False,'observerValidated':False,
                'fileManifestSha256':__import__('hashlib').sha256(checker.canonical(files)).hexdigest()}}
            config = {'sdkId':sdk_id}
            for key, value in [('descriptor',descriptor),('phaseSeal',seal)]:
                file = root/key;file.write_bytes(checker.canonical(value))
                config[key] = {'path':str(file),'sha256':checker.digest(file)}
            checker.sdk_bindings(config)
            config['sdkId'] = 'b'*64
            with self.assertRaisesRegex(ValueError,'descriptor identity'):
                checker.sdk_bindings(config)
            config['sdkId'] = sdk_id
            seal['detail']['files']['bin/lean']['sha256'] = 'c'*64
            file = root/'phaseSeal';file.write_bytes(checker.canonical(seal))
            config['phaseSeal']['sha256'] = checker.digest(file)
            with self.assertRaisesRegex(ValueError,'manifest'):
                checker.sdk_bindings(config)

    def test_rehashed_wrong_kind_or_acceptance_state_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for change in ('kind','schemaVersion','status','abiValidated','measurementAccepted','observerValidated'):
                descriptor = {'schemaVersion':1,'kind':'u01-hybrid-sdk-source-v1'}
                detail = dict(status='HYBRID_BUILT_NOT_ACCEPTED',abiValidated=False,
                              measurementAccepted=False,observerValidated=False,files={})
                if change == 'kind':
                    descriptor['kind'] = 'another-producer'
                elif change == 'schemaVersion':
                    descriptor['schemaVersion'] = 2
                elif change == 'status':
                    detail['status'] = 'ACCEPTED'
                else:
                    detail[change] = True
                sdk_id = __import__('hashlib').sha256(checker.canonical(descriptor)).hexdigest()
                detail.update(sdkId=sdk_id,fileManifestSha256=__import__('hashlib').sha256(checker.canonical({})).hexdigest())
                seal = dict(sdkId=sdk_id,phase='seal',detail=detail)
                config = {'sdkId':sdk_id}
                for key, value in [('descriptor',descriptor),('phaseSeal',seal)]:
                    file = root/key;file.write_bytes(checker.canonical(value))
                    config[key] = dict(path=str(file),sha256=checker.digest(file))
                with self.subTest(change=change), self.assertRaisesRegex(ValueError,'unexpected SDK'):
                    checker.sdk_bindings(config)

    def test_file_barrier_partial_publication_and_malformed_input(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp);file = root/'ready'
            process = SimpleNamespace(poll=lambda:None)
            file.write_bytes(b'')
            def publish():
                time.sleep(0.02);file.write_bytes(b'rea')
                time.sleep(0.02);file.write_bytes(b'ready')
            writer = threading.Thread(target=publish);writer.start()
            try:
                checker.wait_file(process,root,'ready',time.monotonic()+1)
            finally:
                writer.join()
            for data in (b'wrong',b'ready-extra'):
                file.write_bytes(data)
                with self.assertRaisesRegex(ValueError,'invalid'):
                    checker.wait_file(process,root,'ready',time.monotonic()+1)
            file.write_bytes(b'rea')
            with self.assertRaisesRegex(ValueError,'timeout'):
                checker.wait_file(process,root,'ready',time.monotonic()+0.03)
            file.unlink();file.symlink_to(root/'absent')
            with self.assertRaisesRegex(ValueError,'invalid'):
                checker.wait_file(process,root,'ready',time.monotonic()+1)

    def test_sdk_mapping_cannot_be_authorized_by_fixture_binding(self):
        config = {'sdkRoot':'/sdk'}
        route = {'cwd':'/private','loadedFiles':{'/sdk/lib/lean/x.so':'a'*64},
                 'boundFiles':{'/sdk/lib/lean/x.so':'a'*64}}
        with patch.object(checker,'sdk_bindings',return_value=({'linkInputs':{'files':{}}},{})):
            with self.assertRaisesRegex(ValueError,'not sealed'):
                checker.classify_loaded(config,route)
            route['loadedFiles'] = {'/unlisted/lib.so':'a'*64}
            with self.assertRaisesRegex(ValueError,'unclassified'):
                checker.classify_loaded(config,route)

    def test_loaded_drift_reports_exact_differences_without_updating_binding(self):
        expected = {'/same':'a'*64, '/removed':'b'*64, '/changed':'c'*64}
        observed = {'/same':'a'*64, '/added':'d'*64, '/changed':'e'*64}
        original = dict(expected)
        with self.assertRaisesRegex(ValueError,'HOLD loaded identities changed:') as caught:
            checker.check_loaded(expected,observed)
        difference = json.loads(str(caught.exception).split(': ',1)[1])
        self.assertEqual(difference, dict(added={'/added':'d'*64},removed={'/removed':'b'*64},
            changed={'/changed':dict(expected='c'*64,observed='e'*64)}))
        self.assertEqual(expected,original)
        checker.check_loaded(expected,dict(expected))

    def test_partial_stdout_deadline_and_exact_framing(self):
        for body, message in [('import time;print("REA",end="",flush=True);time.sleep(10)','timeout'),
                              ('print("wrong",flush=True)','unexpected')]:
            process = subprocess.Popen([sys.executable,'-c',body],stdout=subprocess.PIPE,bufsize=0)
            try:
                with self.assertRaisesRegex(ValueError,message):
                    checker.line(process,b'READY\n',time.monotonic()+0.2)
            finally:
                process.kill();process.wait();process.stdout.close()

    def test_incomplete_matrix_and_unknown_fields_refused(self):
        with self.assertRaisesRegex(ValueError,'fields'):
            checker.validate_config({'sdkId':'a'*64})
        with tempfile.TemporaryDirectory() as tmp, patch.object(checker,'sdk_bindings'):
            config = dict(sdkId='a'*64,sdkRoot=tmp,routes=[],descriptor={},phaseSeal={})
            with self.assertRaisesRegex(ValueError,'complete ordered'):
                checker.validate_config(config)


if __name__ == '__main__':
    unittest.main()
