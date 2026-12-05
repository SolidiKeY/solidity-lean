"use strict";
// Exact v1 refusal boundaries for unchanged reconstructed SolcVerify fixtures.
// Compiler structure is evidence of admission prerequisites, not execution,
// verification success, reachable initial state, or historical equivalence.
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path'), os = require('node:os');
const {pathToFileURL} = require('node:url');
const repository = path.resolve(__dirname, '../../../..');
const perf = path.join(repository, 'vscode/test/perf');
const corpus = require('../../perf/corpus.cjs');
const W = require('../../perf/workloads.cjs');
const language = require('../../../src/language-services.cjs');
const prefix = 'Solidity/Examples/Benchmark/SolcVerify/';
const signature = n => n.name + '(' + n.parameters.parameters.map(p => p.typeDescriptions.typeString).join(',') + ')';
// Include every explicit function, including baseline preparatory callers;
// constructors are not domain operations and implicit getters do not occur.
const operations = {
  CaseAnalysisSimple: ['correct()', 'wrongdefault()', 'editorPerfCall()'],
  DoWhile: ['f1()', 'f2()', 'f3()', 'f4()', 'editorPerfCall()'],
  LoopInvar: ['correct()', 'cannotProveWithoutInvariant()', 'doesNotHoldOnEntry()', 'isNotMaintainedByLoop()', 'forLoop()', 'editorPerfCall()'],
  OldExpr: ['changeOwnerCorrect(address)', 'changeOwnerIncorrect(address)', 'increment()', 'editorPerfCall()'],
  OverflowSpec: ['inc()', 'set()', 'editorPerfCall()'],
  Simple: ['add(uint256)', 'add_incorrect(uint256)', 'add_incorrect_2(uint256)'],
  Storage: ['changeOwner(address)', 'isSet(struct Storage.Record)', 'set(int256)', 'update(int256)', 'clear(address)'],
  StructMapping: ['f(uint256,uint256)', 'editorPerfCall(uint256,uint256)'],
};
const parameterless = new Set(['CaseAnalysisSimple', 'DoWhile', 'LoopInvar', 'OverflowSpec']);
const ledgerReasons = {
  OldExpr: {
    'changeOwnerCorrect(address)': 'unsupported ambient account identity or monetary context',
    'changeOwnerIncorrect(address)': 'unsupported persistent state reference',
    'increment()': 'unsupported persistent owner state address',
    'editorPerfCall()': 'unsupported persistent owner state address',
  },
  Storage: {
    'changeOwner(address)': 'unsupported ambient account identity or monetary context',
    'isSet(struct Storage.Record)': 'unsupported persistent owner state mapping(address => struct Storage.Record)',
    'set(int256)': 'unsupported persistent owner state mapping(address => struct Storage.Record)',
    'update(int256)': 'unsupported persistent owner state mapping(address => struct Storage.Record)',
    'clear(address)': 'unsupported ambient account identity or monetary context',
  },
  StructMapping: {
    'f(uint256,uint256)': 'unsupported persistent state reference',
    'editorPerfCall(uint256,uint256)': 'unsupported persistent state reference',
  },
};

test('all eight SolcVerify inputs retain their complete compiler operation inventories and exact v1 boundaries', async t => {
  const temporary = fs.mkdtempSync(path.join(os.tmpdir(), 'solcverify-refusals-'));
  t.after(() => fs.rmSync(temporary, {recursive: true, force: true}));
  const baseline = corpus.loadManifest(perf);
  assert.equal(baseline.inputs.length, 153);
  assert.deepEqual(baseline.inputs.filter(e => e.input.startsWith(prefix)).map(e => e.input).sort(),
    Object.keys(operations).map(name => prefix + name + '.lean').sort());
  const {compileFixture} = await import('../../../../scripts/solc-ast.mjs');
  for (const [name, expected] of Object.entries(operations)) {
    await t.test(name, () => {
      const original = baseline.inputs.find(e => e.input === prefix + name + '.lean');
      assert.equal(original.fixture, 'fixtures/SolcVerify/' + name + '.sol');
      const file = path.join(perf, original.fixture), text = fs.readFileSync(file, 'utf8');
      assert.equal(corpus.sha256(text), original.fixtureSha256, 'unchanged authenticated baseline');
      const compiled = compileFixture({args: ['--source', file, '--out', path.join(temporary, name + '.json'), '--no-wrapper', '--project-root', repository], analysisOnly: true, quiet: true});
      const index = language.index(text, compiled.rawAst, compiled.project ? {asts: compiled.rawAsts, files: compiled.project.files, uri: pathToFileURL(file).href} : {uri: pathToFileURL(file).href});
      const functions = index.allNodes.filter(n => n.nodeType === 'FunctionDefinition' && n.kind === 'function');
      assert.deepEqual(functions.map(signature).sort(), [...expected].sort(), 'no operation silently omitted');
      if (parameterless.has(name)) {
        // v1 originalCalleeRefs requires argumentIndex and scenarioParameter;
        // an operation with zero arguments cannot supply that direct link.
        for (const fn of functions) {
          assert.equal(fn.parameters.parameters.length, 0, signature(fn) + ': no original argument for v1 operand link');
          assert.doesNotThrow(() => W.assertLedgerIndependent(index, fn, original.input), 'parameterless refusal is not an unknown-ledger claim');
        }
      } else if (name === 'Simple') {
        for (const fn of functions) assert.doesNotThrow(() => W.assertLedgerIndependent(index, fn, original.input));
      } else {
        assert.deepEqual(Object.keys(ledgerReasons[name]).sort(), [...expected].sort());
        for (const fn of functions) {
          assert.throws(() => W.assertLedgerIndependent(index, fn, original.input), error => {
            assert.equal(error.code, 'UNMET_FUNCTIONAL_PREREQUISITES');
            assert.equal(error.missing.length, 1);
            const missing = error.missing[0];
            assert.equal(missing.input, original.input);
            assert.equal(missing.reason, 'unknown ledger state');
            assert.equal(missing.detail, ledgerReasons[name][signature(fn)]);
            assert.equal(missing.sourceHash, original.fixtureSha256);
            assert.equal(missing.sourceUri, pathToFileURL(file).href);
            assert.equal(missing.declarationId, fn.id);
            return true;
          }, name + '.' + signature(fn));
        }
      }
    });
  }
});

// Refused originals stay in the denominator; no guessed or dummy workload is
// admitted just to make the family look complete.
test('published SolcVerify fragment accounts for one positive row and seven precise refusals', () => {
  const discovery = W.discoverWorkloads(repository);
  const fragment = JSON.parse(fs.readFileSync(path.join(perf, 'workload-corpus/SolcVerify.json'), 'utf8'));
  assert.equal(fragment.schemaVersion, 1);
  assert.equal(fragment.family, 'SolcVerify');
  assert.deepEqual(fragment.workloads.map(row => row.input), [prefix + 'Simple.lean']);
  assert.deepEqual(discovery.rows.filter(row => row.input.startsWith(prefix)), fragment.workloads);
  assert.deepEqual(fs.readdirSync(__dirname).filter(name => name.endsWith('.sol')).sort(), ['Simple.sol']);
  const refused = [...parameterless, ...Object.keys(ledgerReasons)].sort();
  assert.equal(refused.length, 7);
  assert.deepEqual([...refused, 'Simple'].sort(), Object.keys(operations).sort());
  for (const name of refused) {
    const input = prefix + name + '.lean';
    assert.throws(() => W.selectWorkloads(discovery, input), error => {
      assert.equal(error.code, 'UNMET_WORKLOAD_PREREQUISITES');
      assert.deepEqual(error.missing, [{input, reason: 'no preparatory workload'}]);
      return true;
    });
  }
  assert.equal(W.selectWorkloads(discovery, prefix + 'Simple.lean').length, 1);
});
