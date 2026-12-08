'use strict';
// Exercise the retained row through public discovery, including the complete
// baseline before selection. Only disposable copies of the catalog are changed.
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs'), os = require('node:os'), path = require('node:path');
const W = require('../../perf/workloads.cjs');
const corpus = require('../../perf/corpus.cjs');
const repository = path.resolve(__dirname, '../../../..');
const input = 'Solidity/Examples/Benchmark/SolcVerify/Simple.lean';

test('retained Simple discovery authenticates identity and closure before selection', async t => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'solcverify-discovery-'));
  t.after(() => fs.rmSync(root, {recursive: true, force: true}));
  for (const relative of ['Solidity/Examples/Benchmark', 'tests/migration/solkey',
    'tests/migration/solkey.pin.json', 'vscode/test/perf', 'vscode/test/editor-workloads']) {
    const target = path.join(root, relative);
    fs.mkdirSync(path.dirname(target), {recursive: true});
    fs.cpSync(path.join(repository, relative), target, {recursive: true});
  }
  const perf = path.join(root, 'vscode/test/perf');
  const fragmentFile = path.join(perf, 'workload-corpus/SolcVerify.json');
  const catalogFile = path.join(perf, 'workload-manifest.json');
  const fragmentBytes = fs.readFileSync(fragmentFile), catalogBytes = fs.readFileSync(catalogFile);
  function positive() {
    const discovery = W.discoverWorkloads(root, perf);
    assert.equal(discovery.baseline.inputs.length, 153);
    assert.equal(W.selectWorkloads(discovery, input)[0].input, input);
    return discovery;
  }
  const discovery = positive();
  async function reject(label, mutate, reason) {
    await t.test(label, () => {
      const fragment = JSON.parse(fragmentBytes), catalog = JSON.parse(catalogBytes);
      mutate(fragment.workloads[0]);
      const bytes = JSON.stringify(fragment);
      catalog.fragments.find(entry => entry.family === 'SolcVerify').sha256 = corpus.sha256(bytes);
      try {
        fs.writeFileSync(fragmentFile, bytes);
        fs.writeFileSync(catalogFile, JSON.stringify(catalog));
        assert.throws(() => W.selectWorkloads(W.discoverWorkloads(root, perf), input), reason);
      } finally {
        fs.writeFileSync(fragmentFile, fragmentBytes);
        fs.writeFileSync(catalogFile, catalogBytes);
      }
      positive();
    });
  }
  for (const field of ['inputRevision', 'inputSha256', 'fixtureSha256']) {
    await reject('baseline ' + field, row => { row.baseline[field] = '0'.repeat(row.baseline[field].length); }, /authenticated baseline reference/);
  }
  await reject('baseline input identity', row => { row.input = input.replace('Simple.lean', 'OldExpr.lean'); }, /authenticated baseline reference/);
  await reject('source closure', row => { row.sources = row.sources.filter(source => source.source.root !== 'baseline'); }, /undeclared import/);
  await reject('source hash', row => { row.sources[0].sha256 = '0'.repeat(64); }, /unauthenticated baseline dependency/);
  await reject('baseline fixture identity', row => { row.baseline.fixture = 'fixtures/SolcVerify/OldExpr.sol'; }, /authenticated baseline reference/);
  const caller = row => row.sources.find(source => source.source.root === 'workload');
  await reject('caller source hash', row => { caller(row).sha256 = '0'.repeat(64); }, /source hash mismatch/);
  await reject('main source hash', row => { row.workload.sha256 = '0'.repeat(64); }, /main hash/);
  for (const pick of [row => row.scenario.definition, row => row.scenario.call, row => row.originalCalleeRefs[0].call,
    row => row.originalCalleeRefs[0].definition, row => row.originalCalleeRefs[0].scenarioParameter]) {
    await reject('node source hash', row => { pick(row).sha256 = '0'.repeat(64); }, /node hash mismatch/);
  }
  // Changed caller bytes under an unchanged row must stop discovery as well.
  const callerFile = path.join(root, 'vscode/test/editor-workloads/SolcVerify/Simple.sol'), callerBytes = fs.readFileSync(callerFile);
  try {
    fs.appendFileSync(callerFile, '\n');
    assert.throws(() => W.discoverWorkloads(root, perf), /source hash mismatch/);
  } finally { fs.writeFileSync(callerFile, callerBytes); }
  positive();
  // Corruption outside this family must still stop Simple selection.
  const other = discovery.baseline.inputs.find(entry => entry.fixture && !entry.input.includes('/SolcVerify/'));
  const otherFile = path.join(perf, other.fixture), otherBytes = fs.readFileSync(otherFile);
  try {
    fs.appendFileSync(otherFile, '\n');
    assert.throws(() => W.selectWorkloads(W.discoverWorkloads(root, perf), input), error => {
      assert.equal(error.code, 'ERR_ASSERTION');
      assert.ok(error.message.startsWith('Fixture changed: ' + other.fixture));
      return true;
    });
  } finally { fs.writeFileSync(otherFile, otherBytes); }
  positive();
});
