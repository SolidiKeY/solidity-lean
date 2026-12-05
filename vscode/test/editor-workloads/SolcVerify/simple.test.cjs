"use strict";
// The rescued positive row remains byte-for-byte unchanged. These checks use
// the published catalog (and its private checkRow), then the actual compiler
// and editor index; they make no verifier, ledger-prestate or EVM claim.
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {pathToFileURL} = require('node:url');
const W = require('../../perf/workloads.cjs');
const language = require('../../../src/language-services.cjs');
const repository = path.resolve(__dirname, '../../../..');

test('retained Simple row binds exact original operation and positive editor call', async t => {
  const discovery = W.discoverWorkloads(repository);
  assert.equal(discovery.baseline.inputs.length, 153);
  const input = 'Solidity/Examples/Benchmark/SolcVerify/Simple.lean';
  const selection = W.selectWorkloads(discovery, input)[0];
  const row = discovery.rows.find(r => r.input === input);
  assert.equal(row.scenario.contract, 'SimpleWorkload');
  assert.equal(row.scenario.signature, 'scenario(uint256)');
  assert.equal(row.originalCalleeRefs.length, 1);
  const link = row.originalCalleeRefs[0];
  assert.equal(link.contract, 'Simple');
  assert.equal(link.signature, 'add(uint256)');
  assert.equal(link.argumentIndex, 0);
  assert.deepEqual(link.definition.source, {root: 'baseline', path: 'fixtures/SolcVerify/Simple.sol'});
  const out = fs.mkdtempSync(path.join(os.tmpdir(), 'solcverify-simple-'));
  t.after(() => fs.rmSync(out, {recursive: true, force: true}));
  const {compileFixture} = await import('../../../../scripts/solc-ast.mjs');
  const compiled = compileFixture({args: ['--source', selection.sourceFile, '--out', path.join(out, 'ast.json'),
    '--no-wrapper', '--project-root', repository], analysisOnly: true, quiet: true});
  const text = fs.readFileSync(selection.sourceFile, 'utf8');
  const index = language.index(text, compiled.rawAst, {asts: compiled.rawAsts,
    files: compiled.project.files, uri: pathToFileURL(selection.sourceFile).href});
  // bindWorkload checks every stored ID, SHA256, src/nameSrc, UTF-16 range,
  // source URI, direct parameter flow, original meaningful use and effects.
  const bound = W.bindWorkload(selection, index);
  assert.equal(bound.arguments.length, 1);
  assert.equal(bound.arguments[0].sourceName, 'amount');
  assert.equal(bound.arguments[0].sourceType, 'uint256');
  assert.equal(bound.arguments[0].value, '7');
  for (const [callRef, definitionRef] of [[row.scenario.call, row.scenario.definition], [link.call, link.definition]]) {
    const occurrence = index.occurrence(callRef.nameRange.start);
    assert.ok(occurrence?.declaration, 'positive editor definition lookup');
    assert.equal(occurrence.declaration.id, definitionRef.id);
    assert.deepEqual(index.nameRange(occurrence.declaration), definitionRef.nameRange);
    const prefix = definitionRef.source.root === 'baseline' ? 'vscode/test/perf' : 'vscode/test/editor-workloads';
    assert.equal(index.origins.get(occurrence.declaration).uri,
      pathToFileURL(path.join(repository, prefix, definitionRef.source.path)).href);
  }
  const point = {...row.scenario.call.nameRange.end};
  point.character += 1; // immediately after the opening parenthesis
  const help = language.signatureHelp(text, point, index);
  assert.equal(help.signatures[0].label, 'scenario(uint256 amount)');
  assert.equal(help.activeParameter, 0);
  t.diagnostic('Compiler ' + compiled.compiler.version + '; authenticated preparation only');
});
