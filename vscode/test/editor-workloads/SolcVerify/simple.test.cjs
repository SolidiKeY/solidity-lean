"use strict";
// The rescued positive row is pinned by the catalog fragment hash. These checks use
// the public discovery and binding routes, then the actual compiler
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
  const original = discovery.baseline.inputs.find(entry => entry.input === input);
  assert.deepEqual(row.baseline, Object.fromEntries(
    ['inputRevision', 'inputSha256', 'fixture', 'fixtureSha256'].map(key => [key, original[key]])));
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
  // Mutate one compiler observation at a time; the authenticated selection and
  // retained row stay untouched. Restore and rebind after every rejection so a
  // stale previous mutation cannot make a later negative pass accidentally.
  const node = ref => index.allNodes.find(n => n.id === ref.id);
  async function rejects(label, object, key, value, reason) {
    await t.test(label, () => {
      const previous = object[key];
      try {
        object[key] = value;
        assert.throws(() => W.bindWorkload(selection, index), reason);
      } finally { object[key] = previous; }
      assert.equal(W.bindWorkload(selection, index).arguments[0].value, '7');
    });
  }
  await rejects('original declaration identity', node(link.definition), 'id', -999, /unique compiler node ID/);
  await rejects('original declaration byte span', node(link.definition), 'src', '0:1:1', /stale compiler byte span/);
  await rejects('original declaration name span', node(link.definition), 'nameLocation', '0:1:1', /stale declaration\/call name byte span/);
  for (const [label, ref] of [['scenario definition', row.scenario.definition], ['scenario call', row.scenario.call],
    ['original call', link.call], ['scenario parameter', link.scenarioParameter]]) {
    await rejects(label + ' byte span', node(ref), 'src', '0:1:0', /stale compiler byte span/);
  }
  await rejects('scenario definition name span', node(row.scenario.definition), 'nameLocation', '0:1:0', /stale declaration\/call name byte span/);
  await rejects('scenario call name span', node(row.scenario.call).expression, 'src', '0:1:0', /stale declaration\/call name byte span/);
  const elsewhere = {start: {line: 0, character: 0}, end: {line: 0, character: 1}};
  await rejects('UTF-16 range', index, 'nodeRange', () => elsewhere, /stale UTF-16 range/);
  await rejects('UTF-16 name range', index, 'nameRange', () => elsewhere, /stale UTF-16 name range/);
  await rejects('scenario call declaration link', node(row.scenario.call).expression,
    'referencedDeclaration', link.definition.id, /scenario declaration binding/);
  await rejects('original call declaration link', node(link.call).expression,
    'referencedDeclaration', row.scenario.definition.id, /original declaration binding/);
  await rejects('direct parameter identity', node(link.call).arguments[0],
    'referencedDeclaration', link.definition.id, /unbound operation argument/);
  const origin = index.origins.get(node(link.definition));
  await rejects('authenticated source snapshot', origin, 'text', origin.text + '\n', /compiled source snapshot mismatch/);
  await rejects('authenticated source URI', origin, 'uri', origin.uri + '.substituted', /compiler closure substitution/);
  assert.throws(() => W.bindWorkload({...selection}, index), /authenticated selection required/);
  t.diagnostic('Compiler ' + compiled.compiler.version + '; authenticated preparation only');
});
