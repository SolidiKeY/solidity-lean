"use strict";
// Generate exact compiler links, or validate them through the registered catalog.
// Generation is preparation only: it never creates a private catalog/selection.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const os = require('node:os');
const {pathToFileURL, fileURLToPath} = require('node:url');
const corpus = require('../../perf/corpus.cjs');
const workloads = require('../../perf/workloads.cjs');
const language = require('../../../src/language-services.cjs');
const repository = path.resolve(__dirname, '../../../..');
const fragmentPath = path.join(repository, 'vscode/test/perf/workload-corpus/Inheritance.json');
// The optional fourth entry is the exact v1 functional refusal the row keeps
// (recorded in workloads.test.cjs); such a row is a caller, not an admission.
const unresolved = 'Unmet workload prerequisites: unknown ledger state (unresolved or external call effects)';
const targets = [
  ['ConstructorArgs', 'Derived', 'BaseBase_constructor'],
  ['UsingFor', 'C', 'D_double'],
  ['ConstructorOrder', 'X', 'f', unresolved],
  ['ModifierOrder', 'D', 'f', unresolved],
];
function refuses(action, refusal) {
  assert.throws(action, error => error.code === 'UNMET_FUNCTIONAL_PREREQUISITES' && error.message === refusal);
}
async function main() {
  assert.ok(process.argv.length === 2 || (process.argv.length === 3 && process.argv[2] === '--generate'), 'usage: node validate.cjs [--generate]');
  const generate = process.argv[2] === '--generate';
  const baseline = corpus.loadManifest(path.join(repository, 'vscode/test/perf'));
  const {compileFixture} = await import('../../../../scripts/solc-ast.mjs');
  const temporary = fs.mkdtempSync(path.join(os.tmpdir(), 'inheritance-workloads-'));
  const records = [], indices = [], refusals = [];
  try {
    for (const [name, contract, operation, refusal] of targets) {
      const source = path.join(__dirname, name + 'Caller.sol');
      const text = fs.readFileSync(source, 'utf8');
      const compiled = compileFixture({args: ['--source', source, '--out', path.join(temporary, name + '.json'), '--no-wrapper', '--project-root', repository], analysisOnly: true, quiet: true});
      const index = language.index(text, compiled.rawAst, {asts: compiled.rawAsts, files: compiled.project.files, uri: pathToFileURL(source).href});
      function sourceRef(uri) {
        const relative = path.relative(repository, fileURLToPath(uri)).split(path.sep).join('/');
        for (const [root, prefix] of [['baseline', 'vscode/test/perf/'], ['workload', 'vscode/test/editor-workloads/']]) {
          if (relative.startsWith(prefix)) return {root, path: relative.slice(prefix.length)};
        }
        throw new Error('Unexpected compiler source: ' + relative);
      }
      function ref(node) {
        const origin = index.origins.get(node), named = node.nodeType === 'FunctionCall' ? node.expression : node;
        return {source: sourceRef(origin.uri), sha256: corpus.sha256(origin.text), id: node.id, src: node.src,
          nameSrc: node.nodeType === 'FunctionCall' ? (named.memberLocation ?? named.nameLocation ?? named.src) : (node.nameLocation ?? null),
          range: index.nodeRange(node), nameRange: index.nameRange(named)};
      }
      function unique(predicate) {
        const found = index.allNodes.filter(predicate); assert.equal(found.length, 1, 'unique compiler declaration/call'); return found[0];
      }
      const original = baseline.inputs.find(row => row.input === 'Solidity/Examples/Benchmark/Inheritance/' + name + '.lean');
      assert.equal(original.positiveFunctionCall.function, operation, 'preserve selected original operation');
      assert.equal(original.positiveFunctionCall.contract, contract);
      const fn = unique(n => n.nodeType === 'FunctionDefinition' && n.name === 'scenario');
      const target = unique(n => n.nodeType === 'FunctionDefinition' && n.name === operation);
      const call = unique(n => n.nodeType === 'FunctionCall' && n.expression?.referencedDeclaration === fn.id);
      const operationCall = unique(n => n.nodeType === 'FunctionCall' && n.expression?.referencedDeclaration === target.id && index.origins.get(n).uri === pathToFileURL(source).href);
      if (refusal) refuses(() => workloads.assertLedgerIndependent(index, target, original.input), refusal);
      else workloads.assertLedgerIndependent(index, target, original.input);
      const origins = new Map(index.allNodes.map(n => {const o = index.origins.get(n); return [o.uri, o];}));
      const row = {input: original.input,
        baseline: Object.fromEntries(['inputRevision', 'inputSha256', 'fixture', 'fixtureSha256'].map(k => [k, original[k]])),
        workload: {source: ref(fn).source, sha256: corpus.sha256(text)},
        sources: [...origins.values()].map(o => ({source: sourceRef(o.uri), sha256: corpus.sha256(o.text), role: sourceRef(o.uri).root === 'baseline' ? 'unchanged-baseline' : 'caller'})).sort((a,b) => JSON.stringify(a.source).localeCompare(JSON.stringify(b.source))),
        scenario: {contract: name + 'Caller', signature: 'scenario(uint256)', definition: ref(fn), call: ref(call)},
        originalCalleeRefs: [{contract, signature: operation + '(uint256)', call: ref(operationCall), definition: ref(target), scenarioParameter: ref(fn.parameters.parameters[0]), argumentIndex: 0}]};
      records.push(row); indices.push(index); refusals.push(refusal);
      console.log(JSON.stringify({input: original.input, compiler: compiled.compiler, structuralLedgerCheck: refusal ? 'refused' : 'pass'}));
    }
    const bytes = JSON.stringify({schemaVersion: 1, family: 'Inheritance', workloads: records}, null, 2) + '\n';
    if (generate) { fs.writeFileSync(fragmentPath, bytes); console.log('Prepared fragment SHA256 ' + corpus.sha256(bytes)); return; }
    assert.equal(fs.readFileSync(fragmentPath, 'utf8'), bytes, 'regenerate stale compiler references');
    const discovery = workloads.discoverWorkloads(repository);
    records.forEach((row, i) => {
      const selection = workloads.selectWorkloads(discovery, row.input)[0];
      if (refusals[i]) {
        refuses(() => workloads.bindWorkload(selection, indices[i]), refusals[i]);
        console.log('Registered compiler binding REFUSED ' + row.input + ': ' + refusals[i]);
        return;
      }
      workloads.bindWorkload(selection, indices[i]);
      console.log('Registered compiler binding PASS ' + row.input);
    });
  } finally { fs.rmSync(temporary, {recursive: true, force: true}); }
}
main().catch(error => { console.error(error); process.exitCode = 1; });
