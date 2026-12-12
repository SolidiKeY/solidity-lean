"use strict";
// Exact v1 refusal boundaries for unchanged reconstructed SolcVerify fixtures.
// Compiler structure is evidence of admission prerequisites, not execution,
// verification success, reachable initial state, or historical equivalence.
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path'), os = require('node:os');
const {pathToFileURL, fileURLToPath} = require('node:url');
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

// Independent source oracles: these spans name the missing state obligation,
// including the declaration reached through a preparatory caller.
const refusingSyntax = {
  OldExpr: {
    'changeOwnerCorrect(address)': ['528:10:0', 'msg.sender'],
    'changeOwnerIncorrect(address)': ['721:5:0', 'owner'],
    'increment()': ['279:13:0', 'address owner'],
    'editorPerfCall()': ['279:13:0', 'address owner'],
  },
  Storage: {
    'changeOwner(address)': ['529:10:0', 'msg.sender'],
    'isSet(struct Storage.Record)': ['329:32:0', 'mapping(address=>Record) records'],
    'set(int256)': ['329:32:0', 'mapping(address=>Record) records'],
    'update(int256)': ['329:32:0', 'mapping(address=>Record) records'],
    'clear(address)': ['1644:10:0', 'msg.sender'],
  },
  StructMapping: {
    'f(uint256,uint256)': ['370:4:0', 'smap'],
    'editorPerfCall(uint256,uint256)': ['370:4:0', 'smap'],
  },
};

test('all eight SolcVerify inputs retain their complete compiler operation inventories and exact v1 boundaries', async t => {
  const temporary = fs.mkdtempSync(path.join(os.tmpdir(), 'solcverify-refusals-'));
  t.after(() => fs.rmSync(temporary, {recursive: true, force: true}));
  const baseline = corpus.loadManifest(perf);
  const provenance = corpus.validate(baseline, repository, perf);
  assert.equal(provenance.inputs, 153, 'full baseline authenticated before compiler selection');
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
      // Every indexed source must belong to this authenticated baseline closure.
      for (const origin of index.origins.values()) {
        assert.equal(origin.uri, pathToFileURL(file).href);
        assert.equal(corpus.sha256(origin.text), original.fixtureSha256);
      }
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
            const nodes = index.allNodes.filter(node => node.id === missing.nodeId);
            assert.equal(nodes.length, 1, 'unique refusing compiler node');
            const node = nodes[0];
            assert.equal(missing.src, node.src);
            const [expectedSpan, expectedText] = refusingSyntax[name][signature(fn)];
            assert.equal(missing.src, expectedSpan);
            const [start, size] = expectedSpan.split(':').map(Number);
            assert.equal(Buffer.from(text).subarray(start, start + size).toString(), expectedText);
            assert.deepEqual(missing.range, index.nodeRange(node));
            assert.ok(missing.range, 'refusal has a source range');
            const [offset, length] = node.src.split(':').map(Number);
            assert.ok(length > 0 && offset >= 0 && offset + length <= Buffer.byteLength(text));
            assert.deepEqual(Object.keys(missing).sort(),
              ['input', 'reason', 'detail', 'sourceUri', 'sourceHash', 'declarationId', 'nodeId', 'src', 'range'].sort());
            return true;
          }, name + '.' + signature(fn));
        }
      }
    });
  }
});

// Parameterless originals stay in the denominator; no guessed or dummy
// workload is admitted just to make the family look complete. Originals with
// an argument-taking operation have a published direct-forwarding caller whose
// binding refusal is pinned by workloads.test.cjs (recordedRefusals).
const callers = ['OldExpr', 'Storage', 'StructMapping'];
test('published SolcVerify fragment accounts for one positive row, three refused callers and four parameterless refusals', () => {
  const discovery = W.discoverWorkloads(repository);
  const fragment = JSON.parse(fs.readFileSync(path.join(perf, 'workload-corpus/SolcVerify.json'), 'utf8'));
  assert.equal(fragment.schemaVersion, 1);
  assert.equal(fragment.family, 'SolcVerify');
  assert.deepEqual(fragment.workloads.map(row => row.input), ['Simple', ...callers].map(name => prefix + name + '.lean'));
  assert.deepEqual(discovery.rows.filter(row => row.input.startsWith(prefix)), fragment.workloads);
  assert.deepEqual(fs.readdirSync(__dirname).filter(name => name.endsWith('.sol')).sort(), ['Simple.sol', ...callers.map(name => name + 'Caller.sol')].sort());
  assert.deepEqual(Object.keys(ledgerReasons).sort(), callers);
  const refused = [...parameterless].sort();
  assert.equal(refused.length, 4);
  assert.deepEqual([...refused, ...callers, 'Simple'].sort(), Object.keys(operations).sort());
  for (const name of callers) assert.equal(W.selectWorkloads(discovery, prefix + name + '.lean').length, 1);
  for (const name of refused) {
    const input = prefix + name + '.lean';
    assert.throws(() => W.selectWorkloads(discovery, input), error => {
      assert.equal(error.code, 'UNMET_WORKLOAD_PREREQUISITES');
      assert.deepEqual(error.missing, [{input, reason: 'no preparatory workload'}]);
      return true;
    });
  }
  assert.equal(W.selectWorkloads(discovery, prefix + 'Simple.lean').length, 1);
  // Whole-run selection must retain every absent original in baseline order.
  const missing = discovery.baseline.inputs.filter(entry =>
    !discovery.rows.some(row => row.input === entry.input))
    .map(entry => ({input: entry.input, reason: 'no preparatory workload'}));
  assert.throws(() => W.selectWorkloads(discovery), error => {
    assert.equal(error.code, 'UNMET_WORKLOAD_PREREQUISITES');
    assert.deepEqual(error.missing, missing);
    assert.deepEqual(error.missing.filter(entry => entry.input.startsWith(prefix)),
      discovery.baseline.inputs.filter(entry => entry.input.startsWith(prefix) &&
        !['Simple', ...callers].some(name => entry.input === prefix + name + '.lean'))
        .map(entry => ({input: entry.input, reason: 'no preparatory workload'})));
    return true;
  });
  assert.throws(() => W.selectWorkloads({...discovery}, prefix + 'OldExpr.lean'),
    /authenticated discovery required/);
});


// Negative candidates are private test inputs. Each runs against the fragment
// without the published caller for its original, so every operation is tried.
// Zero-argument operations have a real scenario() call but cannot truthfully
// supply the v1 scenarioParameter link. No dummy argument is published; a
// private dummy-parameter candidate only records that binding refuses it.
test('exact candidates exercise public discovery, selection and binding boundaries', async t => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'solcverify-candidates-'));
  t.after(() => fs.rmSync(root, {recursive: true, force: true}));
  for (const relative of ['Solidity/Examples/Benchmark', 'tests/migration/solkey',
    'tests/migration/solkey.pin.json', 'vscode/test/perf', 'vscode/test/editor-workloads']) {
    const target = path.join(root, relative);
    fs.mkdirSync(path.dirname(target), {recursive: true});
    fs.cpSync(path.join(repository, relative), target, {recursive: true});
  }
  const localPerf = path.join(root, 'vscode/test/perf');
  const baseline = corpus.loadManifest(localPerf);
  assert.equal(corpus.validate(baseline, root, localPerf).inputs, 153);
  const fragmentFile = path.join(localPerf, 'workload-corpus/SolcVerify.json');
  const catalogFile = path.join(localPerf, 'workload-manifest.json');
  const fragment = JSON.parse(fs.readFileSync(fragmentFile));
  const catalog = JSON.parse(fs.readFileSync(catalogFile));
  for (const row of fragment.workloads.filter(row => row.input !== prefix + 'Simple.lean'))
    fs.rmSync(path.join(root, 'vscode/test/editor-workloads', row.workload.source.path));
  fragment.workloads = fragment.workloads.filter(row => row.input === prefix + 'Simple.lean');
  // An unrelated baseline corruption must stop every family's refusal
  // selection before it can masquerade as an ordinary missing-workload row.
  const other = baseline.inputs.find(entry => entry.fixture && !entry.input.startsWith(prefix));
  const otherFile = path.join(localPerf, other.fixture), otherBytes = fs.readFileSync(otherFile);
  try {
    fs.appendFileSync(otherFile, '\n');
    for (const name of Object.keys(operations).filter(name => name !== 'Simple')) {
      assert.throws(() => W.selectWorkloads(W.discoverWorkloads(root, localPerf), prefix + name + '.lean'), error => {
        assert.equal(error.code, 'ERR_ASSERTION');
        assert.ok(error.message.startsWith('Fixture changed: ' + other.fixture));
        return true;
      });
    }
  } finally { fs.writeFileSync(otherFile, otherBytes); }
  const {compileFixture} = await import('../../../../scripts/solc-ast.mjs');
  const addressRefusal = 'Address numeric encoding lacks a supported visible address label';
  for (const [name, inventory] of Object.entries(operations)) {
    if (name === 'Simple') continue; // sibling owns its positive binding.
    for (const operation of inventory) {
      await t.test(name + '.' + operation, t => {
        const original = baseline.inputs.find(entry => entry.input === prefix + name + '.lean');
        const contract = name === 'StructMapping' ? 'C' : name === 'OverflowSpec' ? 'Overflow' : name;
        const operationName = operation.slice(0, operation.indexOf('('));
        const types = operation.slice(operation.indexOf('(') + 1, -1).split(',').filter(Boolean);
        const storageReference = operation === 'isSet(struct Storage.Record)';
        const parameters = storageReference ? 'Record storage p0' : types.map((type, i) => type + ' p' + i).join(',');
        const operands = types.map((_, i) => 'p' + i).join(',');
        // This negative storage candidate names the real mapping reference;
        // no record contents or initial state are supplied or assumed. V1
        // must reject its unsupported source type before any ledger claim.
        const literals = storageReference ? 'records[address(1)]' :
          types.map(type => type === 'address' ? 'address(1)' : '1').join(',');
        const relative = 'SolcVerify/RefusalCandidate.sol';
        const file = path.join(root, 'vscode/test/editor-workloads', relative);
        let text = ['// SPDX-License-Identifier: UNLICENSED', 'pragma solidity 0.8.34;',
          'import "../../perf/fixtures/SolcVerify/' + name + '.sol";',
          'contract RefusalCandidate is ' + contract + ' {',
          'function scenario(' + parameters + ') ' + (storageReference ? 'internal' : 'public') + ' { ' + operationName + '(' + operands + '); }',
          'function run() external { scenario(' + literals + '); }', '}', ''].join('\n');
        let compiled, index;
        const compile = () => {
          fs.writeFileSync(file, text);
          compiled = compileFixture({args: ['--source', file, '--out', path.join(root, 'candidate.json'),
            '--no-wrapper', '--project-root', root], analysisOnly: true, quiet: true});
          index = language.index(text, compiled.rawAst, {asts: compiled.rawAsts,
            files: compiled.project.files, uri: pathToFileURL(file).href});
        };
        compile();
        const ref = node => {
          const origin = index.origins.get(node);
          const sourcePath = path.relative(root, fileURLToPath(origin.uri)).split(path.sep).join('/');
          const baselineSource = sourcePath.startsWith('vscode/test/perf/');
          return {source: {root: baselineSource ? 'baseline' : 'workload',
            path: sourcePath.slice((baselineSource ? 'vscode/test/perf/' : 'vscode/test/editor-workloads/').length)},
            sha256: corpus.sha256(origin.text), id: node.id, src: node.src,
            nameSrc: node.nodeType === 'FunctionCall' ?
              (node.expression.memberLocation ?? node.expression.nameLocation ?? node.expression.src) : node.nameLocation,
            range: index.nodeRange(node), nameRange: index.nameRange(node.nodeType === 'FunctionCall' ? node.expression : node)};
        };
        const unique = predicate => {
          const nodes = index.allNodes.filter(predicate);
          assert.equal(nodes.length, 1);
          return nodes[0];
        };
        const fn = unique(node => node.nodeType === 'FunctionDefinition' && node.name === 'scenario');
        const target = unique(node => node.nodeType === 'FunctionDefinition' && signature(node) === operation &&
          index.parents.get(node)?.name === contract);
        const callTo = id => unique(node => node.nodeType === 'FunctionCall' && node.expression?.referencedDeclaration === id && index.origins.get(node).uri === pathToFileURL(file).href);
        const link = {contract, signature: operation, call: ref(callTo(target.id)), definition: ref(target), argumentIndex: 0};
        if (types.length) link.scenarioParameter = ref(fn.parameters.parameters[0]);
        const row = {input: original.input,
          baseline: Object.fromEntries(['inputRevision', 'inputSha256', 'fixture', 'fixtureSha256'].map(key => [key, original[key]])),
          workload: {source: {root: 'workload', path: relative}, sha256: corpus.sha256(text)},
          sources: [{source: {root: 'workload', path: relative}, sha256: corpus.sha256(text), role: 'caller'},
            {source: {root: 'baseline', path: original.fixture}, sha256: original.fixtureSha256, role: 'unchanged-baseline'}],
          scenario: {contract: 'RefusalCandidate', signature: signature(fn), definition: ref(fn), call: ref(callTo(fn.id))},
          originalCalleeRefs: [link]};
        const publish = () => {
          const bytes = JSON.stringify({...fragment, workloads: [...fragment.workloads, row]});
          fs.writeFileSync(fragmentFile, bytes);
          fs.writeFileSync(catalogFile, JSON.stringify({...catalog, fragments: catalog.fragments.map(entry =>
            entry.family === 'SolcVerify' ? {...entry, sha256: corpus.sha256(bytes)} : entry)}));
        };
        // Closure authentication must precede even a missing operand link.
        const sources = row.sources;
        row.sources = sources.slice(0, 1);
        publish();
        assert.throws(() => W.discoverWorkloads(root, localPerf), /undeclared import/);
        row.sources = sources;
        publish();
        let refusal;
        if (!types.length) {
          assert.throws(() => W.discoverWorkloads(root, localPerf), error => {
            assert.equal(error.code, 'ERR_ASSERTION');
            assert.match(error.message, /original operation link fields/);
            refusal = {code: error.code, message: error.message};
            return true;
          });
          // The only other v1 shape adds a scenario parameter the operation
          // cannot consume. This private candidate shows binding refuses it.
          text = text.replace('function scenario() public', 'function scenario(uint256 p0) public')
            .replace('scenario();', 'scenario(1);');
          compile();
          const dummy = unique(node => node.nodeType === 'FunctionDefinition' && node.name === 'scenario');
          const again = unique(node => node.nodeType === 'FunctionDefinition' && signature(node) === operation &&
            index.parents.get(node)?.name === contract);
          row.workload.sha256 = row.sources[0].sha256 = corpus.sha256(text);
          row.scenario = {contract: 'RefusalCandidate', signature: signature(dummy), definition: ref(dummy), call: ref(callTo(dummy.id))};
          row.originalCalleeRefs = [{contract, signature: operation, call: ref(callTo(again.id)), definition: ref(again),
            scenarioParameter: ref(dummy.parameters.parameters[0]), argumentIndex: 0}];
          publish();
          const selection = W.selectWorkloads(W.discoverWorkloads(root, localPerf), original.input)[0];
          assert.throws(() => W.bindWorkload(selection, index), error => {
            if (parameterless.has(name)) {
              assert.equal(error.code, 'ERR_ASSERTION');
              assert.equal(error.message, 'direct declaration-ID dataflow required');
            } else {
              // OldExpr's zero-argument operations meet the ledger boundary first.
              assert.equal(error.code, 'UNMET_FUNCTIONAL_PREREQUISITES');
              assert.equal(error.missing.length, 1);
              assert.equal(error.missing[0].reason, 'unknown ledger state');
              assert.equal(error.missing[0].detail, ledgerReasons[name][operation]);
              assert.equal(error.missing[0].declarationId, again.id);
            }
            refusal.dummyParameter = error.message;
            return true;
          });
        } else {
          const discovery = W.discoverWorkloads(root, localPerf);
          const selection = W.selectWorkloads(discovery, original.input)[0];
          assert.throws(() => W.bindWorkload(selection, index), error => {
            refusal = {code: error.code, message: error.message, missing: error.missing};
            assert.equal(error.code, 'UNMET_FUNCTIONAL_PREREQUISITES');
            if (storageReference) {
              assert.equal(error.message, 'unsupported source type');
              assert.equal(error.missing, undefined, 'storage reference has no v1 literal interface');
            } else if (types.includes('address')) {
              assert.equal(error.message, addressRefusal);
              assert.equal(error.missing, undefined, 'address presentation fails before ledger admission');
            } else {
              assert.equal(error.missing.length, 1);
              const missing = error.missing[0];
              assert.equal(missing.input, original.input);
              assert.equal(missing.reason, 'unknown ledger state');
              assert.equal(missing.detail, ledgerReasons[name][operation]);
              assert.equal(missing.sourceHash, original.fixtureSha256);
              assert.equal(missing.sourceUri, pathToFileURL(path.join(localPerf, original.fixture)).href);
              assert.equal(missing.declarationId, target.id);
              const [span, syntax] = refusingSyntax[name][operation];
              // Importing the fixture changes its source-unit ID, not its byte span.
              assert.deepEqual(missing.src.split(':').slice(0, 2), span.split(':').slice(0, 2));
              const node = unique(node => node.id === missing.nodeId);
              assert.equal(node.src, missing.src);
              assert.deepEqual(missing.range, index.nodeRange(node));
              const [start, length] = missing.src.split(':').map(Number);
              assert.equal(Buffer.from(index.origins.get(node).text).subarray(start, start + length).toString(), syntax);
            }
            return true;
          });
          // Alter a single declaration reference: identity failure must precede
          // the functional refusal; restore and observe the original refusal.
          const saved = row.scenario.definition.src;
          row.scenario.definition.src = '0:1:0';
          publish();
          const stale = W.selectWorkloads(W.discoverWorkloads(root, localPerf), original.input)[0];
          assert.throws(() => W.bindWorkload(stale, index), /stale compiler byte span/);
          row.scenario.definition.src = saved;
          publish();
          const restored = W.selectWorkloads(W.discoverWorkloads(root, localPerf), original.input)[0];
          assert.throws(() => W.bindWorkload(restored, index), error =>
            error.code === 'UNMET_FUNCTIONAL_PREREQUISITES');
        }
        t.diagnostic(JSON.stringify({input: row.input, operation, compiler: compiled.compiler,
          baseline: row.baseline, sources: row.sources, definition: link.definition,
          call: link.call, refusal}));
      });
    }
  }
});
