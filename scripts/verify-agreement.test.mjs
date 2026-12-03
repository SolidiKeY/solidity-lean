import test from 'node:test';
import assert from 'node:assert/strict';
import {compareModes, runFunctionAgreement, agreementTable} from './verify-agreement.mjs';
import {createHash} from 'node:crypto';
import {execFileSync, spawnSync} from 'node:child_process';
const row = {source:'fixture.sol', contract:'C', function:'f', sourceId:12, status:'proved', reading:'solc', assumptions:{callback:'noCallback',overflow:'default',tails:'solc',order:'legacy',hash:'opaque',zeroAddress:'noCode'}, sourceSha256:'a'.repeat(64), requestSha256:'b'.repeat(64), compilationSha256:'c'.repeat(64)};
const report = (verification, rows = [row]) => ({results:rows.map(r => ({...r, verification})), errors:[]});
const fast = () => report('native');
const certified = () => report('certified');
test('matching explicit verdicts agree without mutating reports', () => {
  const a=fast(), b=certified(), before=JSON.stringify([a,b]);
  assert.deepEqual(compareModes(a,b,[row]), {status:'agree', obligations:1, bugs:[]});
  assert.equal(JSON.stringify([a,b]),before);
});
test('a false native success is a bug', () => {
  assert.match(compareModes(fast(),report('certified',[{...row,status:'refuted'}]),[row]).bugs.join(' '), /verdict disagreement/);
});
test('missing, duplicate, empty and failed workloads cannot agree', () => {
  for (const a of [report('native',[]), report('native',[row,row]), {results:fast().results,errors:[{reason:'timeout'}]}, null])
    assert.equal(compareModes(a,certified(),[row]).status,'bug');
});
test('direct output cannot masquerade as native or certified', () => {
  for (const marker of [undefined,'direct','certified']) assert.equal(compareModes(report(marker),certified(),[row]).status,'bug');
  for (const marker of [undefined,'direct','native']) assert.equal(compareModes(fast(),report(marker),[row]).status,'bug');
});
test('identity includes source, contract and source id', () => {
  for (const changed of [{source:'other.sol'},{contract:'D'},{sourceId:13},{function:'g'}])
    assert.equal(compareModes(fast(),report('certified',[{...row,...changed}]),[row]).status,'bug');
});

test('shared omissions, changed readings and failed rows are bugs', () => {
  assert.equal(compareModes(fast(),certified(),[row,{...row,function:'missing'}]).status,'bug');
  assert.equal(compareModes(fast(),certified()).status,'bug');
  for (const changed of [{reading:'clean'}, {sourceSha256:'c'.repeat(64)}, {requestSha256:'d'.repeat(64)}, {status:'error'}, {sourceId:undefined}, {assumptions:{...row.assumptions,callback:'withCallback'}}])
    assert.equal(compareModes(report('native',[{...row,...changed}]),report('certified',[{...row,...changed}]),[row]).status,'bug');
  assert.equal(compareModes(report('native',[null]),certified(),[row]).status,'bug');
  assert.equal(compareModes({results:fast().results,errors:[null]},certified(),[row]).status,'bug');
});


test('disagreements retain both verdicts, function identity and open branches', () => {
  const a = report('native', [{...row, openBranches: [{id: 1, sequent: 'native branch'}]}]);
  const b = report('certified', [{...row, status: 'pending', openBranches: [{id: 2, sequent: 'certified branch'}]}]);
  const before = JSON.stringify([a, b]);
  const result = compareModes(a, b, [row]);
  assert.equal(result.status, 'bug');
  const bug = result.bugs.find(bug => bug.startsWith('verdict disagreement:'));
  for (const fragment of ['fixture.sol', 'C', 'f', 'native=proved', 'certified=pending',
    'native branch', 'certified branch', '"id":1', '"id":2']) assert.ok(bug.includes(fragment), fragment);
  assert.equal(JSON.stringify([a, b]), before);
});


const inputs = [row, {...row, function: 'g', sourceId: 13, status: 'internal'}]
  .map(r => ({...r, sourceHash: r.sourceSha256, signature: r.function + '()'}));
function functionResult(input, timingsMs = {fast: 3, certified: 7}) {
  const normalized = {...input, requestSha256: createHash('sha256').update(JSON.stringify({
    source: input.source, sourceSha256: input.sourceHash, compilationSha256: input.compilationSha256,
    contract: input.contract, sourceId: input.sourceId, signature: input.signature, selfAddress: null,
  })).digest('hex')};
  return {status: 'agree', bugs: [], timingsMs,
    fast: report('native', [normalized]), certified: report('certified', [normalized])};
}
const listing = () => ({results: inputs, errors: []});
test('runs each discovered declaration separately and retains each mode wall time', async () => {
  const calls = [], original = JSON.stringify(inputs);
  const result = await runFunctionAgreement(['fixture.sol'], {policy: {}}, {listing,
    differential: (paths, options) => {
      calls.push({paths, options});
      const input = inputs.find(r => r.signature === options.function);
      return functionResult(input, {fast: input.sourceId, certified: input.sourceId * 2});
    }});
  assert.equal(result.status, 'agree');
  assert.equal(result.rows.length, 2);
  assert.deepEqual(result.rows.map(r => [r.fastVerdict, r.certifiedVerdict, r.agreement, r.wallMs]), [
    ['proved', 'proved', true, {fast: 12, certified: 24}],
    ['internal', 'internal', true, {fast: 13, certified: 26}],
  ]);
  assert.deepEqual(calls.map(c => [c.paths, c.options.contract, c.options.function, c.options.list]),
    [[['fixture.sol'], 'C', 'f()', false], [['fixture.sol'], 'C', 'g()', false]]);
  assert.ok(calls.every(c => c.options.policy === undefined));
  assert.equal(JSON.stringify(inputs), original);
  const table = agreementTable(result);
  assert.match(table, /f\(\) \(12\).*proved.*proved.*yes.*12.*24/);
  assert.match(table, /g\(\) \(13\).*internal.*internal.*yes.*13.*26/);
});
test('shared omissions, extra rows and changed input cannot produce an agreement table', async () => {
  for (const change of [r => {r.fast.results = []; r.certified.results = [];},
    r => {r.fast.results.push({...r.fast.results[0], sourceId: 99});},
    r => {for (const mode of ['fast', 'certified']) r[mode].results[0].sourceSha256 = 'f'.repeat(64);},
    r => {r.timingsMs.fast = NaN;}, r => {r.timingsMs.certified = -1;}]) {
    const result = await runFunctionAgreement(['fixture.sol'], {}, {listing, differential: () => {
      const r = functionResult(inputs[0]); change(r); return r;
    }});
    assert.equal(result.status, 'bug');
    assert.ok(result.rows.every(r => !r.agreement));
  }
});
test('a disagreement retains both verdicts and open branches in the function report', async () => {
  const result = await runFunctionAgreement(['fixture.sol'], {}, {
    listing: () => ({results: [inputs[0]], errors: []}), differential: () => {
      const r = functionResult(inputs[0]);
      r.certified.results[0] = {...r.certified.results[0], status: 'pending', openBranches: [{id: 4, sequent: 'open goal'}]};
      r.status = 'bug'; return r;
    }});
  assert.equal(result.status, 'bug');
  assert.equal(result.rows[0].fastVerdict, 'proved');
  assert.equal(result.rows[0].certifiedVerdict, 'pending');
  assert.deepEqual(result.rows[0].openBranches.certified, [{id: 4, sequent: 'open goal'}]);
  assert.match(result.bugs.join(' '), /native=proved, certified=pending.*open goal/);
});
test('a thrown function failure is recorded and later functions still run', async () => {
  let calls = 0;
  const result = await runFunctionAgreement(['fixture.sol'], {}, {listing, differential: () => {
    if (++calls === 1) throw new Error('timeout');
    return functionResult(inputs[1]);
  }});
  assert.equal(calls, 2);
  assert.equal(result.status, 'bug');
  assert.equal(result.rows[0].fastVerdict, null);
  assert.equal(result.rows[1].agreement, true);
  assert.match(result.bugs.join(' '), /timeout/);
});
test('empty discovery, listing errors, duplicates and malformed comparisons fail', async () => {
  for (const discovery of [{results: [], errors: []}, {results: inputs, errors: [{reason: 'compiler'}]},
    {results: [inputs[0], inputs[0]], errors: []}]) {
    const result = await runFunctionAgreement([], {}, {listing: () => discovery,
      differential: () => functionResult(inputs[0])});
    assert.equal(result.status, 'bug');
  }
  const result = await runFunctionAgreement([], {}, {listing, differential: () => undefined});
  assert.equal(result.status, 'bug');
});
test('table escapes cells and the standalone command documents source inputs', () => {
  assert.match(agreementTable({rows: [{source: 'a|b\nc', contract: 'C', function: 'f',
    sourceId: 1, agreement: false, wallMs: {fast: null, certified: null}}]}), /a\\\|b c/);
  assert.match(execFileSync(process.execPath, ['scripts/verify-agreement.mjs', '--help'], {encoding: 'utf8'}), /FILE_OR_DIR/);
});


test('standalone source execution reaches backend errors without an import-cycle deadlock', () => {
  const child = spawnSync(process.execPath, ['scripts/verify-agreement.mjs',
    '/nonexistent-h906-input.sol', '--json'], {encoding: 'utf8', timeout: 10000});
  assert.equal(child.error, undefined);
  assert.equal(child.status, 2, child.stderr);
  assert.match(child.stderr, /verify-agreement: ENOENT:.*nonexistent-h906-input/);
});


test('malformed backend rows remain bugs and do not abort later functions', async () => {
  for (const malformed of [[null], {}, 'invalid']) {
    let calls = 0;
    const result = await runFunctionAgreement(['fixture.sol'], {}, {listing, differential: () => {
      const r = functionResult(inputs[calls++]);
      if (calls === 1) r.fast.results = malformed;
      return r;
    }});
    assert.equal(calls, 2);
    assert.equal(result.status, 'bug');
    assert.equal(result.rows.length, 2);
    assert.equal(result.rows[0].fastVerdict, null);
    assert.equal(result.rows[0].certifiedVerdict, 'proved');
    assert.equal(result.rows[0].agreement, false);
    assert.equal(result.rows[1].agreement, true);
    assert.match(result.bugs.join(' '), /invalid obligation identity|malformed report/);
  }
});
