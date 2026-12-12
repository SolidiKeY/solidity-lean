import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync, mkdtempSync, rmSync, readdirSync, existsSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join, resolve, dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createRequire} from 'node:module';
import {parseSpec, parseExpr, evalExpr, toSolidity, parseStorageLine, toWord, fromWord, encodeStorage,
  decodeStorage, abiDecode, classify, matchesOutcome, leanTable, soljsonPath, main, Blocked,
  solidityClause, failedBySpec} from './verify-foundry.mjs';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const FIXTURES = join(ROOT, 'scripts/agent-fixtures/counterexamples');
const env = (extra = {}) => ({args:{a:3n, flag:false}, returns:{}, result:5n, pre:{count:2n}, post:{count:2n},
  tx:{'msg.sender':1n, 'msg.value':4n, 'block.timestamp':0n}, ...extra});

test('clauses parse with the printer precedences and evaluate over mathematical integers', () => {
  assert.deepEqual(parseSpec('@custom:key requires a > 1\n @custom:key ensures \\result == a\n@custom:key box'),
    {requires:['a > 1'], ensures:['\\result == a'], tags:['box']});
  assert.equal(evalExpr(parseExpr('count == \\old(count) + 1'), env()), false);
  assert.equal(evalExpr(parseExpr('count == \\old(count) + 1'), env({post:{count:3n}})), true);
  assert.equal(evalExpr(parseExpr('a + 2 * 3 == 9 && !flag'), env()), true);
  assert.equal(evalExpr(parseExpr('false -> false -> false'), env()), true);
  assert.equal(evalExpr(parseExpr('\\result >= a <-> a <= \\result'), env()), true);
  assert.equal(evalExpr(parseExpr('msg.value / 3 == 1 && -a % 2 == -1'), env()), true);
  // unbounded: no wrap at 2^256
  assert.equal(evalExpr(parseExpr('count + 1 > count'), env({post:{count:(1n << 256n) - 1n}})), true);
});

test('clauses outside the scalar fragment are blocked, never guessed', () => {
  for (const c of ['net(owner) == 0', 'values[0] == 1', 'alice.age == 1', '\\forall uint i; i >= 0', 'a == ', 'a ? b : c'])
    assert.throws(() => parseExpr(c), Blocked, c);
  assert.throws(() => evalExpr(parseExpr('missing == 1'), env()), Blocked);
  assert.throws(() => evalExpr(parseExpr('flag == 1'), env()), Blocked);
  assert.throws(() => evalExpr(parseExpr('a / 0 == 1'), env()), Blocked);
});

test('clauses translate to Solidity over the test locals', () => {
  const names = {args:new Set(['a']), returns:new Set(), storage:new Set(['count']), result:'ret_0'};
  assert.equal(toSolidity(parseExpr('count == \\old(count) + a'), names), '(post_count == (pre_count + arg_a))');
  assert.equal(toSolidity(parseExpr('\\result == a -> msg.value == 0'), names), '(!((ret_0 == arg_a)) || ((value == 0)))');
});

test('storage pre-states pack into solc slots and read back', () => {
  const layout = {storage:[{label:'total', slot:'0', offset:0, type:'t_uint256'}, {label:'open', slot:'1', offset:0, type:'t_bool'},
    {label:'small', slot:'1', offset:1, type:'t_int8'}],
    types:{t_uint256:{encoding:'inplace', label:'uint256', numberOfBytes:'32'}, t_bool:{encoding:'inplace', label:'bool', numberOfBytes:'1'},
      t_int8:{encoding:'inplace', label:'int8', numberOfBytes:'1'}}};
  const values = parseStorageLine('total = 7; open = true; small = -1');
  const words = encodeStorage(layout, values);
  assert.equal(words.get(0n), 7n);
  assert.equal(words.get(1n), 0xff01n);
  assert.deepEqual(decodeStorage(layout, words), {total:7n, open:true, small:-1n});
  assert.throws(() => encodeStorage(layout, {missing:'1'}), Blocked);
  assert.throws(() => toWord('uint8', '256'), Blocked);
  assert.throws(() => toWord('int8', '-129'), Blocked);
  assert.throws(() => parseStorageLine('values = [1, 2]'), Blocked);
  assert.equal(fromWord('int256', (1n << 256n) - 1n), -1n);
  assert.deepEqual(abiDecode(['bool', 'uint256'], '0x' + '1'.padStart(64, '0') + '2a'.padStart(64, '0')), [true, 42n]);
});

test('the certificate outcome is compared, a mismatch is a finding', () => {
  const ok = {halt:{kind:'success'}, returnData:'0x', post:{count:0n}};
  assert.equal(matchesOutcome({kind:'postStorage', storage:'count = 0'}, ok).same, true);
  assert.match(matchesOutcome({kind:'postStorage', storage:'count = 1'}, ok).reasons[0], /model 1, machine 0/);
  const panic = {halt:classify(true, '0x4e487b71' + '1'.padStart(64, '0')), returnData:'0x'};
  assert.deepEqual(panic.halt, {kind:'panic', code:1});
  assert.equal(matchesOutcome({kind:'halt', halt:'panic (an `assert` failed)'}, panic).same, true);
  assert.equal(matchesOutcome({kind:'halt', halt:'revert'}, panic).same, false);
  assert.equal(matchesOutcome({kind:'halt', halt:'revert'}, {halt:classify(true, '0x'), returnData:'0x'}).same, true);
  assert.throws(() => matchesOutcome({kind:'halt', halt:'diverge (a loop that never ends)'}, ok), Blocked);
  // No predicted outcome is no agreement (review finding 2).
  assert.throws(() => matchesOutcome(null, ok), Blocked);
});

test('Foundry assertions are written only where Solidity reads a clause as the integers do', () => {
  const types = {args:{a:'uint256', s:'int8'}, returns:{}, storage:{count:'uint8'}, result:'uint256'};
  const at = (a, extra = {}) => env({args:{a, s:-128n}, result:0n, ...extra});
  // \result >= a - 1 holds over the integers at a = 0, but a - 1 panics in uint256.
  assert.equal(evalExpr(parseExpr('\\result >= a - 1'), at(0n)), true);
  assert.throws(() => solidityClause(parseExpr('\\result >= a - 1'), types, at(0n)), Blocked);
  assert.equal(solidityClause(parseExpr('\\result >= a - 1'), types, at(1n)).v, true);
  assert.throws(() => solidityClause(parseExpr('-a == 0'), types, at(0n)), Blocked);
  assert.throws(() => solidityClause(parseExpr('-s == 128'), types, at(0n)), Blocked);
  assert.throws(() => solidityClause(parseExpr('s == a'), types, at(0n)), Blocked);
  // a uint8 storage read plus one overflows at 255 in the test's local
  assert.throws(() => solidityClause(parseExpr('count == \\old(count) + 1'), types, at(0n, {pre:{count:255n}, post:{count:0n}})), Blocked);
  assert.equal(solidityClause(parseExpr('count == \\old(count) + 1'), types, at(0n, {pre:{count:2n}, post:{count:2n}})).v, false);
  assert.equal(solidityClause(parseExpr('msg.sender == msg.sender && 2 - 3 == -1'), types, at(0n)).v, true);
});

test('forge counts a test as failed as expected only by the specification', () => {
  assert.equal(failedBySpec(1, '[FAIL: ensures \\result == flag] test_bad_counterexample()'), true);
  assert.equal(failedBySpec(1, '[FAIL: assert] test_f_counterexample()'), true);
  assert.equal(failedBySpec(1, '[FAIL: panic: arithmetic underflow or overflow (0x11)] test_f()'), false);
  assert.equal(failedBySpec(0, '[PASS] test_f()'), false);
});

const compiler = soljsonPath();
const machineReady = existsSync(join(ROOT, 'scripts/evm-reference/node_modules/@ethereumjs/evm'));
const missing = !compiler ? 'pinned soljson 0.8.38 not available' : !machineReady ? 'scripts/evm-reference dependencies not installed' : false;
// Under CI the replay tests never skip: the goal table is checked only here (review finding 1).
const skip = process.env.CI ? false : missing;
const ready = () => assert.equal(missing, false, `replay prerequisites missing under CI: ${missing}`);

async function run(input, extra = []) {
  const out = mkdtempSync(join(tmpdir(), 'verify-foundry-test-'));
  const path = join(out, 'input.json');
  writeFileSync(path, JSON.stringify(input));
  const log = console.log; console.log = () => {};
  try {
    const code = await main(['--input', path, '--out', out, '--forge', 'skip', ...extra]);
    return {code, out, report:JSON.parse(readFileSync(join(out, 'replays.json'), 'utf8'))};
  } finally { console.log = log; }
}
const committed = () => JSON.parse(readFileSync(join(FIXTURES, 'certified.json'), 'utf8'));

test('every refuted fixture row replays on solc 0.8.38 and matches the Lean goal table', {skip}, async () => {
  ready();
  const {code, out, report} = await run(committed());
  try {
    assert.equal(code, 0);
    assert.deepEqual(report.findings, []);
    const refuted = report.rows.filter(r => r.status === 'refuted');
    assert.ok(refuted.length >= 5);
    for (const r of refuted) {
      assert.equal(r.replay.status, 'agree', JSON.stringify(r));
      assert.equal(r.replay.specViolated, true);
      assert.ok(existsSync(r.foundryTest));
    }
    // Falsifying stuck goals is parked (H10285): the literal-only bug stays pending.
    assert.equal(report.rows.find(r => r.function === 'check').status, 'pending');
    const lean = readFileSync(join(ROOT, 'Solidity/Goals/CounterexamplesReplayed.lean'), 'utf8');
    const table = lean.match(/def table : List Row := \[\n([\s\S]*?)\n\]/)[1];
    assert.equal(table, leanTable(report.rows), 'regenerate the goal table with --lean-table');
    // The Foundry tests compile with the pinned compiler.
    const solc = createRequire(import.meta.url)(compiler);
    const compile = solc.cwrap('solidity_compile', 'string', ['string', 'number', 'number']);
    for (const name of readdirSync(join(out, 'test'))) {
      const sources = {[`test/${name}`]:{content:readFileSync(join(out, 'test', name), 'utf8')}};
      for (const src of readdirSync(join(out, 'src'))) sources[`src/${src}`] = {content:readFileSync(join(out, 'src', src), 'utf8')};
      const result = JSON.parse(compile(JSON.stringify({language:'Solidity', sources,
        settings:{evmVersion:'osaka', outputSelection:{}}}), 0, 0));
      assert.deepEqual((result.errors ?? []).filter(e => e.severity === 'error').map(e => e.formattedMessage), [], name);
    }
  } finally { rmSync(out, {recursive:true, force:true}); }
});

test('a model-versus-solc disagreement is reported, never hidden', {skip}, async () => {
  ready();
  const input = committed();
  const row = input.results.find(r => r.contract === 'Model' && r.function === 'bad');
  row.counterexample.arguments[0].value = true; // the machine now satisfies the spec
  const wide = input.results.find(r => r.function === 'wide');
  wide.counterexample.outcome = {kind:'postStorage', storage:'count = 9'};
  const {code, out, report} = await run(input);
  try {
    assert.equal(code, 1);
    const bad = report.findings.find(r => r.function === 'bad');
    assert.equal(bad.replay.status, 'disagree');
    assert.match(bad.replay.reasons.join(), /satisfies the specification/);
    assert.match(report.findings.find(r => r.function === 'wide').replay.reasons.join(), /count: model 9, machine 0/);
  } finally { rmSync(out, {recursive:true, force:true}); }
});

test('uncertified or unreplayable rows are blocked findings', {skip}, async () => {
  ready();
  const input = committed();
  input.results.find(r => r.function === 'bad').counterexample.certified = false;
  input.results.find(r => r.function === 'max').counterexample.initialLedger = [{address:'2', amount:'1'}];
  const {code, out, report} = await run(input);
  try {
    assert.equal(code, 1);
    assert.match(report.findings.find(r => r.function === 'bad').replay.reasons[0], /no certified counterexample/);
    assert.match(report.findings.find(r => r.function === 'max').replay.reasons[0], /ledger/);
  } finally { rmSync(out, {recursive:true, force:true}); }
});
