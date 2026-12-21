import test from 'node:test';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {canonicalWireV2, parseCanonicalWireV2, wireDigestV2,
  schemaV2, comparisonPolicyV2, parseCanonicalBytesV2} from './state-observation.mjs';

test('versioned wire and comparison profiles are explicit', () => {
  assert.equal(schemaV2, 'df2-observation/2.1.0');
  assert.equal(comparisonPolicyV2, 'allreads-transaction/2');
});

test('canonical bytes use code point key order, preserve array order and exact strings', () => {
  const input = {'\u{10000}': ['2','1'], '\ue000': 'é', a: '\n"\\', z: null};
  const expected = '{"a":"\\n\\"\\\\","z":null,"\ue000":"é","\u{10000}":["2","1"]}';
  assert.equal(canonicalWireV2(input), expected);
  assert.equal(canonicalWireV2(parseCanonicalWireV2(expected)), expected);
  assert.equal(wireDigestV2(input), createHash('sha256').update(expected, 'utf8').digest('hex'));
  assert.notEqual(wireDigestV2(input), wireDigestV2({...input, '\u{10000}': ['1','2']}));
  assert.notEqual(wireDigestV2({s:'é'}), wireDigestV2({s:'e\u0301'}));
});

test('wire values cannot silently lose information through JSON coercion', () => {
  const cyclic = {}; cyclic.self = cyclic;
  const hole = Array(1), named = ['0']; named.extra = '1';
  const hidden = Object.defineProperty({}, 'x', {value:'1'});
  const accessor = Object.defineProperty({}, 'x', {get: () => { throw Error('invoked'); }, enumerable:true});
  for (const bad of [0, -0, 1, 0.1, NaN, Infinity, 1n, undefined, Symbol(), () => {},
    new Date(), new Map(), new Uint8Array([1]), cyclic, hole, named, hidden, accessor,
    {[Symbol()]: '1'}, {x:undefined}, '\ud800', {'\udc00':'x'}]) {
    assert.throws(() => canonicalWireV2(bad), /observation v2 wire/);
  }
  assert.equal(canonicalWireV2({x:'9007199254740993'}), '{"x":"9007199254740993"}');
});

test('strict parser rejects ambiguous and noncanonical saved bytes', () => {
  for (const text of ['{"a":"0","a":"1"}', '{"a":"0","\\u0061":"1"}',
    '{"x":{"a":null,"a":true}}', '{"x":0}', '-0', '1e100',
    '{"b":true,"a":false}', '{ "a":true}', 'null\n', 'true false',
    '"\\u0061"', '"\\ud800"', '"\ud800"', '[null,]', '{"a":null,}',
    '"bad\nstring"', '"\\x00"', '"unterminated', '[', '{', '', 'undefined']) {
    assert.throws(() => parseCanonicalWireV2(text));
  }
});

test('prototype names stay data without prototype mutation', () => {
  const text = '{"__proto__":{"polluted":true},"constructor":"x","toString":null}';
  const parsed = parseCanonicalWireV2(text);
  assert.equal(Object.getPrototypeOf(parsed), null);
  assert.equal(Object.hasOwn(parsed, '__proto__'), true);
  assert.equal({}.polluted, undefined);
  assert.equal(canonicalWireV2(parsed), text);
});

test('nested round trips retain all data and shared subvalues without coercion', () => {
  const shared = {present:false, bytes:'0x00', value:'0'};
  for (const value of [null, true, false, '', '\u{1f600}', [], {},
    [shared, shared], {a:[{b:[null, 'false', true]}]}]) {
    const encoded = canonicalWireV2(value);
    assert.equal(canonicalWireV2(parseCanonicalWireV2(encoded)), encoded);
  }
});

test('raw ingestion rejects malformed UTF-8 and BOM without replacement decoding', () => {
  const bytes = Buffer.from('{"x":"é"}', 'utf8');
  assert.equal(canonicalWireV2(parseCanonicalBytesV2(bytes)), '{"x":"é"}');
  for (const bad of [Buffer.from([34, 0xff, 34]), Buffer.from([34, 0xc0, 0xaf, 34]),
    Buffer.from([34, 0xed, 0xa0, 0x80, 34]), Buffer.from([34, 0xe2, 0x82, 34]),
    Buffer.concat([Buffer.from([0xef, 0xbb, 0xbf]), bytes])])
    assert.throws(() => parseCanonicalBytesV2(bad));
  assert.throws(() => parseCanonicalBytesV2('"x"'));
});


import {captureReferenceWorldV2, ReferenceCaptureError} from './state-observation.mjs';
import {machine} from '../evm-reference/replay.mjs';
import {Account, createAddressFromString, hexToBytes} from '../evm-reference/node_modules/@ethereumjs/util/dist/esm/index.js';

const address = n => createAddressFromString('0x' + n.toString(16).padStart(40, '0'));
const slot = n => hexToBytes('0x' + n.toString(16).padStart(64, '0'));
const accountAt = (world, addr) => world.accounts.find(row => row.address === addr.toString()).account;
const cellAt = (world, addr, key) => world.storage.find(row => row.key === addr.toString() + '_' + key).bytes;

test('world copies all active maps, explicit zeros and tombstoned-account data', async () => {
  const vm = await machine(), sm = vm.evm.stateManager;
  const a = address(1), b = address(2), partial = address(3);
  const code = Uint8Array.of(0x60, 0), stored = Uint8Array.of(0, 7);
  await sm.putAccount(a, new Account(2n, 9n, new Uint8Array(32)));
  await sm.putCode(a, code);
  await sm.putStorage(a, slot(4), stored);
  await sm.putStorage(a, slot(999), Uint8Array.of(0));
  await sm.putStorage(b, slot(1000), new Uint8Array());
  await sm.putCode(b, Uint8Array.of(0));
  await sm.deleteAccount(b); // does not delete the independent code/storage maps
  await sm.putAccount(partial, new Account(null, null, null, null, null, null));
  const before = captureReferenceWorldV2(sm), bytes = canonicalWireV2(before);
  assert.equal(before.accounts.length, sm.topAccountStack().size);
  assert.equal(before.code.length, sm.topCodeStack().size);
  assert.equal(before.storage.length, sm.topStorageStack().size);
  assert.deepEqual(before.storage.map(row => row.key), [...sm.topStorageStack().keys()]);
  assert.equal(accountAt(before, b), null);
  assert.equal(before.code.find(row => row.address === b.toString()).bytes, '0x00');
  assert.equal(cellAt(before, b, '0x' + '3e8'.padStart(64, '0')), '0x');
  assert.equal(cellAt(before, a, '0x' + '3e7'.padStart(64, '0')), '0x00');
  assert.deepEqual(accountAt(before, partial), {implementation:'wrapperAccount', nonce:null, balance:null,
    storageRoot:null, codeHash:null, codeSize:null, version:null});
  assert.equal(accountAt(before, a).nonce, '2');
  assert.equal(accountAt(before, a).balance, '9');
  code[0] = 0xff; stored[1] = 99;
  const live = await sm.getAccount(a);
  live.balance = 88n;
  live.codeHash[0] ^= 0xff;
  live.storageRoot[0] ^= 0xff;
  await sm.putStorage(a, slot(8), Uint8Array.of(4));
  assert.equal(canonicalWireV2(before), bytes);
  assert.notEqual(canonicalWireV2(captureReferenceWorldV2(sm)), bytes);
  assert.throws(() => { before.accounts[0].address = 'changed'; }, TypeError);
  assert.throws(() => before.storage.push({key:'changed', bytes:'0x'}), TypeError);
});

test('unknown supplier fields and malformed checkpoints cannot become complete worlds', async () => {
  const vm = await machine(), sm = vm.evm.stateManager;
  sm.futureWorld = new Map();
  assert.throws(() => captureReferenceWorldV2(sm), ReferenceCaptureError);
  delete sm.futureWorld;
  sm.storageStack.push(new Map());
  assert.throws(() => captureReferenceWorldV2(sm), /checkpoint depths/);
  sm.storageStack.pop();
  const caller = address(BigInt('0x' + '12'.repeat(20)));
  const a = await sm.getAccount(caller);
  a.futureField = 'not audited';
  assert.throws(() => captureReferenceWorldV2(sm), /account field/);
  delete a.futureField;
  a._nonce = -1n;
  assert.throws(() => captureReferenceWorldV2(sm), /reference natural/);
  a._nonce = 0n;
  sm.topStorageStack().set('malformed key', Uint8Array.of(1));
  assert.throws(() => captureReferenceWorldV2(sm), /storage key/);
  sm.topStorageStack().delete('malformed key');
  assert.doesNotThrow(() => captureReferenceWorldV2(sm));
  assert.throws(() => captureReferenceWorldV2({}), ReferenceCaptureError);
});

test('real machine successive calls retain updates and rollback writes without rolling back caller nonce', async () => {
  const vm = await machine();
  // Empty calldata increments slot0. Nonempty calldata writes99 then reverts
  // with byte aa. This is executed by the existing reference EVM, not a model.
  const runtime = '36600e57600054600101600055005b606360005560aa60005360016000fd';
  const size = (runtime.length / 2).toString(16).padStart(2, '0');
  const init = '60' + size + '600c60003960' + size + '6000f3' + runtime;
  const deployment = await vm.call({data:hexToBytes('0x' + init)});
  assert.equal(deployment.result.execResult.exceptionError, undefined);
  const deployed = deployment.result.createdAddress;
  assert.ok(deployed);
  const caller = address(BigInt('0x' + '12'.repeat(20)));
  const zero = '0x' + '0'.repeat(64);
  const first = await vm.call({to:deployed, data:new Uint8Array()});
  assert.equal(first.result.execResult.exceptionError, undefined);
  const one = captureReferenceWorldV2(vm.evm.stateManager), savedOne = canonicalWireV2(one);
  assert.equal(cellAt(one, deployed, zero), '0x01');
  const second = await vm.call({to:deployed, data:new Uint8Array()});
  assert.equal(second.result.execResult.exceptionError, undefined);
  const two = captureReferenceWorldV2(vm.evm.stateManager);
  assert.equal(cellAt(two, deployed, zero), '0x02');
  assert.deepEqual(first.result.execResult.returnValue, second.result.execResult.returnValue);
  assert.notEqual(wireDigestV2(one), wireDigestV2(two)); // scalar bytes alone hide state changes
  const failure = await vm.call({to:deployed, data:Uint8Array.of(0)});
  assert.equal(failure.result.execResult.exceptionError.error, 'revert');
  assert.equal(Buffer.from(failure.result.execResult.returnValue).toString('hex'), 'aa');
  const reverted = captureReferenceWorldV2(vm.evm.stateManager);
  assert.deepEqual(reverted.storage, two.storage);
  assert.deepEqual(reverted.code, two.code);
  const expectedAccounts = structuredClone(two.accounts);
  expectedAccounts.find(row => row.address === caller.toString()).account.nonce =
    (BigInt(accountAt(two, caller).nonce) + 1n).toString();
  assert.deepEqual(reverted.accounts, expectedAccounts);
  await vm.call({to:deployed, data:new Uint8Array()});
  const three = captureReferenceWorldV2(vm.evm.stateManager);
  assert.equal(cellAt(three, deployed, zero), '0x03');
  assert.equal(canonicalWireV2(one), savedOne);
});


import {referenceBoundaryMachineV2} from './state-observation.mjs';
const creationCode = runtime => hexToBytes('0x60' + (runtime.length / 2).toString(16).padStart(2, '0') +
  '600c60003960' + (runtime.length / 2).toString(16).padStart(2, '0') + '6000f3' + runtime);
async function boundaryDeploy(vm, runtime) {
  const call = await vm.call({data:creationCode(runtime)});
  assert.equal(call.execution.status, 'returned');
  assert.equal(call.execution.value.result.execResult.exceptionError, undefined);
  assert.deepEqual(call.boundaries.errors, []);
  return call.execution.value.result.createdAddress;
}

test('actual boundary hooks distinguish nonce entry, pre-cleanup transient and committed worlds', async () => {
  const vm = await referenceBoundaryMachineV2();
  const deployed = await boundaryDeploy(vm, '600054600101600055600760005d00');
  const caller = address(BigInt('0x' + '12'.repeat(20))), zero = '0x' + '0'.repeat(64);
  const cleanup = vm.evm.postMessageCleanup;
  const priorListeners = vm.evm.events.listenerCount('beforeMessage');
  const result = await vm.call({to:deployed, data:new Uint8Array()});
  assert.equal(result.execution.status, 'returned');
  const b = result.boundaries, f = b.frames[0];
  assert.deepEqual(b.errors, []);
  assert.deepEqual(b.unfinishedFrames, []);
  assert.equal(b.frames.length, 1);
  assert.equal(f.parent, null); assert.equal(f.depth, '0');
  assert.equal(BigInt(accountAt(f.entered.world, caller).nonce), BigInt(accountAt(b.before.world, caller).nonce) + 1n);
  assert.equal(f.cleanups.length, 1);
  assert.equal(f.cleanups[0].transient[deployed.toString()][zero], '0x07');
  assert.deepEqual(Object.keys(f.committed.transient), []);
  assert.equal(cellAt(f.committed.world, deployed, zero), '0x01');
  assert.deepEqual(f.committed, b.after);
  assert.equal(vm.evm.postMessageCleanup, cleanup);
  assert.equal(Object.hasOwn(vm.evm, 'postMessageCleanup'), false);
  assert.equal(vm.evm.events.listenerCount('beforeMessage'), priorListeners);
  const saved = canonicalWireV2(b);
  const next = await vm.call({to:deployed, data:new Uint8Array()});
  assert.equal(cellAt(next.boundaries.after.world, deployed, zero), '0x02');
  assert.equal(canonicalWireV2(b), saved);
});

test('actual mutating child rollback retains nested frame pairing and parent commit', async () => {
  const vm = await referenceBoundaryMachineV2();
  const child = await boundaryDeploy(vm, '6063600055600760005d60aa60005360016000fd');
  const parent = await boundaryDeploy(vm, '60076001556000600060006000600073' +
    child.toString().slice(2) + '61fffff15000');
  const result = await vm.call({to:parent, data:new Uint8Array()});
  assert.equal(result.execution.value.result.execResult.exceptionError, undefined);
  const b = result.boundaries;
  assert.deepEqual(b.errors, []); assert.deepEqual(b.unfinishedFrames, []);
  assert.equal(b.frames.length, 2);
  assert.equal(b.frames[1].parent, '0'); assert.equal(b.frames[1].depth, '1');
  assert.deepEqual(b.frames[1].terminal, {exception:'revert', returnData:'0xaa'});
  assert.deepEqual(b.frames[1].committed.world.storage, b.frames[1].entered.world.storage);
  assert.equal(b.frames[1].cleanups.length, 0); // nested frames do not run top-level cleanup
  assert.equal(b.frames[0].cleanups.length, 1);
  assert.equal(cellAt(b.after.world, parent, '0x' + '0'.repeat(63) + '1'), '0x07');
  assert.equal(b.after.world.storage.some(row => row.key.startsWith(child.toString() + '_')), false);
});

test('host interruption preserves unfinished prefix and restores observer hooks', async () => {
  const vm = await referenceBoundaryMachineV2(20);
  const deployed = await boundaryDeploy(vm, '5b600056');
  const original = vm.evm.postMessageCleanup;
  const result = await vm.call({to:deployed, data:new Uint8Array()});
  assert.equal(result.execution.status, 'threw');
  assert.match(String(result.execution.error), /budget exhausted/);
  assert.equal(result.boundaries.frames.length, 1);
  assert.deepEqual(result.boundaries.unfinishedFrames, ['0']);
  assert.equal(result.boundaries.frames[0].committed, null);
  assert.deepEqual(result.boundaries.frames[0].cleanups, []);
  assert.equal(vm.evm.postMessageCleanup, original);
  assert.equal(vm.evm.events.listenerCount('beforeMessage'), 0);
  const interruptedWorld = canonicalWireV2(captureReferenceWorldV2(vm.evm.stateManager));
  await assert.rejects(vm.call({to:address(777n), data:new Uint8Array()}), /continuation unavailable/);
  assert.equal(canonicalWireV2(captureReferenceWorldV2(vm.evm.stateManager)), interruptedWorld);
});

test('capture failure is recorded without replacing actual reference execution', async () => {
  const vm = await referenceBoundaryMachineV2();
  const deployed = await boundaryDeploy(vm, '600160005500');
  vm.evm.stateManager.extraUnauditedField = true;
  const result = await vm.call({to:deployed, data:new Uint8Array()});
  assert.equal(result.execution.status, 'returned');
  assert.equal(result.execution.value.result.execResult.exceptionError, undefined);
  assert.equal(result.boundaries.before.world, null);
  assert.ok(result.boundaries.before.transient);
  assert.ok(result.boundaries.errors.length >= 4);
  delete vm.evm.stateManager.extraUnauditedField;
  assert.equal(cellAt(captureReferenceWorldV2(vm.evm.stateManager), deployed, '0x' + '0'.repeat(64)), '0x01');
});


test('no-code paths retain absent cleanup and concurrent calls cannot interleave observers', async () => {
  const vm = await referenceBoundaryMachineV2();
  let originalEvents = 0;
  const existing = () => { originalEvents++; };
  vm.evm.events.on('beforeMessage', existing);
  const first = vm.call({to:address(777n), data:new Uint8Array()});
  await assert.rejects(vm.call({to:address(778n), data:new Uint8Array()}), /concurrent reference boundary call/);
  const observed = await first;
  assert.equal(observed.execution.status, 'returned');
  assert.deepEqual(observed.boundaries.errors, []);
  assert.deepEqual(observed.boundaries.frames[0].cleanups, []);
  assert.ok(observed.boundaries.frames[0].committed);
  assert.deepEqual(observed.boundaries.frames[0].terminal, {exception:null, returnData:'0x'});
  assert.equal(originalEvents, 1);
  assert.deepEqual(vm.evm.events.listeners('beforeMessage'), [existing]);
  await vm.call({to:address(779n), data:new Uint8Array()});
  assert.equal(originalEvents, 2);
});


test('malformed transient keys cannot disappear through toJSON coercion', async () => {
  const vm = await referenceBoundaryMachineV2();
  const a = address(666n).toString();
  vm.evm.transientStorage._storage.set(a, new Map([['__proto__', Uint8Array.of(7)]]));
  const observed = await vm.call({to:address(777n), data:new Uint8Array()});
  assert.equal(observed.execution.status, 'returned');
  assert.equal(observed.execution.value.result.execResult.exceptionError, undefined);
  assert.equal(observed.boundaries.before.transient, null);
  assert.ok(observed.boundaries.before.world);
  assert.ok(observed.boundaries.errors.some(error => /malformed transient key/.test(error.message)));
  assert.equal(vm.evm.transientStorage._storage.get(a).has('__proto__'), true);
});


import {captureReferenceResultComponentsV2} from './state-observation.mjs';
const rawValue = (capture, key) => capture.fields[key].value;

test('raw STOP retains present undefined, semantic memory and popped stack backing', async () => {
  const vm = await referenceBoundaryMachineV2();
  // MSTORE word aa, leave word11 live, push22 then pop it. STOP has undefined
  // merged runState.returnValue while outer execResult.returnValue is empty.
  const deployed = await boundaryDeploy(vm, '60aa600052601160225000');
  const result = await vm.call({to:deployed, data:new Uint8Array()});
  const raw = result.boundaries.frames[0].resultComponents;
  assert.deepEqual(result.boundaries.errors, []);
  assert.equal(raw.completeness, 'unverified');
  assert.equal(rawValue(raw, 'returnValue'), '0x');
  const core = rawValue(raw, 'runState');
  assert.deepEqual(core.fields.returnValue, {kind:'undefined'});
  assert.ok(rawValue(core, 'env').pendingFields.includes('accessWitness'));
  assert.ok(rawValue(core, 'interpreter').pendingFields.includes('_evm'));
  assert.equal(rawValue(core, 'memory').materializedBytes, '0x' + '00'.repeat(31) + 'aa');
  assert.equal(rawValue(core, 'memory').wordCount, '1');
  assert.equal(rawValue(core, 'memory').capacityBytes, '8192');
  assert.deepEqual(rawValue(core, 'stack'), {length:'1', maxHeight:'1024', active:['17'], backing:['17','34']});
  const live = result.execution.value.result.execResult.runState;
  const oldStore = live.memory._store, length = oldStore.length;
  const saved = canonicalWireV2(raw);
  captureReferenceResultComponentsV2(result.execution.value.result.execResult);
  assert.equal(live.memory._store, oldStore); assert.equal(live.memory._store.length, length);
  live.memory._store[31] = 9; live.stack._store[0] = 99n;
  assert.equal(canonicalWireV2(raw), saved);
});

test('raw noninterpreter, logs and complete revert payload remain distinct', async () => {
  const vm = await referenceBoundaryMachineV2();
  const empty = await vm.call({to:address(777n), data:new Uint8Array()});
  const noCode = empty.boundaries.frames[0].resultComponents;
  assert.equal(Object.hasOwn(noCode.fields, 'runState'), false);
  assert.deepEqual(noCode.fields.exceptionError, {kind:'undefined'});
  // LOG1 over memory byte aa, topic2, then STOP.
  const logger = await boundaryDeploy(vm, '60aa600053600260016000a100');
  const logged = await vm.call({to:logger, data:new Uint8Array()});
  const rawLog = logged.boundaries.frames[0].resultComponents;
  assert.deepEqual(rawValue(rawLog, 'logs'), [[logger.toString(), ['0x' + '00'.repeat(31) + '02'], '0xaa']]);
  assert.deepEqual(rawValue(rawLog, 'selfdestruct'), []);
  assert.deepEqual(rawValue(rawLog, 'createdAddresses'), []);
  const reverter = await boundaryDeploy(vm, '60aa60005360016000fd');
  const failed = await vm.call({to:reverter, data:new Uint8Array()});
  const rawFailure = failed.boundaries.frames[0].resultComponents;
  assert.deepEqual(rawValue(rawFailure, 'exceptionError'), {error:'revert', errorType:'EVMError'});
  assert.equal(rawValue(rawFailure, 'returnValue'), '0xaa');
  assert.equal(rawValue(rawFailure, 'gas'), failed.execution.value.result.execResult.gas.toString());
});

test('unknown fields and invalid stack/cache shapes fail while unmaterialized memory is retained', async () => {
  const vm = await referenceBoundaryMachineV2();
  const deployed = await boundaryDeploy(vm, '600160005200');
  const call = await vm.call({to:deployed, data:new Uint8Array()});
  const actual = call.execution.value.result.execResult;
  actual.futureField = true;
  assert.throws(() => captureReferenceResultComponentsV2(actual), /unknown execution-result field/);
  delete actual.futureField;
  const gas = actual.gas; actual.gas = Number(gas);
  assert.throws(() => captureReferenceResultComponentsV2(actual), /unsupported raw bigint/);
  actual.gas = gas;
  const state = actual.runState;
  state.memoryWordCount = 1n << 200n; // representation stress only; no allocation
  const backing = state.memory._store;
  const large = rawValue(rawValue(captureReferenceResultComponentsV2(actual), 'runState'), 'memory');
  assert.equal(large.unmaterializedBytes, ((1n << 205n) - BigInt(backing.length)).toString());
  assert.equal(state.memory._store, backing);
  state.memoryWordCount = 1n;
  state.stack._len = state.stack._store.length + 1;
  assert.throws(() => captureReferenceResultComponentsV2(actual), /inconsistent stack length/);
  state.stack._len = 0;
  state.cachedPushes['01'] = 1n;
  assert.throws(() => captureReferenceResultComponentsV2(actual), /malformed cached push/);
  delete state.cachedPushes['01'];
  assert.doesNotThrow(() => captureReferenceResultComponentsV2(actual));
});


test('actual OOG retains declared memory extent before backing allocation', async () => {
  const vm = await referenceBoundaryMachineV2();
  const deployed = await boundaryDeploy(vm, '60016120005200');
  const observed = await vm.call({to:deployed, data:new Uint8Array(), gasLimit:100n});
  assert.equal(observed.execution.status, 'returned');
  assert.equal(observed.execution.value.result.execResult.exceptionError.error, 'out of gas');
  assert.deepEqual(observed.boundaries.errors, []);
  const raw = observed.boundaries.frames[0].resultComponents;
  const memory = rawValue(rawValue(raw, 'runState'), 'memory');
  assert.equal(memory.wordCount, '257');
  assert.equal(memory.capacityBytes, '8192');
  assert.equal(memory.materializedBytes.length, 2 + 8192 * 2);
  assert.equal(memory.unmaterializedBytes, '32');
  assert.equal(rawValue(raw, 'exceptionError').error, 'out of gas');
  assert.equal(raw.completeness, 'unverified');
});


import {defaultBlock} from '../evm-reference/node_modules/@ethereumjs/evm/dist/esm/evm.js';
test('actual context data retains nested and flattened environments with block values', async () => {
  const vm = await referenceBoundaryMachineV2();
  const deployed = await boundaryDeploy(vm, '4260005200'); // TIMESTAMP -> memory
  let providerCalls = 0;
  const block = defaultBlock();
  block.header.timestamp = 123n; block.header.number = 5n;
  block.header.getBlobGasPrice = () => { providerCalls++; throw Error('must not observe by invoking'); };
  const origin = address(789n), data = Uint8Array.of(0, 170);
  const call = await vm.call({to:deployed, data, value:7n, gasPrice:9n, origin, block});
  assert.equal(call.execution.value.result.execResult.exceptionError, undefined);
  assert.deepEqual(call.boundaries.errors, []);
  const raw = call.boundaries.frames[0].resultComponents, core = rawValue(raw, 'runState');
  const env = rawValue(core, 'env'), header = rawValue(rawValue(env, 'block'), 'header');
  assert.equal(rawValue(env, 'address').bytes, deployed.toString());
  assert.equal(rawValue(env, 'origin').bytes, origin.toString());
  assert.equal(rawValue(env, 'caller').bytes, '0x' + '12'.repeat(20));
  assert.equal(rawValue(env, 'callValue'), '7'); assert.equal(rawValue(env, 'gasPrice'), '9');
  assert.equal(rawValue(env, 'callData'), '0x00aa');
  assert.equal(rawValue(env, 'contract').balance, '7');
  assert.equal(rawValue(header, 'timestamp'), '123'); assert.equal(rawValue(header, 'number'), '5');
  assert.deepEqual(header.fields.baseFeePerGas, {kind:'undefined'});
  assert.ok(header.pendingFields.includes('getBlobGasPrice')); assert.equal(providerCalls, 0);
  assert.equal(rawValue(core, 'memory').materializedBytes, '0x' + '00'.repeat(31) + '7b');
  assert.deepEqual(rawValue(core, 'callValue'), rawValue(env, 'callValue'));
  const saved = canonicalWireV2(raw), actual = call.execution.value.result.execResult;
  // Distinct supplied fields must not be reconstructed from their current peers.
  actual.runState.env.callValue = 11n;
  const changed = rawValue(captureReferenceResultComponentsV2(actual), 'runState');
  assert.equal(rawValue(changed, 'callValue'), '7');
  assert.equal(rawValue(rawValue(changed, 'env'), 'callValue'), '11');
  block.header.timestamp = 999n; origin.bytes[0] = 9; data[0] = 1;
  assert.equal(canonicalWireV2(raw), saved); assert.equal(providerCalls, 0);
  assert.equal(raw.completeness, 'unverified');
});

test('context unsupported providers remain pending and getters are never invoked', async () => {
  const vm = await referenceBoundaryMachineV2();
  const deployed = await boundaryDeploy(vm, '00');
  const call = await vm.call({to:deployed, data:new Uint8Array()});
  const actual = call.execution.value.result.execResult, env = actual.runState.env;
  env.futureProvider = {opaque:'unbound'};
  const raw = captureReferenceResultComponentsV2(actual);
  assert.ok(rawValue(rawValue(raw, 'runState'), 'env').pendingFields.includes('futureProvider'));
  let reads = 0;
  Object.defineProperty(env, 'caller', {get() { reads++; return address(0n); }, configurable:true});
  assert.throws(() => captureReferenceResultComponentsV2(actual), /accessor in raw record/);
  assert.equal(reads, 0);
});


test('actual internal refund and reverted logs are not replaced by merged output fields', async () => {
  const vm = await referenceBoundaryMachineV2();
  const deployed = await boundaryDeploy(vm, '36600a576001600055005b600060005500');
  await vm.call({to:deployed, data:new Uint8Array()}); // persist slot0=1
  const clear = await vm.call({to:deployed, data:Uint8Array.of(0)});
  assert.deepEqual(clear.boundaries.errors, []);
  const raw = clear.boundaries.frames[0].resultComponents, core = rawValue(raw, 'runState');
  const internal = rawValue(core, 'interpreter');
  assert.equal(rawValue(raw, 'gasRefund'), '4800');
  assert.equal(rawValue(core, 'gasRefund'), '0');
  assert.equal(rawValue(internal.runState, 'gasRefund'), '4800');
  assert.equal(rawValue(internal.environment, 'gasRefund'), '0');
  assert.deepEqual(internal.links, {self:true, environment:true, stateManager:true});
  assert.ok(internal.runState.pendingFields.includes('interpreter')); // cycle not traversed
  const failedLogger = await boundaryDeploy(vm, '60aa600053600260016000a160016000fd');
  const failure = await vm.call({to:failedLogger, data:new Uint8Array()});
  assert.deepEqual(failure.boundaries.errors, []);
  const failed = failure.boundaries.frames[0].resultComponents;
  const failedCore = rawValue(failed, 'runState'), failedInternal = rawValue(failedCore, 'interpreter');
  assert.deepEqual(rawValue(failed, 'logs'), []);
  assert.deepEqual(rawValue(failedCore, 'logs'), []);
  assert.deepEqual(rawValue(failedInternal.result, 'logs'),
    [[failedLogger.toString(), ['0x' + '00'.repeat(31) + '02'], '0xaa']]);
  assert.equal(rawValue(failed, 'returnValue'), '0xaa');
  const saved = canonicalWireV2(failed);
  failure.execution.value.result.execResult.runState.interpreter._result.logs[0][2][0] = 0;
  assert.equal(canonicalWireV2(failed), saved);
});


import {observeReferenceSequenceV2, tallySequenceV2, replayIdentityV2, sealReplayV2,
  checkReplayV2, ReplayIdentityError, sequenceSchemaV2, replaySchemaV2} from './state-observation.mjs';
const hex = bytes => '0x' + Buffer.from(bytes).toString('hex');
// Empty calldata adds `step` to slot0; nonempty calldata writes 99 then reverts with aa.
const counter = step => '36600e5760005460' + step + '01600055005b606360005560aa60005360016000fd';
const counterCalls = step => [
  {identity:'deploy', to:null, data:hex(creationCode(counter(step)))},
  {identity:'bump-1', to:{deployed:'0'}, data:'0x'},
  {identity:'bump-2', to:{deployed:'0'}, data:'0x'},
  {identity:'revert', to:{deployed:'0'}, data:'0x00'},
  {identity:'bump-3', to:{deployed:'0'}, data:'0x'}];
const slot0 = (step, deployed) => cellAt(step.boundaries.after.world, deployed, '0x' + '0'.repeat(64));

test('sequence schemas are versioned separately from the wire profile', () => {
  assert.equal(sequenceSchemaV2, 'df2-observation-sequence/2.2.0');
  assert.equal(replaySchemaV2, 'df2-observation-replay/2.2.0');
});

test('successive real calls on one deployment retain updates, rollback and complete failure payload', async () => {
  const seq = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(), counterCalls('01'));
  assert.equal(seq.complete, true);
  assert.deepEqual(seq.remaining, []);
  assert.deepEqual(seq.reached.map(s => s.status), ['succeeded','succeeded','succeeded','failed','succeeded']);
  const deployed = seq.reached[0].created;
  assert.ok(deployed);
  assert.deepEqual(seq.reached.slice(1).map(s => s.created), [null, null, null, null]);
  assert.deepEqual(seq.reached.slice(1).map(s => slot0(s, deployed)), ['0x01','0x02','0x02','0x03']);
  assert.equal(seq.reached[3].exception, 'revert');
  assert.equal(seq.reached[3].returnData, '0xaa');
  // The reverted write of 99 is absent from the failed frame's committed world.
  assert.deepEqual(seq.reached[3].boundaries.frames[0].committed.world.storage,
    seq.reached[3].boundaries.frames[0].entered.world.storage);
  assert.deepEqual(tallySequenceV2(seq), {succeeded:4, failed:1, invalid:0, exhausted:0,
    interrupted:0, incomplete:0, unexecuted:0});
});

test('state-only differences survive identical statuses and return bytes', async () => {
  const one = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(), counterCalls('01'));
  const two = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(), counterCalls('02'));
  const projection = seq => seq.reached.slice(1).map(s => [s.status, s.exception, s.returnData]);
  assert.deepEqual(projection(one), projection(two));
  assert.equal(slot0(one.reached[4], one.reached[0].created), '0x03');
  assert.equal(slot0(two.reached[4], two.reached[0].created), '0x06');
  assert.notEqual(wireDigestV2(one.reached[4]), wireDigestV2(two.reached[4]));
});

test('non-revert EVM failure is an outcome; host exhaustion stops and retains the unexecuted suffix', async () => {
  const failing = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(), [
    {identity:'deploy', to:null, data:hex(creationCode('fe'))},
    {identity:'invalid-op', to:{deployed:'0'}, data:'0x'},
    {identity:'after', to:{deployed:'0'}, data:'0x'}]);
  assert.deepEqual(failing.reached.map(s => s.status), ['succeeded','failed','failed']);
  assert.equal(failing.reached[1].exception, 'invalid opcode');
  const vm = await referenceBoundaryMachineV2(20);
  const looping = await observeReferenceSequenceV2(vm, [
    {identity:'deploy', to:null, data:hex(creationCode('5b600056'))},
    {identity:'loop', to:{deployed:'0'}, data:'0x'},
    {identity:'never-1', to:{deployed:'0'}, data:'0x'},
    {identity:'never-2', to:null, data:'0x'}]);
  assert.deepEqual(looping.reached.map(s => s.status), ['succeeded','exhausted']);
  assert.match(looping.reached[1].error, /budget exhausted/);
  assert.deepEqual(looping.reached[1].boundaries.unfinishedFrames, ['0']);
  assert.deepEqual(looping.remaining, ['never-1','never-2']);
  assert.equal(looping.complete, false);
  assert.deepEqual(tallySequenceV2(looping), {succeeded:1, failed:0, invalid:0, exhausted:1,
    interrupted:0, incomplete:0, unexecuted:2});
  const invalid = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(), [
    {identity:'missing', to:{deployed:'0'}, data:'0x'}, {identity:'later', to:null, data:'0x'}]);
  assert.deepEqual(invalid.reached.map(s => s.status), ['invalid']);
  assert.deepEqual(invalid.remaining, ['later']);
  // A reverted creation still reports an address; it is not a deployment.
  const undeployed = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(), [
    {identity:'deploy', to:null, data:'0x60006000fd'}, {identity:'call', to:{deployed:'0'}, data:'0x'}]);
  assert.deepEqual(undeployed.reached.map(s => [s.status, s.created ?? null]), [['failed', null], ['invalid', null]]);
});

test('a refused call keeps the reached prefix and the unexecuted suffix', async () => {
  const vm = await referenceBoundaryMachineV2();
  const real = vm.call;
  let n = 0;
  vm.call = options => n++ === 1 ? Promise.reject(Error('continuation unavailable')) : real(options);
  const seq = await observeReferenceSequenceV2(vm, [{identity:'a', to:null, data:'0x'},
    {identity:'b', to:null, data:'0x'}, {identity:'c', to:null, data:'0x'}]);
  assert.deepEqual(seq.reached.map(s => s.status), ['succeeded', 'interrupted']);
  assert.match(seq.reached[1].error, /continuation unavailable/);
  assert.deepEqual(seq.remaining, ['c']);
  assert.equal(tallySequenceV2(seq).interrupted, 1);
});

test('capture errors make a sequence incomplete without changing the actual outcome', async () => {
  const vm = await referenceBoundaryMachineV2();
  vm.evm.stateManager.extraUnauditedField = true;
  const seq = await observeReferenceSequenceV2(vm, [{identity:'empty', to:'0x' + '0'.repeat(37) + '777', data:'0x'}]);
  assert.equal(seq.reached[0].status, 'succeeded');
  assert.equal(seq.reached[0].observation, 'incomplete');
  assert.equal(seq.complete, false);
  assert.equal(tallySequenceV2(seq).incomplete, 1);
});

test('call descriptions are exact wire data', async () => {
  const vm = await referenceBoundaryMachineV2();
  for (const [bad, reason] of [[[{identity:'x', to:null, data:'0xAB'}], /lowercase hex/],
    [[{identity:'x', to:null, data:'0x', gas:'1'}], /unknown call field/],
    [[{identity:'', to:null, data:'0x'}], /nonempty string/],
    [[{identity:'x', to:null, data:'0x', value:'01'}], /decimal/],
    [[{identity:'x', to:'0xAB' + '0'.repeat(38), data:'0x'}], /lowercase address/],
    [[{identity:'x', to:{deployed:'00'}, data:'0x'}], /\{deployed\}/],
    [[{identity:'x', to:null, data:'0x'}, {identity:'x', to:null, data:'0x'}], /duplicate call identity/],
    [[{identity:'x', data:1}], /typed string encoding|only null/]])
    await assert.rejects(observeReferenceSequenceV2(vm, bad), reason);
  await assert.rejects(observeReferenceSequenceV2(await machine(), []), /boundary machine/);
});

test('replay re-executes deterministically and rejects every changed identity component', async () => {
  const calls = counterCalls('01');
  const components = {fixture:{name:'counter'}, source:{runtime:counter('01')}, calls,
    compiler:{bytecode:'hand-assembled'}, observation:{schema:schemaV2, sequence:sequenceSchemaV2,
      policy:comparisonPolicyV2, machine:{stepLimit:'5000000', captureCreations:false, captureCalls:false}}};
  const first = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(), calls);
  const saved = parseCanonicalWireV2(canonicalWireV2(sealReplayV2(components, first)));
  const again = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(), calls);
  assert.equal(checkReplayV2(saved, components, again), 'replayed');
  for (const key of Object.keys(components)) {
    const changed = {...components, [key]:{changed:key}};
    assert.throws(() => checkReplayV2(saved, changed, again),
      e => e instanceof ReplayIdentityError && e.changed.length === 1 && e.changed[0] === key);
  }
  // Calls and machine configuration are bound to what actually executed.
  const other = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(), counterCalls('02'));
  assert.throws(() => checkReplayV2(saved, components, other), e => e.changed?.join() === 'calls');
  assert.throws(() => sealReplayV2(components, other), e => e.changed?.join() === 'calls');
  const budget = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(1000), calls);
  assert.throws(() => checkReplayV2(saved, components, budget), e => e.changed?.join() === 'observation');
  // Same identity, different result (hidden pre-state): nondeterministic, not a mismatch.
  const perturbed = await referenceBoundaryMachineV2();
  await perturbed.evm.stateManager.putAccount(address(5n), new Account(0n, 1n));
  assert.equal(checkReplayV2(saved, components, await observeReferenceSequenceV2(perturbed, calls)),
    'nondeterministic');
  assert.throws(() => replayIdentityV2({...components, extra:'1'}), /exactly/);
  const {fixture, ...missing} = components;
  assert.throws(() => replayIdentityV2(missing), /exactly/);
  assert.throws(() => checkReplayV2({...saved, schema:'df2-observation-replay/2.1.0'}, components, again), /schema/);
  // Call order is identity: a permuted sequence is a different replay.
  assert.notEqual(replayIdentityV2(components).calls,
    replayIdentityV2({...components, calls:[...calls].reverse()}).calls);
});


import {referenceProfileV2, generatedManifestV2, contextBatchCommandV2, checkContextV2} from './state-observation.mjs';
import {mkdtempSync as tempDir, writeFileSync as writeFile, rmSync as removeTree, readFileSync as readFile, copyFileSync}
  from 'node:fs';
import {tmpdir} from 'node:os';
import {join, resolve as resolvePath} from 'node:path';
import {execFileSync} from 'node:child_process';

test('context profile is bound on the observation identity and on every Lean row', () => {
  assert.equal(referenceProfileV2, 'df2-context/reference-1');
  const m = 'ab'.repeat(32);
  const components = {fixture:{manifestSha256:m}, observation:{context:referenceProfileV2}};
  const row = {context:referenceProfileV2, manifestSha256:m};
  assert.equal(checkContextV2(components, [row, row]), referenceProfileV2);
  for (const [c, rows] of [[{...components, observation:{}}, [row]],
    [{...components, observation:{context:'df2-context/reference-2'}}, [row]],
    [components, [row, {manifestSha256:m}]], [components, [{...row, context:'df2-context/solc-ef-1'}]]])
    assert.throws(() => checkContextV2(c, rows), e => e instanceof ReplayIdentityError && e.changed[0] === 'observation');
  // The manifest the rows report must be the one bound in the fixture identity.
  for (const [c, rows] of [[{observation:components.observation}, [row]], [components, [{...row, manifestSha256:'cd'.repeat(32)}]],
    [{...components, fixture:{manifestSha256:'AB'.repeat(32)}}, [row]]])
    assert.throws(() => checkContextV2(c, rows), e => e instanceof ReplayIdentityError && e.changed[0] === 'fixture');
  assert.throws(() => checkContextV2(components, []), /needs Lean rows/);
});

test('manifest digests are the exact file SHA-256 and the command quotes paths', () => {
  const dir = tempDir(join(tmpdir(), 'ctx-'));
  try {
    const a = join(dir, 'a.json'), b = join(dir, 'b.json');
    writeFile(a, '{"x":1}'); writeFile(b, '{"x":2}');
    assert.deepEqual(generatedManifestV2([a, b]).map(r => r.sha256),
      [a, b].map(f => createHash('sha256').update(readFile(f)).digest('hex')));
    assert.throws(() => generatedManifestV2([]), /generated fixtures/);
    for (const bad of ['a\bb', 'a\fb', 'a\nb', 'a\u0000', '\ud800', ''])
      assert.throws(() => contextBatchCommandV2(bad, 'i', 'o'), /batch path/);
    assert.equal(contextBatchCommandV2('m "q".json', 'i', 'o'),
      'import Solidity.Tools.Upstream\n#upstream_batch_context "df2-context/reference-1" "m \\"q\\".json" "i" to "o"\n');
    assert.equal(contextBatchCommandV2('m', 'i', 'o', {observe:true}),
      'import Solidity.Tools.Upstream\nimport Solidity.Tools.DifferentialObservationV2.StateWire\n' +
      '#upstream_batch_context "df2-context/reference-1" "m" "i" observing ' +
      'Solidity.Tools.DifferentialObservationV2.Codec.StateWire.boundarySnap to "o"\n');
    assert.equal(contextBatchCommandV2('m', 'i', 'o', {}), contextBatchCommandV2('m', 'i', 'o'));
    assert.throws(() => contextBatchCommandV2('m', 'i', 'o', {observe:'yes'}), /observe flag/);
  } finally { removeTree(dir, {recursive:true, force:true}); }
});

// Opt in with the pinned compiler (DF2_SOLC=path/to/soljson) after building
// Solidity.Tools.Upstream: real importer + typed interpreter + reference EVM.
test('real profile batch: Lean sender agrees with the reference EVM; admission is checked',
  {skip: !process.env.DF2_SOLC, timeout: 600000}, async () => {
    const {compiler} = await import('../evm-reference/generated.mjs');
    const {prepareFuzz, referenceFuzz, leanFuzzObservation, compareFuzz} = await import('./run.mjs');
    const compile = compiler(process.env.DF2_SOLC);
    const program = 'pragma solidity 0.8.38; contract Generated { function run() external view returns (uint256) ' +
      '{ return uint256(uint160(msg.sender)); } }';
    const prepared = prepareFuzz({program, function:'run()', args:[]}, compile);
    assert.equal(prepared.status, 'ready');
    const reference = await referenceFuzz(prepared);
    assert.equal(reference.returnData, '0x' + '0'.repeat(24) + '12'.repeat(20));
    const root = resolvePath(import.meta.dirname, '../..');
    const dir = tempDir(join(tmpdir(), 'ctx-real-'));
    try {
      const generated = join(dir, 'generated.json'), unlisted = join(dir, 'unlisted.json');
      writeFile(generated, JSON.stringify(prepared.fixture));
      writeFile(unlisted, JSON.stringify(prepared.fixture) + ' ');
      const upstream = join(root, 'tests/upstream/ErrorCaptureLocations.legacy.ast.json');
      const manifest = join(dir, 'manifest.json');
      // The upstream fixture is listed too: the path rule alone must refuse it.
      writeFile(manifest, JSON.stringify(generatedManifestV2([generated, upstream])));
      const vectors = [{signature:'run()', args:[], failure:false, expected:['0'], revertBytes:[]}];
      const job = (path, fixture, extra = {}) => ({path, fixture, contract:'Generated', pipeline:'legacy', vectors, ...extra});
      const jobs = [job('0', generated), job('1', unlisted), job('2', upstream),
        job('3', generated, {hostContext:{kind:'direct-self-try', selfAddress:'1'}}), {path:'4', vectors},
        job('5', join(dir, 'missing.json'))];
      const input = join(dir, 'jobs.json'), output = join(dir, 'ctx.json'), legacyOut = join(dir, 'legacy.json');
      writeFile(input, JSON.stringify(jobs));
      const run = (name, text) => {
        const file = join(dir, name); writeFile(file, text);
        execFileSync('lake', ['env', 'lean', '--tstack=131072', '-j1', file],
          {cwd:root, env:{...process.env, LEAN_NUM_THREADS:'1'}, encoding:'utf8', timeout:300000});
      };
      run('Ctx.lean', contextBatchCommandV2(manifest, input, output));
      const rows = JSON.parse(readFile(output, 'utf8'));
      assert.deepEqual(rows.map(r => [r.path, r.status, r.context]), [['0', 'broken', referenceProfileV2],
        ['1', 'blocked', referenceProfileV2], ['2', 'blocked', referenceProfileV2],
        ['3', 'blocked', referenceProfileV2], ['4', 'blocked', referenceProfileV2],
        ['5', 'blocked', referenceProfileV2]]);
      assert.match(rows[5].reason, /unreadable/);
      const manifestSha256 = createHash('sha256').update(readFile(manifest)).digest('hex');
      assert.ok(rows.every(r => r.manifestSha256 === manifestSha256));
      assert.match(rows[1].reason, /generated families/); assert.match(rows[2].reason, /generated families/);
      assert.match(rows[3].reason, /host-context/); assert.match(rows[4].reason, /requires a fixture/);
      const bound = {fixture:{manifestSha256}, observation:{context:referenceProfileV2}};
      assert.equal(checkContextV2(bound, rows), referenceProfileV2);
      assert.equal(compareFuzz(leanFuzzObservation(rows[0]), reference).status, 'agree');
      // The legacy command is unchanged: no context tag, legacy sender, so it disagrees.
      writeFile(input, JSON.stringify([job('0', generated)]));
      run('Legacy.lean', 'import Solidity.Tools.Upstream\n#upstream_batch ' + JSON.stringify(input) +
        ' to ' + JSON.stringify(legacyOut) + '\n');
      const [legacy] = JSON.parse(readFile(legacyOut, 'utf8'));
      assert.equal(Object.hasOwn(legacy, 'context'), false);
      assert.deepEqual(legacy.observed[0].values, ['103164821458651970696730694074090566015747358738']);
      assert.equal(compareFuzz(leanFuzzObservation(legacy), reference).status, 'mismatch');
      assert.throws(() => checkContextV2(bound, [legacy]), ReplayIdentityError);
      // Any other profile string, or a malformed manifest, is an elaboration error.
      assert.throws(() => run('Bad.lean', contextBatchCommandV2(manifest, input, output)
        .replace(referenceProfileV2, 'df2-context/reference-2')));
      writeFile(manifest, JSON.stringify([{sha256:'XYZ'}]));
      assert.throws(() => run('BadManifest.lean', contextBatchCommandV2(manifest, input, output)));
    } finally { removeTree(dir, {recursive:true, force:true}); }
  });

import {layoutCommandV2, leanLayoutV2, solcLayoutV2, checkLayoutV2, layoutMarkerV2} from './state-observation.mjs';

test('layout admission: any difference is invalid, never a mismatch', () => {
  const types = {t_uint8:{label:'uint8', numberOfBytes:'1', encoding:'inplace'},
    t_uint256:{label:'uint256', numberOfBytes:'32', encoding:'inplace'},
    t_string_storage:{label:'string', numberOfBytes:'32', encoding:'bytes'},
    't_struct(S)1_storage':{label:'struct G.S', numberOfBytes:'64', encoding:'inplace',
      members:[{label:'x', slot:'0', offset:0, type:'t_uint8'}, {label:'y', slot:'1', offset:0, type:'t_uint256'}]}};
  const solc = solcLayoutV2({storage:[{label:'a', slot:'0', offset:0, type:'t_uint8'},
    {label:'s', slot:'1', offset:0, type:'t_struct(S)1_storage'}], types});
  const w = (label, slot, offset, bytes, encoding = 'inplace') => ({label, slot, offset, type:{bytes, encoding}});
  const members = [w('x', '0', 0, '1'), w('y', '1', 0, '32')];
  const sRoot = {label:'s', slot:'1', offset:0, type:{bytes:'64', encoding:'inplace', members}};
  const lean = {storage:[w('a', '0', 0, '1'), sRoot], structs:{S:members}};
  assert.deepEqual(checkLayoutV2(solc, lean), {status:'admitted'});
  const bad = (l, where) => {
    const r = checkLayoutV2(solc, l);
    assert.equal(r.status, 'invalid'); assert.equal(r.differences[0].where, where);
  };
  bad({...lean, storage:[{...lean.storage[0], offset:1}, lean.storage[1]]}, 'storage');
  bad({...lean, storage:[w('a', '0', 0, '32'), lean.storage[1]]}, 'storage');
  bad({...lean, storage:[lean.storage[0]]}, 'storage');
  bad({...lean, storage:null}, 'storage');
  bad({...lean, structs:{}}, 'struct S');
  // Members travel in the type tree too: a struct root without them differs.
  bad({...lean, storage:[lean.storage[0], w('s', '1', 0, '64')]}, 'storage');
  bad({...lean, storage:[lean.storage[0], w('s', '1', 0, '64', 'mapping')]}, 'storage');
  // A `string` root takes one slot as a dynamic array does; only its encoding differs.
  const str = solcLayoutV2({storage:[{label:'t', slot:'0', offset:0, type:'t_string_storage'}], types});
  assert.equal(checkLayoutV2(str, {storage:[w('t', '0', 0, '32', 'dynamic_array')], structs:{}}).status, 'invalid');
  bad({...lean, structs:{S:[lean.structs.S[1], lean.structs.S[0]]}}, 'struct S');
  assert.throws(() => solcLayoutV2({storage:[], types:{...types,
    't_struct(S)2_storage':{...types['t_struct(S)1_storage']}}}), /two solc struct types/);
  assert.throws(() => solcLayoutV2({storage:[{label:'q', slot:'0', offset:0, type:'t_missing'}], types}), /solc layout type/);
  assert.deepEqual(leanLayoutV2('noise\n' + layoutMarkerV2 + '{"storage":[]}\n'), {storage:[]});
  assert.throws(() => leanLayoutV2('noise\n'), /exactly one/);
  assert.throws(() => leanLayoutV2('f.lean:3:0: error: x\n' + layoutMarkerV2 + '{}\n'), /reported an error/);
  // A slot total hides an element's width: `E[] es` is 32 bytes on both sides.
  const arr = solcLayoutV2({storage:[{label:'es', slot:'0', offset:0, type:'t_array(E)dyn_storage'}],
    types:{'t_array(E)dyn_storage':{label:'enum E[]', numberOfBytes:'32', encoding:'dynamic_array', base:'t_enum(E)'},
      't_enum(E)':{label:'enum E', numberOfBytes:'1', encoding:'inplace'}}});
  const es = (k) => ({storage:[{label:'es', slot:'0', offset:0, type:{bytes:'32', encoding:'dynamic_array',
    base:{bytes:k, encoding:'inplace'}}}], structs:{}});
  assert.deepEqual(checkLayoutV2(arr, es('1')), {status:'admitted'});
  assert.equal(checkLayoutV2(arr, es('32')).status, 'invalid');
  // A file-level struct is labelled `struct S`, a contract one `struct G.S`.
  const fileLevel = {...types['t_struct(S)1_storage'], label:'struct S'};
  assert.deepEqual(Object.keys(solcLayoutV2({storage:[], types:{...types, 't_struct(S)1_storage':fileLevel}}).structs), ['S']);
  assert.throws(() => layoutCommandV2('x.json', 'Bad Name'), /contract name/);
  assert.throws(() => layoutCommandV2('a\nb', 'G'), /fixture path/);
});

// Opt in with DF2_SOLC after building Solidity.Tools.Upstream and DifferentialObservationV2.ReadCorrespondence.
test('real layout: Lean derivation agrees with solc storageLayout; an imported enum is unadmitted',
  {skip: !process.env.DF2_SOLC, timeout: 600000}, async () => {
    const {compiler} = await import('../evm-reference/generated.mjs');
    const {prepareFuzz} = await import('./run.mjs');
    const compile = compiler(process.env.DF2_SOLC);
    const root = resolvePath(import.meta.dirname, '../..');
    const dir = tempDir(join(tmpdir(), 'layout-real-'));
    const body = (decl) => 'pragma solidity 0.8.38; contract Generated { ' + decl +
      ' function run() external view returns (uint256) { return 0; } }';
    const packed = 'struct S { uint8 x; uint256 y; bool z; } struct T { int16 p; S q; address r; }' +
      ' uint8 a; uint16 b; bool c; address d; uint256 e; int8 g; S s; T t; mapping(uint8 => uint16) m;' +
      ' uint8[] xs; uint8[3] fx; uint16[17] wide; S[2] ss; int16 last; bool[40] flags;';
    try {
      const layoutOf = (decl, tag) => {
        const sources = {'generated.sol':{content:body(decl)}, 'Empty.sol':{content:'pragma solidity 0.8.38;'}};
        const prepared = prepareFuzz({program:body(decl), function:'run()', args:[]}, compile);
        assert.equal(prepared.status, 'ready');
        const out = compile({language:'Solidity', sources, settings:{evmVersion:'osaka',
          outputSelection:{'*':{'*':['storageLayout']}}}});
        const solc = solcLayoutV2(out.contracts['generated.sol'].Generated.storageLayout);
        const fixture = join(dir, tag + '.json'), file = join(dir, tag + '.lean');
        writeFile(fixture, JSON.stringify(prepared.fixture));
        writeFile(file, layoutCommandV2(fixture, 'Generated'));
        const stdout = execFileSync('lake', ['env', 'lean', '--tstack=131072', '-j1', file],
          {cwd:root, env:{...process.env, LEAN_NUM_THREADS:'1'}, encoding:'utf8', timeout:300000});
        return checkLayoutV2(solc, leanLayoutV2(stdout));
      };
      assert.deepEqual(layoutOf(packed, 'packed'), {status:'admitted'});
      const withEnum = layoutOf('enum E {X, Y} uint8 a; E f; int8 g;', 'enum');
      assert.equal(withEnum.status, 'invalid');
      assert.equal(withEnum.differences[0].solc.label, 'f');
      // The slot total of an enum array agrees; its element width does not.
      const enumArray = layoutOf('enum E {X, Y} uint8 a; E[] es;', 'enumArray');
      assert.equal(enumArray.status, 'invalid');
      assert.equal(enumArray.differences[0].solc.label, 'es');
    } finally { removeTree(dir, {recursive:true, force:true}); }
  });

import {parseBoundaryV2} from './state-observation.mjs';

test('boundary wire: the Lean control bytes parse; non-canonical wires are refused', () => {
  // The exact wire of `BoundaryWireControls.sample` (#guard in the Lean examples).
  const text = '{"fields":[[{"fields":[{"fields":["7"],"tag":"uint"}],"tag":"prim"},' +
    '{"fields":[[{"fields":[{"fields":["3"],"tag":"uint"},{"fields":[{"fields":[true],' +
    '"tag":"bool"}],"tag":"prim"}],"tag":"entry"}],{"fields":[{"fields":[false],' +
    '"tag":"bool"}],"tag":"prim"}],"tag":"map"}],[{"fields":["18","-2"],"tag":"net"}],' +
    '"0",{"fields":["18","0","0","0",[{"fields":[{"fields":["1","f()",[]],"tag":"key"},' +
    '{"fields":["0xab"],"tag":"error"}],"tag":"external"}]],"tag":"tx"}],"tag":"boundary"}';
  const b = parseBoundaryV2(JSON.parse(text));
  assert.deepEqual(b.storage[0], {prim:{uint:7n}});
  assert.deepEqual(b.storage[1].map.entries, [{key:{uint:3n}, value:{prim:{bool:true}}}]);
  assert.deepEqual(b.net, [{address:18n, amount:-2n}]);
  assert.equal(b.tx.msgSender, 18n);
  assert.deepEqual(b.tx.ext[0].result, {error:'0xab'});
  // The exact wire of `BoundaryWireControls.rich` (#guard in the Lean examples).
  const rich = '{"fields":[[{"fields":[[{"fields":[{"fields":["-1"],"tag":"int"}],"tag":"prim"}]],"tag":' +
    '"struct"},{"fields":[[{"fields":[{"fields":["0"],"tag":"uint"}],"tag":"prim"},{"fields":' +
    '[{"fields":["2"],"tag":"uint"}],"tag":"prim"}]],"tag":"fixed"},{"fields":["1",[{"fields"' +
    ':[{"fields":[true],"tag":"bool"}],"tag":"prim"}],[{"fields":[{"fields":[true],"tag":"boo' +
    'l"}],"tag":"prim"}]],"tag":"array"},{"fields":[[{"fields":[{"fields":["-3"],"tag":"int"}' +
    ',{"fields":[[]],"tag":"struct"}],"tag":"entry"}],{"fields":[[]],"tag":"struct"}],"tag":"' +
    'map"}],[],"5",{"fields":["1","2","0","3",[{"fields":[{"fields":["4","g(uint8)",[{"fields' +
    '":["9"],"tag":"uint"}]],"tag":"key"},{"fields":[["1","2"]],"tag":"ok"}],"tag":"external"' +
    '},{"fields":[{"fields":["4","h()",[]],"tag":"key"},{"fields":["17"],"tag":"panic"}],"tag' +
    '":"external"},{"fields":[{"fields":["4","\\"q\\"",[]],"tag":"key"},{"fields":["0x"],"tag":' +
    '"other"}],"tag":"external"}]],"tag":"tx"}],"tag":"boundary"}';
  const r = parseBoundaryV2(JSON.parse(rich));
  assert.deepEqual(r.storage[0], {struct:[{prim:{int:-1n}}]});
  assert.deepEqual(r.storage[2].array, {length:1n, live:[{prim:{bool:true}}], shadow:[{prim:{bool:true}}]});
  assert.deepEqual(r.storage[3].map.entries[0].key, {int:-3n});
  assert.deepEqual(r.tx.ext.map(e => e.result), [{ok:[1n, 2n]}, {panic:17n}, {other:'0x'}]);
  assert.equal(r.tx.ext[2].key.fn, '"q"');
  for (const bad of [rich.replace('["1",[{', '["2",[{'), rich.replace('"-3"', '"' + (1n << 255n) + '"'),
    rich.replace('"fields":["0"],"tag":"uint"', '"fields":["-1"],"tag":"uint"'), rich.replace('"5"', '"-5"')])
    assert.throws(() => parseBoundaryV2(JSON.parse(bad)), /boundary wire/);
  const negative = {fields:[[{fields:['-1', [], []], tag:'array'}], [], '0',
    {fields:['0', '0', '0', '0', []], tag:'tx'}], tag:'boundary'};
  assert.throws(() => parseBoundaryV2(negative), /natural/);
  for (const bad of [text.replace('"7"', '"07"'), text.replace('"-2"', '"-0"'), text.replace('"0xab"', '"0xAB"'),
    text.replace('"tag":"map"', '"tag":"mapping"'), text.replace('{"fields":["18","-2"],"tag":"net"}',
      '{"fields":["18","-2"],"tag":"net","x":1}'), text.replace('["18","-2"]', '["18"]'), text.replace('[true]', '["true"]')])
    assert.throws(() => parseBoundaryV2(JSON.parse(bad)), /boundary wire/);
});

import {checkStateRelationV2, checkSubsetV2} from './state-observation.mjs';

// Opt in with DF2_SOLC: the relation against the real reference EVM, with the Lean
// boundary written by hand (no runner produces it yet) and the solc layout standing
// in for the admitted Lean layout (checkLayoutV2 requires them equal).
test('real relation: R1-R6 agree on a reached state; perturbations are caught',
  {skip: !process.env.DF2_SOLC, timeout: 600000}, async () => {
    const {compiler} = await import('../evm-reference/generated.mjs');
    const compile = compiler(process.env.DF2_SOLC);
    const source = 'pragma solidity 0.8.38; contract G { uint8 a; int16 b; mapping(uint256 => uint8) m;' +
      ' uint8[] xs; struct S { uint8 p; bool q; } S s; int8 c;' +
      ' function set() external { a = 7; b = -2; m[5] = 9; xs.push(3); xs.push(4); s.p = 1; s.q = true; c = -1; } }';
    const out = compile({language:'Solidity', sources:{'g.sol':{content:source}}, settings:{evmVersion:'osaka',
      outputSelection:{'*':{'*':['storageLayout', 'evm.bytecode.object', 'evm.deployedBytecode.object',
        'evm.deployedBytecode.immutableReferences', 'evm.methodIdentifiers']}}}});
    const g = out.contracts['g.sol'].G;
    const layout = solcLayoutV2(g.storageLayout).storage;
    assert.deepEqual(checkSubsetV2(g.storageLayout), {status:'admitted'});
    const seq = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(), [
      {identity:'deploy', to:null, data:'0x' + g.evm.bytecode.object},
      {identity:'set', to:{deployed:'0'}, data:'0x' + g.evm.methodIdentifiers['set()']}]);
    assert.deepEqual(seq.reached.map(s => s.status), ['succeeded', 'succeeded']);
    const before = seq.reached[0].boundaries.before.world, after = seq.reached[1].boundaries.after;
    const sender = '0x' + '12'.repeat(20);
    const context = {target:seq.reached[0].created, sender,
      senderBefore:BigInt(before.accounts.find(a => a.address === sender)?.account?.balance ?? '0'),
      accountsBefore:before.accounts.filter(a => a.account !== null).map(a => a.address),
      deployed:{object:g.evm.deployedBytecode.object, immutableReferences:g.evm.deployedBytecode.immutableReferences},
      timestamp:0n};
    const u = v => ({prim:{uint:v}}), i = v => ({prim:{int:v}});
    const storage = [u(7n), i(-2n), {map:{entries:[{key:{uint:5n}, value:u(9n)}], dflt:u(0n)}},
      {array:{length:2n, live:[u(3n), u(4n)], shadow:[]}}, {struct:[u(1n), {prim:{bool:true}}]}, i(-1n)];
    const boundary = {storage, net:[], selfBalance:0n,
      tx:{msgSender:BigInt(sender), selfAddress:0n, msgValue:0n, timestamp:0n, ext:[]}};
    const check = (b, ctx = context) => checkStateRelationV2(layout, b, after.world, after.transient, ctx);
    const ok = check(boundary);
    assert.deepEqual([ok.status, ok.failures], ['agree', []]);
    assert.equal(ok.credit, 'partial');
    assert.deepEqual(ok.assumptions, ['keccak256 collision/second-preimage resistance']);
    const at = (k, v) => ({...boundary, storage:storage.map((x, j) => j === k ? v : x)});
    const first = r => [r.status, r.failures[0]?.relation];
    assert.deepEqual(first(check(at(0, u(8n)))), ['mismatch', 'R1']);
    assert.deepEqual(first(check(at(0, u(256n)))), ['mismatch', 'R1']);
    assert.deepEqual(first(check(at(5, i(-129n)))), ['mismatch', 'R1']);
    assert.deepEqual(first(check(at(1, i(2n)))), ['mismatch', 'R1']);
    // The entry dropped from Lean leaves its EVM byte unexplained.
    assert.deepEqual(first(check(at(2, {map:{entries:[], dflt:u(0n)}}))), ['mismatch', 'R2']);
    assert.deepEqual(first(check(at(2, {map:{entries:storage[2].map.entries, dflt:u(1n)}}))), ['mismatch', 'R1']);
    // A nonzero shadow element has no EVM image.
    assert.deepEqual(first(check(at(3, {array:{length:2n, live:[u(3n), u(4n)], shadow:[u(5n)]}}))), ['mismatch', 'R1']);
    assert.deepEqual(first(check(at(3, {array:{length:1n, live:[u(3n)], shadow:[]}}))), ['mismatch', 'R1']);
    assert.deepEqual(first(check(at(4, {struct:[u(1n), {prim:{bool:false}}]}))), ['mismatch', 'R1']);
    assert.deepEqual(first(check({...boundary, storage:storage.slice(1)})), ['invalid', 'L']);
    assert.deepEqual(first(check(at(0, {struct:[]}))), ['invalid', 'L']);
    assert.deepEqual(first(check({...boundary, selfBalance:1n})), ['mismatch', 'R3']);
    assert.deepEqual(first(check({...boundary, tx:{...boundary.tx, msgSender:103164821458651970696730694074090566015747358738n}})),
      ['mismatch', 'R5']);
    assert.deepEqual(first(check(boundary, {...context, accountsBefore:[]})), ['mismatch', 'R4']);
    assert.deepEqual(first(check(boundary, {...context, deployed:{...context.deployed, object:'00'}})), ['mismatch', 'R4']);
    assert.deepEqual(first(check(boundary, {...context, deployed:{...context.deployed, immutableReferences:{1:[]}}})),
      ['invalid', 'R4']);
    assert.deepEqual(first(check(boundary, {...context, deployed:{...context.deployed, linkReferences:{'l.sol':{}}}})),
      ['invalid', 'R4']);
    assert.deepEqual(first(checkStateRelationV2(layout, boundary, after.world, null, context)), ['invalid', 'R6']);
    assert.deepEqual(first(check({...boundary, net:[{address:5n, amount:1n}, {address:5n, amount:-1n}]})), ['invalid', 'R3']);
    assert.equal(check(at(0, u(8n))).credit, 'none');
    assert.deepEqual(first(checkStateRelationV2(layout, boundary, after.world, {[context.target]:{['0x' + '0'.repeat(64)]:'0x01'}},
      context)), ['mismatch', 'R6']);
  });

test('relation: overlapping obligations are unadmitted; cells and addresses are checked', () => {
  const t = (bytes) => ({bytes, encoding:'inplace'});
  const layout = [{label:'a', slot:'0', offset:0, type:t('1')}, {label:'b', slot:'0', offset:0, type:t('1')}];
  const target = '0x' + 'ab'.repeat(20), sender = '0x' + '12'.repeat(20);
  const boundary = {storage:[{prim:{uint:0n}}, {prim:{uint:0n}}], net:[], selfBalance:0n,
    tx:{msgSender:BigInt(sender), selfAddress:0n, msgValue:0n, timestamp:0n, ext:[]}};
  const world = {accounts:[{address:target, account:{balance:'0'}}], code:[{address:target, bytes:'0x00'}], storage:[]};
  const context = {target, sender, senderBefore:0n, accountsBefore:[], deployed:{object:'00', immutableReferences:{}}, timestamp:0n};
  const r = checkStateRelationV2(layout, boundary, world, {}, context);
  assert.deepEqual([r.status, r.failures[0].relation], ['invalid', 'R7']);
  assert.deepEqual(r.assumptions, []);
  const ok = checkStateRelationV2([layout[0]], {...boundary, storage:[{prim:{uint:0n}}]}, world, {}, context);
  assert.equal(ok.status, 'agree');
  // A transient root (or any extra root) the layout does not list is unadmitted.
  assert.equal(checkStateRelationV2([layout[0]], boundary, world, {}, context).status, 'invalid');
  assert.throws(() => checkStateRelationV2([layout[0]], boundary, {...world,
    storage:[{key:target + '_0x' + '0'.repeat(64), bytes:'0x' + '00'.repeat(33)}]}, {}, context), /longer than a word/);
  assert.throws(() => checkStateRelationV2(layout, boundary, world, {}, {...context, target:'0xAB'}), /relation address/);
  assert.throws(() => checkStateRelationV2(layout, boundary, world, {}, {...context, timestamp:0}), /BigInt/);
  assert.equal(checkStateRelationV2(null, boundary, world, {}, context).status, 'invalid');
  // A bool in a word-wide position is a shape error (unadmitted), not a range mismatch.
  const wide = [{label:'a', slot:'0', offset:0, type:t('32')}];
  const r2 = checkStateRelationV2(wide, {...boundary, storage:[{prim:{bool:false}}]}, world, {}, context);
  assert.deepEqual([r2.status, r2.failures[0].relation], ['invalid', 'L']);
  // A static array of the wrong length is unadmitted even when its slots agree.
  const fixed = [{label:'f', slot:'0', offset:0, type:{bytes:'32', encoding:'inplace', base:t('1'), length:'3'}}];
  const two = {...boundary, storage:[{fixed:[{prim:{uint:0n}}, {prim:{uint:0n}}]}]};
  assert.equal(checkStateRelationV2(fixed, two, world, {}, context).status, 'invalid');
  assert.equal(checkStateRelationV2(fixed, {...two, storage:[{fixed:[...two.storage[0].fixed, {prim:{uint:0n}}]}]},
    world, {}, context).status, 'agree');
});

test('subset (§1a) by solc type names', () => {
  const layout = (labels) => ({storage:[], types:Object.fromEntries(labels.map((label, i) => [String(i), {label}]))});
  assert.deepEqual(checkSubsetV2(layout(['bool', 'uint8', 'int256', 'address', 'enum G.E', 'struct G.S',
    'mapping(uint256 => uint8)', 'uint8[]', 'struct G.S[2]'])), {status:'admitted'});
  for (const bad of ['bytes4', 'bytes', 'string', 'contract G', 'MyType', 'function () external', 'uint7', 'uint264'])
    assert.equal(checkSubsetV2(layout(['bool', bad])).status, 'invalid', bad);
});

import {stepVectorsV2, compareStateSequenceV2, boundaryObserverV2} from './state-observation.mjs';

test('§3 vectors and sequence verdicts without an EVM', () => {
  const call = (status, returnData, extra = {}) => ({identity:'c', status, returnData, observation:'captured', ...extra});
  const seq = {calls:[{}, {}, {}, {}], remaining:[], reached:[call('succeeded', '0x', {created:'0x' + '11'.repeat(20)}),
    call('succeeded', '0x' + '0'.repeat(63) + 'f'), call('failed', '0x08c379a0'), {identity:'x', status:'interrupted'}]};
  assert.deepEqual(stepVectorsV2(seq, ['a()', 'b()', 'c()']), [
    {signature:'a()', args:[], failure:false, expected:['15'], revertBytes:[]},
    {signature:'b()', args:[], failure:true, expected:[], revertBytes:[8, 195, 121, 160]},
    {signature:'c()', args:[], failure:false, expected:[], revertBytes:[]}]);
  assert.throws(() => stepVectorsV2(seq, ['a()']), /one signature per call/);
  assert.throws(() => stepVectorsV2({...seq, reached:[seq.reached[0], call('succeeded', '0x01')]}, ['a()', 'b()', 'c()']),
    /static returns only/);
  assert.throws(() => stepVectorsV2({...seq, reached:[seq.reached[0], call('failed', '0x0')]}, ['a()', 'b()', 'c()']),
    /return data/);
  assert.throws(() => stepVectorsV2({...seq, calls:[{}]}, []), /one signature per call/);
  const row = {status:'blocked', reason:'deployment exhausted loop fuel/resources', context:referenceProfileV2,
    observer:boundaryObserverV2, observed:[], boundaries:[]};
  const sigs = ['a()', 'b()', 'c()'];
  const verdict = compareStateSequenceV2([], row, seq, {}, sigs);
  assert.deepEqual([verdict.status, verdict.at, verdict.credited, verdict.steps[0].verdict], ['inconclusive', null, 0, 'inconclusive']);
  assert.equal(compareStateSequenceV2([], {...row, context:'other'}, seq, {}, sigs).status, 'invalid');
  const exhausted = {...seq, reached:[{identity:'d', status:'exhausted'}], remaining:['a', 'b', 'c']};
  assert.deepEqual(compareStateSequenceV2([], row, exhausted, {}, sigs).steps, [{index:0, identity:'d', verdict:'inconclusive',
    reason:'reference step exhausted'}]);
});

// Opt in with DF2_SOLC after building Solidity.Tools.Upstream and DifferentialObservationV2.{ReadCorrespondence,StateWire}:
// the Lean interpreter writes its boundaries (observer route) and each one is checked
// against the reference EVM at the same step, through the admitted layout.
test('real end to end: Lean boundaries agree with the reference EVM at every step',
  {skip: !process.env.DF2_SOLC, timeout: 600000}, async () => {
    const {compiler} = await import('../evm-reference/generated.mjs');
    const {prepareFuzz} = await import('./run.mjs');
    const compile = compiler(process.env.DF2_SOLC);
    const program = 'pragma solidity 0.8.38; contract Generated { uint8 a; int16 b; mapping(uint256 => uint8) m;' +
      ' uint8[] xs; function set() external { a = 7; b = -2; m[5] = 9; xs.push(3); xs.push(4); }' +
      ' function pop() external { xs.pop(); a = a + 1; } function run() external view returns (uint256) { return a; }' +
      ' function bad() external { a = 99; m[5] = 1; require(false); } }';
    const prepared = prepareFuzz({program, function:'run()', args:[]}, compile);
    assert.equal(prepared.status, 'ready');
    const sources = {'generated.sol':{content:program}, 'Empty.sol':{content:'pragma solidity 0.8.38;'}};
    const meta = compile({language:'Solidity', sources, settings:{evmVersion:'osaka',
      outputSelection:{'*':{'*':['storageLayout', 'evm.methodIdentifiers', 'evm.deployedBytecode.immutableReferences']}}}})
      .contracts['generated.sol'].Generated;
    assert.deepEqual(checkSubsetV2(meta.storageLayout), {status:'admitted'});
    const root = resolvePath(import.meta.dirname, '../..');
    const dir = tempDir(join(tmpdir(), 'e2e-'));
    try {
      const fixture = join(dir, 'g.json'), manifest = join(dir, 'm.json'), input = join(dir, 'i.json'), output = join(dir, 'o.json');
      writeFile(fixture, JSON.stringify(prepared.fixture));
      writeFile(manifest, JSON.stringify(generatedManifestV2([fixture])));
      // The reference first: deployment, then the calls on the same deployment; its
      // outcomes are the Lean vectors' expectations (§3).
      const ids = meta.evm.methodIdentifiers, signatures = ['set()', 'run()', 'pop()', 'run()', 'bad()'];
      const seq = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(), [
        {identity:'deploy', to:null, data:'0x' + prepared.artifact.bytecode.object},
        ...signatures.map((f, k) => ({identity:'call' + k, to:{deployed:'0'}, data:'0x' + ids[f]}))]);
      assert.deepEqual(seq.reached.map(s => s.status), [...Array(5).fill('succeeded'), 'failed']);
      const vectors = stepVectorsV2(seq, signatures);
      const vector = (signature, expected = []) => ({signature, args:[], failure:false, expected, revertBytes:[]});
      assert.deepEqual(vectors, [vector('set()'), vector('run()', ['7']), vector('pop()'), vector('run()', ['8']),
        {...vector('bad()'), failure:true}]);
      writeFile(input, JSON.stringify([{path:'0', fixture, contract:'Generated', pipeline:'legacy', vectors}]));
      const lean = (name, text) => {
        const file = join(dir, name); writeFile(file, text);
        return execFileSync('lake', ['env', 'lean', '--tstack=131072', '-j1', file],
          {cwd:root, env:{...process.env, LEAN_NUM_THREADS:'1'}, encoding:'utf8', timeout:300000});
      };
      lean('Batch.lean', contextBatchCommandV2(manifest, input, output, {observe:true}));
      const [row] = JSON.parse(readFile(output, 'utf8'));
      assert.equal(row.status, 'working', row.reason);
      assert.equal(row.observer, 'Solidity.Tools.DifferentialObservationV2.Codec.StateWire.boundarySnap');
      assert.equal(row.boundaries.length, 6);
      // The Lean layout of the same fixture, admitted against solc.
      writeFile(join(dir, 'g2.json'), JSON.stringify(prepared.fixture));
      const layout = leanLayoutV2(lean('Layout.lean', layoutCommandV2(join(dir, 'g2.json'), 'Generated')));
      assert.deepEqual(checkLayoutV2(solcLayoutV2(meta.storageLayout), layout), {status:'admitted'});
      const sender = '0x' + '12'.repeat(20), before = seq.reached[0].boundaries.before.world;
      const context = {target:seq.reached[0].created, sender,
        senderBefore:BigInt(before.accounts.find(a => a.address === sender)?.account?.balance ?? '0'),
        accountsBefore:before.accounts.filter(a => a.account !== null).map(a => a.address),
        deployed:{object:prepared.artifact.deployedBytecode.object, immutableReferences:meta.evm.deployedBytecode.immutableReferences},
        timestamp:0n};
      // Every Lean boundary against every EVM step: agreement exactly where the committed
      // states coincide (deploy; set = run; pop = run = the reverted bad), so a shifted
      // pairing or a boundary that kept the reverted writes is caught.
      const verdict = (k, j) => {
        const after = seq.reached[j].boundaries.after;
        return checkStateRelationV2(layout.storage, parseBoundaryV2(row.boundaries[k]), after.world, after.transient, context);
      };
      row.boundaries.forEach((_, k) => assert.deepEqual(verdict(k, k).failures, [], 'step ' + k));
      const classes = [0, 1, 1, 2, 2, 2];
      const matrix = classes.map((_, k) => classes.map((_, j) => verdict(k, j).status));
      assert.deepEqual(matrix, classes.map(c => classes.map(d => c === d ? 'agree' : 'mismatch')));
      // After the pop one element is live and the popped one is a shadow (R1 reads it as zero).
      const popped = parseBoundaryV2(row.boundaries[3]).storage[3].array;
      assert.deepEqual([popped.length, popped.live.length, popped.shadow.length], [1n, 1, 1]);
      // §3 over the whole sequence, and its refusals on altered Lean rows.
      const compare = r => compareStateSequenceV2(layout.storage, r, seq, context, signatures);
      const agreed = compare(row);
      assert.deepEqual([agreed.status, agreed.at, agreed.credited], ['agree', null, 6]);
      const swapped = {...row, boundaries:[row.boundaries[0], row.boundaries[3], ...row.boundaries.slice(2)]};
      assert.deepEqual([compare(swapped).status, compare(swapped).at], ['mismatch', 1]);
      const wrong = {...row, observed:row.observed.map((o, i) => i === 1 ? {...o, values:['8']} : o)};
      const outcome = compare(wrong);
      assert.deepEqual([outcome.status, outcome.at, outcome.steps[2].reason, outcome.credited], ['mismatch', 2, 'outcome', 2]);
      const kept = {...row, boundaries:[...row.boundaries.slice(0, 5), row.boundaries[1]]};
      assert.deepEqual([compare(kept).status, compare(kept).at], ['mismatch', 5]);
      const stopped = {...row, status:'blocked', reason:'execution exhausted loop fuel', observed:row.observed.slice(0, 4),
        boundaries:row.boundaries.slice(0, 5)};
      assert.deepEqual([compare(stopped).status, compare(stopped).at, compare(stopped).credited], ['inconclusive', null, 5]);
      assert.equal(compare({...row, observer:undefined}).status, 'invalid');
      assert.equal(compare({...row, boundaries:[...row.boundaries, row.boundaries[5]]}).status, 'invalid');
      assert.equal(compare({...row, boundaries:row.boundaries.slice(0, 5)}).status, 'invalid');
      assert.equal(compare({...row, observed:row.observed.map((o, i) => i === 1 ? {...o, signature:'pop()'} : o)}).status, 'invalid');
      // A mismatch stands when a later step is invalid.
      const late = compare({...swapped, observed:row.observed.map((o, i) => i === 3 ? {...o, signature:'x()'} : o)});
      assert.deepEqual([late.status, late.at, late.steps[4].verdict], ['mismatch', 1, 'invalid']);
      assert.equal(compare({...row, status:'blocked', reason:'x'}).status, 'invalid');
      // A genuine broken row: Lean's second outcome differs, the replay stops there.
      const broken = {...row, status:'broken', reason:'runtime expectation mismatch: run()',
        observed:[row.observed[0], {...row.observed[1], values:['8']}], boundaries:row.boundaries.slice(0, 2)};
      assert.deepEqual([compare(broken).status, compare(broken).at, compare(broken).credited], ['mismatch', 2, 2]);
      // The last call as a Lean model panic, against an ABI panic (inconclusive) or not (mismatch);
      // and a reference failure other than revert (triage).
      const panicked = {...row, status:'blocked', reason:'generic model panic does not retain the ABI panic code',
        observed:row.observed.slice(0, 4), boundaries:row.boundaries.slice(0, 5)};
      const lastAs = extra => ({...seq, reached:[...seq.reached.slice(0, 5), {...seq.reached[5], ...extra}]});
      const abiPanic = compareStateSequenceV2(layout.storage, panicked,
        lastAs({returnData:'0x4e487b71' + '0'.repeat(63) + '1'}), context, signatures);
      assert.deepEqual([abiPanic.status, abiPanic.at, abiPanic.credited], ['inconclusive', null, 5]);
      assert.deepEqual([compare(panicked).status, compare(panicked).at], ['mismatch', 5]);
      const triage = compareStateSequenceV2(layout.storage, row, lastAs({exception:'out of gas'}), context, signatures);
      assert.deepEqual([triage.status, triage.at, triage.steps[5].reason], ['mismatch', 5, 'triage: reference out of gas']);
      const failedDeploy = {...row, status:'broken', reason:'unexpected default deployment failure', observed:[], boundaries:[]};
      assert.deepEqual([compare(failedDeploy).status, compare(failedDeploy).at], ['mismatch', 0]);
    } finally { removeTree(dir, {recursive:true, force:true}); }
  });

import {layoutBatchCommandV2, leanLayoutsV2} from './state-observation.mjs';
test('layout batch: one import header, indexed markers, read back in order', () => {
  const dir = tempDir(join(tmpdir(), 'lb-'));
  try {
    const f = join(dir, 'f.json'); writeFile(f, '{}');
    const text = layoutBatchCommandV2([{fixture:f, contract:'G'}, {fixture:f, contract:'H'}]);
    assert.equal(text.match(/^import /gm).length, 2);
    assert.deepEqual(text.match(/as DF2Layout[0-9]+\.«[GH]»/g), ['as DF2Layout0.«G»', 'as DF2Layout1.«H»']);
    assert.equal(text.split('\n').slice(2).join('\n'), layoutCommandV2(f, 'G').split('\n').slice(2).join('\n')
      .replaceAll('DF2Layout.', 'DF2Layout0.').replace('"DF2-LAYOUT "', '"DF2-LAYOUT 0 "') +
      layoutCommandV2(f, 'H').split('\n').slice(2).join('\n')
      .replaceAll('DF2Layout.', 'DF2Layout1.').replace('"DF2-LAYOUT "', '"DF2-LAYOUT 1 "'));
    assert.throws(() => layoutBatchCommandV2([]), /layout batch entries/);
    assert.throws(() => layoutBatchCommandV2([{fixture:f, contract:'1x'}]), /layout contract name/);
    const out = Array.from({length:11}, (_, i) => 'DF2-LAYOUT ' + i + ' ' + JSON.stringify({i})).reverse().join('\n');
    assert.deepEqual(leanLayoutsV2(out, 11).map(x => x.i), [...Array(11).keys()]);
    assert.throws(() => leanLayoutsV2(out, 12), /entry 11/);
    assert.throws(() => leanLayoutsV2('x.lean:1:2: error: no\n' + out, 11), /reported an error/);
  } finally { removeTree(dir, {recursive:true, force:true}); }
});

import {parseImmutablesV2, immutableWordV2, fillImmutablesV2} from './state-observation.mjs';
test('R4 immutables: the pinned Lean wire, independent words, and filled code', () => {
  // The exact string the Lean control pins (Examples/DifferentialObservationV2.lean).
  const wire = '[{"fields":["12","uint8","7"],"tag":"immutable"},{"fields":["15","int16","-2"],"tag":"immutable"},' +
    '{"fields":["21","bool","1"],"tag":"immutable"}]';
  const ms = parseImmutablesV2(JSON.parse(wire));
  assert.deepEqual(ms, [{id:12n, type:'uint8', value:7n}, {id:15n, type:'int16', value:-2n}, {id:21n, type:'bool', value:1n}]);
  assert.throws(() => parseImmutablesV2([...JSON.parse(wire), JSON.parse(wire)[0]]), /duplicate id/);
  const w = (type, value) => immutableWordV2(type, value).word;
  assert.equal(w('uint8', 7n), '0'.repeat(63) + '7');
  assert.equal(w('int16', -2n), 'f'.repeat(63) + 'e');
  assert.equal(w('int16', 32767n), '0'.repeat(60) + '7fff');
  assert.equal(w('address payable', 1n), '0'.repeat(63) + '1');
  for (const [type, value] of [['uint8', 256n], ['int16', 32768n], ['int16', -32769n], ['bool', 2n], ['uint8', -1n]])
    assert.deepEqual(immutableWordV2(type, value), {range:true}, type + ' ' + value);
  for (const type of ['bytes32', 'uint7', 'uint', 'string'])
    assert.deepEqual(immutableWordV2(type, 0n), {type:true}, type);
  const object = '60' + '00'.repeat(32) + '60' + '00'.repeat(32) + 'f3';
  const refs = {12:[{start:1, length:32}], 15:[{start:34, length:32}]};
  const two = ms.slice(0, 2);
  assert.equal(fillImmutablesV2(object, refs, two).code,
    '60' + w('uint8', 7n) + '60' + w('int16', -2n) + 'f3');
  assert.match(fillImmutablesV2(object, refs, ms.slice(0, 1)).invalid, /without a Lean value: 15/);
  // An immutable runtime code never reads has no reference: its value is not needed.
  assert.equal(fillImmutablesV2(object, refs, ms).code, fillImmutablesV2(object, refs, two).code);
  assert.match(fillImmutablesV2(object, refs, [...two, two[0]]).invalid, /duplicate/);
  assert.match(fillImmutablesV2(object, refs, [two[0], {...two[1], type:'bytes2'}]).invalid, /outside v1/);
  assert.match(fillImmutablesV2(object, {12:refs[12], 15:[{start:20, length:32}]}, two).invalid, /overlapping/);
  assert.match(fillImmutablesV2(object, refs, null).invalid, /not a list/);
  assert.match(fillImmutablesV2(object, refs, [two[0], {...two[1], value:-40000n}]).mismatch, /immutable 15/);
  assert.match(fillImmutablesV2(object, {12:[{start:66, length:32}], 15:refs[15]}, two).invalid, /malformed/);
});

// Opt in with DF2_SOLC: real solc immutableReferences on a real deployment; R4 agrees
// only with the matching Lean values, and stays invalid without them (unchanged default).
test('real R4: deployed code with immutables filled from hand-supplied values (stand-in for the Lean wire)',
  {skip:!process.env.DF2_SOLC, timeout:300000}, async () => {
    const {compiler} = await import('../evm-reference/generated.mjs');
    const compile = compiler(process.env.DF2_SOLC);
    const program = 'pragma solidity 0.8.38; contract Generated { uint8 immutable k = 7; int16 immutable s = -2;' +
      ' function run() external view returns (uint256) { return k + uint16(s); } }';
    const out = compile({language:'Solidity', sources:{'generated.sol':{content:program}},
      settings:{evmVersion:'osaka', metadata:{appendCBOR:false}, outputSelection:{'*':{'':['ast'],
        '*':['evm.bytecode.object', 'evm.deployedBytecode.object', 'evm.deployedBytecode.immutableReferences']}}}});
    const evm = out.contracts['generated.sol'].Generated.evm;
    const ids = Object.fromEntries(out.sources['generated.sol'].ast.nodes.at(-1).nodes
      .filter(n => n.mutability === 'immutable').map(n => [n.name, BigInt(n.id)]));
    const seq = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(),
      [{identity:'deploy', to:null, data:'0x' + evm.bytecode.object}]);
    const step = seq.reached[0], before = step.boundaries.before.world, sender = '0x' + '12'.repeat(20);
    const context = {target:step.created, sender, timestamp:0n,
      senderBefore:BigInt(before.accounts.find(a => a.address === sender)?.account?.balance ?? '0'),
      accountsBefore:before.accounts.filter(a => a.account !== null).map(a => a.address),
      deployed:{object:evm.deployedBytecode.object, immutableReferences:evm.deployedBytecode.immutableReferences}};
    const boundary = {storage:[], net:[], selfBalance:0n,
      tx:{msgSender:BigInt(sender), selfAddress:0n, msgValue:0n, timestamp:0n, ext:[]}};
    const check = immutables => checkStateRelationV2([], boundary, step.boundaries.after.world,
      step.boundaries.after.transient, immutables === undefined ? context : {...context, immutables});
    // No Lean producer exists yet (H12179 importer step): these values stand in for it.
    const lean = [{id:ids.k, type:'uint8', value:7n}, {id:ids.s, type:'int16', value:-2n}];
    assert.deepEqual([check(lean).status, check(lean).failures], ['agree', []]);
    assert.deepEqual(check(undefined).failures.map(f => [f.relation, f.kind]), [['R4', 'invalid']]);
    assert.equal(check([lean[0], {...lean[1], value:-3n}]).failures[0].reason, 'deployed code with immutables');
    assert.equal(check([lean[0]]).status, 'invalid');
  });
