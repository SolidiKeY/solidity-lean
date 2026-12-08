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
