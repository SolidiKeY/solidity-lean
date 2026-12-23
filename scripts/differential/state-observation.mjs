/** Additive observation v2 capture prerequisites. These do not certify an executor,
 * a complete capture, a valid comparison, or a semantic agreement. */
import {createHash} from 'node:crypto';
import {keccak_256} from '../evm-reference/node_modules/@noble/hashes/sha3.js';
import {readFileSync} from 'node:fs';
import {machine as referenceMachine, HostLimit, STEP_LIMIT} from '../evm-reference/replay.mjs';
import {createAddressFromString as createSequenceAddress, hexToBytes as sequenceBytes}
  from '../evm-reference/node_modules/@ethereumjs/util/dist/esm/index.js';
import {EVM} from '../evm-reference/node_modules/@ethereumjs/evm/dist/esm/evm.js';
import {Address as WrapperAddress} from '../evm-reference/node_modules/@ethereumjs/util/dist/esm/address.js';
import {Address as EvmAddress} from '../evm-reference/node_modules/@ethereumjs/evm/node_modules/@ethereumjs/util/dist/esm/address.js';
import {Address as ManagerAddress} from '../evm-reference/node_modules/@ethereumjs/statemanager/node_modules/@ethereumjs/util/dist/esm/address.js';
import {Interpreter} from '../evm-reference/node_modules/@ethereumjs/evm/dist/esm/interpreter.js';
import {Memory} from '../evm-reference/node_modules/@ethereumjs/evm/dist/esm/memory.js';
import {Stack} from '../evm-reference/node_modules/@ethereumjs/evm/dist/esm/stack.js';
import {EVMError} from '../evm-reference/node_modules/@ethereumjs/evm/dist/esm/errors.js';
import {TransientStorage} from '../evm-reference/node_modules/@ethereumjs/evm/dist/esm/transientStorage.js';
import {SimpleStateManager} from '../evm-reference/node_modules/@ethereumjs/statemanager/dist/esm/simpleStateManager.js';
import {Account} from '../evm-reference/node_modules/@ethereumjs/util/dist/esm/account.js';
import {Account as EvmAccount} from '../evm-reference/node_modules/@ethereumjs/evm/node_modules/@ethereumjs/util/dist/esm/account.js';
import {Account as ManagerAccount} from '../evm-reference/node_modules/@ethereumjs/statemanager/node_modules/@ethereumjs/util/dist/esm/account.js';

export const schemaV2 = 'df2-observation/2.1.0';
export const comparisonPolicyV2 = 'allreads-transaction/2';

function check(ok, message) {
  if (!ok) throw new Error('observation v2 wire: ' + message);
}
function scalarString(value) {
  check(value.isWellFormed(), 'unpaired Unicode surrogate');
  return JSON.stringify(value);
}
// UTF-16's default sort disagrees with Unicode code point order above U+FFFF.
function codePointOrder(a, b) {
  const x = Array.from(a, c => c.codePointAt(0));
  const y = Array.from(b, c => c.codePointAt(0));
  for (let i = 0; i < Math.min(x.length, y.length); i++)
    if (x[i] !== y[i]) return x[i] - y[i];
  return x.length - y.length;
}

/** Compact UTF-8 JSON profile. Integers/bytes must already have their typed
 * decimal/hex string encoding; this layer never guesses or coerces a type. */
export function canonicalWireV2(value) {
  const ancestors = new Set();
  function encode(v) {
    if (v === null) return 'null';
    if (typeof v === 'string') return scalarString(v);
    if (typeof v === 'boolean') return v ? 'true' : 'false';
    check(typeof v === 'object', 'only null, booleans, strings, arrays and records');
    check(!ancestors.has(v), 'cyclic value');
    ancestors.add(v);
    try {
      const descriptors = Object.getOwnPropertyDescriptors(v);
      check(Reflect.ownKeys(v).every(k => typeof k === 'string'), 'symbol key');
      for (const [k, d] of Object.entries(descriptors)) {
        check(Object.hasOwn(d, 'value'), 'accessor property');
        check(d.enumerable || (Array.isArray(v) && k === 'length'), 'hidden property');
        scalarString(k);
      }
      if (Array.isArray(v)) {
        check(Object.keys(descriptors).length === v.length + 1, 'sparse or extended array');
        const parts = [];
        for (let i = 0; i < v.length; i++) {
          check(Object.hasOwn(descriptors, String(i)), 'sparse array');
          parts.push(encode(descriptors[String(i)].value));
        }
        return '[' + parts.join(',') + ']';
      }
      check(Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null,
        'non-record object');
      return '{' + Object.keys(descriptors).sort(codePointOrder)
        .map(k => scalarString(k) + ':' + encode(descriptors[k].value)).join(',') + '}';
    } finally { ancestors.delete(v); }
  }
  return encode(value);
}

/** Unlike JSON.parse alone this rejects duplicate (including escaped) keys
 * before they can be lost. Only canonical profile bytes are accepted. */
export function parseCanonicalWireV2(text) {
  check(typeof text === 'string', 'expected JSON text');
  check(text.isWellFormed(), 'unpaired Unicode surrogate');
  let at = 0;
  function string() {
    const begin = at++;
    while (at < text.length) {
      const c = text[at++];
      if (c === '\\') { at++; continue; }
      if (c === '"') {
        const result = JSON.parse(text.slice(begin, at));
        scalarString(result);
        return result;
      }
    }
    throw new Error('observation v2 wire: unterminated string');
  }
  function value() {
    if (text[at] === '"') return string();
    for (const [token, result] of [['null', null], ['true', true], ['false', false]]) {
      if (text.startsWith(token, at)) { at += token.length; return result; }
    }
    if (text[at] === '[') {
      at++;
      const result = [];
      if (text[at] === ']') { at++; return result; }
      for (;;) {
        result.push(value());
        if (text[at] === ']') { at++; return result; }
        check(text[at++] === ',', 'expected array delimiter');
      }
    }
    if (text[at] === '{') {
      at++;
      const result = Object.create(null);
      if (text[at] === '}') { at++; return result; }
      for (;;) {
        check(text[at] === '"', 'expected object key');
        const key = string();
        check(!Object.hasOwn(result, key), 'duplicate key');
        check(text[at++] === ':', 'expected colon');
        result[key] = value();
        if (text[at] === '}') { at++; return result; }
        check(text[at++] === ',', 'expected object delimiter');
      }
    }
    throw new Error('observation v2 wire: invalid value (numbers require typed string encoding)');
  }
  const result = value();
  check(at === text.length, 'trailing input');
  check(canonicalWireV2(result) === text, 'noncanonical JSON bytes');
  return result;
}

/** Fatal decoding prevents distinct malformed byte sequences from collapsing
 * into the same replacement-character text. Preserve BOM so parsing rejects it. */
export function parseCanonicalBytesV2(bytes) {
  check(bytes instanceof Uint8Array, 'expected UTF-8 bytes');
  const text = new TextDecoder('utf-8', {fatal:true, ignoreBOM:true}).decode(bytes);
  return parseCanonicalWireV2(text);
}

/** Byte integrity only. Full saved-record validation and recomputed semantic
 * comparison are separate mandatory obligations before replay or admission. */
export function wireDigestV2(value) {
  return createHash('sha256').update(canonicalWireV2(value), 'utf8').digest('hex');
}


/** A supplier failure is incomplete observation, never invalid source input,
 * agreement, or a semantic mismatch. Callers must retain the execution prefix. */
export class ReferenceCaptureError extends Error {
  constructor(message) { super(message); this.name = 'ReferenceCaptureError'; }
}
function captureCheck(ok, message) {
  if (!ok) throw new ReferenceCaptureError(message);
}

// These are executable supplier pins, not hashes of private design packets.
// Verify each installed source file before reading its audited private fields.
// A dependency upgrade needs a renewed field/completeness audit and new pins;
// silently accepting a new implementation could omit newly introduced state.
const worldSuppliersV2 = Object.freeze({
  manager: Object.freeze({package:'@ethereumjs/statemanager', installPath:'@ethereumjs/statemanager', version:'10.1.3',
    file:'dist/esm/simpleStateManager.js',
    sha256:'f0ed9a71aa368cdbb7365b7dddc90c317750555cc4e0cec8a9524708f5c96920'}),
  wrapperAccount: Object.freeze({package:'@ethereumjs/util', installPath:'@ethereumjs/util', version:'10.1.2',
    file:'dist/esm/account.js',
    sha256:'6926b9afe99108e17ebe97c972ad37ae8da84f65c6598b99a4159d45aa467611'}),
  evmAccount: Object.freeze({package:'@ethereumjs/util',
    installPath:'@ethereumjs/evm/node_modules/@ethereumjs/util', version:'10.1.3',
    file:'dist/esm/account.js',
    sha256:'5301330d4b00b5ebc9f7fe74ce4b3a17c8c10ca4f3a1c67b16039bfe6a9091ea'}),
  managerAccount: Object.freeze({package:'@ethereumjs/util',
    installPath:'@ethereumjs/statemanager/node_modules/@ethereumjs/util', version:'10.1.3',
    file:'dist/esm/account.js',
    sha256:'5301330d4b00b5ebc9f7fe74ce4b3a17c8c10ca4f3a1c67b16039bfe6a9091ea'}),
});
function verifyWorldSuppliers() {
  for (const supplier of Object.values(worldSuppliersV2)) {
    const base = new URL('../evm-reference/node_modules/' + supplier.installPath + '/', import.meta.url);
    captureCheck(JSON.parse(readFileSync(new URL('package.json', base), 'utf8')).version === supplier.version,
      'reference supplier version changed: ' + supplier.package);
    captureCheck(createHash('sha256').update(readFileSync(new URL(supplier.file, base))).digest('hex') === supplier.sha256,
      'reference supplier source changed: ' + supplier.package + '/' + supplier.file);
  }
}
function ownData(object, keys, label) {
  const descriptors = Object.getOwnPropertyDescriptors(object);
  const actual = Reflect.ownKeys(object);
  captureCheck(actual.length === keys.length && keys.every(k => Object.hasOwn(descriptors, k)),
    'unknown or missing ' + label + ' field');
  for (const key of keys)
    captureCheck(Object.hasOwn(descriptors[key], 'value'), 'accessor in ' + label);
  return Object.fromEntries(keys.map(k => [k, descriptors[k].value]));
}
function captureBytes(value) {
  captureCheck(value instanceof Uint8Array && Reflect.ownKeys(value).length === value.length,
    'unsupported reference byte value');
  return '0x' + Buffer.from(value).toString('hex');
}
function captureNatural(value, kind) {
  captureCheck(typeof value === kind && (kind === 'bigint' ? value >= 0n :
    Number.isSafeInteger(value) && value >= 0 && !Object.is(value, -0)),
  'unsupported reference natural');
  return value.toString();
}
function captureAccount(account) {
  if (account === undefined) return null; // actual map tombstone, not omitted
  // The existing wrapper, EVM and manager resolve distinct installed Account
  // classes. Accept exactly these audited producers, not a class-name match.
  const implementation = [[Account, 'wrapperAccount'], [EvmAccount, 'evmAccount'],
    [ManagerAccount, 'managerAccount']].find(([type]) => Object.getPrototypeOf(account) === type.prototype)?.[1];
  captureCheck(implementation !== undefined, 'unsupported account implementation');
  const a = ownData(account,
    ['_nonce','_balance','_storageRoot','_codeHash','_codeSize','_version'], 'account');
  const nullable = (v, encode) => v === null ? null : encode(v);
  const hash = value => {
    captureCheck(value instanceof Uint8Array && value.length === 32, 'malformed account hash');
    return captureBytes(value);
  };
  return {implementation, nonce:nullable(a._nonce, v => captureNatural(v, 'bigint')),
    balance:nullable(a._balance, v => captureNatural(v, 'bigint')),
    storageRoot:nullable(a._storageRoot, hash), codeHash:nullable(a._codeHash, hash),
    codeSize:nullable(a._codeSize, v => captureNatural(v, 'number')),
    version:nullable(a._version, v => captureNatural(v, 'number'))};
}
function activeMap(stack) {
  captureCheck(Array.isArray(stack) && stack.length > 0, 'missing reference checkpoint stack');
  ownData(stack, [...Array.from({length:stack.length}, (_, i) => String(i)), 'length'], 'checkpoint stack');
  for (const map of stack)
    captureCheck(map instanceof Map && Object.getPrototypeOf(map) === Map.prototype &&
      Reflect.ownKeys(map).length === 0, 'unsupported reference checkpoint map');
  return stack[stack.length - 1];
}
function immutable(value) {
  if (value !== null && typeof value === 'object') {
    for (const child of Object.values(value)) immutable(child);
    Object.freeze(value);
  }
  return value;
}

/** Copy every entry in the actual active SimpleStateManager maps. No slot
 * sampling, state-root proxy, zero elision or filtering by live accounts.
 * Account tombstones and partial/null fields survive independently of code and
 * storage. Byte strings detach snapshots from later mutations/checkpoints.
 *
 * This is ONLY the account/code/storage world component. It does not capture
 * execution frames, transient state, message context or transaction boundaries,
 * and cannot by itself make a complete ReferenceSequence or an agreement. The
 * eventual job must bind all transitive dependency/host/execution identities. */
export function captureReferenceWorldV2(manager) {
  try {
    verifyWorldSuppliers();
    captureCheck(Object.getPrototypeOf(manager) === SimpleStateManager.prototype,
      'unsupported state manager implementation');
    const m = ownData(manager,
      ['accountStack','codeStack','storageStack','originalStorageCache','common'], 'state manager');
    captureCheck(m.accountStack.length === m.codeStack.length &&
      m.codeStack.length === m.storageStack.length, 'inconsistent reference checkpoint depths');
    const accounts = activeMap(m.accountStack), code = activeMap(m.codeStack), storage = activeMap(m.storageStack);
    const address = value => {
      captureCheck(typeof value === 'string' && /^0x[0-9a-f]{40}$/.test(value), 'malformed reference address');
      return value;
    };
    return immutable({supplier:worldSuppliersV2,
      accounts:Array.from(accounts, ([key, value]) => ({address:address(key), account:captureAccount(value)})),
      code:Array.from(code, ([key, value]) => ({address:address(key), bytes:captureBytes(value)})),
      storage:Array.from(storage, ([key, value]) => {
        captureCheck(typeof key === 'string' && /^0x[0-9a-f]{40}_0x[0-9a-f]{64}$/.test(key),
          'malformed reference storage key');
        return {key, bytes:captureBytes(value)};
      })});
  } catch (error) {
    if (error instanceof ReferenceCaptureError) throw error;
    throw new ReferenceCaptureError('reference world capture failed: ' + String(error));
  }
}


// Audited event/cleanup locations in the existing executor, separate from the
// world-field supplier pins. Any upgrade requires rechecking boundary ordering.
const boundarySuppliersV2 = Object.freeze({
  evm: 'e978f659e72aeb8ee22ebc4559bafb37e4760b0557512224f734b5b46da22f46',
  transientStorage: '929184c828a7162df16bd98f0552646a4fa0137a84ba3d31d86c640cf271ea5f',
  wrapperAddress: '5277a11133c853af8bea176c10941af4a543acd3cb1f09dbb2abb66b8670a15d',
  evmAddress: '5277a11133c853af8bea176c10941af4a543acd3cb1f09dbb2abb66b8670a15d',
  managerAddress: '5277a11133c853af8bea176c10941af4a543acd3cb1f09dbb2abb66b8670a15d',
  memory: 'd5203f84ad27c8463386b62cc1150d18a322c52ea228fe9f9550c49fc605d83e',
  stack: 'b79441161e8b289daf8090cdd066273188d4b2135f086cdacd2febb374119414',
  errors: 'bd4c90925975559c657b55a74f224bcf15defd1e8666638daff672db901f3b4d',
  interpreter: '27106c4194446a01eb6207a2c5158e13eb242fc6cbb7e180d4b937cd87ba6499',
  referenceMachine: '26fc8345c3ec9e3eb26640281ecc29c446f6208419fece2e452f53f5df469ff0',
});
function verifyBoundarySuppliers() {
  const files = {evm:'node_modules/@ethereumjs/evm/dist/esm/evm.js',
    transientStorage:'node_modules/@ethereumjs/evm/dist/esm/transientStorage.js', referenceMachine:'replay.mjs'};
  for (const name of ['memory','stack','errors','interpreter'])
    files[name] = 'node_modules/@ethereumjs/evm/dist/esm/' + name + '.js';
  files.wrapperAddress = 'node_modules/@ethereumjs/util/dist/esm/address.js';
  files.evmAddress = 'node_modules/@ethereumjs/evm/node_modules/@ethereumjs/util/dist/esm/address.js';
  files.managerAddress = 'node_modules/@ethereumjs/statemanager/node_modules/@ethereumjs/util/dist/esm/address.js';
  for (const [name, file] of Object.entries(files))
    captureCheck(createHash('sha256').update(readFileSync(new URL('../evm-reference/' + file, import.meta.url)))
      .digest('hex') === boundarySuppliersV2[name], 'reference boundary supplier changed: ' + name);
}
function transientSnapshot(evm) {
  const store = evm.transientStorage;
  captureCheck(Object.getPrototypeOf(store) === TransientStorage.prototype, 'unsupported transient implementation');
  const fields = ownData(store, ['_storage','_changeJournal','_indices'], 'transient store');
  // Validate before toJSON: its plain-object assignments otherwise lose keys
  // such as __proto__ or coerce different Map keys to the same property.
  for (const [address, cells] of activeMap([fields._storage])) {
    captureCheck(typeof address === 'string' && /^0x[0-9a-f]{40}$/.test(address),
      'malformed transient address');
    for (const [key, value] of activeMap([cells])) {
      captureCheck(typeof key === 'string' && /^0x[0-9a-f]{64}$/.test(key),
        'malformed transient key');
      captureBytes(value);
      captureCheck(value.length <= 32, 'malformed transient value');
    }
  }
  // Pinned toJSON copies all current transient cells, including explicit zeros.
  // This is the current store, not a claim to encode its rollback journal.
  return parseCanonicalWireV2(canonicalWireV2(store.toJSON()));
}

/** Actual execution with supplementary world/transient boundary observations.
 * This is NOT a complete ReferenceSequence: raw interpreter state, full context,
 * identities and cross-engine relations remain mandatory separate components.
 * Observation failures retain the prefix and never interrupt the real call.
 * Engine exceptions remain distinct and retain the original exception object.
 * Calls on one wrapper must be serial; no extra cleanup/checkpoint is performed.
 * An interrupted engine cannot be reused: its unfinished checkpoints and writes
 * remain untouched, and the returned prefix retains the actual interruption. */
export async function referenceBoundaryMachineV2(...machineArgs) {
  verifyBoundarySuppliers();
  const actual = await referenceMachine(...machineArgs), evm = actual.evm;
  captureCheck(Object.getPrototypeOf(evm) === EVM.prototype, 'unsupported EVM implementation');
  let busy = false, interrupted = false;
  // Configuration that changes outcomes; caller, gas and hardfork are fixed by
  // the pinned replay.mjs (boundarySuppliersV2.referenceMachine).
  const [stepLimit = STEP_LIMIT, creations = false, calls = false] = machineArgs;
  const configuration = immutable({stepLimit:String(stepLimit), captureCreations:Boolean(creations),
    captureCalls:Boolean(calls)});
  return {evm, configuration, async call(options) {
    captureCheck(!busy, 'concurrent reference boundary call');
    captureCheck(!interrupted, 'reference machine interrupted; continuation unavailable');
    busy = true;
    const frames = [], stack = [], errors = [];
    const capture = (label, action) => {
      try { return action(); }
      catch (error) { errors.push({label, message:String(error)}); return null; }
    };
    const snapshot = label => ({
      world:capture(label + ':world', () => captureReferenceWorldV2(evm.stateManager)),
      transient:capture(label + ':transient', () => transientSnapshot(evm)),
    });
    const before = snapshot('before-call');
    const onBefore = message => {
      const frame = {ordinal:String(frames.length), parent:stack.at(-1)?.ordinal ?? null,
        depth:capture('frame-depth', () => captureNatural(message.depth, 'number')),
        entered:snapshot('entered'), cleanups:[], committed:null, terminal:null, resultComponents:null};
      frames.push(frame); stack.push(frame);
    };
    const onAfter = result => {
      const frame = stack.pop();
      if (!frame) errors.push({label:'after-message', message:'unmatched frame'});
      else {
        frame.committed = snapshot('committed');
        frame.resultComponents = capture('result-components', () => captureReferenceResultComponentsV2(result.execResult));
        // Only this terminal subset is captured here, not the full execResult.
        frame.terminal = capture('terminal', () => ({
          exception:result.execResult.exceptionError?.error ?? null,
          returnData:captureBytes(result.execResult.returnValue)}));
      }
    };
    const descriptor = Object.getOwnPropertyDescriptor(evm, 'postMessageCleanup');
    const original = evm.postMessageCleanup;
    let execution, after;
    try {
      captureCheck(original === EVM.prototype.postMessageCleanup && descriptor === undefined,
        'reference cleanup was already wrapped');
      evm.postMessageCleanup = function (...args) {
        const frame = stack.at(-1);
        if (frame) frame.cleanups.push(snapshot('pre-cleanup'));
        else errors.push({label:'pre-cleanup', message:'cleanup outside a frame'});
        return Reflect.apply(original, this, args);
      };
      evm.events.on('beforeMessage', onBefore);
      evm.events.on('afterMessage', onAfter);
      try { execution = {status:'returned', value:await actual.call(options)}; }
      catch (error) { execution = {status:'threw', error}; }
      after = snapshot('after-call');
      interrupted = execution.status === 'threw' || stack.length !== 0;
    } finally {
      evm.events.removeListener('beforeMessage', onBefore);
      evm.events.removeListener('afterMessage', onAfter);
      if (descriptor === undefined) delete evm.postMessageCleanup;
      else Object.defineProperty(evm, 'postMessageCleanup', descriptor);
      busy = false;
    }
    // Missing cleanup remains [] (early noninterpreter paths can omit it).
    // Unfinished frames remain explicit; do not fabricate committed snapshots.
    return {execution, boundaries:immutable({supplier:boundarySuppliersV2, before,
      frames, after, unfinishedFrames:stack.map(f => f.ordinal), errors})};
  }};
}


// Undefined is an actual supplier value, distinct from an absent own property.
// This tagged representation never feeds JavaScript undefined to the wire codec.
const rawPresence = (value, encode) => value === undefined ? {kind:'undefined'} :
  {kind:'value', value:encode(value)};
function rawBigint(value) {
  captureCheck(typeof value === 'bigint', 'unsupported raw bigint');
  return value.toString();
}
function rawArray(value, encode) {
  captureCheck(Array.isArray(value), 'unsupported raw array');
  ownData(value, [...Array.from({length:value.length}, (_, i) => String(i)), 'length'], 'raw array');
  return value.map(encode);
}
function rawRecord(value) {
  captureCheck(value !== null && typeof value === 'object' &&
    [Object.prototype, null].includes(Object.getPrototypeOf(value)), 'unsupported raw record');
  const keys = Reflect.ownKeys(value);
  captureCheck(keys.every(key => typeof key === 'string'), 'symbol in raw record');
  return ownData(value, keys, 'raw record');
}
function rawAddress(value) {
  captureCheck(typeof value === 'string' && /^0x[0-9a-f]{40}$/.test(value), 'malformed raw address');
  return value;
}
function rawLogs(value) {
  return rawArray(value, row => {
    captureCheck(Array.isArray(row) && row.length === 3, 'malformed raw log');
    const [address, topics, data] = rawArray(row, v => v);
    captureCheck(address instanceof Uint8Array && address.length === 20, 'malformed log address');
    return [captureBytes(address), rawArray(topics, topic => {
      captureCheck(topic instanceof Uint8Array && topic.length === 32, 'malformed log topic');
      return captureBytes(topic);
    }), captureBytes(data)];
  });
}
function rawCreated(value) {
  captureCheck(Object.getPrototypeOf(value) === Set.prototype && Reflect.ownKeys(value).length === 0,
    'unsupported created-address set');
  return Array.from(value, rawAddress);
}
function rawDestruct(value) {
  return Array.from(activeMap([value]), ([address, beneficiary]) =>
    [rawAddress(address), rawAddress(beneficiary)]);
}
function rawError(value) {
  captureCheck(Object.getPrototypeOf(value) === EVMError.prototype, 'unsupported EVM error');
  const fields = ownData(value, ['error','errorType'], 'EVM error');
  captureCheck(typeof fields.error === 'string' && typeof fields.errorType === 'string', 'malformed EVM error');
  return fields;
}
function rawMemory(value, words) {
  captureCheck(Object.getPrototypeOf(value) === Memory.prototype, 'unsupported memory implementation');
  const {_store} = ownData(value, ['_store'], 'memory');
  captureCheck(_store instanceof Uint8Array && Reflect.ownKeys(_store).length === _store.length,
    'unsupported memory backing');
  captureNatural(words, 'bigint');
  const size = words * 32n;
  const available = BigInt(_store.length), materialized = size < available ? size : available;
  // Dynamic gas can increase memoryWordCount before OOG prevents allocation.
  // Preserve that actual declared extent without allocating or inventing bytes.
  // Memory.read extends allocation, so copy only the available backing prefix.
  return {wordCount:words.toString(), materializedBytes:captureBytes(_store.subarray(0, Number(materialized))),
    unmaterializedBytes:(size - materialized).toString(), capacityBytes:String(_store.length)};
}
function rawStack(value) {
  captureCheck(Object.getPrototypeOf(value) === Stack.prototype, 'unsupported stack implementation');
  const {_len, _store, _maxHeight} = ownData(value, ['_len','_store','_maxHeight'], 'stack');
  const length = captureNatural(_len, 'number'), maxHeight = captureNatural(_maxHeight, 'number');
  const backing = rawArray(_store, word => {
    captureCheck(typeof word === 'bigint', 'unsupported stack word'); return word.toString();
  });
  captureCheck(_len <= _store.length && _len <= _maxHeight, 'inconsistent stack length');
  // pop only decreases _len. Preserve stale suffix as raw data, not active stack.
  return {length, maxHeight, active:backing.slice(0, _len), backing};
}
// Context data is copied from the supplied environment, never reconstructed
// from the committed world or assumed equal to flattened returned fields.
function rawAddressObject(value) {
  const implementation = [[WrapperAddress, 'wrapperAddress'], [EvmAddress, 'evmAddress'],
    [ManagerAddress, 'managerAddress']].find(([type]) => Object.getPrototypeOf(value) === type.prototype)?.[1];
  captureCheck(implementation !== undefined, 'unsupported address implementation');
  const {bytes} = ownData(value, ['bytes'], 'address');
  captureCheck(bytes instanceof Uint8Array && bytes.length === 20, 'malformed address bytes');
  return {implementation, bytes:captureBytes(bytes)};
}
function rawBoolean(value) {
  captureCheck(typeof value === 'boolean', 'unsupported raw boolean'); return value;
}
function rawBlock(value) {
  const source = rawRecord(value), fields = {}, pendingFields = [];
  for (const [key, data] of Object.entries(source)) {
    if (key !== 'header') { pendingFields.push(key); continue; }
    fields.header = rawPresence(data, header => {
      const entries = rawRecord(header), fields = {}, pendingFields = [];
      for (const [key, data] of Object.entries(entries)) {
        let encode;
        if (['number','timestamp','difficulty','gasLimit','baseFeePerGas','slotNumber'].includes(key)) encode = rawBigint;
        else if (key === 'coinbase') encode = rawAddressObject;
        else if (key === 'prevRandao') encode = captureBytes;
        else { pendingFields.push(key); continue; }
        fields[key] = rawPresence(data, encode);
      }
      // In particular, never call getBlobGasPrice or authenticate it by name.
      return {fields, pendingFields};
    });
  }
  return {fields, pendingFields};
}
function environmentEncoder(key) {
  if (['address','caller','origin','codeAddress'].includes(key)) return rawAddressObject;
  if (['callData','code'].includes(key)) return captureBytes;
  if (['callValue','gasPrice','gasRefund'].includes(key)) return rawBigint;
  if (['isStatic','isCreate','chargeCodeAccesses'].includes(key)) return rawBoolean;
  if (key === 'depth') return v => captureNatural(v, 'number');
  if (key === 'contract') return captureAccount;
  if (key === 'block') return rawBlock;
  if (key === 'createdAddresses') return rawCreated;
  if (key === 'initialLogs') return rawLogs;
  if (key === 'blobVersionedHashes') return v => rawArray(v, hash => {
    captureCheck(typeof hash === 'string' && /^0x[0-9a-fA-F]{64}$/.test(hash), 'malformed versioned hash');
    return hash; // retain exact case and order, not a normalized identity
  });
  return null;
}
function rawEnvironment(value) {
  const source = rawRecord(value), fields = {}, pendingFields = [];
  for (const [key, data] of Object.entries(source)) {
    const encode = environmentEncoder(key);
    if (encode === null) { pendingFields.push(key); continue; }
    fields[key] = rawPresence(data, encode);
  }
  return {fields, pendingFields};
}
function rawInterpreter(value) {
  captureCheck(Object.getPrototypeOf(value) === Interpreter.prototype, 'unsupported interpreter implementation');
  const source = ownData(value, ['opDebuggers','_evm','_stateManager','common','_runState',
    'journal','_env','_result','profilerOpts','performanceLogger'], 'interpreter');
  const result = rawRecord(source._result), fields = {}, pendingFields = [];
  const encoders = {logs:rawLogs, returnValue:captureBytes, selfdestruct:rawDestruct, createdAddresses:rawCreated};
  for (const [key, data] of Object.entries(result)) {
    if (!Object.hasOwn(encoders, key)) { pendingFields.push(key); continue; }
    fields[key] = rawPresence(data, encoders[key]);
  }
  const state = rawRecord(source._runState);
  return {runState:rawRunCore(source._runState, false), environment:rawEnvironment(source._env),
    result:{fields, pendingFields},
    links:{self:state.interpreter === value, environment:state.env === source._env,
      stateManager:state.stateManager === source._stateManager},
    pendingFields:['opDebuggers','_evm','_stateManager','common','journal','profilerOpts','performanceLogger']};
}
function rawRunCore(value, includeInterpreter = true) {
  const source = rawRecord(value), fields = {}, pendingFields = [];
  const integers = ['programCounter','opCode','memoryWordCount','highestMemCost','gasRefund',
    'gasLeft','stateGasSpilled','messageGasLimit','lastCallNewAccountStateGas','lastCreateNewAccountStateGas'];
  const bytes = ['code','validJumps','returnBytes','returnValue'];
  for (const [key, data] of Object.entries(source)) {
    let encode;
    if (key === 'programCounter' || key === 'opCode') encode = v => captureNatural(v, 'number');
    else if (integers.includes(key)) encode = rawBigint;
    else if (bytes.includes(key)) encode = captureBytes;
    else if (key === 'shouldDoJumpAnalysis') encode = v => {
      captureCheck(typeof v === 'boolean', 'malformed jump-analysis flag'); return v;
    };
    else if (key === 'memory') encode = v => rawMemory(v, source.memoryWordCount);
    else if (key === 'stack') encode = rawStack;
    else if (key === 'cachedPushes') encode = v => Object.fromEntries(Object.entries(rawRecord(v)).map(([pc, word]) => {
      captureCheck(/^(0|[1-9][0-9]*)$/.test(pc) && typeof word === 'bigint', 'malformed cached push');
      return [pc, word.toString()];
    }));
    else if (key === 'interpreter' && includeInterpreter) encode = rawInterpreter;
    else if (key === 'env') encode = rawEnvironment;
    else if (key === 'logs') encode = rawLogs;
    else if (key === 'selfdestruct') encode = rawDestruct;
    else if (environmentEncoder(key)) encode = environmentEncoder(key);
    else { pendingFields.push(key); continue; }
    fields[key] = rawPresence(data, encode);
  }
  // Returned runState also merges Env/RunResult and contains cyclic interpreter
  // references. Those fields are explicitly unresolved, never silently dropped.
  return {fields, pendingFields};
}

/** Detached raw-result components only. runState.pendingFields MUST remain an
 * incomplete-capture obligation until the full environment/provider/reference
 * audit and encoding exist. Empty pendingFields is not a completeness proof:
 * this helper does not validate the full required runState/provider shape. */
export function captureReferenceResultComponentsV2(result) {
  try {
    verifyBoundarySuppliers();
    verifyWorldSuppliers(); // contract accounts use the audited account producers
    const source = rawRecord(result), fields = {};
    captureCheck(Object.hasOwn(source, 'returnValue') && Object.hasOwn(source, 'executionGasUsed'),
      'missing required execution result');
    const encoders = {runState:rawRunCore, exceptionError:rawError, gas:rawBigint,
      executionGasUsed:rawBigint, returnValue:captureBytes, logs:rawLogs,
      selfdestruct:rawDestruct, createdAddresses:rawCreated, gasRefund:rawBigint,
      blobGasUsed:rawBigint, stateGasSpilled:rawBigint};
    for (const [key, value] of Object.entries(source)) {
      captureCheck(Object.hasOwn(encoders, key), 'unknown execution-result field: ' + key);
      fields[key] = rawPresence(value, encoders[key]);
    }
    return immutable({fields, completeness:'unverified'});
  } catch (error) {
    if (error instanceof ReferenceCaptureError) throw error;
    throw new ReferenceCaptureError('reference result capture failed: ' + String(error));
  }
}


// ---------------------------------------------------------------------------
// Sequence observation and replay identity (df2-observation-sequence/2.2.0).
//
// A ReferenceSequence here is a SUPPLIER-side record only: successive actual
// calls on one deployed instance of the existing reference machine, each with
// its boundary observations. It makes no cross-engine claim. Agreement still
// needs the Lean capture (captureRegularCalls), an approved representation
// relation and a comparison; none is asserted or approximated here.

export const sequenceSchemaV2 = 'df2-observation-sequence/2.2.0';
export const replaySchemaV2 = 'df2-observation-replay/2.2.0';

/** Call descriptions are wire data and the ONLY input used to build the
 * executed options, so the recorded call identity is the executed call. */
function sequenceCall(call, created) {
  const c = rawRecord(call);
  for (const key of Object.keys(c))
    check(['identity','to','data','value'].includes(key), 'unknown call field: ' + key);
  check(typeof c.identity === 'string' && c.identity.length > 0, 'call identity must be a nonempty string');
  check(typeof c.data === 'string' && /^0x(?:[0-9a-f]{2})*$/.test(c.data), 'call data must be lowercase hex');
  const options = {data:sequenceBytes(c.data)};
  if (c.value !== undefined) {
    check(typeof c.value === 'string' && /^(0|[1-9][0-9]*)$/.test(c.value), 'call value must be decimal');
    options.value = BigInt(c.value);
  }
  if (typeof c.to === 'string') {
    check(/^0x[0-9a-f]{40}$/.test(c.to), 'call target must be a lowercase address');
    options.to = createSequenceAddress(c.to);
  } else if (c.to !== null) {
    const target = rawRecord(c.to);
    check(Object.keys(target).length === 1 && typeof target.deployed === 'string' &&
      /^(0|[1-9][0-9]*)$/.test(target.deployed), 'call target must be null, an address or {deployed}');
    const address = created.get(target.deployed);
    if (address === undefined) return {invalid:'no deployment at call ordinal ' + target.deployed};
    options.to = address;
  }
  return {options};
}

function sequenceStep(identity, observed) {
  const {execution, boundaries} = observed;
  if (execution.status === 'threw') {
    // Host budget exhaustion is not an EVM outcome and not divergence evidence.
    const error = execution.error;
    const exhausted = error instanceof HostLimit && /budget exhausted/.test(String(error.message));
    return {identity, status:exhausted ? 'exhausted' : 'interrupted', error:String(error), boundaries};
  }
  // A call that returned with unfinished frames leaves no usable continuation.
  if (boundaries.unfinishedFrames.length)
    return {identity, status:'interrupted', error:'returned with unfinished frames', boundaries};
  const exec = execution.value.result.execResult;
  const failed = Boolean(exec.exceptionError);
  let returnData = null, captured = boundaries.errors.length === 0;
  try { returnData = captureBytes(exec.returnValue); } catch { captured = false; }
  // Only a successful creation yields a deployment later calls may target.
  const created = !failed && execution.value.result.createdAddress;
  return {identity, status:failed ? 'failed' : 'succeeded',
    exception:failed ? String(exec.exceptionError.error) : null, returnData,
    created:created ? created.toString() : null,
    observation:captured ? 'captured' : 'incomplete', boundaries};
}

/** Run the calls serially on one actual boundary machine. Failed calls (revert,
 * EVM out-of-gas, ...) are outcomes and the sequence continues on the rolled-back
 * state. The first exhausted/interrupted/invalid call ends the sequence; it is
 * reached once, and the exact unexecuted suffix is retained (no credit). */
export async function observeReferenceSequenceV2(vm, calls) {
  check(Array.isArray(calls), 'calls must be an array');
  check(vm.configuration !== undefined, 'sequence requires a reference boundary machine');
  const description = parseCanonicalWireV2(canonicalWireV2(calls));
  const identities = description.map(c => c.identity);
  check(new Set(identities).size === identities.length, 'duplicate call identity');
  const reached = [], created = new Map();
  let stopped = null;
  for (const [i, call] of description.entries()) {
    const built = sequenceCall(call, created);
    if (built.invalid) { reached.push({identity:call.identity, status:'invalid', reason:built.invalid}); stopped = i; break; }
    let step;
    // A refused call (interrupted machine, concurrent use) keeps the reached prefix.
    try { step = sequenceStep(call.identity, await vm.call(built.options)); }
    catch (error) { step = {identity:call.identity, status:'interrupted', error:String(error)}; }
    if (step.created) created.set(String(i), createSequenceAddress(step.created));
    reached.push(step);
    if (step.status === 'exhausted' || step.status === 'interrupted') { stopped = i; break; }
  }
  const remaining = stopped === null ? [] : identities.slice(stopped + 1);
  return immutable({schema:sequenceSchemaV2, machine:vm.configuration, calls:description, reached, remaining,
    complete:stopped === null && reached.every(s => s.observation === 'captured')});
}

/** Honest per-status counts; incomplete observations never count as captured. */
export function tallySequenceV2(sequence) {
  const counts = {succeeded:0, failed:0, invalid:0, exhausted:0, interrupted:0,
    incomplete:0, unexecuted:sequence.remaining.length};
  for (const step of sequence.reached) {
    counts[step.status]++;
    if (step.observation === 'incomplete') counts.incomplete++;
  }
  return counts;
}

export class ReplayIdentityError extends Error {
  constructor(message, changed) { super(message); this.name = 'ReplayIdentityError'; this.changed = changed; }
}
const identityComponentsV2 = ['fixture','source','calls','compiler','observation'];

/** Every component is canonical wire data digested exactly; there is no
 * normalization, version range or optional component. */
export function replayIdentityV2(components) {
  const c = rawRecord(components);
  check(Object.keys(c).length === identityComponentsV2.length &&
    identityComponentsV2.every(k => Object.hasOwn(c, k)), 'replay identity needs exactly ' + identityComponentsV2.join(','));
  return Object.fromEntries(identityComponentsV2.map(k => [k, wireDigestV2(c[k])]));
}

/** The calls and observation components must be the ones the sequence actually
 * executed: calls byte-identical to sequence.calls, observation.machine to the
 * machine configuration. Otherwise the record cannot be sealed or replayed. */
function boundComponents(components, sequence) {
  const c = rawRecord(components), changed = [];
  if (canonicalWireV2(c.calls ?? null) !== canonicalWireV2(sequence.calls)) changed.push('calls');
  const observation = c.observation !== null && typeof c.observation === 'object' ? c.observation : {};
  if (canonicalWireV2(observation.machine ?? null) !== canonicalWireV2(sequence.machine)) changed.push('observation');
  if (changed.length) throw new ReplayIdentityError('components differ from executed sequence: ' + changed.join(','), changed);
}

export function sealReplayV2(components, sequence) {
  boundComponents(components, sequence);
  return immutable({schema:replaySchemaV2, identity:replayIdentityV2(components),
    sequence:wireDigestV2(sequence)});
}

/** Rejects a saved record unless every identity component is byte-identical
 * and bound to the re-executed sequence. Only then are results compared; a
 * different result under the same identity is nondeterministic replay, never
 * agreement or a mismatch. */
export function checkReplayV2(saved, components, sequence) {
  const s = parseCanonicalWireV2(canonicalWireV2(saved));
  check(s.schema === replaySchemaV2, 'unsupported replay schema');
  const current = replayIdentityV2(components);
  const changed = identityComponentsV2.filter(k => s.identity?.[k] !== current[k]);
  if (changed.length) throw new ReplayIdentityError('replay identity changed: ' + changed.join(','), changed);
  boundComponents(components, sequence);
  return wireDigestV2(sequence) === s.sequence ? 'replayed' : 'nondeterministic';
}


// ---------------------------------------------------------------------------
// df2-state-relation/1.0.0 §0.2: profile `df2-context/reference-1` (H11985, H12033).
// Lean runs generated families with sender 0x12×20 via `#upstream_batch_context`;
// the reference machine already uses that caller and is unchanged.
export const referenceProfileV2 = 'df2-context/reference-1';

/** The generator's manifest: the SHA-256 of each generated fixture file, exactly as
 * the Lean command recomputes it. Bind it into the replay identity's fixture component. */
export function generatedManifestV2(files) {
  check(Array.isArray(files) && files.length > 0, 'manifest needs generated fixtures');
  return files.map(file => ({sha256:createHash('sha256').update(readFileSync(file)).digest('hex')}));
}

/** The Lean observer an observed profile row must name (`StateWire.boundarySnap`). */
export const boundaryObserverV2 = 'Solidity.Tools.DifferentialObservationV2.Codec.StateWire.boundarySnap';

/** Lean source for one profile batch. Paths are JSON-quoted, never interpolated raw.
 * Opt-in `{observe: true}`: each row also carries `boundaries`, the boundary wire
 * (`StateWire.boundarySnap`) after the default deployment and after each vector. */
export function contextBatchCommandV2(manifest, input, output, {observe = false} = {}) {
  // JSON escapes such as \b and \f are not Lean string escapes: refuse control characters.
  for (const p of [manifest, input, output])
    check(typeof p === 'string' && p.length > 0 && !/[\u0000-\u001f\u007f]/.test(p) && p.isWellFormed(), 'batch path');
  check(observe === true || observe === false, 'batch observe flag');
  return 'import Solidity.Tools.Upstream\n' +
    (observe ? 'import Solidity.Tools.DifferentialObservationV2.StateWire\n' : '') +
    '#upstream_batch_context ' + JSON.stringify(referenceProfileV2) +
    ' ' + JSON.stringify(manifest) + ' ' + JSON.stringify(input) +
    (observe ? ' observing ' + boundaryObserverV2 : '') +
    ' to ' + JSON.stringify(output) + '\n';
}

/** A relation comparison needs the profile in the observation identity AND on every
 * Lean row, and the manifest digest every row reports in the fixture identity
 * (`fixture.manifestSha256`). A missing or different value is an identity error, never
 * a fallback to the legacy sender or to an unbound manifest. Returns the bound profile. */
export function checkContextV2(components, rows) {
  const c = rawRecord(components);
  const context = rawRecord(c.observation ?? {}).context;
  if (context !== referenceProfileV2)
    throw new ReplayIdentityError('relation comparison requires observation.context ' + referenceProfileV2, ['observation']);
  check(Array.isArray(rows) && rows.length > 0, 'context check needs Lean rows');
  if (!rows.every(row => row !== null && typeof row === 'object' && row.context === context))
    throw new ReplayIdentityError('Lean row context differs from observation.context', ['observation']);
  const manifest = rawRecord(c.fixture ?? {}).manifestSha256;
  if (typeof manifest !== 'string' || !/^[0-9a-f]{64}$/.test(manifest) ||
      !rows.every(row => row.manifestSha256 === manifest))
    throw new ReplayIdentityError('Lean row manifest differs from fixture.manifestSha256', ['fixture']);
  return context;
}

// ---------------------------------------------------------------------------
// df2-state-relation/1.0.0-draft4, L: the Lean layout is derived independently
// (`Layout.layoutReport`, in Solidity/Tools/DifferentialObservationV2/ReadCorrespondence.lean); `checkLayoutV2`
// compares it with solc's `storageLayout`, and a difference leaves the program
// unadmitted (`invalid`), never a relation mismatch. `stateSequenceBatch`
// (scripts/differential/run.mjs, an opt-in API) drives them.
export const layoutMarkerV2 = 'DF2-LAYOUT ';

function fnv1a64(bytes) {
  let h = 0xcbf29ce484222325n;
  for (const b of bytes) h = BigInt.asUintN(64, (h ^ BigInt(b)) * 0x100000001b3n);
  return '0x' + h.toString(16).padStart(16, '0');
}

/** Lean source that imports `fixture` and prints the derived layout of `contract`
 * on one marked line. The fixture's bytes are hashed as `solc_import` checks them. */
export function layoutCommandV2(fixture, contract) {
  check(typeof fixture === 'string' && fixture.length > 0 && !/[\u0000-\u001f\u007f]/.test(fixture) &&
    fixture.isWellFormed(), 'layout fixture path');
  check(typeof contract === 'string' && /^[A-Za-z_][A-Za-z0-9_]*$/.test(contract), 'layout contract name');
  return layoutImports + layoutLines(fixture, contract, 'DF2Layout', layoutMarkerV2);
}

const layoutImports = 'import Solidity.Tools.Upstream\nimport Solidity.Tools.DifferentialObservationV2.ReadCorrespondence\n';

function layoutLines(fixture, contract, space, marker) {
  const name = space + '.«' + contract + '»';
  return 'solc_import ' + JSON.stringify(fixture) + ' hash ' + fnv1a64(readFileSync(fixture)) + ' as ' + name +
    ' testing entrypoints\n#eval IO.println (' + JSON.stringify(marker) +
    ' ++ (Solidity.Tools.DifferentialObservationV2.Layout.layoutReport ' + name + ').compress)\n';
}

/** One Lean source deriving the layouts of several fixtures, line i marked
 * `DF2-LAYOUT i `; `leanLayoutsV2` reads them back in order. */
export function layoutBatchCommandV2(entries) {
  check(Array.isArray(entries) && entries.length > 0, 'layout batch entries');
  return layoutImports + entries.map(({fixture, contract}, i) => {
    layoutCommandV2(fixture, contract); // the same argument checks
    return layoutLines(fixture, contract, 'DF2Layout' + i, layoutMarkerV2 + i + ' ');
  }).join('');
}

export function leanLayoutsV2(stdout, count) {
  check(typeof stdout === 'string' && Number.isInteger(count) && count > 0, 'Lean layout batch output');
  check(!/^[^\n]*:\d+:\d+: error/m.test(stdout), 'Lean layout run reported an error');
  return Array.from({length:count}, (_, i) => {
    const marker = layoutMarkerV2 + i + ' ';
    const lines = stdout.split('\n').filter(line => line.startsWith(marker));
    check(lines.length === 1, 'Lean layout output needs exactly one line for entry ' + i);
    return JSON.parse(lines[0].slice(marker.length));
  });
}

/** The one marked layout line of a Lean run. The caller also requires exit 0; a run
 * that reports an error is refused here too, so a quoted marker cannot stand in. */
export function leanLayoutV2(stdout) {
  check(typeof stdout === 'string', 'Lean layout output');
  check(!/^[^\n]*:\d+:\d+: error/m.test(stdout), 'Lean layout run reported an error');
  const lines = stdout.split('\n').filter(line => line.startsWith(layoutMarkerV2));
  check(lines.length === 1, 'Lean layout output needs exactly one layout line');
  return JSON.parse(lines[0].slice(layoutMarkerV2.length));
}

// solc's type entry as the Lean `typeNode` writes it: bytes, encoding, and the
// array `base`, static array `length`, mapping `key`/`value` and struct `members`.
function solcTypeTree(types, id, depth = 0) {
  check(depth < 64 && typeof id === 'string' && Object.hasOwn(types, id), 'solc layout type ' + id);
  const type = types[id];
  check(typeof type.numberOfBytes === 'string' && typeof type.encoding === 'string', 'solc layout type ' + id);
  const tree = {bytes:type.numberOfBytes, encoding:type.encoding};
  for (const k of ['base', 'key', 'value'])
    if (type[k] !== undefined) tree[k] = solcTypeTree(types, type[k], depth + 1);
  if (type.members !== undefined) tree.members = solcEntries(type.members, types, depth + 1);
  // A static array's length, from solc's own type name (`uint8[3]`, `struct C.S[2]`).
  if (type.encoding === 'inplace' && type.base !== undefined) {
    const n = /\[([0-9]+)\]$/.exec(String(type.label));
    check(n !== null, 'solc layout static array without a length: ' + id);
    tree.length = n[1];
  }
  return tree;
}

function solcEntries(list, types, depth = 0) {
  check(Array.isArray(list), 'solc layout entries');
  return list.map(e => ({label:e.label, slot:e.slot, offset:e.offset, type:solcTypeTree(types, e.type, depth)}));
}

/** solc's `storageLayout` in the Lean report's shape: the variables, and the members
 * of each struct type by its written name (file-level `struct S` or `struct C.S`).
 * Two struct types of one name, or a type without bytes or encoding, throw: callers
 * report a throw as unadmitted. The caller binds this output to the same compiler
 * identity and source as the executed code. */
export function solcLayoutV2(storageLayout) {
  const layout = rawRecord(storageLayout);
  const types = rawRecord(layout.types ?? {});
  const structs = {};
  for (const type of Object.values(types)) {
    if (!Array.isArray(type.members)) continue;
    const label = String(type.label);
    check(label.startsWith('struct '), 'solc layout members on a non-struct');
    const qualified = label.slice('struct '.length);
    const name = qualified.slice(qualified.lastIndexOf('.') + 1);
    check(!Object.hasOwn(structs, name), 'two solc struct types named ' + name);
    structs[name] = solcEntries(type.members, types);
  }
  return {storage:solcEntries(layout.storage ?? [], types), structs};
}

// Key-order-independent rendering, for comparing type trees.
function canonical(value) {
  if (value === null || typeof value !== 'object') return JSON.stringify(value);
  if (Array.isArray(value)) return '[' + value.map(canonical).join(',') + ']';
  return '{' + Object.keys(value).sort().map(k => JSON.stringify(k) + ':' + canonical(value[k])).join(',') + '}';
}

function entryDifferences(where, solc, lean, out) {
  if (!Array.isArray(lean)) { out.push({where, reason:'no Lean layout derived'}); return; }
  const n = Math.max(solc.length, lean.length);
  for (let i = 0; i < n; i++) {
    const s = solc[i], l = lean[i];
    if (!s || !l || s.label !== l.label || s.slot !== l.slot || s.offset !== l.offset ||
        canonical(s.type) !== canonical(l.type ?? null))
      out.push({where, index:i, solc:s ?? null, lean:l ?? null});
  }
}

/** Admission by layout: `admitted` only when every variable and every struct member
 * agrees in label, slot, offset and type tree (bytes, encoding, base, key, value); otherwise `invalid` with the differences. */
export function checkLayoutV2(solc, lean) {
  const s = rawRecord(solc), l = rawRecord(lean);
  const differences = [];
  entryDifferences('storage', s.storage, l.storage, differences);
  const leanStructs = rawRecord(l.structs ?? {});
  for (const [name, members] of Object.entries(rawRecord(s.structs)))
    entryDifferences('struct ' + name, members, Object.hasOwn(leanStructs, name) ? leanStructs[name] : null, differences);
  return differences.length === 0 ? {status:'admitted'} : {status:'invalid', reason:'storage layout differs', differences};
}

// ---------------------------------------------------------------------------
// df2-state-relation/1.0.0-draft4, §4: a reader of the boundary wire defined by
// `StateWire.encodeBoundary` (no runner path produces or reads it yet). It checks
// exact keys, tags and arity, and canonical decimal and hex atoms; anything else
// throws. It also refuses what no intrinsic state holds: a word outside
// [0, 2^256), an int outside [-2^255, 2^255), an array whose length is not its
// live count. Duplicate JSON keys are not seen after `JSON.parse` keeps the last
// one; nesting past 256 levels is refused here although Lean has no such bound.
const decimalAtom = /^(0|-?[1-9][0-9]*)$/;
function wireTagged(value, tag, arity) {
  check(value !== null && typeof value === 'object' && !Array.isArray(value), 'boundary wire: object');
  const keys = Object.keys(value).sort();
  check(keys.length === 2 && keys[0] === 'fields' && keys[1] === 'tag', 'boundary wire: keys');
  check(typeof value.tag === 'string' && (tag === undefined || value.tag === tag), 'boundary wire: tag ' + value.tag);
  check(Array.isArray(value.fields), 'boundary wire: fields');
  if (arity !== undefined) check(value.fields.length === arity, 'boundary wire: arity of ' + value.tag);
  return value.fields;
}
function wireInt(value) {
  check(typeof value === 'string' && decimalAtom.test(value), 'boundary wire: decimal');
  return BigInt(value);
}
function wireNat(value) {
  const n = wireInt(value);
  check(n >= 0n, 'boundary wire: natural');
  return n;
}
const wordBound = 1n << 256n;
function wireWord(value) {
  const n = wireInt(value);
  check(n >= 0n && n < wordBound, 'boundary wire: word range');
  return n;
}
function wireSigned(value) {
  const n = wireInt(value);
  check(n >= -(wordBound >> 1n) && n < wordBound >> 1n, 'boundary wire: int range');
  return n;
}
function wireBytes(value) {
  check(typeof value === 'string' && /^0x([0-9a-f]{2})*$/.test(value), 'boundary wire: hex');
  return value;
}
function wireArray(value, item) {
  check(Array.isArray(value), 'boundary wire: array');
  return value.map(item);
}
function wirePrimitive(value) {
  const fields = wireTagged(value, undefined, 1);
  if (value.tag === 'bool') { check(typeof fields[0] === 'boolean', 'boundary wire: bool'); return {bool:fields[0]}; }
  check(value.tag === 'uint' || value.tag === 'int', 'boundary wire: primitive tag');
  return {[value.tag]:value.tag === 'uint' ? wireWord(fields[0]) : wireSigned(fields[0])};
}
function wireValue(value, depth = 0) {
  check(depth < 256, 'boundary wire: depth');
  const fields = wireTagged(value);
  const sub = v => wireValue(v, depth + 1);
  const arity = n => check(fields.length === n, 'boundary wire: arity of ' + value.tag);
  switch (value.tag) {
    case 'prim': arity(1); return {prim:wirePrimitive(fields[0])};
    case 'struct': arity(1); return {struct:wireArray(fields[0], sub)};
    case 'array': {
      arity(3);
      const array = {length:wireNat(fields[0]), live:wireArray(fields[1], sub), shadow:wireArray(fields[2], sub)};
      check(array.length === BigInt(array.live.length), 'boundary wire: array length');
      return {array};
    }
    case 'fixed': arity(1); return {fixed:wireArray(fields[0], sub)};
    case 'map': arity(2);
      return {map:{entries:wireArray(fields[0], e => {
        const [k, v] = wireTagged(e, 'entry', 2);
        return {key:wirePrimitive(k), value:sub(v)};
      }), dflt:sub(fields[1])}};
    default: check(false, 'boundary wire: value tag ' + value.tag);
  }
}
function wireResult(value) {
  const [field] = wireTagged(value, undefined, 1);
  switch (value.tag) {
    case 'ok': return {ok:wireArray(field, wireWord)};
    case 'error': case 'other': return {[value.tag]:wireBytes(field)};
    case 'panic': return {panic:wireWord(field)};
    default: check(false, 'boundary wire: result tag ' + value.tag);
  }
}

/** The boundary a Lean wire carries: storage trees in declaration order, the
 * ledger, the balance and the transaction. Decimals become BigInt. */
export function parseBoundaryV2(value) {
  const [storage, net, selfBalance, tx] = wireTagged(value, 'boundary', 4);
  const [sender, self, msgValue, timestamp, ext] = wireTagged(tx, 'tx', 5);
  return {
    storage:wireArray(storage, v => wireValue(v)),
    net:wireArray(net, e => { const [a, x] = wireTagged(e, 'net', 2); return {address:wireWord(a), amount:wireInt(x)}; }),
    selfBalance:wireWord(selfBalance),
    tx:{msgSender:wireWord(sender), selfAddress:wireWord(self), msgValue:wireWord(msgValue), timestamp:wireWord(timestamp),
      ext:wireArray(ext, e => {
        const [key, result] = wireTagged(e, 'external', 2);
        const [addr, fn, args] = wireTagged(key, 'key', 3);
        check(typeof fn === 'string', 'boundary wire: function name');
        return {key:{addr:wireWord(addr), fn, args:wireArray(args, wirePrimitive)}, result:wireResult(result)};
      })},
  };
}

// ---------------------------------------------------------------------------
// df2-state-relation/1.0.0-draft4, §1: R(σ, W) at one transaction boundary, from
// the Lean layout (`Layout.layoutReport` storage entries), a parsed Lean boundary
// (`parseBoundaryV2`) and the reference world and transient captures.
// Caller preconditions: the layout was admitted by `checkLayoutV2` and the program
// by `checkSubsetV2` (§1a; the type tree has no type names, so signedness comes from
// the Lean value tags), the boundary's storage roots are in declaration order, and
// the context profile was checked by `checkContextV2` (R5 compares msg.sender).
// `invalid` (unadmitted) wins over `mismatch`; an agreement is partial evidence
// only (`credit: 'partial'`) until the R7 theorem is proved. No runner path calls
// this yet.
const relationWord = 1n << 256n;
const hex32 = n => (((n % relationWord) + relationWord) % relationWord).toString(16).padStart(64, '0');
const keccakWord = hex => BigInt('0x' + Buffer.from(keccak_256(Buffer.from(hex, 'hex'))).toString('hex'));

function treeKind(tree) {
  if (tree.encoding === 'mapping') return 'mapping';
  if (tree.encoding === 'dynamic_array') return 'array';
  if (tree.encoding !== 'inplace') return 'unsupported';
  if (tree.members !== undefined) return 'struct';
  if (tree.base !== undefined) return 'fixed';
  return 'value';
}
const treeSlots = tree => treeKind(tree) === 'value' ? 1n : (BigInt(tree.bytes) + 31n) / 32n;

// The k-byte big-endian image of a Lean value; null when it is outside the
// declared range (a mismatch, never truncated). An enum is checked against 256
// only: the layout carries its byte width, not its member count.
function leafBytes(prim, k) {
  if (Object.hasOwn(prim, 'bool')) return k === 1 ? (prim.bool ? '01' : '00') : null;
  const bits = BigInt(8 * k), v = prim.uint ?? prim.int;
  if (Object.hasOwn(prim, 'uint')) return v >= 0n && v < 1n << bits ? v.toString(16).padStart(2 * k, '0') : null;
  const half = 1n << (bits - 1n);
  return v >= -half && v < half ? (((v % (1n << bits)) + (1n << bits)) % (1n << bits)).toString(16).padStart(2 * k, '0') : null;
}

function relationCollect(storage, layout) {
  const out = {obligations:[], regions:[], probes:[], failures:[], hashed:false};
  const fail = (relation, kind, detail) => out.failures.push({relation, kind, ...detail});
  const element = (base, i, data) => {
    if (treeKind(base) === 'value') {
      const k = Number(base.bytes), per = Math.floor(32 / k);
      return [data + BigInt(Math.floor(i / per)), (i % per) * k];
    }
    return [data + BigInt(i) * treeSlots(base), 0];
  };
  const place = (value, tree, slot, offset, path, depth = 0) => {
    if (depth > 256) return fail('L', 'invalid', {path, reason:'nesting'});
    const kind = treeKind(tree);
    if (kind === 'value') {
      const k = Number(tree.bytes);
      if (!value.prim || (Object.hasOwn(value.prim, 'bool') && k !== 1)) return fail('L', 'invalid', {path, reason:'value shape'});
      const bytes = leafBytes(value.prim, k);
      if (bytes === null) return fail('R1', 'mismatch', {path, reason:'Lean value outside its declared range'});
      out.obligations.push({slot, offset, k, bytes, path});
    } else if (kind === 'struct') {
      if (!value.struct || value.struct.length !== tree.members.length) return fail('L', 'invalid', {path, reason:'struct shape'});
      tree.members.forEach((m, i) => place(value.struct[i], m.type, slot + BigInt(m.slot), m.offset, path + '.' + m.label, depth + 1));
    } else if (kind === 'fixed') {
      if (!value.fixed || String(value.fixed.length) !== tree.length)
        return fail('L', 'invalid', {path, reason:'fixed shape or length differs from its type'});
      value.fixed.forEach((v, i) => { const [s, o] = element(tree.base, i, slot); place(v, tree.base, s, o, path + '[' + i + ']', depth + 1); });
    } else if (kind === 'array') {
      if (!value.array) return fail('L', 'invalid', {path, reason:'array shape'});
      const {length, live, shadow} = value.array, data = keccakWord(hex32(slot));
      out.obligations.push({slot, offset:0, k:32, bytes:hex32(length), path: path + '.length'});
      const all = [...live, ...shadow];
      all.forEach((v, i) => { const [s, o] = element(tree.base, i, data); place(v, tree.base, s, o, path + '[' + i + ']', depth + 1); });
      const [end] = element(tree.base, all.length, data);
      if (all.length) out.regions.push({start:data, end:element(tree.base, all.length - 1, data)[0] + treeSlots(tree.base), path});
      out.hashed = true;
      // R7 (b): the index just past the shadow reads as zero.
      if (treeKind(tree.base) === 'value') {
        const [s, o] = element(tree.base, all.length, data);
        out.probes.push({slot:s, offset:o, k:Number(tree.base.bytes), path:path + '[' + all.length + ']'});
      } else out.regions.push({start:end, end:end + treeSlots(tree.base), path:path + '[probe]'});
    } else if (kind === 'mapping') {
      if (!value.map) return fail('L', 'invalid', {path, reason:'mapping shape'});
      const zero = relationCollect([value.map.dflt], [{label:'dflt', slot:'0', offset:0, type:tree.value}]);
      for (const f of zero.failures.filter(f => f.kind === 'invalid')) fail(f.relation, 'invalid', {...f, path});
      if (zero.failures.length || zero.obligations.some(o => /[^0]/.test(o.bytes)))
        fail('R1', 'mismatch', {path, reason:'mapping default does not encode as zero'});
      const k = Number(tree.key.bytes), seen = new Set(), base = hex32(slot);
      const keyWord = prim => {
        const b = leafBytes(prim, k);
        if (b === null) return null;
        return Object.hasOwn(prim, 'int') ? hex32(prim.int) : b.padStart(64, '0');
      };
      for (const [i, {key, value: v}] of value.map.entries.entries()) {
        if (Object.hasOwn(key, 'bool') && k !== 1) { fail('L', 'invalid', {path, reason:'mapping key shape'}); continue; }
        const enc = keyWord(key);
        if (enc === null) { fail('R1', 'mismatch', {path, reason:'mapping key outside its declared range'}); continue; }
        if (seen.has(enc)) { fail('L', 'invalid', {path, reason:'duplicate mapping key'}); continue; }
        seen.add(enc);
        const s = keccakWord(enc + base);
        out.regions.push({start:s, end:s + treeSlots(tree.value), path:path + '[' + i + ']'});
        place(v, tree.value, s, 0, path + '{' + (key.uint ?? key.int ?? key.bool) + '}', depth + 1);
      }
      // R7 (b): the smallest absent key of 0, 1, 2 reads as zero.
      // (Small non-negative keys encode alike as uint, int, bool or address.)
      const probe = [0n, 1n, 2n].map(n => hex32(n)).find(e => !seen.has(e));
      if (probe !== undefined) {
        const s = keccakWord(probe + base);
        out.regions.push({start:s, end:s + treeSlots(tree.value), path:path + '{probe}'});
        if (treeKind(tree.value) === 'value') out.probes.push({slot:s, offset:0, k:Number(tree.value.bytes), path:path + '{probe}'});
      }
      out.hashed = true;
    } else fail('L', 'invalid', {path, reason:'unsupported encoding ' + tree.encoding});
  };
  if (!Array.isArray(layout) || layout.length !== storage.length)
    fail('L', 'invalid', {path:'storage', reason:'storage roots differ from the layout (transient roots unsupported)'});
  else layout.forEach((e, i) => place(storage[i], e.type, BigInt(e.slot), e.offset, e.label));
  return out;
}

const relationAddress = a => { check(typeof a === 'string' && /^0x[0-9a-f]{40}$/.test(a), 'relation address'); return a; };

/** The immutables wire (`StateWire.encodeImmutables`): one entry per immutable, its
 * AST id, solc type name and Lean value (bool as 0/1). Strict: duplicate ids refused. */
export function parseImmutablesV2(value) {
  const out = wireArray(value, e => {
    const [id, type, v] = wireTagged(e, 'immutable', 3);
    check(typeof type === 'string', 'immutables wire: type');
    return {id:wireInt(id), type, value:wireInt(v)};
  });
  check(new Set(out.map(m => m.id)).size === out.length, 'immutables wire: duplicate id');
  return out;
}

/** R4's 32-byte stack word for an immutable, independent of compiler output: unsigned
 * and address left-padded, signed sign-extended (two's complement), bool 0/1.
 * `{word}`, `{range}` (the value is outside its declared range: a mismatch, never
 * truncated) or `{type}` (a type outside v1: unadmitted). Types are solc's
 * typeString spellings (`uint256`, never a bare `uint`). */
export function immutableWordV2(type, value) {
  check(typeof value === 'bigint', 'immutable value');
  const word = v => ({word:v.toString(16).padStart(64, '0')});
  let m;
  if (type === 'bool') return value === 0n || value === 1n ? word(value) : {range:true};
  if (type === 'address' || type === 'address payable') return value >= 0n && value < 2n ** 160n ? word(value) : {range:true};
  if ((m = /^(u?)int([0-9]+)$/.exec(type))) {
    const n = BigInt(m[2]);
    if (!(n >= 8n && n <= 256n && n % 8n === 0n)) return {type:true};
    const [lo, hi] = m[1] ? [0n, 2n ** n] : [-(2n ** (n - 1n)), 2n ** (n - 1n)];
    if (!(value >= lo && value < hi)) return {range:true};
    return word(value < 0n ? value + 2n ** 256n : value);
  }
  return {type:true};
}

/** The deployed code with every `immutableReferences` range filled from the Lean
 * immutables (H11670): `{code}`, `{invalid}` (an id without a Lean value, a type
 * outside v1, duplicate ids, a malformed or overlapping range) or `{mismatch}` (a value
 * outside its declared range). A Lean value with no reference is allowed: solc emits
 * none for an immutable runtime code never reads. */
export function fillImmutablesV2(object, immutableReferences, immutables) {
  check(typeof object === 'string' && /^([0-9a-f]{2})*$/.test(object), 'deployed object');
  if (!Array.isArray(immutables)) return {invalid:'Lean immutables are not a list'};
  const values = new Map(immutables.map(m => [String(m.id), m]));
  if (values.size !== immutables.length) return {invalid:'duplicate Lean immutable id'};
  const refs = Object.entries(immutableReferences ?? {});
  const missing = refs.filter(([id]) => !values.has(id)).map(([id]) => id);
  if (missing.length) return {invalid:'immutable without a Lean value: ' + missing.join(',')};
  const code = object.split(''), filled = new Set();
  for (const [id, ranges] of refs) {
    const {type, value} = values.get(id);
    const encoded = immutableWordV2(type, value);
    if (encoded.type) return {invalid:'immutable ' + id + ' of a type outside v1: ' + type};
    if (encoded.range) return {mismatch:'immutable ' + id + ' outside its declared range'};
    if (!Array.isArray(ranges)) return {invalid:'malformed immutable ranges for ' + id};
    for (const {start, length} of ranges) {
      if (!(Number.isInteger(start) && length === 32 && start >= 0 && (start + 32) * 2 <= object.length))
        return {invalid:'malformed immutable range for ' + id};
      for (let b = start; b < start + 32; b++) {
        if (filled.has(b)) return {invalid:'overlapping immutable ranges at byte ' + b};
        filled.add(b);
      }
      code.splice(start * 2, 64, ...encoded.word);
    }
  }
  return {code:code.join('')};
}

/** R1-R6 at one boundary (preconditions above). `context`: {target, sender,
 * senderBefore (BigInt), accountsBefore (addresses), deployed:{object,
 * immutableReferences, linkReferences}, timestamp (BigInt)}, and opt-in `immutables`
 * (the Lean values, `parseImmutablesV2`): without it a contract with
 * immutableReferences stays invalid, as before; with it R4 compares the code with every
 * range filled (`fillImmutablesV2`). */
export function checkStateRelationV2(layout, boundary, world, transient, context) {
  const target = relationAddress(context.target), sender = relationAddress(context.sender);
  check(typeof context.senderBefore === 'bigint' && typeof context.timestamp === 'bigint', 'relation context: BigInt fields');
  if (!Array.isArray(layout))
    return {status:'invalid', failures:[{relation:'L', kind:'invalid', reason:'no Lean layout derived'}], credit:'none', assumptions:[]};
  const out = relationCollect(boundary.storage, layout);
  const fail = (relation, kind, detail) => out.failures.push({relation, kind, ...detail});
  // Cells of the target, right-aligned in 32 bytes; a missing or empty cell is zero.
  const cells = new Map();
  for (const {key, bytes} of world.storage) {
    const [address, slot] = key.split('_');
    if (address !== target) continue;
    check(bytes.length <= 66, 'relation: storage cell longer than a word');
    cells.set(BigInt(slot), bytes.slice(2).padStart(64, '0'));
  }
  const cell = slot => cells.get(slot) ?? '0'.repeat(64);
  const span = (o, k) => [2 * (32 - o - k), 2 * (32 - o)];
  // KeccakSeparated on every enumerated preimage, and no byte owned twice.
  const rootEnd = layout.reduce((m, e) => { const end = BigInt(e.slot) + treeSlots(e.type); return end > m ? end : m; }, 0n);
  const regions = [...out.regions].sort((a, b) => (a.start < b.start ? -1 : a.start > b.start ? 1 : 0));
  regions.forEach((r, i) => {
    if (r.end > relationWord || r.start < rootEnd || (i > 0 && regions[i - 1].end > r.start))
      fail('R7', 'invalid', {path:r.path, reason:'hashed slots not separated (KeccakSeparated)'});
  });
  const owner = new Map();
  for (const o of out.obligations) {
    const [from, to] = span(o.offset, o.k);
    const used = owner.get(o.slot) ?? new Array(32).fill(false);
    for (let b = from / 2; b < to / 2; b++) {
      if (used[b]) fail('R7', 'invalid', {path:o.path, reason:'two obligations share a byte'});
      used[b] = true;
    }
    owner.set(o.slot, used);
    if (cell(o.slot).slice(from, to) !== o.bytes)
      fail('R1', 'mismatch', {path:o.path, slot:'0x' + o.slot.toString(16), lean:o.bytes, reference:cell(o.slot).slice(from, to)});
  }
  for (const p of out.probes) {
    const [from, to] = span(p.offset, p.k);
    if (/[^0]/.test(cell(p.slot).slice(from, to))) fail('R7', 'mismatch', {path:p.path, reason:'absent position reads nonzero'});
  }
  // R2: every nonzero byte of the target's storage is some obligation's.
  for (const [slot, value] of cells) {
    const used = owner.get(slot) ?? [];
    for (let b = 0; b < 32; b++)
      if (value.slice(2 * b, 2 * b + 2) !== '00' && !used[b])
        fail('R2', 'mismatch', {slot:'0x' + slot.toString(16), byte:31 - b, reason:'unexplained storage byte'});
  }
  // R3: funds.
  const live = new Map(world.accounts.filter(a => a.account !== null).map(a => [a.address, a.account]));
  const balance = a => BigInt(live.get(a)?.balance ?? '0');
  if (balance(target) !== boundary.selfBalance) fail('R3', 'mismatch', {reason:'target balance'});
  const net = new Map();
  for (const {address, amount} of boundary.net) {
    if (net.has(address)) fail('R3', 'invalid', {reason:'duplicate ledger address 0x' + address.toString(16)});
    net.set(address, amount);
  }
  for (const [address, amount] of net) {
    const expected = address === BigInt(sender) ? context.senderBefore - balance(sender) : 0n;
    if (amount !== expected) fail('R3', 'mismatch', {reason:'ledger entry 0x' + address.toString(16)});
  }
  if (!net.has(BigInt(sender)) && context.senderBefore !== balance(sender)) fail('R3', 'mismatch', {reason:'sender balance moved'});
  // R4: accounts and code.
  const expectedAccounts = new Set([...context.accountsBefore.map(relationAddress), target]);
  if (live.size !== expectedAccounts.size || [...live.keys()].some(a => !expectedAccounts.has(a)))
    fail('R4', 'mismatch', {reason:'unexplained accounts'});
  if (Object.keys(context.deployed.linkReferences ?? {}).length)
    fail('R4', 'invalid', {reason:'library linking is outside v1'});
  else if (Object.keys(context.deployed.immutableReferences ?? {}).length && context.immutables === undefined)
    fail('R4', 'invalid', {reason:'immutables need their Lean values (not yet exposed)'});
  else if (context.immutables !== undefined) {
    const filled = fillImmutablesV2(context.deployed.object, context.deployed.immutableReferences, context.immutables);
    if (filled.invalid) fail('R4', 'invalid', {reason:filled.invalid});
    else if (filled.mismatch) fail('R4', 'mismatch', {reason:filled.mismatch});
    else if (world.code.find(c => c.address === target)?.bytes !== '0x' + filled.code)
      fail('R4', 'mismatch', {reason:'deployed code with immutables'});
  } else {
    const code = world.code.find(c => c.address === target)?.bytes;
    if (code !== '0x' + context.deployed.object) fail('R4', 'mismatch', {reason:'deployed code'});
  }
  // R5: context under the profile (selfAddress excluded: no address(this) reads in v1).
  const tx = boundary.tx;
  if (tx.msgSender !== BigInt(sender)) fail('R5', 'mismatch', {reason:'msg.sender'});
  if (tx.msgValue !== 0n || tx.ext.length !== 0) fail('R5', 'invalid', {reason:'value transfer or external calls'});
  if (tx.timestamp !== context.timestamp) fail('R5', 'mismatch', {reason:'timestamp'});
  // R6: transient storage is zero at the boundary. The EVM clears it at depth 0
  // (postMessageCleanup) before the `after` snapshot, so on that snapshot R6 holds by
  // that definition, as the packet states; the check guards a changed supplier.
  if (transient === null || typeof transient !== 'object') fail('R6', 'invalid', {reason:'no transient capture'});
  else for (const [address, entries] of Object.entries(transient))
    for (const [key, value] of Object.entries(entries))
      if (/[^0]/.test(value.slice(2))) fail('R6', 'mismatch', {reason:'transient ' + address + ' ' + key});
  const status = out.failures.some(f => f.kind === 'invalid') ? 'invalid' : out.failures.length ? 'mismatch' : 'agree';
  return {status, failures:out.failures, credit:status === 'agree' ? 'partial' : 'none',
    assumptions:out.hashed ? ['keccak256 collision/second-preimage resistance'] : []};
}

const subsetLabel = /^(bool|address|address payable|u?int(8|16|24|32|40|48|56|64|72|80|88|96|104|112|120|128|136|144|152|160|168|176|184|192|200|208|216|224|232|240|248|256)|enum .+|struct .+|mapping\(.+\)|.+\[[0-9]*\])$/;

/** §1a by solc's own type names: every storage type is bool, uintN, intN, address,
 * an enum, or a struct, static or dynamic array or mapping of these. bytesN, string,
 * bytes, contract, interface, function and user-defined value types are outside v1
 * (an array or mapping is checked through its own element, key and value entries).
 * Transient roots are refused by `checkStateRelationV2`'s root count instead.
 * `admitted` or `invalid` with the offending types. */
export function checkSubsetV2(storageLayout) {
  const layout = rawRecord(storageLayout);
  const types = rawRecord(layout.types ?? {});
  const outside = Object.entries(types).filter(([, type]) => !subsetLabel.test(String(type.label)))
    .map(([id, type]) => ({type:id, label:String(type.label)}));
  return outside.length ? {status:'invalid', reason:'outside the v1 subset (§1a)', outside} : {status:'admitted'};
}

/** §3 vectors for the Lean replay of one reference sequence: step 0 is the creation,
 * then one call per signature (no arguments, static returns). Each reached call's
 * outcome becomes the vector's expectation, so the Lean replay stops (`broken`) at the
 * first call whose outcome differs; `compareStateSequenceV2` reads Lean's own outcome
 * from `observed`, never from these expectations. A call the reference did not complete
 * gets a placeholder: the comparison ends before it. */
export function stepVectorsV2(sequence, signatures) {
  // The Lean replay needs at least one vector: a creation-only sequence is not compared.
  check(Array.isArray(signatures) && signatures.length >= 1 && signatures.length === sequence.calls.length - 1 &&
    signatures.every(s => typeof s === 'string' && s.length > 0), 'step vectors: one signature per call after the creation');
  return signatures.map((signature, i) => {
    const step = sequence.reached[i + 1];
    const placeholder = {signature, args:[], failure:false, expected:[], revertBytes:[]};
    if (!step || (step.status !== 'succeeded' && step.status !== 'failed') || typeof step.returnData !== 'string')
      return placeholder;
    check(/^0x([0-9a-f]{2})*$/.test(step.returnData), 'step vectors: return data');
    const bytes = [...Buffer.from(step.returnData.slice(2), 'hex')];
    if (step.status === 'failed') return {...placeholder, failure:true, revertBytes:bytes};
    check(bytes.length % 32 === 0, 'step vectors: static returns only');
    const words = step.returnData.slice(2).match(/.{64}/g) ?? [];
    return {...placeholder, expected:words.map(w => BigInt('0x' + w).toString())};
  });
}

const stepInconclusive = new Set(['invalid', 'exhausted', 'interrupted']);

/** The return data a Lean outcome stands for: the revert bytes of a failed call, else
 * the 32-byte words of its typed return values (raw calls: their return bytes). */
function leanReturnData(lean) {
  const hex = bytes => '0x' + Buffer.from(bytes).toString('hex');
  check(typeof lean?.failed === 'boolean' && Array.isArray(lean.values) && Array.isArray(lean.revertBytes) &&
    [...lean.revertBytes, ...(lean.returnBytes ?? [])].every(n => Number.isInteger(n) && n >= 0 && n < 256), 'Lean outcome');
  if (lean.failed) { check(lean.values.length === 0, 'Lean outcome: values on a failed call'); return hex(lean.revertBytes); }
  if (lean.calldataBytes !== undefined) return hex(lean.returnBytes ?? []);
  return '0x' + lean.values.map(v => {
    check(typeof v === 'string' && /^(0|[1-9][0-9]*)$/.test(v) && BigInt(v) < 2n ** 256n, 'Lean outcome: word');
    return BigInt(v).toString(16).padStart(64, '0');
  }).join('');
}

/** §3 over one sequence on one deployment. `sequence` comes from
 * `observeReferenceSequenceV2` (step 0 the creation); `row` is the observed profile row
 * of the Lean replay of `stepVectorsV2(sequence, …)`; `layout` and `context` are those of
 * `checkStateRelationV2` (layout admitted, subset checked by the caller); `signatures`
 * those given to `stepVectorsV2`. Lean boundary k pairs with reference step k, and Lean
 * outcome k-1 with call k (checked by signature). At each step the outcome (status and return data) and
 * then R(σ_k, W_k) are compared. The first violation is the mismatch (`at`); later steps
 * are still reported but never credited; an inconclusive step ends the comparison. */
export function compareStateSequenceV2(layout, row, sequence, context, signatures) {
  check(Array.isArray(signatures) && signatures.length === sequence.calls.length - 1, 'compare: one signature per call');
  const steps = [];
  let at = null;
  // A reported mismatch stands: a later invalid or inconclusive step cannot hide it.
  const done = (status, extra = {}) => ({status: at !== null ? 'mismatch' : status, at, steps,
    credited:steps.slice(0, at ?? steps.length).filter(s => s.verdict === 'agree').length, ...extra});
  if (row?.context !== referenceProfileV2 || row.observer !== boundaryObserverV2 ||
      !Array.isArray(row.boundaries) || !Array.isArray(row.observed))
    return done('invalid', {reason:'not an observed profile row'});
  const leanStop = row.status === 'working' ? null : String(row.reason);
  // A finished replay reports every outcome and boundary: a missing one is a malformed row.
  const missing = () => { if (leanStop === null) { verdictInvalid('finished Lean row lacks this step'); return true; } return false; };
  let verdictInvalid;
  for (const [k, ref] of sequence.reached.entries()) {
    const step = {index:k, identity:ref.identity};
    steps.push(step);
    const verdict = (v, detail = {}) => { Object.assign(step, {verdict:v}, detail); if (v === 'mismatch' && at === null) at = k; };
    verdictInvalid = reason => verdict('invalid', {reason});
    if (stepInconclusive.has(ref.status) || ref.observation !== 'captured') {
      verdict('inconclusive', {reason:'reference step ' + (ref.observation === 'incomplete' ? 'incomplete' : ref.status)});
      return done('inconclusive');
    }
    if (k === 0) {
      if (ref.status !== 'succeeded' || !ref.created) {
        if (row.boundaries.length) { verdict('mismatch', {reason:'the reference creation failed'}); continue; }
        verdict('inconclusive', {reason:'creation failed on both sides'}); return done('inconclusive');
      }
    } else {
      const lean = row.observed[k - 1];
      if (lean === undefined && missing()) return done('invalid');
      if (lean === undefined) {
        // The Lean replay stopped before this call's outcome: only a model panic against
        // an ABI panic is inconclusive by §3; any other panic is a mismatch.
        if (leanStop !== null && /generic model panic/.test(leanStop)) {
          const panic = ref.status === 'failed' && ref.exception === 'revert' && /^0x4e487b71[0-9a-f]{64}$/.test(ref.returnData);
          verdict(panic ? 'inconclusive' : 'mismatch', {reason:'Lean panic'});
          return done(panic ? 'inconclusive' : 'mismatch');
        }
        verdict('inconclusive', {reason:'Lean stopped: ' + leanStop}); return done('inconclusive');
      }
      if (lean.signature !== signatures[k - 1]) {
        verdict('invalid', {reason:'Lean outcome for another call: ' + lean.signature}); return done('invalid');
      }
      let data;
      try { data = leanReturnData(lean); }
      catch (error) { verdict('invalid', {reason:String(error)}); return done('invalid'); }
      if (lean.failed !== (ref.status === 'failed') || data !== ref.returnData) {
        verdict('mismatch', {reason:'outcome', lean:{failed:lean.failed, returnData:data},
          reference:{status:ref.status, returnData:ref.returnData}});
        continue;
      }
      // An EVM failure other than revert has no Lean counterpart: a candidate for triage.
      if (ref.status === 'failed' && ref.exception !== 'revert') {
        verdict('mismatch', {reason:'triage: reference ' + ref.exception}); continue;
      }
    }
    const wire = row.boundaries[k];
    if (wire === undefined && missing()) return done('invalid');
    // A Lean deployment that reverted or panicked (`broken`) against a succeeded creation.
    if (wire === undefined && k === 0 && /unexpected default deployment failure/.test(leanStop)) {
      verdict('mismatch', {reason:'Lean deployment failed'}); return done('mismatch');
    }
    if (wire === undefined) { verdict('inconclusive', {reason:'Lean stopped: ' + leanStop}); return done('inconclusive'); }
    let relation;
    try {
      const after = ref.boundaries.after;
      relation = checkStateRelationV2(layout, parseBoundaryV2(wire), after.world, after.transient, context);
    } catch (error) { verdict('invalid', {reason:String(error)}); return done('invalid'); }
    if (relation.status === 'invalid') { verdict('invalid', {failures:relation.failures}); return done('invalid'); }
    verdict(relation.status, {failures:relation.failures, assumptions:relation.assumptions});
  }
  // Every Lean boundary pairs with a reached step: a longer Lean record is not this sequence.
  if (row.boundaries.length > sequence.reached.length)
    return done('invalid', {reason:'more Lean boundaries than reference steps'});
  // Every step agreed: only a finished replay may say so.
  if (leanStop !== null) return done('invalid', {reason:'a stopped Lean row reports every step'});
  return done('agree');
}
