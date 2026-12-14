#!/usr/bin/env node
/**
 * verify-foundry — make each refuted `verify --mode certified --json` row usable.
 *
 * For every refuted row it (a) replays the counterexample (arguments, msg fields,
 * storage pre-state) on the pinned solc 0.8.38 bytecode with the repository's
 * EthereumJS machine (scripts/evm-reference/replay.mjs, as scripts/differential-evm
 * uses it) and records agree/disagree, and (b) writes a Foundry test that sets
 * the pre-state, calls the function and asserts the specification the
 * counterexample violates (the test is expected to FAIL: it reproduces the bug).
 *
 * agree: the machine ends as the model's certificate predicts (post-storage or
 * halt) and the specification, evaluated on the machine's own observation, is
 * violated. Any other replay is a `disagree` (a model-versus-solc finding) or
 * `blocked` (a pre-state or clause this script cannot reproduce); both are
 * reported in `findings` and make the exit status nonzero. Nothing is hidden.
 *
 * Pending rows are listed as they are: falsifying stuck goals is parked (an open
 * gap, decision H10285), so no row becomes refuted here.
 * Running forge is optional (`--forge auto|skip`): skipped when absent.
 *
 * Usage: node scripts/verify-foundry.mjs (--input REPORT.json | --run FILE.sol...)
 *          --out DIR [--soljson DIR] [--forge auto|skip] [--lean-table]
 */
import {readFileSync, writeFileSync, mkdirSync, existsSync} from 'node:fs';
import {resolve, dirname, join, relative, basename} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createRequire} from 'node:module';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const sha = data => createHash('sha256').update(data).digest('hex');
export const COMPILER = {version:'0.8.38+commit.1835d247.Emscripten.clang',
  file:'soljson-v0.8.38+commit.1835d247.js',
  sha256:'6c74ffba0ea4cf9521e78b16052a98208770bb7677616de08ced239f4312d390'};
export class Blocked extends Error {}

/* ------------------------------------------------------------------ spec */

/** The `@custom:key` clauses of a NatSpec text. */
export function parseSpec(text = '') {
  const spec = {requires:[], ensures:[], tags:[]};
  for (const raw of text.split('\n')) {
    const m = raw.match(/@custom:key\s+(.*)$/);
    if (!m) continue;
    const body = m[1].trim();
    const clause = body.match(/^(requires|ensures)\s+(.*)$/);
    if (clause) spec[clause[1]].push(clause[2].trim());
    else spec.tags.push(body);
  }
  return spec;
}

const TOKEN = /\s*(\\old|\\result|0x[0-9a-fA-F]+|[0-9]+|[A-Za-z_$][A-Za-z0-9_$]*(?:\.[A-Za-z_$][A-Za-z0-9_$]*)?|<==>|==>|<->|->|==|!=|<=|>=|&&|\|\||[-+*/%<>!()])/y;

/** A clause as a tree. Anything outside the scalar fragment throws `Blocked`. */
export function parseExpr(src) {
  const tokens = [];
  TOKEN.lastIndex = 0;
  let at = 0;
  while (at < src.length) {
    if (/^\s*$/.test(src.slice(at))) break;
    TOKEN.lastIndex = at;
    const m = TOKEN.exec(src);
    if (!m) throw new Blocked(`unsupported clause syntax at '${src.slice(at).trim()}'`);
    tokens.push(m[1]); at = TOKEN.lastIndex;
  }
  let i = 0;
  const peek = () => tokens[i], next = () => tokens[i++];
  const expect = t => { if (next() !== t) throw new Blocked(`expected '${t}' in '${src}'`); };
  const levels = [['<->','<==>'], ['->','==>'], ['||'], ['&&'], ['==','!='], ['<','<=','>','>='], ['+','-'], ['*','/','%']];
  const binary = level => {
    if (level === levels.length) return unary();
    if (level === 1) { // implication associates to the right
      const left = binary(2);
      if (levels[1].includes(peek())) { next(); return {op:'->', a:left, b:binary(1)}; }
      return left;
    }
    let left = binary(level + 1);
    while (levels[level].includes(peek())) {
      const op = next();
      left = {op:op === '<==>' ? '<->' : op, a:left, b:binary(level + 1)};
    }
    return left;
  };
  const unary = () => {
    const t = peek();
    if (t === '!' || t === '-') { next(); return {op:t === '!' ? 'not' : 'neg', a:unary()}; }
    return primary();
  };
  const primary = () => {
    const t = next();
    if (t === undefined) throw new Blocked(`truncated clause '${src}'`);
    if (t === '(') { const e = binary(0); expect(')'); return e; }
    if (/^(0x[0-9a-fA-F]+|[0-9]+)$/.test(t)) return {op:'num', v:BigInt(t)};
    if (t === 'true' || t === 'false') return {op:'bool', v:t === 'true'};
    if (t === '\\result') return {op:'result'};
    if (t === '\\old') { expect('('); const e = binary(0); expect(')'); return {op:'old', a:e}; }
    if (['msg.sender', 'msg.value', 'block.timestamp'].includes(t)) return {op:'env', name:t};
    if (t.includes('.') || t.startsWith('\\')) throw new Blocked(`unsupported clause term '${t}'`);
    if (peek() === '(') throw new Blocked(`unsupported clause call '${t}('`);
    if (!/^[A-Za-z_$]/.test(t)) throw new Blocked(`unsupported clause token '${t}'`);
    return {op:'name', name:t};
  };
  const tree = binary(0);
  if (i !== tokens.length) throw new Blocked(`trailing clause input in '${src}'`);
  return tree;
}

const truncDiv = (a, b) => { if (b === 0n) throw new Blocked('division by zero in a clause'); return a / b; };
/** Mathematical integers, as the model reads a clause. */
export function evalExpr(e, env, old = false) {
  const num = x => { if (typeof x !== 'bigint') throw new Blocked('a clause compares a Boolean as a number'); return x; };
  const bool = x => { if (typeof x !== 'boolean') throw new Blocked('a clause uses a number as a Boolean'); return x; };
  const ev = x => evalExpr(x, env, old);
  switch (e.op) {
    case 'num': case 'bool': return e.v;
    case 'result': if (env.result === undefined) throw new Blocked('\\result without a return value'); return env.result;
    case 'old': return evalExpr(e.a, env, true);
    case 'env': return env.tx[e.name];
    case 'name': {
      if (e.name in env.args) return env.args[e.name];
      if (e.name in env.returns) return env.returns[e.name];
      const st = old ? env.pre : env.post;
      if (e.name in st) return st[e.name];
      throw new Blocked(`unknown clause name '${e.name}'`);
    }
    case 'not': return !bool(ev(e.a));
    case 'neg': return -num(ev(e.a));
    case '+': return num(ev(e.a)) + num(ev(e.b));
    case '-': return num(ev(e.a)) - num(ev(e.b));
    case '*': return num(ev(e.a)) * num(ev(e.b));
    case '/': return truncDiv(num(ev(e.a)), num(ev(e.b)));
    case '%': { const b = num(ev(e.b)); if (b === 0n) throw new Blocked('modulo by zero in a clause'); return num(ev(e.a)) % b; }
    case '<': return num(ev(e.a)) < num(ev(e.b));
    case '<=': return num(ev(e.a)) <= num(ev(e.b));
    case '>': return num(ev(e.a)) > num(ev(e.b));
    case '>=': return num(ev(e.a)) >= num(ev(e.b));
    case '==': case '!=': {
      const a = ev(e.a), b = ev(e.b);
      if (typeof a !== typeof b) throw new Blocked('a clause compares values of different types');
      return (a === b) === (e.op === '==');
    }
    case '&&': return bool(ev(e.a)) && bool(ev(e.b));
    case '||': return bool(ev(e.a)) || bool(ev(e.b));
    case '->': return !bool(ev(e.a)) || bool(ev(e.b));
    case '<->': return bool(ev(e.a)) === bool(ev(e.b));
  }
  throw new Blocked('unsupported clause node ' + e.op);
}

/** A clause as a Solidity expression over the test's locals. */
export function toSolidity(e, names, old = false) {
  const go = x => toSolidity(x, names, old);
  switch (e.op) {
    case 'num': return e.v.toString();
    case 'bool': return String(e.v);
    case 'result': if (!names.result) throw new Blocked('\\result without a return value'); return names.result;
    case 'old': return toSolidity(e.a, names, true);
    case 'env': return {'msg.sender':'sender', 'msg.value':'value', 'block.timestamp':'timestamp'}[e.name];
    case 'name': {
      if (names.args.has(e.name)) return 'arg_' + e.name;
      if (names.returns.has(e.name)) return 'ret_' + e.name;
      if (names.storage.has(e.name)) return (old ? 'pre_' : 'post_') + e.name;
      throw new Blocked(`unknown clause name '${e.name}'`);
    }
    case 'not': return `!(${go(e.a)})`;
    case 'neg': return `-(${go(e.a)})`;
    case '->': return `(!(${go(e.a)}) || (${go(e.b)}))`;
    case '<->': return `((${go(e.a)}) == (${go(e.b)}))`;
    default: return `(${go(e.a)} ${e.op} ${go(e.b)})`;
  }
}

/* --------------------------------------------------------------- values */

/** `name = value; …` as the certificate prints a primitive storage. */
export function parseStorageLine(line = '') {
  const out = {};
  for (const part of line.split(';').map(s => s.trim()).filter(Boolean)) {
    const m = part.match(/^([A-Za-z_$][A-Za-z0-9_$]*) = (-?[0-9]+|true|false)$/);
    if (!m) throw new Blocked(`unsupported storage entry '${part}'`);
    out[m[1]] = m[2];
  }
  return out;
}

/** A solc type label read as a primitive: kind and bit width. */
export function primitive(label) {
  if (label === 'bool') return {kind:'bool', bits:8};
  if (label === 'address' || label === 'address payable') return {kind:'address', bits:160};
  let m = label.match(/^uint(\d*)$/); if (m) return {kind:'uint', bits:Number(m[1] || 256)};
  m = label.match(/^int(\d*)$/); if (m) return {kind:'int', bits:Number(m[1] || 256)};
  m = label.match(/^enum /); if (m) return {kind:'uint', bits:8};
  throw new Blocked(`unsupported primitive type '${label}'`);
}

/** A printed value at a solc type: its unsigned word, or `Blocked` if out of range. */
export function toWord(type, text) {
  const t = primitive(type);
  if (t.kind === 'bool') {
    if (text !== 'true' && text !== 'false') throw new Blocked(`'${text}' is not a bool`);
    return text === 'true' ? 1n : 0n;
  }
  const v = BigInt(text);
  if (t.kind === 'int') {
    const lo = -(1n << BigInt(t.bits - 1)), hi = (1n << BigInt(t.bits - 1)) - 1n;
    if (v < lo || v > hi) throw new Blocked(`${text} is outside ${type}`);
    return BigInt.asUintN(t.bits, v);
  }
  if (v < 0n || v >= (1n << BigInt(t.bits))) throw new Blocked(`${text} is outside ${type}`);
  return v;
}
export function fromWord(type, word) {
  const t = primitive(type);
  const w = BigInt.asUintN(t.bits, word);
  if (t.kind === 'bool') return w !== 0n;
  if (t.kind === 'int') return BigInt.asIntN(t.bits, w);
  return w;
}
const show = v => typeof v === 'boolean' ? String(v) : v.toString();

/** Storage words for a primitive pre-state over solc's storage layout. */
export function encodeStorage(layout, values) {
  const words = new Map();
  for (const name of Object.keys(values)) if (!layout.storage.some(s => s.label === name))
    throw new Blocked(`model storage '${name}' is not in the solc layout`);
  for (const s of layout.storage) {
    const type = layout.types[s.type];
    if (type.encoding !== 'inplace') throw new Blocked(`storage '${s.label}' is not a primitive`);
    const slot = BigInt(s.slot), word = words.get(slot) ?? 0n;
    const v = values[s.label] === undefined ? 0n : toWord(type.label, values[s.label]);
    words.set(slot, word | (v << BigInt(8 * s.offset)));
  }
  return words;
}
export function decodeStorage(layout, words) {
  const out = {};
  for (const s of layout.storage) {
    const type = layout.types[s.type];
    const word = (words.get(BigInt(s.slot)) ?? 0n) >> BigInt(8 * s.offset);
    out[s.label] = fromWord(type.label, word & ((1n << BigInt(8 * Number(type.numberOfBytes))) - 1n));
  }
  return out;
}

const hex32 = v => v.toString(16).padStart(64, '0');
/** Static ABI head encoding of primitive arguments. */
export function abiEncode(types, words) { return types.map((t, i) => { primitive(t); return hex32(words[i]); }).join(''); }
export function abiDecode(types, hex) {
  const clean = hex.replace(/^0x/, '');
  if (clean.length < 64 * types.length) throw new Blocked('short return data');
  return types.map((t, i) => fromWord(t, BigInt('0x' + clean.slice(64 * i, 64 * i + 64))));
}

/* -------------------------------------------------------------- compile */

export function soljsonPath(dir) {
  const candidates = [dir, process.env.SOLJSON_DIR, join(ROOT, '../solkey/keyext.solidity.core/build/soljson'),
    join(process.env.HOME ?? '', '.cache/solidity-lean/soljson')].filter(Boolean).map(d => join(resolve(d), COMPILER.file));
  for (const path of candidates) if (existsSync(path)) {
    if (sha(readFileSync(path)) !== COMPILER.sha256) throw new Error(`${path} does not have the pinned sha256`);
    return path;
  }
  return null;
}

/** Compile one source with the pinned solc 0.8.38: ABI, bytecode, layout, AST. */
export function compileSource(path, compilerPath) {
  const solc = createRequire(import.meta.url)(compilerPath);
  const compile = solc.cwrap('solidity_compile', 'string', ['string', 'number', 'number']);
  const name = basename(path);
  const input = {language:'Solidity', sources:{[name]:{content:readFileSync(path, 'utf8')}},
    settings:{evmVersion:'osaka', optimizer:{enabled:false, runs:200}, metadata:{appendCBOR:false},
      outputSelection:{'*':{'':['ast'], '*':['abi', 'evm.bytecode.object', 'evm.deployedBytecode.object',
        'evm.methodIdentifiers', 'storageLayout']}}}};
  const out = JSON.parse(compile(JSON.stringify(input), 0, 0));
  const errors = (out.errors ?? []).filter(e => e.severity === 'error');
  if (errors.length) throw new Error('solc: ' + errors.map(e => e.formattedMessage ?? e.message).join('\n'));
  return {name, ast:out.sources[name].ast, contracts:out.contracts[name], inputSha256:sha(JSON.stringify(input))};
}

/** The function a row names, with its spec, ABI entry and signature. */
export function locate(compiled, row) {
  const definition = compiled.ast.nodes.find(n => n.nodeType === 'ContractDefinition' && n.name === row.contract);
  const artifact = compiled.contracts[row.contract];
  if (!definition || !artifact) throw new Blocked(`contract ${row.contract} is not in the compiled source`);
  const fn = definition.nodes.find(n => n.nodeType === 'FunctionDefinition' && n.id === row.sourceId) ??
    definition.nodes.find(n => n.nodeType === 'FunctionDefinition' && n.name === row.function);
  if (!fn) throw new Blocked(`function ${row.function} is not in ${row.contract}`);
  const abi = artifact.abi.find(e => e.type === 'function' && e.name === fn.name &&
    e.inputs.length === fn.parameters.parameters.length);
  if (!abi) throw new Blocked(`function ${fn.name} has no external ABI entry`);
  const signature = `${abi.name}(${abi.inputs.map(i => i.type).join(',')})`;
  return {fn, abi, signature, selector:artifact.evm.methodIdentifiers[signature], artifact,
    spec:parseSpec(fn.documentation?.text ?? '')};
}

/* --------------------------------------------------------------- replay */

const PANIC = '4e487b71';
const ZERO = 0n;
/** The pre-state a certified counterexample names, as machine words. */
export function plan(row, located) {
  const w = row.counterexample;
  if (!w || w.certified !== true) throw new Blocked('the row carries no certified counterexample');
  if ((w.initialLedger ?? []).length) throw new Blocked('a nonempty model ledger has no EVM pre-state');
  if ((w.transaction?.ext ?? []).length) throw new Blocked('external responses are not replayed');
  const {abi, artifact} = located;
  const byIndex = new Map(), byName = new Map();
  for (const a of w.arguments ?? []) {
    if (Number.isSafeInteger(a.paramIndex)) byIndex.set(a.paramIndex, a);
    byName.set(a.sourceName ?? a.modelName, a);
  }
  const args = abi.inputs.map((input, i) => {
    const a = byIndex.get(i) ?? byName.get(input.name);
    if (!a) throw new Blocked(`no counterexample value for argument ${input.name || i}`);
    return {name:input.name || `a${i}`, type:input.type, text:String(a.value), word:toWord(input.type, String(a.value))};
  });
  const tx = w.transaction ?? {};
  const sender = BigInt(tx.msgSender ?? '0'), self = BigInt(tx.selfAddress ?? '0');
  const value = BigInt(tx.msgValue ?? '0'), timestamp = BigInt(tx.timestamp ?? '0'), balance = BigInt(w.initialBalance ?? '0');
  for (const [k, v] of [['msg.sender', sender], ['address(this)', self]]) if (v >= (1n << 160n)) throw new Blocked(`${k} exceeds 160 bits`);
  if (self === sender) throw new Blocked('address(this) equals msg.sender');
  if (self >= 1n && self <= 0x11n || self === 0x100n) throw new Blocked('address(this) is a precompile');
  if (value > ZERO && abi.stateMutability !== 'payable') throw new Blocked('msg.value on a non-payable function');
  const layout = artifact.storageLayout;
  const pre = parseStorageLine(w.initialStorage ?? '');
  return {args, sender, self, value, timestamp, balance, layout, pre, words:encodeStorage(layout, pre),
    outcome:w.outcome ?? null};
}

/** Classify returned bytes as success, panic(code), or revert. */
export function classify(failed, data) {
  const hex = data.replace(/^0x/, '');
  if (!failed) return {kind:'success'};
  if (hex.startsWith(PANIC) && hex.length === 8 + 64) return {kind:'panic', code:Number(BigInt('0x' + hex.slice(8)))};
  return {kind:'revert', data:'0x' + hex};
}

/** Run one plan on a fresh reference machine. */
export async function execute(p, located, machineFactory) {
  const require = createRequire(new URL('./evm-reference/package.json', import.meta.url));
  const {Account, createAddressFromString, hexToBytes, bytesToHex} = require('@ethereumjs/util');
  const vm = await machineFactory();
  const sm = vm.evm.stateManager;
  const address = n => createAddressFromString('0x' + n.toString(16).padStart(40, '0'));
  const deployed = await vm.call({data:hexToBytes('0x' + located.artifact.evm.bytecode.object)});
  if (deployed.result.execResult.exceptionError || !deployed.result.createdAddress)
    throw new Blocked('default deployment failed: ' + (deployed.result.execResult.exceptionError?.error ?? 'no address'));
  const code = await sm.getCode(deployed.result.createdAddress);
  const self = address(p.self), sender = address(p.sender);
  await sm.putAccount(self, new Account(0n, p.balance));
  await sm.putCode(self, code);
  for (const [slot, word] of p.words) if (word !== 0n)
    await sm.putStorage(self, hexToBytes('0x' + hex32(slot)), hexToBytes('0x' + hex32(word)));
  const senderAccount = await sm.getAccount(sender);
  await sm.putAccount(sender, new Account(senderAccount?.nonce ?? 0n, p.value + 10n ** 18n));
  const header = {number:0n, coinbase:address(0n), timestamp:p.timestamp, difficulty:0n,
    prevRandao:new Uint8Array(32), gasLimit:30_000_000n, baseFeePerGas:undefined, slotNumber:0n, getBlobGasPrice:() => undefined};
  const data = located.selector + abiEncode(p.args.map(a => a.type), p.args.map(a => a.word));
  const {result} = await vm.call({to:self, caller:sender, origin:sender, value:p.value,
    block:{header}, data:hexToBytes('0x' + data)});
  const e = result.execResult, error = e.exceptionError?.error;
  if (error && error !== 'revert') throw new Blocked('unadapted machine halt: ' + error);
  const returnData = bytesToHex(e.returnValue);
  const words = new Map();
  for (const slot of p.words.keys()) {
    const bytes = await sm.getStorage(self, hexToBytes('0x' + hex32(slot)));
    words.set(slot, bytes.length ? BigInt(bytesToHex(bytes)) : 0n);
  }
  const halt = classify(!!error, returnData);
  const outputs = located.abi.outputs.map(o => o.type);
  return {halt, returnData, returns:halt.kind === 'success' ? abiDecode(outputs, returnData) : null,
    post:decodeStorage(p.layout, words)};
}

/** Does the machine end as the certificate's outcome says? */
export function matchesOutcome(outcome, observed) {
  if (!outcome) throw new Blocked('the certificate predicts no outcome to compare with');
  const reasons = [];
  if (outcome.kind === 'postStorage') {
    if (observed.halt.kind !== 'success') reasons.push(`model returns, machine halts with ${observed.halt.kind}`);
    else for (const [name, text] of Object.entries(parseStorageLine(outcome.storage))) {
      if (!(name in observed.post)) reasons.push(`post-storage ${name} is not in the layout`);
      else if (show(observed.post[name]) !== text) reasons.push(`post-storage ${name}: model ${text}, machine ${show(observed.post[name])}`);
    }
  } else if (outcome.kind === 'halt') {
    const h = outcome.halt;
    const kind = observed.halt.kind;
    if (h === 'revert') { if (kind !== 'revert' || observed.halt.data !== '0x') reasons.push(`model reverts, machine ${kind}${kind === 'revert' ? ' with data ' + observed.halt.data : ''}`); }
    else if (h.startsWith('panic')) { if (kind !== 'panic' || observed.halt.code !== 1) reasons.push(`model fails an assert, machine ${kind}${kind === 'panic' ? ' 0x' + observed.halt.code.toString(16) : ''}`); }
    else if (h.startsWith('revert with data ')) { if (kind === 'success' || observed.returnData !== h.slice(17)) reasons.push(`model reverts with ${h.slice(17)}, machine ${kind} ${observed.returnData}`); }
    else throw new Blocked(`unadapted model halt '${h}'`);
  } else throw new Blocked(`unadapted model outcome '${outcome.kind}'`);
  return {checked:true, same:reasons.length === 0, reasons};
}

/** The clause environment of a replay: arguments, returns, pre/post storage, tx. */
function environment(p, located, observed) {
  const args = {}, returns = {};
  p.args.forEach(a => { args[a.name] = fromWord(a.type, a.word); });
  let result;
  if (observed?.returns) located.abi.outputs.forEach((o, i) => {
    if (i === 0) result = observed.returns[0];
    if (o.name) returns[o.name] = observed.returns[i];
  });
  const pre = {};
  for (const s of p.layout.storage) pre[s.label] = fromWord(p.layout.types[s.type].label,
    (p.words.get(BigInt(s.slot)) ?? 0n) >> BigInt(8 * s.offset) & ((1n << BigInt(8 * Number(p.layout.types[s.type].numberOfBytes))) - 1n));
  return {args, returns, result, pre, post:observed?.post ?? pre,
    tx:{'msg.sender':p.sender, 'msg.value':p.value, 'block.timestamp':p.timestamp}};
}

/** Evaluate the obligation on the machine's observation: violated or not, and which clause. */
export function judge(located, p, observed) {
  const {spec} = located;
  const env = environment(p, located, observed);
  const requires = spec.requires.map(c => ({clause:c, holds:evalExpr(parseExpr(c), {...env, post:env.pre})}));
  if (requires.some(r => r.holds !== true)) return {premises:false, violated:false, clauses:requires.filter(r => !r.holds).map(r => 'requires ' + r.clause)};
  if (observed.halt.kind === 'panic' && observed.halt.code === 1) return {premises:true, violated:true, clauses:['assert']};
  if (observed.halt.kind !== 'success') return {premises:true, violated:false, clauses:[]};
  const failed = spec.ensures.filter(c => evalExpr(parseExpr(c), env) !== true);
  return {premises:true, violated:failed.length > 0, clauses:failed.map(c => 'ensures ' + c)};
}

/** A clause evaluated as the generated Foundry test evaluates it: Solidity's
static types and checked arithmetic at each operand's width. `Blocked` when the
clause does not compile there or a subterm leaves its type's range (the test
would then fail by its own panic, not by the specification); otherwise the
value equals `evalExpr`'s. */
export function solidityClause(e, types, env, old = false) {
  const go = x => solidityClause(x, types, env, old);
  const typed = (label, v) => {
    if (label === undefined) throw new Blocked('a clause name has no Solidity type');
    const t = primitive(label);
    return {v, t:t.kind === 'bool' ? 'bool' : t.kind === 'address' ? 'addr' : t.kind, bits:t.bits};
  };
  const fits = r => {
    if (r.t === 'uint' && (r.v < 0n || r.v >= (1n << BigInt(r.bits)))) throw new Blocked(`a clause subterm leaves uint${r.bits} in the Foundry test`);
    if (r.t === 'int' && (r.v < -(1n << BigInt(r.bits - 1)) || r.v >= (1n << BigInt(r.bits - 1)))) throw new Blocked(`a clause subterm leaves int${r.bits} in the Foundry test`);
    return r;
  };
  const join = (a, b) => {
    if (a.t === 'lit' && b.t === 'lit') return {t:'lit', bits:0};
    if (a.t === 'lit' || b.t === 'lit') { const [n, l] = a.t === 'lit' ? [b, a] : [a, b]; if (!['uint', 'int'].includes(n.t)) throw new Blocked('a clause mixes a literal with a non-number'); fits({...n, v:l.v}); return n; }
    if (a.t !== b.t || !['uint', 'int'].includes(a.t)) throw new Blocked('a clause mixes Solidity types the test cannot compile');
    return {t:a.t, bits:Math.max(a.bits, b.bits)};
  };
  const arith = (a, b, v) => { const t = join(a, b); return t.t === 'lit' ? {v, t:'lit', bits:0} : fits({...t, v}); };
  switch (e.op) {
    case 'num': return {v:e.v, t:'lit', bits:0};
    case 'bool': return {v:e.v, t:'bool'};
    case 'result': return typed(types.result, env.result);
    case 'old': return solidityClause(e.a, types, env, true);
    case 'env': return e.name === 'msg.sender' ? {v:env.tx[e.name], t:'addr', bits:160} : {v:env.tx[e.name], t:'uint', bits:256};
    case 'name': {
      if (e.name in env.args) return typed(types.args[e.name], env.args[e.name]);
      if (e.name in env.returns) return typed(types.returns[e.name], env.returns[e.name]);
      return typed(types.storage[e.name], (old ? env.pre : env.post)[e.name]);
    }
    case 'not': { const a = go(e.a); if (a.t !== 'bool') throw new Blocked('! on a number'); return {v:!a.v, t:'bool'}; }
    case 'neg': { const a = go(e.a); if (a.t === 'lit') return {v:-a.v, t:'lit', bits:0}; if (a.t !== 'int') throw new Blocked('unary minus on a non-int does not compile'); return fits({...a, v:-a.v}); }
    case '+': case '-': case '*': case '/': case '%': {
      const a = go(e.a), b = go(e.b);
      if ((e.op === '/' || e.op === '%') && b.v === 0n) throw new Blocked('division by zero in a clause');
      const v = {'+':a.v + b.v, '-':a.v - b.v, '*':a.v * b.v, '/':a.v / b.v, '%':a.v % b.v}[e.op];
      return arith(a, b, v);
    }
    case '<': case '<=': case '>': case '>=': {
      const a = go(e.a), b = go(e.b); join(a, b);
      return {v:{'<':a.v < b.v, '<=':a.v <= b.v, '>':a.v > b.v, '>=':a.v >= b.v}[e.op], t:'bool'};
    }
    case '==': case '!=': {
      const a = go(e.a), b = go(e.b);
      if (!(a.t === b.t && (a.t === 'bool' || a.t === 'addr'))) join(a, b);
      return {v:(a.v === b.v) === (e.op === '=='), t:'bool'};
    }
    default: {
      const a = go(e.a), b = go(e.b);
      if (a.t !== 'bool' || b.t !== 'bool') throw new Blocked('a Boolean connective over numbers');
      return {v:{'&&':a.v && b.v, '||':a.v || b.v, '->':!a.v || b.v, '<->':a.v === b.v}[e.op], t:'bool'};
    }
  }
}

/** Check every `ensures` clause reads in the Foundry test as it does over the integers. */
export function foundryClausesSound(located, p, observed) {
  if (observed.halt.kind !== 'success') return;
  const env = environment(p, located, observed);
  const types = {args:Object.fromEntries(p.args.map(a => [a.name, a.type])),
    returns:Object.fromEntries(located.abi.outputs.filter(o => o.name).map(o => [o.name, o.type])),
    storage:Object.fromEntries(p.layout.storage.map(s => [s.label, p.layout.types[s.type].label])),
    result:located.abi.outputs[0]?.type};
  for (const c of located.spec.ensures) {
    const r = solidityClause(parseExpr(c), types, env);
    if (r.v !== evalExpr(parseExpr(c), env)) throw new Blocked(`'${c}' reads differently in the Foundry test`);
  }
}

/* -------------------------------------------------------------- foundry */

const solType = t => t === 'address payable' ? 'address' : t;
const cast = (type, expr) => {
  const t = primitive(type);
  if (t.kind === 'bool') return `(${expr}) != 0`;
  if (t.kind === 'address') return `address(uint160(${expr}))`;
  if (t.kind === 'int') return `int${t.bits}(uint${t.bits}(${expr}))`;
  return `uint${t.bits}(${expr})`;
};
const literal = (type, text) => {
  const t = primitive(type);
  if (t.kind === 'address') return `address(uint160(${text}))`;
  if (t.kind === 'int' && text.startsWith('-')) return `int${t.bits}(${text})`;
  return text;
};

/** A self-contained Foundry test reproducing one counterexample. */
export function foundryTest(row, located, p, sourceImport) {
  const {spec, signature, fn} = located;
  const contract = row.contract, name = located.abi.name;
  const outputs = located.abi.outputs;
  const names = {args:new Set(p.args.map(a => a.name)), returns:new Set(outputs.filter(o => o.name).map(o => o.name)),
    storage:new Set(p.layout.storage.map(s => s.label)), result:outputs.length ? 'ret_0' : null};
  const reads = (prefix) => p.layout.storage.map(s => {
    const type = p.layout.types[s.type];
    const mask = ((1n << BigInt(8 * Number(type.numberOfBytes))) - 1n).toString();
    return `    ${solType(type.label)} ${prefix}${s.label} = ${cast(type.label, `(uint256(vm.load(self, bytes32(uint256(${s.slot})))) >> ${8 * s.offset}) & ${mask}`)};`;
  }).join('\n');
  const stores = [...p.words].filter(([, w]) => w !== 0n)
    .map(([slot, w]) => `    vm.store(self, bytes32(uint256(${slot})), bytes32(uint256(0x${hex32(w)})));`).join('\n');
  const decl = p.args.map(a => `    ${solType(a.type)} arg_${a.name} = ${literal(a.type, fromWord(a.type, a.word).toString())};`).join('\n');
  const call = `abi.encodeWithSignature(${JSON.stringify(signature)}${p.args.map(a => ', arg_' + a.name).join('')})`;
  const decode = outputs.length ? `    (${outputs.map((o, i) => `${solType(o.type)} ret_${o.name || i}`).join(', ')}) = abi.decode(ret, (${outputs.map(o => solType(o.type)).join(', ')}));\n` +
    (outputs[0].name ? `    ${solType(outputs[0].type)} ret_0 = ret_${outputs[0].name};\n` : '') : '';
  const asserts = spec.ensures.map(c => `    check(${toSolidity(parseExpr(c), names)}, ${JSON.stringify('ensures ' + c)});`).join('\n');
  const requires = spec.requires.map(c => `    // requires ${c}: holds on this pre-state (checked by the replay)`).join('\n');
  const testName = `${contract}_${name}_Counterexample`;
  return `// SPDX-License-Identifier: MIT
// Generated by scripts/verify-foundry.mjs from a certified counterexample
// (${row.counterexample.certificateDeclaration ?? 'certificate'}). Expected to FAIL:
// it asserts ${contract}.${fn.name}'s specification on the counterexample's pre-state.
pragma solidity ^0.8.34;

import {${contract}} from ${JSON.stringify(sourceImport)};

interface Vm {
  function store(address target, bytes32 slot, bytes32 value) external;
  function load(address target, bytes32 slot) external view returns (bytes32);
  function etch(address target, bytes calldata code) external;
  function deal(address account, uint256 amount) external;
  function warp(uint256 timestamp) external;
  function prank(address sender) external;
}

contract ${testName} {
  Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

  function check(bool holds, string memory clause) internal pure {
    require(holds, clause);
  }

  function test_${name}_counterexample() public {
    address self = address(uint160(${p.self}));
    address sender = address(uint160(${p.sender}));
    uint256 value = ${p.value};
    uint256 timestamp = ${p.timestamp};
    vm.etch(self, address(new ${contract}()).code);
    vm.deal(self, ${p.balance});
${stores}
    vm.deal(sender, value);
    vm.warp(timestamp);
${decl}
${requires}
${reads('pre_')}
    vm.prank(sender);
    (bool ok, bytes memory ret) = self.call{value: value}(${call});
    // A failed assert (Panic 0x01) violates the obligation; any other revert does not.
    if (!ok) {
      check(!(ret.length == 36 && bytes4(ret) == bytes4(0x4e487b71) && uint256(bytes32(slice4(ret))) == 1), "assert");
      return;
    }
${decode}${reads('post_')}
${asserts}
  }

  function slice4(bytes memory data) internal pure returns (bytes memory out) {
    out = new bytes(data.length - 4);
    for (uint256 i = 0; i < out.length; i++) out[i] = data[i + 4];
  }
}
`.replace(/\n\n\n+/g, '\n\n');
}

/* ----------------------------------------------------------------- rows */

/** Replay one refuted row: agree, disagree (a finding) or blocked. */
export async function replayRow(row, compiled, machineFactory, out, sourceImport) {
  const record = {source:row.source, contract:row.contract, function:row.function, signature:row.signature ?? null,
    status:row.status, certified:row.counterexample?.certified === true,
    certificateDeclaration:row.counterexample?.certificateDeclaration ?? null};
  try {
    const located = locate(compiled, row);
    const p = plan(row, located);
    const observed = await execute(p, located, machineFactory);
    const predicted = matchesOutcome(p.outcome, observed);
    const verdict = judge(located, p, observed);
    const reasons = [...predicted.reasons];
    if (!verdict.premises) reasons.push('the replayed pre-state does not meet the premise: ' + verdict.clauses.join('; '));
    else if (!verdict.violated) reasons.push('the machine run satisfies the specification');
    // The Foundry test is written only where its assertion reads as the replay's.
    let testPath = null, foundryBlocked;
    try {
      foundryClausesSound(located, p, observed);
      const test = foundryTest(row, located, p, sourceImport);
      testPath = join(out, `${row.contract}.${located.abi.name}.t.sol`);
      writeFileSync(testPath, test);
    } catch (error) { if (!(error instanceof Blocked)) throw error; foundryBlocked = error.message; }
    return {...record, ...(foundryBlocked ? {foundryBlocked} : {}), replay:{status:reasons.length ? 'disagree' : 'agree', reasons, outcomeChecked:predicted.checked,
      specViolated:verdict.premises && verdict.violated, violated:verdict.clauses,
      observed:{halt:observed.halt, returns:observed.returns?.map(show) ?? null,
        postStorage:Object.fromEntries(Object.entries(observed.post).map(([k, v]) => [k, show(v)]))}},
      foundryTest:testPath};
  } catch (error) {
    if (!(error instanceof Blocked)) throw error;
    return {...record, replay:{status:'blocked', reasons:[error.message], specViolated:null}, foundryTest:null};
  }
}

/** A forge run fails as expected only by the specification's own check:
a revert reason naming an `ensures` clause or the failed `assert`. */
export function failedBySpec(status, output) {
  return status !== 0 && /\[FAIL[^\]\n]*(?:ensures |assert)/.test(output);
}

/** Run forge on the tests of `agree` rows when it is installed; every one must fail by its spec. */
export function runForge(out, tests) {
  const which = spawnSync('forge', ['--version'], {encoding:'utf8'});
  if (which.error || which.status !== 0) return {status:'skipped', reason:'forge is not installed'};
  const results = tests.map(path => {
    const r = spawnSync('forge', ['test', '--root', out, '--match-path', relative(out, path)], {encoding:'utf8', timeout:600000});
    return {test:path, exit:r.status, failedAsExpected:failedBySpec(r.status, (r.stdout ?? '') + (r.stderr ?? ''))};
  });
  return {status:'ran', results};
}

/** Lean rows for Solidity/Goals/CounterexamplesReplayed.lean. */
export function leanTable(rows) {
  const s = x => JSON.stringify(x);
  const verdict = v => ({refuted:'.refuted', proved:'.proved', pending:'.pending'})[v] ?? '.other';
  return rows.map(r => {
    const replay = r.replay && r.replay.status !== undefined && r.status === 'refuted'
      ? `some ⟨${r.replay.status === 'agree' ? 'true' : 'false'}, ${r.replay.specViolated === true ? 'true' : 'false'}, ${s(r.foundryTest ? basename(r.foundryTest) : '')}⟩`
      : 'none';
    return `  ⟨${s(basename(r.source ?? ''))}, ${s(r.contract)}, ${s(r.function)}, ${verdict(r.status)}, ${r.certified ? 'true' : 'false'}, ${replay}⟩`;
  }).join(',\n');
}

/* ----------------------------------------------------------------- main */

export async function main(argv) {
  const opts = {run:[], forge:'auto', leanTable:false};
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--input') opts.input = argv[++i];
    else if (a === '--run') { while (argv[i + 1] && !argv[i + 1].startsWith('--')) opts.run.push(argv[++i]); }
    else if (a === '--out') opts.out = argv[++i];
    else if (a === '--soljson') opts.soljson = argv[++i];
    else if (a === '--solkey') opts.solkey = argv[++i];
    else if (a === '--forge') opts.forge = argv[++i];
    else if (a === '--lean-table') opts.leanTable = true;
    else if (a === '--save-input') opts.saveInput = argv[++i];
    else if (a === '-h' || a === '--help') { console.log('Usage: verify-foundry (--input REPORT.json | --run FILE.sol...) --out DIR [--soljson DIR] [--solkey DIR] [--save-input FILE] [--forge auto|skip] [--lean-table]'); return 0; }
    else throw new Error('unknown option ' + a);
  }
  if (!opts.out || (!opts.input === !opts.run.length)) throw new Error('need --out and exactly one of --input or --run');
  if (!['auto', 'skip'].includes(opts.forge)) throw new Error('--forge must be auto or skip');
  let report;
  if (opts.input) report = JSON.parse(readFileSync(opts.input === '-' ? 0 : opts.input, 'utf8'));
  else {
    const r = spawnSync(process.execPath, [join(ROOT, 'scripts/verify.mjs'), ...opts.run, '--mode', 'certified', '--json'],
      {cwd:ROOT, encoding:'utf8', maxBuffer:256 * 1024 * 1024, env:{...process.env, ...(opts.solkey ? {SOLKEY_ROOT:resolve(opts.solkey)} : {})}});
    report = JSON.parse(r.stdout);
  }
  if (report.mode !== 'certified') throw new Error('the input is not a certified verify report');
  // Relative sources are read from the repository root (committed fixtures).
  const rows = report.results.map(r => ({...r, source:r.source && resolve(ROOT, r.source)}));
  if (opts.saveInput) writeFileSync(opts.saveInput, JSON.stringify({...report, results:rows.map(({elapsedMs, diagnosticSource, ...r}) =>
    ({...r, source:relative(ROOT, r.source)}))}, null, 2) + '\n');
  const out = resolve(opts.out);
  mkdirSync(join(out, 'test'), {recursive:true});
  mkdirSync(join(out, 'src'), {recursive:true});
  writeFileSync(join(out, 'foundry.toml'), "[profile.default]\nsrc = 'src'\ntest = 'test'\nsolc_version = '0.8.38'\nevm_version = 'osaka'\n");
  const compilerPath = soljsonPath(opts.soljson);
  const {machine} = await import('./evm-reference/replay.mjs');
  const compiled = new Map(), records = [];
  for (const row of rows) {
    if (row.status !== 'refuted') { records.push({source:row.source, contract:row.contract, function:row.function, status:row.status, certified:false, reason:row.reason ?? ''}); continue; }
    if (!compilerPath) { records.push({source:row.source, contract:row.contract, function:row.function, status:row.status,
      certified:row.counterexample?.certified === true, replay:{status:'blocked', reasons:['the pinned soljson 0.8.38 is not available'], specViolated:null}, foundryTest:null}); continue; }
    if (!compiled.has(row.source)) compiled.set(row.source, compileSource(row.source, compilerPath));
    const copy = join(out, 'src', basename(row.source));
    if (!existsSync(copy)) writeFileSync(copy, readFileSync(row.source));
    const sourceImport = '../src/' + basename(row.source);
    records.push(await replayRow(row, compiled.get(row.source), () => machine(), join(out, 'test'), sourceImport));
  }
  const tests = records.filter(r => r.replay?.status === 'agree').map(r => r.foundryTest).filter(Boolean);
  const forge = opts.forge === 'skip' ? {status:'skipped', reason:'--forge skip'} : runForge(out, tests);
  const failedForge = new Set((forge.results ?? []).filter(r => !r.failedAsExpected).map(r => r.test));
  const findings = records.filter(r => r.status === 'refuted' &&
    (r.replay?.status !== 'agree' || r.foundryBlocked || failedForge.has(r.foundryTest)));
  const result = {schemaVersion:1, compiler:COMPILER, harness:'scripts/evm-reference/replay.mjs machine (EthereumJS, osaka)',
    rows:records, findings, forge, errors:report.errors ?? []};
  writeFileSync(join(out, 'replays.json'), JSON.stringify(result, (k, v) => typeof v === 'bigint' ? v.toString() : v, 2) + '\n');
  if (opts.leanTable) console.log(leanTable(records));
  else console.log(JSON.stringify({rows:records.length, refuted:records.filter(r => r.status === 'refuted').length,
    agree:records.filter(r => r.replay?.status === 'agree').length, findings:findings.length, forge:forge.status}));
  return findings.length ? 1 : 0;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url))
  main(process.argv.slice(2)).then(code => { process.exitCode = code; }).catch(e => { console.error('verify-foundry: ' + e.message); process.exitCode = 2; });
