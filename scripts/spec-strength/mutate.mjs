#!/usr/bin/env node
/**
 * Solidity source mutator for spec-strength checks (plan step ag2-spec-strength).
 *
 * Each operator models an audit bug class and edits one function body through
 * the byte ranges of the pinned compiler's AST, so the mutant differs from the
 * original only inside that function. Every candidate is compiled with the
 * pinned soljson (the sha256 the solkey checkout's build.gradle names); a
 * candidate that fails to compile, or that repeats an earlier candidate's text,
 * is discarded.
 *
 * Operators (ids):
 *   comparison-off-by-one  `<`↔`<=`, `>`↔`>=`
 *   bound-off-by-one       a number literal operand of a comparison, ±1
 *   drop-require           delete a `require(...)` statement
 *   drop-if-guard          `if (c) S` without `else` becomes `S`
 *   swap-operands          swap the operands of `- / % ** << >> < <= > >=`
 *   unchecked              wrap a checked arithmetic statement in `unchecked { }`
 *   storage-to-memory      a `storage` local becomes `memory`
 *   delete-statement       delete one statement
 *   compound-to-assign     `+=`, `-=`, `*=`, … becomes `=`
 *   swap-state-writes      swap two adjacent state writes that share a state variable
 *                          (independent writes commute, so their swap is equivalent)
 *   early-return           `return` (with default values) before a top-level statement
 *   empty-body             the body becomes `{}` (functions without results)
 *   default-return         the body becomes `{ return <defaults>; }` (functions with results)
 *
 * Usage: node scripts/spec-strength/mutate.mjs FILE.sol [--out DIR] [--json]
 *          [--solkey DIR] [--soljson DIR]
 */
import {readFileSync, writeFileSync, mkdirSync, existsSync, rmSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {createRequire} from 'node:module';
import {basename, dirname, join, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
/** The repository's own solkey pin (build.gradle only); SOLKEY_ROOT overrides it. */
export const DEFAULT_SOLKEY = join(ROOT, 'tests/migration/solkey');

export function solkeyRoot(options = {}) {
  return resolve(options.solkey ?? process.env.SOLKEY_ROOT ?? DEFAULT_SOLKEY);
}

export function soljsonDir(options = {}) {
  return resolve(options.soljson ?? process.env.SOLJSON_DIR
    ?? join(solkeyRoot(options), 'keyext.solidity.core/build/soljson'));
}

const compilers = new Map();
/** The pinned compiler: file name and sha256 from the checkout's build.gradle. */
export function pinnedCompiler(options = {}) {
  const gradle = readFileSync(join(solkeyRoot(options), 'keyext.solidity.core/build.gradle'), 'utf8');
  const file = gradle.match(/ext\.soljsonFile\s*=\s*"([^"]+)"/)?.[1];
  const sha = gradle.match(/ext\.soljsonSha256\s*=\s*"([0-9a-f]{64})"/)?.[1];
  if (!file || !sha) throw new Error('spec-strength: no soljsonFile/soljsonSha256 in build.gradle');
  const path = join(soljsonDir(options), file);
  if (compilers.has(path)) return compilers.get(path);
  if (!existsSync(path)) throw new Error(`spec-strength: ${path} is missing (download ${file})`);
  if (createHash('sha256').update(readFileSync(path)).digest('hex') !== sha)
    throw new Error(`spec-strength: ${file} does not have the pinned sha256`);
  const solc = createRequire(import.meta.url)(path);
  const compiler = {file, sha256: sha,
    compile: solc.cwrap('solidity_compile', 'string', ['string', 'number', 'number'])};
  compilers.set(path, compiler);
  return compiler;
}

/** Compile one source unit; returns {ast, errors} where errors are severity `error`. */
export function compileSource(name, text, options = {}) {
  const {compile} = pinnedCompiler(options);
  const input = {language: 'Solidity', sources: {[name]: {content: text}},
    settings: {evmVersion: 'osaka', optimizer: {enabled: false, runs: 200},
      outputSelection: {'*': {'': ['ast']}}}};
  const output = JSON.parse(compile(JSON.stringify(input), 0, 0));
  const errors = (output.errors ?? []).filter(e => e.severity === 'error')
    .map(e => e.formattedMessage ?? e.message);
  return {ast: errors.length ? null : output.sources?.[name]?.ast ?? null, errors};
}

const span = node => {
  const [start, length] = node.src.split(':').map(Number);
  return {start, end: start + length};
};

function children(node) {
  const out = [];
  for (const [key, value] of Object.entries(node)) {
    if (key === 'documentation' || key === 'typeDescriptions') continue;
    if (Array.isArray(value)) for (const v of value) { if (v && typeof v === 'object' && v.nodeType) out.push(v); }
    else if (value && typeof value === 'object' && value.nodeType) out.push(value);
  }
  return out;
}

function walk(node, visit, parent = null, inUnchecked = false) {
  visit(node, parent, inUnchecked);
  const unchecked = inUnchecked || node.nodeType === 'UncheckedBlock';
  for (const child of children(node)) walk(child, visit, node, unchecked);
}

const COMPARISONS = {'<': '<=', '<=': '<', '>': '>=', '>=': '>'};
const SWAPPABLE = new Set(['-', '/', '%', '**', '<<', '>>', '<', '<=', '>', '>=']);
const ARITH = new Set(['+', '-', '*', '**']);
const COMPOUND = new Set(['+=', '-=', '*=', '/=', '%=', '|=', '&=', '^=', '<<=', '>>=']);
const BLOCKS = new Set(['Block', 'UncheckedBlock']);

/** A Solidity default-value expression for a result type, or null. */
export function defaultValue(typeString) {
  if (/^u?int\d*$/.test(typeString)) return '0';
  if (typeString === 'bool') return 'false';
  if (typeString === 'address' || typeString === 'address payable') return 'address(0)';
  if (/^bytes\d+$/.test(typeString)) return `${typeString}(0)`;
  return null;
}

function returnStatement(fn) {
  const params = fn.returnParameters?.parameters ?? [];
  if (!params.length) return 'return;';
  // solc requires return arguments even for named results: return their current values.
  if (params.every(p => p.name)) {
    const names = params.map(p => p.name);
    return `return ${names.length === 1 ? names[0] : `(${names.join(', ')})`};`;
  }
  const values = params.map(p => defaultValue(p.typeDescriptions?.typeString ?? ''));
  if (values.some(v => v === null)) return null;
  return `return ${values.length === 1 ? values[0] : `(${values.join(', ')})`};`;
}

function defaultReturn(fn) {
  const params = fn.returnParameters?.parameters ?? [];
  if (!params.length) return null;
  const values = params.map(p => defaultValue(p.typeDescriptions?.typeString ?? ''));
  if (values.some(v => v === null)) return null;
  return `return ${values.length === 1 ? values[0] : `(${values.join(', ')})`};`;
}

/** A statement's byte range including the `;` solc leaves out of simple statements. */
function statementSpan(node, bytes) {
  const {start, end} = span(node);
  let i = end;
  for (;;) {  // whitespace and comments may stand between a statement and its `;`
    const rest = bytes.subarray(i, i + 2).toString();
    if (i < bytes.length && /\s/.test(String.fromCharCode(bytes[i]))) i++;
    else if (rest === '//') { while (i < bytes.length && bytes[i] !== 0x0a) i++; }
    else if (rest === '/*') { const close = bytes.indexOf('*/', i + 2); i = close < 0 ? bytes.length : close + 2; }
    else break;
  }
  return {start, end: bytes[i] === 0x3b && bytes[end - 1] !== 0x7d ? i + 1 : end};
}

/** Edits are [start, end, replacement] over the original bytes, non-overlapping. */
function applyEdits(bytes, edits) {
  const sorted = [...edits].sort((a, b) => b[0] - a[0]);
  let out = bytes;
  for (const [start, end, text] of sorted)
    out = Buffer.concat([out.subarray(0, start), Buffer.from(text), out.subarray(end)]);
  return out;
}

/** Candidate edits of one function, in source order, before compilation. */
export function candidates(fn, bytes, stateVars) {
  const out = [];
  const text = (n) => bytes.subarray(span(n).start, span(n).end).toString();
  const add = (operator, edits) => out.push({operator, edits});
  const body = fn.body;
  if (!body) return out;
  const stateIds = node => {
    const ids = new Set();
    let calls = false;
    walk(node, n => {
      if (n.nodeType === 'Identifier' && stateVars.has(n.referencedDeclaration)) ids.add(n.referencedDeclaration);
      if (n.nodeType === 'FunctionCall' && n.kind === 'functionCall'
          && !(n.expression?.nodeType === 'Identifier' && n.expression.name === 'require')) calls = true;
    });
    return {ids, calls};
  };
  const writesState = stmt => stmt.nodeType === 'ExpressionStatement'
    && stmt.expression.nodeType === 'Assignment'
    && stateIds(stmt.expression.leftHandSide).ids.size > 0;

  walk(body, (node, parent, inUnchecked) => {
    const {start, end} = span(node);
    if (node.nodeType === 'BinaryOperation') {
      const l = span(node.leftExpression), r = span(node.rightExpression);
      const between = bytes.subarray(l.end, r.start).toString();
      const op = node.operator;
      if (COMPARISONS[op] && between.includes(op))
        add('comparison-off-by-one', [[l.end, r.start, between.replace(op, COMPARISONS[op])]]);
      if (COMPARISONS[op]) for (const side of [node.leftExpression, node.rightExpression]) {
        // A literal with a unit (`1 ether`, `2 days`) is skipped: ±1 would drop the unit.
        if (side.nodeType !== 'Literal' || side.kind !== 'number' || side.subdenomination
            || !/^\d+$/.test(side.value)) continue;
        const n = BigInt(side.value), s = span(side);
        add('bound-off-by-one', [[s.start, s.end, String(n + 1n)]]);
        if (n > 0n) add('bound-off-by-one', [[s.start, s.end, String(n - 1n)]]);
      }
      if (SWAPPABLE.has(op))
        add('swap-operands', [[l.start, l.end, text(node.rightExpression)], [r.start, r.end, text(node.leftExpression)]]);
    }
    if (node.nodeType === 'Assignment' && COMPOUND.has(node.operator)) {
      const l = span(node.leftHandSide), r = span(node.rightHandSide);
      const between = bytes.subarray(l.end, r.start).toString();
      if (between.includes(node.operator))
        add('compound-to-assign', [[l.end, r.start, between.replace(node.operator, '=')]]);
    }
    if (node.nodeType === 'VariableDeclarationStatement'
        && node.declarations.some(d => d?.storageLocation === 'storage')) {
      const t = text(node), i = t.search(/\bstorage\b/);
      if (i >= 0) add('storage-to-memory', [[start + i, start + i + 'storage'.length, 'memory']]);
    }
    if (!parent || !BLOCKS.has(parent.nodeType)) return;
    // `node` is a statement of a block; solc's range stops before its `;`.
    const stmt = statementSpan(node, bytes), whole = bytes.subarray(stmt.start, stmt.end).toString();
    if (node.nodeType === 'ExpressionStatement' && node.expression.nodeType === 'FunctionCall'
        && node.expression.expression?.nodeType === 'Identifier' && node.expression.expression.name === 'require')
      add('drop-require', [[stmt.start, stmt.end, '']]);
    // Drop the guard, keep the guarded statement: `if (c) S` becomes `S` (deleting the
    // whole `if` is delete-statement's mutant).
    if (node.nodeType === 'IfStatement' && !node.falseBody) {
      const body = node.trueBody.nodeType === 'Block' ? span(node.trueBody) : statementSpan(node.trueBody, bytes);
      add('drop-if-guard', [[stmt.start, stmt.end, bytes.subarray(body.start, body.end).toString()]]);
    }
    if (!inUnchecked && ['ExpressionStatement', 'Return'].includes(node.nodeType)) {
      let arithmetic = false;
      walk(node, n => {
        if (n.nodeType === 'BinaryOperation' && ARITH.has(n.operator)) arithmetic = true;
        if (n.nodeType === 'Assignment' && ['+=', '-=', '*='].includes(n.operator)) arithmetic = true;
        if (n.nodeType === 'UnaryOperation' && ['++', '--'].includes(n.operator)) arithmetic = true;
      });
      if (arithmetic) add('unchecked', [[stmt.start, stmt.end, `unchecked { ${whole} }`]]);
    }
    add('delete-statement', [[stmt.start, stmt.end, '']]);
    const siblings = parent.statements;
    const i = siblings.indexOf(node);
    const next = siblings[i + 1];
    if (next && writesState(node) && writesState(next)) {
      const a = stateIds(node), b = stateIds(next);
      const shared = [...a.ids].some(id => b.ids.has(id));
      if (shared || a.calls || b.calls)
        add('swap-state-writes', [[start, end, text(next)], [span(next).start, span(next).end, text(node)]]);  // both before `;`
    }
    if (parent === body && i > 0) {
      const ret = returnStatement(fn);
      if (ret) add('early-return', [[start, start, ret + ' ']]);
    }
  });
  const b = span(body);
  // With results, an empty body returns the defaults: one mutant covers both.
  const ret = defaultReturn(fn);
  if (ret) add('default-return', [[b.start, b.end, `{ ${ret} }`]]);
  else add('empty-body', [[b.start, b.end, '{}']]);
  return out;
}

/** `name(t1,t2)` with each parameter's source type, without data locations. */
export function signature(fn) {
  const type = p => (p.typeDescriptions?.typeString ?? '')
    .replace(/ (storage ref|storage pointer|memory|calldata|storage)$/, '')
    .replace(/^(struct|enum|contract) /, '');
  return `${fn.name || fn.kind}(${(fn.parameters?.parameters ?? []).map(type).join(',')})`;
}

/** Specified functions: those with a `@custom:key` NatSpec line. */
export function specifiedFunctions(ast) {
  const out = [];
  for (const contract of ast.nodes ?? []) {
    if (contract.nodeType !== 'ContractDefinition') continue;
    const stateVars = new Set((contract.nodes ?? [])
      .filter(n => n.nodeType === 'VariableDeclaration' && n.stateVariable).map(n => n.id));
    const fns = (contract.nodes ?? []).filter(n => n.nodeType === 'FunctionDefinition');
    for (const fn of fns) {
      if (!fn.body) continue;
      if (!/@custom:key\b/.test(fn.documentation?.text ?? '')) continue;
      const name = fn.name || fn.kind;
      // An overloaded name is keyed by its signature: ids, mutant files and the
      // `--function` selector then name exactly one function.
      const overloaded = fns.filter(g => (g.name || g.kind) === name).length > 1;
      const sig = signature(fn);
      out.push({contract: contract.name, name, selector: overloaded ? sig : name,
        key: `${contract.name}.${overloaded ? sig : name}`, fn, stateVars});
    }
  }
  return out;
}

/** A line diff of a single-region change: the differing lines with 1-based numbers. */
export function lineDiff(before, after) {
  const a = before.split('\n'), b = after.split('\n');
  let p = 0;
  while (p < a.length && p < b.length && a[p] === b[p]) p++;
  let s = 0;
  while (s < a.length - p && s < b.length - p && a[a.length - 1 - s] === b[b.length - 1 - s]) s++;
  const removed = a.slice(p, a.length - s), added = b.slice(p, b.length - s);
  return [`@@ -${p + 1},${removed.length} +${p + 1},${added.length} @@`,
    ...removed.map(l => '-' + l), ...added.map(l => '+' + l)].join('\n');
}

/**
 * All compiling mutants of a source, grouped by specified function.
 * Returns {functions: [{contract, function, selector, key, mutants: [{id, operator, text, diff}]}],
 *          discarded: [{id, operator, reason}]}.
 */
export function mutateSource(name, text, options = {}) {
  const original = compileSource(name, text, options);
  if (!original.ast) throw new Error(`spec-strength: ${name} does not compile:\n${original.errors.join('\n')}`);
  const bytes = Buffer.from(text);
  const seen = new Set([text]);
  const functions = [], discarded = [];
  for (const {contract, name: fname, selector, key, fn, stateVars} of specifiedFunctions(original.ast)) {
    const counters = new Map(), mutants = [];
    for (const {operator, edits} of candidates(fn, bytes, stateVars)) {
      const k = (counters.get(operator) ?? 0) + 1;
      counters.set(operator, k);
      const id = `${key}/${operator}-${k}`;
      const mutated = applyEdits(bytes, edits).toString();
      if (seen.has(mutated)) { discarded.push({id, operator, reason: 'duplicate'}); continue; }
      seen.add(mutated);
      const compiled = compileSource(name, mutated, options);
      if (!compiled.ast) { discarded.push({id, operator, reason: 'does not compile'}); continue; }
      mutants.push({id, operator, text: mutated, diff: lineDiff(text, mutated)});
    }
    functions.push({contract, function: fname, selector, key, mutants});
  }
  return {functions, discarded};
}

/** A mutant's file name: its id with `/` replaced. */
export const mutantFile = id => id.replace(/\//g, '__').replace(/[^A-Za-z0-9._-]/g, '_') + '.sol';

/** Write each mutant under OUT/<source stem>/; the directory is replaced. */
export function writeMutants(source, result, out) {
  const dir = join(out, basename(source, '.sol'));
  rmSync(dir, {recursive: true, force: true});
  mkdirSync(dir, {recursive: true});
  for (const f of result.functions) for (const m of f.mutants) writeFileSync(join(dir, mutantFile(m.id)), m.text);
  return dir;
}

export function main(args) {
  const opt = (flag) => { const i = args.indexOf(flag); return i >= 0 ? args[i + 1] : undefined; };
  const files = args.filter((a, i) => a.endsWith('.sol') && !['--out', '--solkey', '--soljson'].includes(args[i - 1]));
  if (!files.length) {
    console.error('usage: mutate.mjs FILE.sol [--out DIR] [--json] [--solkey DIR] [--soljson DIR]');
    return 2;
  }
  const options = {solkey: opt('--solkey'), soljson: opt('--soljson')};
  const report = [];
  for (const file of files) {
    let result;
    try { result = mutateSource(basename(file), readFileSync(file, 'utf8'), options); }
    catch (error) {
      if (args.includes('--json')) console.log(JSON.stringify([{source: file, error: error.message}], null, 2));
      else console.error(error.message);
      return 1;
    }
    if (opt('--out')) writeMutants(file, result, resolve(opt('--out')));
    report.push({source: file, functions: result.functions.map(f => ({...f,
      mutants: f.mutants.map(({text, ...m}) => m)})), discarded: result.discarded});
  }
  if (args.includes('--json')) console.log(JSON.stringify(report, null, 2));
  else for (const r of report) for (const f of r.functions)
    console.log(`${r.source}: ${f.contract}.${f.function}: ${f.mutants.length} mutants`);
  return 0;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) process.exitCode = main(process.argv.slice(2));
