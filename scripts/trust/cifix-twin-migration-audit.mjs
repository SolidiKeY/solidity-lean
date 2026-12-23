// H11231. Run from the clean candidate checkout:
//   node scripts/trust/cifix-twin-migration-audit.mjs REFERENCE.json CANDIDATE.json
// Or replay checked Lean inventory directly with the unlabelled reference:
//   node scripts/trust/cifix-twin-migration-audit.mjs REFERENCE.json Solidity/TrustSurface/CompiledTwinMigrationV2.lean
// REFERENCE is the completed schema-1 trust-implemented-by inventory (all
// rows, or its 28 unresolved pairs). The frozen base anchors the exact set.
// CANDIDATE is {schema: 1, tree: "<HEAD tree SHA>", rows: [...]}. Each row
// names {module, declaration, implementation, family, kernelEquality, migration}.
// family describes the site, independent of how Lean generated the bridge.
// Use literal CIFIX 9209 labels (H11231, publication 9259): interpreter, memo/frame, loop.
// Optional reference family labels must cover all 28 and match these names.
// Use git show b3a3a92b887dd76d0284d16b54b2665b7bb0cb53:scripts/trust/trust-implemented-by-baseline.json
// for the unlabelled reference and git rev-parse 'HEAD^{tree}' for tree.
// kernelEquality is null or a theorem name from fresh trust extraction of
// the original pair. migration is null or {replacement, path, sha256}.
// path is relative to the independently supplied CIFIX_CHECKED_RECEIPTS
// directory. CIFIX must populate that directory from its successful check,
// independently of the candidate JSON (and never use a candidate-writable
// directory). The checked producer's receipt at that
// path must be JSON {schema: 1, tree, module, declaration, implementation,
// replacement, status: "checked-v2-migration"}. Supply only independently
// checked producer receipts: the audit verifies digest and exact bindings,
// while the producer check establishes the migration claim itself.
// Exit 0 means exact coverage and valid claims (including explicit open rows).
// See v1EqualityGaps and openObligations for pending work.
import {execFileSync, fork} from 'node:child_process';
import {mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync} from 'node:fs';
import {dirname, isAbsolute, relative, resolve, sep} from 'node:path';
import {pathToFileURL} from 'node:url';
import {extract, sha} from './trust-closure.mjs';
import {reconcile, sourceAttributes} from './trust-implemented-by.mjs';

const base = 'b3a3a92b887dd76d0284d16b54b2665b7bb0cb53';
const inventory = 'scripts/trust/trust-implemented-by-baseline.json';
export function readFrozenInventory() {
  return JSON.parse(execFileSync('git', ['show', base + ':' + inventory], {
    cwd: new URL('../../', import.meta.url), encoding: 'utf8',
  }));
}

const fields = ['module', 'declaration', 'implementation'];
const name = value => typeof value === 'string' && value.length > 0;
const key = row => JSON.stringify(fields.map(field => row[field]));
const identity = row => Object.fromEntries(fields.map(field => [field, row[field]]));
// The anchor fixes identities. Both explicit interpreter calls belong with
// the 19 generated evalExpr/evalConst bridges, not with the five state sites.
function family(row) {
  switch (row.declaration) {
    case 'Solidity.TLoop.run':
    case 'Solidity.Evm.loopRun':
      return 'loop';
    case 'Solidity.CallMemo.body?':
    case 'Solidity.CallMemo.setBody':
    case 'Solidity.QMemo.find':
    case 'Solidity.QMemo.add':
    case 'Solidity.RecThunk.get':
      return 'memo/frame';
    case '_private.Solidity.Calculus.RuleShapes.0.Solidity.evalNames':
    case 'Solidity.Walk.evalQuoteOpt':
      return 'interpreter';
    default:
      if (row.compilerGenerated) return 'interpreter';
      throw Error('unclassified frozen site: ' + key(row));
  }
}

// Lean numbers both generated declaration names. Matching their stems is
// diagnostic only: a group can contain several distinct frozen pairs.
function sameGeneratedSite(original, actual) {
  if (!original.compilerGenerated || original.module !== actual.module) return false;
  const stem = (value, suffix) => value.match(suffix)?.[1];
  const declarationSuffix = /^(.+)\.unsafe_impl_\d+$/u;
  const implementationSuffix = /^(.+)\.unsafe_\d+$/u;
  const declaration = stem(original.declaration, declarationSuffix);
  const implementation = stem(original.implementation, implementationSuffix);
  return Boolean(declaration && implementation &&
    declaration === stem(actual.declaration, declarationSuffix) &&
    implementation === stem(actual.implementation, implementationSuffix));
}

function referenceRows(input) {
  if (input?.schema !== 1 || !Array.isArray(input.rows)) throw Error('invalid reference inventory');
  const keys = new Set();
  for (const row of input.rows) {
    if (!row || !fields.slice(0, 2).every(field => name(row[field])) ||
      !(name(row.implementation) || row.implementation === null) ||
      !['extern', 'compilerGenerated', 'implementationUnsafe'].every(field => typeof row[field] === 'boolean') ||
      !Array.isArray(row.links) || !row.links.every(name)) throw Error('invalid reference row');
    if (keys.has(key(row))) throw Error('duplicate reference row: ' + key(row));
    keys.add(key(row));
  }
  return input.rows.filter(row => row.extern || !row.links.length);
}

function checkMigration(row, tree, readReceipt) {
  const ref = row.migration;
  if (!ref || !name(ref.replacement) || [row.declaration, row.implementation].includes(ref.replacement) ||
    !name(ref.path) || typeof ref.sha256 !== 'string' || !/^[a-f0-9]{64}$/u.test(ref.sha256)) {
    throw Error('invalid migration evidence reference');
  }
  const bytes = readReceipt(ref.path);
  if (sha(bytes) !== ref.sha256) throw Error('migration receipt digest mismatch');
  const receipt = JSON.parse(bytes);
  if (receipt?.schema !== 1 || receipt.status !== 'checked-v2-migration' ||
    receipt.tree !== tree || key(receipt) !== key(row) || receipt.replacement !== ref.replacement) {
    throw Error('migration receipt does not bind this tree, exact pair and replacement');
  }
  return ref;
}

export function audit(reference, candidate, {anchor, tree, currentRows, readReceipt}) {
  const frozen = referenceRows(anchor);
  const expected = new Map(frozen.map(row => [key(row), row]));
  if (expected.size !== 28 || frozen.some(row => row.extern || !name(row.implementation))) {
    throw Error('invalid frozen 28-pair anchor');
  }
  const supplied = referenceRows(reference);
  if (supplied.length !== expected.size) throw Error('reference inventory differs from the frozen 28 pairs');
  const labelled = supplied.some(row => Object.hasOwn(row, 'family'));
  for (const row of supplied) {
    const original = expected.get(key(row));
    if (!original || row.extern || original.compilerGenerated !== row.compilerGenerated ||
      original.implementationUnsafe !== row.implementationUnsafe) {
      throw Error('reference inventory differs from the frozen 28 pairs or their metadata');
    }
    if (labelled && row.family !== family(original)) throw Error('wrong reference family: ' + key(row));
  }
  if (candidate?.schema !== 1 || candidate.tree !== tree || !Array.isArray(candidate.rows)) {
    throw Error('candidate schema or current tree mismatch');
  }
  const diagnostics = {missing: [], extra: [], duplicate: [], substituted: [], misclassified: [],
    invalid: [], invalidEvidence: []};
  const seen = new Set();
  const valid = new Map();
  for (const [index, row] of candidate.rows.entries()) {
    if (!row || !fields.every(field => name(row[field]))) {
      diagnostics.invalid.push({index});
      continue;
    }
    const pair = key(row);
    const duplicate = seen.has(pair);
    seen.add(pair);
    if (duplicate) {
      diagnostics.duplicate.push({index, ...identity(row)});
      valid.delete(pair);
    }
    const original = expected.get(pair);
    if (!original) {
      if (!duplicate) diagnostics.extra.push(identity(row));
      continue;
    }
    if (row.family !== family(original)) {
      diagnostics.misclassified.push({...identity(row), actual: row.family, expected: family(original)});
      continue;
    }
    if (!duplicate) valid.set(pair, row);
  }

  for (const actual of diagnostics.extra) {
    const replaced = frozen.filter(item => !seen.has(key(item)) &&
      (item.declaration === actual.declaration || item.implementation === actual.implementation ||
        sameGeneratedSite(item, actual)));
    if (replaced.length) diagnostics.substituted.push({actual, expected: replaced.map(identity)});
  }

  const links = new Map(currentRows.filter(row => !row.extern).map(row => [key(row), row.links]));
  const rows = frozen.map(original => {
    const pair = key(original);
    const row = valid.get(pair);
    const site = {...identity(original), family: family(original)};
    if (!seen.has(pair)) diagnostics.missing.push(site);
    const checkedLinks = links.get(pair) ?? [];
    let kernelEquality = checkedLinks[0] ?? null;
    let migration = null;
    if (row) {
      if (row.kernelEquality !== null) {
        if (name(row.kernelEquality) && checkedLinks.includes(row.kernelEquality)) {
          kernelEquality = row.kernelEquality;
        } else diagnostics.invalidEvidence.push({...site, reason: 'unverified original-pair kernel equality'});
      } else if (kernelEquality) {
        diagnostics.invalidEvidence.push({...site, reason: 'candidate omits current original-pair kernel equality'});
      }
      if (row.migration !== null) {
        try {
          migration = checkMigration(row, tree, readReceipt);
        } catch (error) {
          diagnostics.invalidEvidence.push({...site, reason: error.message});
        }
      }
    }
    return {...site, kernelEquality, migration};
  });
  return {
    ok: Object.values(diagnostics).every(items => items.length === 0),
    tree, historicalEvidence: {status: 'UNVERIFIABLE', decision: 'H151'},
    diagnostics, rows,
    v1EqualityGaps: rows.filter(row => !row.kernelEquality).map(identity),
    openObligations: rows.filter(row => !row.kernelEquality && !row.migration).map(identity),
  };
}

const extractCurrent = () => reconcile(
  extract('scripts/trust/trust-implemented-by.lean', 'TRUST_IMPLEMENTED_BY_JSON='), sourceAttributes());

function currentEvidence(producerSource) {
  return new Promise((resolveEvidence, reject) => {
    const child = fork(new URL(import.meta.url), ['--extract-current'], {stdio: ['ignore', 2, 2, 'ipc']});
    child.send({producerSource});
    let rows;
    child.on('message', message => { rows = message; });
    child.on('error', reject);
    child.on('exit', code => {
      if (code === 0 && Array.isArray(rows?.currentRows)) resolveEvidence(rows);
      else reject(Error('current trust extraction failed'));
    });
  });
}

// For CIFIX's Lean inventory, pass CompiledTwinMigrationV2.lean in place of
// CANDIDATE.json. Re-elaborate the reviewed protocol (30c6e9f694de) against
// HEAD imports. No archived output or external receipt directory is used.
// The source digest identifies the protocol independently of the tree hash.
const protocolDigest = '440a7e09d4249ce52caa1e7539c44100f34d23fd4fca3c1a6802a89364561d64';
const replay = `
open Lean Elab Command Solidity.TrustSurface.CompiledTwinMigrationV2 in
run_elab do
  let mut dependencies : Array String := #[]
  for n in [\`\`produce, \`\`inventory, \`\`consume_sound, \`\`no_upgrade] do
    for axiomName in ← collectAxioms n do
      unless [\`\`propext, \`\`Classical.choice, \`\`Quot.sound].contains axiomName do
        throwError "nonstandard axiom in migration {n}: {axiomName}"
      dependencies := dependencies.push axiomName.toString
  let mut rows : Array Json := #[]
  for (p, entry) in inventory do
    let mut route := "-"
    let mut family := "interpreter"
    match entry with
    | none => unless interpreterOpen.contains p do throwError "unexpected open pair"
    | some e =>
      let .migration r := e.claim | throwError "unexpected original claim"
      unless consume p (.migration r) e && !consume p .original e do
        throwError "migration refusal or original upgrade"
      family ← if memoFrame.contains r then pure "memo/frame"
        else if loops.contains r then pure "loop" else throwError "unknown route"
      route := match r with
        | .quoteRead => "quoteRead"
        | .quoteWrite => "quoteWrite"
        | .bodyRead => "bodyRead"
        | .bodyWrite => "bodyWrite"
        | .frame => "frame"
        | .typedLoop => "typedLoop"
        | .machineLoop => "machineLoop"
    rows := rows.push (toJson [p.logical.toString, p.compiled.toString, family, route])
  let result := Json.mkObj [("axioms", toJson dependencies), ("rows", toJson rows)]
  liftM <| IO.println <| "CIFIX_INVENTORY=" ++ result.compress
`;

function extractProducer(source) {
  if (sha(source) !== protocolDigest) throw Error('unreviewed CIFIX producer revision');
  const directory = mkdtempSync('.lake/cifix-replay-');
  try {
    const file = resolve(directory, 'Replay.lean');
    writeFileSync(file, 'import Lean\n' + source + replay);
    return extract(file, 'CIFIX_INVENTORY=');
  } finally {
    rmSync(directory, {recursive: true, force: true});
  }
}

// This boundary is internal to the audit. Only the fresh Lean extraction can
// supply the inventory and transitive axiom census, never candidate JSON.
export function bindProducer(output, currentRows, tree) {
  const allowed = new Set(['propext', 'Classical.choice', 'Quot.sound']);
  if (!Array.isArray(output?.axioms) || !output.axioms.every(a => allowed.has(a))) {
    throw Error('missing or nonstandard migration proof dependencies');
  }
  const receipts = new Map();
  const rows = output.rows.map(([declaration, implementation, family, replacement]) => {
    // The protocol publishes names only. Resolve ownership and equality from
    // the same fresh, reconciled compiler environment, never the reference.
    const current = currentRows.find(item => !item.extern &&
      item.declaration === declaration && item.implementation === implementation);
    const row = {module: current?.module ?? '<unresolved>', declaration, implementation,
      family, kernelEquality: current?.links[0] ?? null, migration: null};
    if (replacement !== '-') {
      const path = 'inventory/' + replacement;
      const bytes = JSON.stringify({schema: 1, tree, ...identity(row), replacement,
        status: 'checked-v2-migration', protocolDigest});
      receipts.set(path, bytes);
      row.migration = {replacement, path, sha256: sha(bytes)};
    }
    return row;
  });
  return {candidate: {schema: 1, tree, rows}, readReceipt: path => receipts.get(path)};
}

// CIFIX_CHECKED_RECEIPTS contract: a directory the candidate cannot write,
// distinct from the candidate JSON's directory. Receipt paths stay inside it,
// also after symbolic links resolve.
export function checkedReceiptReader(configured, candidateDirectory) {
  return path => {
    if (!configured) throw Error('CIFIX_CHECKED_RECEIPTS is required for migration evidence');
    const receiptDir = realpathSync(configured);
    if (receiptDir === realpathSync(candidateDirectory)) throw Error('checked receipts require a separate directory');
    if (isAbsolute(path)) throw Error('migration receipt path must be relative');
    const file = realpathSync(resolve(receiptDir, path));
    const local = relative(receiptDir, file);
    if (!local || local === '..' || local.startsWith('..' + sep) || isAbsolute(local)) {
      throw Error('migration receipt escapes checked receipts directory');
    }
    return readFileSync(file);
  };
}

async function main(args) {
  if (args[0] === '--extract-current' && args.length === 1 && process.send) {
    process.once('message', ({producerSource}) => {
      const producer = producerSource === null ? null : extractProducer(producerSource);
      process.send({currentRows: extractCurrent(), producer}, error => {
        process.disconnect();
        if (error) {
          console.error(error.message);
          process.exitCode = 1;
        }
      });
    });
    return;
  }
  if (args.length !== 2) throw Error('usage: node scripts/trust/cifix-twin-migration-audit.mjs REFERENCE.json CANDIDATE.json');
  const git = (...args) => execFileSync('git', args, {encoding: 'utf8'}).trim();
  if (realpathSync(git('rev-parse', '--show-toplevel')) !== realpathSync('.') ||
    realpathSync('scripts/trust/cifix-twin-migration-audit.mjs') !== realpathSync(process.argv[1])) {
    throw Error('run the audit from the candidate checkout root');
  }
  const readReceipt = checkedReceiptReader(process.env.CIFIX_CHECKED_RECEIPTS, dirname(resolve(args[1])));
  const cleanTree = () => {
    if (git('status', '--porcelain', '--untracked-files=normal')) {
      throw Error('audit requires a clean candidate checkout; store inputs outside the worktree');
    }
    return git('rev-parse', 'HEAD^{tree}');
  };
  const tree = cleanTree();
  const reference = JSON.parse(readFileSync(args[0], 'utf8'));
  const input = readFileSync(args[1], 'utf8');
  const anchor = readFrozenInventory();
  const lean = args[1].endsWith('.lean');
  if (lean) {
    const tracked = execFileSync('git', ['show', 'HEAD:Solidity/TrustSurface/CompiledTwinMigrationV2.lean'],
      {encoding: 'utf8'});
    if (tracked !== input) throw Error('producer must match the candidate tree');
  }
  const {currentRows, producer: output} = await currentEvidence(lean ? input : null);
  const producer = lean ? bindProducer(output, currentRows, tree) : null;
  const candidate = producer?.candidate ?? JSON.parse(input);
  if (tree !== cleanTree()) throw Error('candidate tree changed during trust extraction');
  const result = audit(reference, candidate, {
    anchor, tree, currentRows, readReceipt: producer?.readReceipt ?? readReceipt,
  });
  if (producer) result.producerSha256 = protocolDigest;
  console.log(JSON.stringify(result, null, 2));
  if (!result.ok) process.exitCode = 1;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  main(process.argv.slice(2)).catch(error => {
    if (error.stdout) process.stderr.write(error.stdout);
    console.error(error.message);
    process.exitCode = 1;
  });
}
