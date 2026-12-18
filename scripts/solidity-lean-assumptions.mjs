/**
 * Assumption policy (docs/options.md O10) and target profile (O13) of the
 * public CLI. This mirrors `Solidity/Calculus/Assumptions.lean`: a record of
 * one reading per option (`Assumptions`), the records a proof entails
 * (`Assumptions.weakenings`: equal, or `tails=solc` weakened to `clean`), a
 * policy's acceptance (`Policy.allows`) and verdict (`Policy.verdict`): a row
 * is proved only when some record it entails is accepted, so a row that holds
 * only under a refused reading is reported `refused`, never `proved`.
 * The six baseline options share a pinned decision table. Optional protocol
 * premises come from the verifier row and are preserved across tail weakening.
 * The baseline table is pinned on both sides
 * (`Solidity/Examples/Tactics/Assumptions.lean`, `solidity-lean.test.mjs`).
 */
import { existsSync, readFileSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');

/** Options and their readings, in `Assumptions`' field order. */
export const MODES = Object.freeze({
  callback: ['noCallback', 'withCallback'],
  overflow: ['default', 'checked', 'ignoring'],
  tails: ['solc', 'clean'],
  order: ['legacy', 'viaIR'],
  hash: ['opaque'],
  zeroAddress: ['noCode'],
});

/** Optional protocol premises emitted by the verifier for an obligation. */
const PROTOCOL_MODES = Object.freeze({
  standardERC20: ['assumed'],
  noFeeOnTransfer: ['assumed'],
  noCallbackDuringCall: ['assumed'],
  balanceAccounting: ['assumed'],
});
const POLICY_MODES = {...MODES, ...PROTOCOL_MODES};

/** `KEY=VALUE[,KEY=VALUE…]` into checked atoms `{key, value}`. */
export function parseAtoms(text, flag = '--require') {
  return text.split(',').map(part => {
    const match = /^([A-Za-z][A-Za-z0-9]*)=([A-Za-z]+)$/.exec(part.trim());
    if (!match) throw new Error(`${flag} needs KEY=VALUE, got: ${part}`);
    const [, key, value] = match;
    if (!Object.hasOwn(POLICY_MODES, key)) throw new Error(`${flag}: unknown assumption ${key}; use one of ${Object.keys(POLICY_MODES).join(', ')}`);
    if (!POLICY_MODES[key].includes(value)) throw new Error(`${flag}: ${key} is one of ${POLICY_MODES[key].join(', ')}, not ${value}`);
    return {key, value};
  });
}

const atomText = a => `${a.key}=${a.value}`;

/** A policy; two requirements on one option, or a required reading denied,
 * is an invalid invocation (no row could be admitted). */
export function policyOf(require = [], deny = []) {
  const required = {};
  for (const a of require) {
    if (required[a.key] !== undefined && required[a.key] !== a.value)
      throw new Error(`--require: ${a.key} required as both ${required[a.key]} and ${a.value}`);
    required[a.key] = a.value;
  }
  const denied = new Set(deny.map(atomText));
  for (const a of require) if (denied.has(atomText(a)))
    throw new Error(`${atomText(a)} is both required and denied`);
  return {require:[...new Set(require.map(atomText))], deny:[...denied], required, denied};
}

/** The record a runner row is stated under (`Frontend/Testing.lean`): a
 * calling-back obligation is `ValidT .noCallback`, a plain one `Fml.Valid`,
 * which is the same reading where nothing calls back (`validA_of_validTail`);
 * `reading` is its tail mode; the solc import elaborates legacy order with no
 * overflow block; hash and address 0 have one reading. */
export function rowAssumptions(row) {
  const record = {callback:'noCallback', overflow:'default', tails:row.reading === 'clean' ? 'clean' : 'solc',
    order:'legacy', hash:'opaque', zeroAddress:'noCode'};
  if (!Object.hasOwn(row, 'protocolAssumptions')) return record;
  const keys = row.protocolAssumptions;
  if (!Array.isArray(keys) || keys.some(key => typeof key !== 'string' || !Object.hasOwn(PROTOCOL_MODES, key)))
    throw new Error('invalid protocol assumptions in verifier row');
  for (const key of keys) record[key] = 'assumed';
  return record;
}

/** `Assumptions.weakenings`. */
export function weakenings(a) {
  return a.tails === 'solc' ? [a, {...a, tails:'clean'}] : [a];
}

/** `Policy.allows`. */
export function allows(policy, a) {
  return policyConflicts(policy, a).length === 0;
}

function policyConflicts(policy, record) {
  return Object.keys(POLICY_MODES).flatMap(key => {
    const actual = record[key];
    const expected = policy.required[key];
    if (expected !== undefined && actual === undefined) return [`missing ${key}=${expected}`];
    const atom = `${key}=${actual}`;
    return policy.denied.has(atom) || (expected !== undefined && expected !== actual) ? [atom] : [];
  });
}

/** `Policy.admits`, returning the accepted record (or null). */
export function admitted(policy, a) {
  return weakenings(a).find(b => allows(policy, b)) ?? null;
}

/** `Policy.verdict` on a row: a proved row stays proved under an accepted
 * record; otherwise it is `refused`, naming the readings refused. */
export function applyPolicy(row, policy) {
  const under = admitted(policy, row.assumptions);
  const conflicts = weakenings(row.assumptions).map(b => policyConflicts(policy, b));
  // A candidate with only missing requirements already satisfies every reading
  // constraint. The other candidates' conflicts do not explain its refusal.
  const missingOnly = conflicts.find(items => items.every(reason => reason.startsWith('missing ')));
  const refusedBy = missingOnly ?? [...new Set(conflicts.flat())];
  const result = {...row, policy: under ? {admitted:true, under} : {admitted:false, refused:refusedBy}};
  if (row.status !== 'proved' || under) return result;
  const missing = refusedBy.filter(reason => reason.startsWith('missing '));
  const refused = refusedBy.filter(reason => !reason.startsWith('missing '));
  const reasons = [
    ...(refused.length ? [`holds only under refused assumptions: ${refused.join(', ')}`] : []),
    ...(missing.length ? [`required assumptions absent from verifier row: ${missing.map(reason => reason.slice(8)).join(', ')}`] : []),
  ];
  return {...result, status:'refused',
    reason:`${reasons.join('; ')}${row.reason ? `; ${row.reason}` : ''}`};
}

/** The compiler file solkey's build pins (`scripts/solc-ast.mjs` reads the
 * same `ext.soljsonFile`), as a version, or null when no checkout is found. */
export function pinnedSolc(options = {}, env = process.env) {
  const solkey = resolve(options.solkey || env.SOLKEY_ROOT || resolve(ROOT, '../solkey'));
  const gradle = resolve(solkey, 'keyext.solidity.core/build.gradle');
  if (!existsSync(gradle)) return null;
  const file = readFileSync(gradle, 'utf8').match(/ext\.soljsonFile\s*=\s*"soljson-v([^"]+)\.js"/)?.[1];
  return file ?? null;
}

/** The target profile (O13, `TargetProfile`): compiler, pipeline (which
 * selects the O9 order, here the rows' `legacy`) and EVM fork (Osaka, the
 * pinned and only one: `scripts/solc-ast.mjs`'s default `evmVersion`). */
export function targetProfile(options = {}, env = process.env) {
  return {solc:pinnedSolc(options, env), pipeline:'legacy', evmFork:'osaka'};
}

/** The exhaustive decision table `tests/cli/assumption-policies.txt` holds:
 * every record (hash and address `0` have one reading) under the empty
 * policy, each single requirement or denial, and each requirement with a
 * denial of another reading; one line `require deny callback overflow tails
 * order verdict` per case, `-` for none. `Examples/Tactics/Assumptions.lean`
 * reads the file and checks each verdict against `Policy.verdict`. */
export function policyTable() {
  const atoms = Object.entries(MODES).flatMap(([key, values]) => values.map(value => ({key, value})));
  const policies = [[null, null], ...atoms.map(a => [a, null]), ...atoms.map(a => [null, a]),
    ...atoms.flatMap(r => atoms.filter(d => atomText(d) !== atomText(r)).map(d => [r, d]))];
  const lines = [];
  for (const callback of MODES.callback) for (const overflow of MODES.overflow)
    for (const tails of MODES.tails) for (const order of MODES.order) {
      const record = {callback, overflow, tails, order, hash:'opaque', zeroAddress:'noCode'};
      for (const [r, d] of policies) {
        const policy = policyOf(r ? [r] : [], d ? [d] : []);
        const verdict = applyPolicy({status:'proved', assumptions:record}, policy).status;
        lines.push([r ? atomText(r) : '-', d ? atomText(d) : '-', callback, overflow, tails, order, verdict].join(' '));
      }
    }
  return lines.join('\n') + '\n';
}
