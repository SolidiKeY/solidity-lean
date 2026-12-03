import {createHash} from 'node:crypto';
import {resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {rowAssumptions} from './solidity-lean-assumptions.mjs';

/** Compare complete verdict reports; never promote a native verdict to a theorem. */
export function compareModes(fast, certified, expected) {
  const bugs = [];
  const assumptionKeys = ['callback','overflow','tails','order','hash','zeroAddress'];
  const identity = row => JSON.stringify([row.source, row.contract, row.sourceId,
    row.signature ?? row.function, row.reading, row.sourceSha256, row.requestSha256, row.compilationSha256, assumptionKeys.map(k => row.assumptions[k])]);
  function validRow(row) {
    return row && typeof row === 'object' && typeof row.source === 'string' && row.source.length > 0
      && typeof row.contract === 'string' && row.contract.length > 0
      && typeof (row.signature ?? row.function) === 'string' && (row.signature ?? row.function).length > 0
      && Number.isSafeInteger(row.sourceId) && (row.sourceId > 0 || (row.sourceId === -1 && row.function === 'constructor'))
      && row.assumptions && assumptionKeys.every(k => typeof row.assumptions[k] === 'string' && row.assumptions[k].length > 0)
      && typeof row.reading === 'string' && row.reading.length > 0
      && /^[a-f0-9]{64}$/.test(row.sourceSha256 ?? '')
      && /^[a-f0-9]{64}$/.test(row.requestSha256 ?? '')
      && /^[a-f0-9]{64}$/.test(row.compilationSha256 ?? '');
  }
  const manifest = new Set();
  if (!Array.isArray(expected) || !expected.length) bugs.push('missing expected workload');
  else for (const row of expected) {
    if (!validRow(row)) { bugs.push('invalid expected obligation'); continue; }
    const key = identity(row);
    if (manifest.has(key)) bugs.push(`duplicate expected obligation: ${key}`);
    manifest.add(key);
  }
  function index(report, mode) {
    const rows = new Map();
    if (!report || !Array.isArray(report.results) || !Array.isArray(report.errors)) {
      bugs.push(`${mode}: malformed report`);
      return rows;
    }
    for (const error of report.errors) bugs.push(`${mode}: runner error: ${error?.reason ?? 'unknown'}`);
    for (const row of report.results) {
      if (!validRow(row)) { bugs.push(`${mode}: invalid obligation identity`); continue; }
      const key = identity(row);
      if (!manifest.has(key)) bugs.push(`${mode}: unexpected obligation: ${key}`);
      if (row.status === 'error') bugs.push(`${mode}: failed obligation: ${key}`);
      if (rows.has(key)) bugs.push(`${mode}: duplicate obligation: ${key}`);
      const expected = mode === 'fast' ? 'native' : 'certified';
      if (row.verification !== expected) bugs.push(`${mode}: expected ${expected} marker: ${key}`);
      if (!['proved', 'refuted', 'pending', 'unsupported', 'excluded', 'skipped', 'skip', 'internal', 'error'].includes(row.status))
        bugs.push(`${mode}: invalid verdict: ${key}`);
      rows.set(key, row);
    }
    for (const key of manifest) if (!rows.has(key)) bugs.push(`${mode}: missing expected obligation: ${key}`);
    if (!rows.size) bugs.push(`${mode}: empty workload`);
    return rows;
  }
  const a = index(fast, 'fast'), b = index(certified, 'certified');
  for (const key of new Set([...a.keys(), ...b.keys()])) {
    if (!a.has(key) || !b.has(key)) bugs.push(`missing obligation in one mode: ${key}`);
    else if (a.get(key).status !== b.get(key).status) {
      const native = a.get(key), certified = b.get(key);
      bugs.push(`verdict disagreement: ${key}: native=${native.status}, certified=${certified.status}; `
        + `open branches: native=${JSON.stringify(native.openBranches ?? [])}, `
        + `certified=${JSON.stringify(certified.openBranches ?? [])}`);
    }
  }
  return {status: bugs.length ? 'bug' : 'agree', obligations: a.size, bugs};
}


/** Execute each independently discovered function separately so timings are per function.
 * This is a source runner, not U01 admission: the accepted suite must supply its inputs. */
export async function runFunctionAgreement(paths, options = {}, runners = {}) {
  const listing = runners.listing ?? (await import('./verify-source.mjs')).sourceReport;
  const run = runners.differential ?? (await import('./verify-differential.mjs')).differential;
  // Compare engine verdicts before caller policy, as differential does. Listing is never a verdict.
  const engineOptions = {...options, policy: undefined};
  const discovered = listing(paths, {...engineOptions, list: true, counterexamples: false});
  const bugs = (discovered.errors ?? []).map(error => 'listing failed: ' + error?.reason);
  const rows = [], seen = new Set();
  const sha = value => createHash('sha256').update(JSON.stringify(value)).digest('hex');
  for (const input of discovered.results ?? []) {
    const signature = input.signature ?? input.function;
    const id = JSON.stringify([input.source, input.contract, input.sourceId, signature]);
    if (seen.has(id)) { bugs.push('duplicate discovered function: ' + id); continue; }
    seen.add(id);
    const reading = input.tag === 'specified' ? 'solc' : input.reading;
    const expected = {...input, reading,
      sourceSha256: input.sourceHash, assumptions: rowAssumptions({...input, reading}),
      requestSha256: sha({source: input.source, sourceSha256: input.sourceHash,
        compilationSha256: input.compilationSha256, contract: input.contract, sourceId: input.sourceId,
        signature, selfAddress: options.selfAddress ?? null})};
    let result;
    try {
      result = await run([input.source], {...engineOptions, list: false,
        contract: input.contract, function: signature});
    } catch (error) {
      bugs.push(`function runner failed: ${id}: ${error.message}`);
      rows.push({...input, fastVerdict: null, certifiedVerdict: null, agreement: false,
        wallMs: {fast: null, certified: null}, openBranches: {fast: [], certified: []}});
      continue;
    }
    // Recheck against the original discovery: re-listing a changed source must not agree.
    result ??= {};
    const comparison = compareModes(result.fast, result.certified, [expected]);
    const localBugs = [...comparison.bugs, ...(result.bugs ?? [])];
    if (result.status !== 'agree') localBugs.push('function comparison did not agree: ' + id);
    const wallMs = result.timingsMs;
    if (!wallMs || !['fast', 'certified'].every(mode => Number.isFinite(wallMs[mode]) && wallMs[mode] >= 0))
      localBugs.push('invalid per-function wall time: ' + id);
    const match = report => Array.isArray(report?.results) ? report.results.find(row =>
      row && JSON.stringify([row.source, row.contract, row.sourceId, row.signature ?? row.function]) === id) : undefined;
    const fast = match(result.fast), certified = match(result.certified);
    rows.push({source: input.source, contract: input.contract, sourceId: input.sourceId,
      function: input.function, signature, fastVerdict: fast?.status ?? null,
      certifiedVerdict: certified?.status ?? null, agreement: localBugs.length === 0,
      wallMs: {fast: wallMs?.fast ?? null, certified: wallMs?.certified ?? null},
      openBranches: {fast: fast?.openBranches ?? [], certified: certified?.openBranches ?? []}});
    bugs.push(...localBugs.map(bug => `${id}: ${bug}`));
  }
  if (!rows.length) bugs.push('empty function workload');
  return {schemaVersion: 1, status: bugs.length ? 'bug' : 'agree', rows, bugs,
    comparisonScope: 'engine verdicts before caller assumption policy',
    timingScope: 'per-function source-to-report wall time; discovery excluded; each mode includes compiler and process overhead'};
}

export function agreementTable(report) {
  const cell = value => String(value ?? 'missing').replaceAll('|', '\\|').replaceAll('\n', ' ');
  return ['| Source | Contract | Function (source id) | Fast | Certified | Agreement | Fast ms | Certified ms |',
    '| --- | --- | --- | --- | --- | --- | --- | --- |',
    ...report.rows.map(row => '| ' + [row.source, row.contract,
      `${row.signature ?? row.function} (${row.sourceId})`, row.fastVerdict, row.certifiedVerdict,
      row.agreement ? 'yes' : 'BUG', row.wallMs.fast, row.wallMs.certified].map(cell).join(' | ') + ' |')].join('\n');
}

async function agreementMain(args) {
  try {
    const {parseArgs} = await import('./solidity-lean.mjs');
    const parsed = parseArgs(['verify', ...args]);
    if (parsed.help) console.log('Usage: node scripts/verify-agreement.mjs FILE_OR_DIR ... [--json] [verification options]');
    else {
      const report = await runFunctionAgreement(parsed.paths, parsed.options);
      console.log(parsed.options.json ? JSON.stringify(report, null, 2) : agreementTable(report));
      if (!parsed.options.json) for (const bug of report.bugs) console.error(bug);
      process.exitCode = report.status === 'agree' ? 0 : 2;
    }
  } catch (error) { console.error('verify-agreement: ' + error.message); process.exitCode = 2; }
}

// Do not top-level-await a backend that imports compareModes from this module.
if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url))
  void agreementMain(process.argv.slice(2));
