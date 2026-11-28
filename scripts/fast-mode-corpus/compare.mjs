/** Compare complete mode reports and form the stable per-function verdict table. */
import {compareModes} from '../verify-agreement.mjs';

const assumptions = ['callback', 'overflow', 'tails', 'order', 'hash', 'zeroAddress'];
const key = row => JSON.stringify([row.source, row.contract, row.sourceId, row.signature ?? row.function,
  row.reading, row.sourceSha256, row.requestSha256, row.compilationSha256,
  assumptions.map(name => row.assumptions?.[name])]);
const compare = (a, b) => a < b ? -1 : a > b ? 1 : 0;
const allowedStatuses = new Set(['proved','refuted','pending','unsupported','excluded','skipped','skip','internal']);
const stableKey = row => JSON.stringify([row.source,row.contract,row.signature ?? row.function,row.reading,
  row.tag ?? null,row.obligationKind ?? null,
  assumptions.map(name => row.assumptions?.[name])]);

export function compareCorpus(fast, certified, expected, pinned) {
  const comparison = compareModes(fast, certified, expected);
  const byKey = rows => new Map((rows ?? []).map(row => [key(row), row]));
  const fastRows = byKey(fast?.results), certifiedRows = byKey(certified?.results);
  const findings = [...comparison.bugs], seen = new Set();
  for (const row of expected ?? []) {
    const id = stableKey(row);
    if (seen.has(id)) findings.push(`duplicate pinned function identity: ${id}`);
    seen.add(id);
  }
  for (const row of expected ?? []) {
    const id=key(row);
    for (const [mode,actual] of [['fast',fastRows.get(id)],['certified',certifiedRows.get(id)]]) {
      if (actual && ((row.tag !== undefined && actual.tag !== row.tag) ||
          (row.obligationKind !== undefined && actual.obligationKind !== row.obligationKind)))
        findings.push(`${mode}: obligation metadata mismatch: ${stableKey(row)}`);
    }
  }
  const table = [...(expected ?? [])].sort((a,b) => compare(stableKey(a),stableKey(b)) || compare(key(a),key(b))).map(row => {
    const id = key(row);
    return {
      source: row.source, contract: row.contract,
      function: row.signature ?? row.function, reading: row.reading,
      ...(row.tag === undefined ? {} : {tag:row.tag}),
      ...(row.obligationKind === undefined ? {} : {obligationKind:row.obligationKind}),
      assumptions: Object.fromEntries(assumptions.map(name => [name, row.assumptions?.[name]])),
      fast: fastRows.get(id)?.status ?? null,
      certified: certifiedRows.get(id)?.status ?? null,
    };
  });
  if (pinned !== undefined && JSON.stringify(table) !== JSON.stringify(pinned))
    findings.push('per-function verdict table differs from the pin');
  // Fixture eligibility is structural and does not depend on diagnostic text.
  const valid = row => row && typeof row.source === 'string' && !!row.source &&
    typeof row.contract === 'string' && !!row.contract && Number.isSafeInteger(row.sourceId) &&
    (row.sourceId > 0 || (row.sourceId === -1 && row.function === 'constructor')) &&
    typeof (row.signature ?? row.function) === 'string' && !!(row.signature ?? row.function) &&
    ['solc','clean'].includes(row.reading) &&
    ['sourceSha256','requestSha256','compilationSha256'].every(k=>/^[a-f0-9]{64}$/.test(row[k] ?? '')) &&
    assumptions.every(k=>typeof row.assumptions?.[k] === 'string' && !!row.assumptions[k]);
  const ids=new Set(), stableIds=new Set();
  let fixtureSafe=Array.isArray(expected) && expected.length>0;
  for (const row of expected ?? []) {
    if (!valid(row)) {fixtureSafe=false;continue;}
    const id=key(row), stable=stableKey(row);
    if (ids.has(id) || stableIds.has(stable)) fixtureSafe=false;
    ids.add(id);stableIds.add(stable);
  }
  for (const [mode,report] of [['native',fast],['certified',certified]]) {
    if (!report || !Array.isArray(report.results) || !Array.isArray(report.errors)) {fixtureSafe=false;continue;}
    const seenRows=new Set();
    for (const row of report.results) {
      if (!valid(row)) {fixtureSafe=false;continue;}
      const id=key(row), original=(expected ?? []).find(candidate=>valid(candidate) && key(candidate)===id);
      if (!original || seenRows.has(id) || row.verification!==mode || !allowedStatuses.has(row.status) ||
          (original.tag!==undefined && row.tag!==original.tag) ||
          (original.obligationKind!==undefined && row.obligationKind!==original.obligationKind)) fixtureSafe=false;
      seenRows.add(id);
    }
  }
  return {status: findings.length ? 'bug' : 'agree', table, findings,fixtureSafe};
}
