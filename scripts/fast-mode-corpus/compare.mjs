/** Compare complete mode reports and form the stable per-function verdict table. */
import {compareModes} from '../verify-agreement.mjs';

const assumptions = ['callback', 'overflow', 'tails', 'order', 'hash', 'zeroAddress'];
const key = row => JSON.stringify([row.source, row.contract, row.sourceId, row.signature ?? row.function,
  row.reading, row.sourceSha256, row.requestSha256, row.compilationSha256,
  assumptions.map(name => row.assumptions?.[name])]);
const compare = (a, b) => a < b ? -1 : a > b ? 1 : 0;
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
  return {status: findings.length ? 'bug' : 'agree', table, findings};
}
