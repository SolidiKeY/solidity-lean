/** Compare complete mode reports and form the stable per-function verdict table. */
import {compareModes} from '../verify-agreement.mjs';

const key = row => JSON.stringify([row.source, row.contract, row.sourceId, row.signature ?? row.function]);
const compare = (a, b) => a < b ? -1 : a > b ? 1 : 0;

export function compareCorpus(fast, certified, expected, pinned) {
  const comparison = compareModes(fast, certified, expected);
  const byKey = rows => new Map((rows ?? []).map(row => [key(row), row]));
  const fastRows = byKey(fast?.results), certifiedRows = byKey(certified?.results);
  const table = (expected ?? []).map(row => {
    const id = key(row);
    return {
      source: row.source, contract: row.contract, sourceId: row.sourceId,
      function: row.signature ?? row.function,
      fast: fastRows.get(id)?.status ?? null,
      certified: certifiedRows.get(id)?.status ?? null,
    };
  }).sort((a, b) => compare(key(a), key(b)));
  const findings = [...comparison.bugs];
  if (pinned !== undefined && JSON.stringify(table) !== JSON.stringify(pinned))
    findings.push('per-function verdict table differs from the pin');
  return {status: findings.length ? 'bug' : 'agree', table, findings};
}
