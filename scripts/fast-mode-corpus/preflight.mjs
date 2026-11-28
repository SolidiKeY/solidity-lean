/** Reject an already known incomplete or disagreeing fixture before a long run. */
export function pinnedFindings(table) {
  if (!Array.isArray(table) || !table.length) return ['missing or empty verdict table'];
  const findings=[],seen=new Set(),allowed=new Set(['proved','refuted','pending','unsupported','excluded','skipped','skip','internal']);
  for (const row of table) {
    if (!row || typeof row.source!=='string' || !row.source || typeof row.contract!=='string' || !row.contract ||
        typeof row.function!=='string' || !row.function || !['solc','clean'].includes(row.reading)) {
      findings.push('malformed pinned function identity');continue;
    }
    const label=`${row.source} ${row.contract}.${row.function}`;
    const id=JSON.stringify([row.source,row.contract,row.function,row.reading,row.tag,row.obligationKind,row.assumptions]);
    if (seen.has(id)) findings.push(`${label}: duplicate pinned identity`);
    seen.add(id);
    if (row.fast===null || row.certified===null) findings.push(`${label}: no verdict in one or both modes`);
    else if (!allowed.has(row.fast) || !allowed.has(row.certified)) findings.push(`${label}: invalid pinned verdict`);
    else if (row.fast!==row.certified) findings.push(`${label}: fast=${row.fast}, certified=${row.certified}`);
  }
  return findings;
}
