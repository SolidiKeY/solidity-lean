/** Compare every planned row, retaining per-mode failures and disagreements. */
import {compareCorpus} from './compare.mjs';

export async function executeWorkload(jobs, {prepare, fast, certified, pinned, allowUnpinned=false, progress=()=>{}}) {
  if (!Array.isArray(jobs) || !jobs.length || typeof prepare!=='function' || typeof fast!=='function' ||
      typeof certified!=='function' || typeof progress!=='function') throw new Error('invalid corpus execution');
  if (pinned===undefined && !allowUnpinned) throw new Error('a reviewed verdict pin is required');
  const expected=[], reports={fast:{results:[],errors:[]},certified:{results:[],errors:[]}}, findings=[];
  for (const job of jobs) {
    const label=`${job.contract.module} ${job.contract.contract}.${job.row.signature ?? job.row.function}`;
    let identity;
    try {
      identity=await prepare(job);
      const fields=['source','contract','sourceSha256','requestSha256','compilationSha256','assumptions','reading'];
      if (!identity || typeof identity !== 'object' || Array.isArray(identity) ||
          Object.keys(identity).some(k=>!fields.includes(k)) || fields.some(k=>!Object.hasOwn(identity,k)) ||
          identity.contract!==job.contract.contract || identity.source!==job.contract.module.replaceAll('.','/')+'.lean' ||
          !['solc','clean'].includes(identity.reading) || (job.row.tag==='specified' && identity.reading!=='solc'))
        throw new Error('invalid independently prepared identity or reading');
    }
    catch (error) {
      const reason=`${label}: preparation failed: ${error.message}`;findings.push(reason);
      for (const [mode,run] of [['fast',fast],['certified',certified]]) {
        try { await run(job,null); findings.push(`${label}: ${mode} result not compared: preparation failed`); }
        catch (modeError) {findings.push(`${label}: ${mode} failed without prepared identity: ${modeError.message}`);}
      }
      progress({label,error:error.message});continue;
    }
    const target={...identity,sourceId:job.row.sourceId,function:job.row.function,signature:job.row.signature,
      reading:identity.reading,tag:job.row.tag,obligationKind:job.kind};
    expected.push(target);
    const result={};
    for (const [mode,run] of [['fast',fast],['certified',certified]]) {
      try {
        const row=await run(job,target);
        if (!row || typeof row!=='object' || ['sourceId','function','signature','reading','tag'].some(k=>row[k]!==target[k]) ||
            row.verification!==(mode==='fast'?'native':'certified') ||
            (row.obligationKind!==undefined && row.obligationKind!==job.kind))
          throw new Error('mode result identity or marker mismatch');
        if (!['proved','refuted','pending','unsupported','excluded','skipped','skip','internal'].includes(row.status))
          throw new Error(`invalid mode verdict: ${row.status}${row.reason ? `: ${row.reason}` : ''}`);
        for (const [key,value] of Object.entries(identity))
          if (row[key] !== undefined && JSON.stringify(row[key]) !== JSON.stringify(value))
            throw new Error(`mode result conflicts with independent ${key}`);
        result[mode]=row.status;
        reports[mode].results.push({...identity,...row,obligationKind:job.kind});
      } catch (error) {
        const reason=`${label}: ${mode} failed: ${error.message}`;
        reports[mode].errors.push({reason});findings.push(reason);progress({label,mode,finding:reason});result[mode]=null;
      }
    }
    if (result.fast!==null && result.certified!==null && result.fast!==result.certified)
      {const finding=`${label}: fast=${result.fast}, certified=${result.certified}`;findings.push(finding);progress({label,finding});}
    progress({label,...result});
  }
  const compared=compareCorpus(reports.fast,reports.certified,expected,pinned);
  findings.push(...compared.findings);
  return {status:findings.length?'bug':'agree',table:compared.table,findings,expected,reports,fixtureSafe:compared.fixtureSafe};
}

/** Preserve planning failures when checking any independently executable rows. */
export async function executePlan(plan, options) {
  if (!plan || !Array.isArray(plan.jobs) || !Array.isArray(plan.findings) ||
      plan.findings.some(finding=>typeof finding!=="string" || !finding))
    throw new Error("invalid corpus plan");
  if (!plan.jobs.length) return {status:"bug",table:[],findings:[...plan.findings,"no executable corpus jobs"],expected:[],reports:null};
  const result=await executeWorkload(plan.jobs,options);
  const findings=[...plan.findings,...result.findings];
  // Coverage is separate from verdict completeness: a null cell means an
  // attempted mode failed, and never counts as agreement or a verdict.
  const coverageComplete=plan.findings.length===0 && result.expected.length===plan.jobs.length &&
    ['fast','certified'].every(mode=>result.reports[mode].results.length + result.reports[mode].errors.length === plan.jobs.length) &&
    result.fixtureSafe;
  const verdictsComplete=coverageComplete && result.reports.fast.errors.length===0 && result.reports.certified.errors.length===0;
  return {...result,status:findings.length?"bug":"agree",findings,coverageComplete,verdictsComplete};
}
