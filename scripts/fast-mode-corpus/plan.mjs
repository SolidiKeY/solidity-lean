/** Build the corpus workload without letting a single broken listing hide others. */
import {planWorkload} from './workload.mjs';

export async function planCorpus(inventory, {list, listGetter, progress=()=>{}}) {
  if (!inventory || !Array.isArray(inventory.modules) || !inventory.modules.length ||
      !Array.isArray(inventory.contracts) || typeof list!=='function' ||
      typeof listGetter!=='function' || typeof progress!=='function')
    throw new Error('invalid corpus planning inputs');
  const modules=new Set(inventory.modules), names=new Set();
  if (modules.size!==inventory.modules.length) throw new Error('duplicate corpus module');
  for (const contract of inventory.contracts) {
    if (!modules.has(contract.module) || names.has(contract.contract))
      throw new Error('unexpected module or duplicate corpus contract');
    names.add(contract.contract);
  }
  const jobs=[], findings=[], represented=new Set();
  for (const contract of inventory.contracts) {
    represented.add(contract.module);
    try {
      const listing=await list(contract);
      const planned=planWorkload({modules:[contract.module],contracts:[contract]},
        new Map([[contract.contract,listing]]),{allowEmpty:true});
      for (const job of planned) {
        if (job.getter) {
          try {
            const getterListing=await listGetter(contract,job.getter);
            const actual=getterListing?.[0];
            if (!Array.isArray(getterListing) || getterListing.length!==1 ||
                ['sourceId','function','signature','tag','status','reading','invalidSpecification','obligationKind']
                  .some(key=>actual?.[key]!==job.row[key]))
              throw new Error('getter listing does not match independent inventory');
            job.listing=getterListing;
          } catch (error) {
            findings.push(`${contract.module} ${contract.contract}.${job.row.signature}: getter listing failed: ${error.message}`);
            continue;
          }
        }
        jobs.push(job);
      }
      progress({contract:contract.contract,jobs:planned.length});
    } catch (error) {
      findings.push(`${contract.module} ${contract.contract}: listing failed: ${error.message}`);
      progress({contract:contract.contract,error:error.message});
    }
  }
  for (const module of inventory.modules)
    if (!represented.has(module)) findings.push(`${module}: no discovered contract`);
  if (!jobs.length) findings.push('empty corpus workload');
  return {jobs,findings};
}
