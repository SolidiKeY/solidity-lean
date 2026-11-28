/** Reconcile the independently discovered contract functions with frontend rows. */
import {validateListing} from './certified.mjs';
import {getterIdentity} from './getter-wrapper.mjs';

export function planWorkload(inventory, listings, {allowEmpty=false}={}) {
  if (!inventory || !Array.isArray(inventory.modules) || !inventory.modules.length ||
      new Set(inventory.modules).size !== inventory.modules.length || !Array.isArray(inventory.contracts) ||
      !(listings instanceof Map)) throw new Error('invalid corpus inventory or listings');
  const modules=new Set(inventory.modules), represented=new Set(), contracts=new Set(), jobs=[];
  for (const contract of inventory.contracts) {
    if (!modules.has(contract.module) || contracts.has(contract.contract)) throw new Error('unexpected or duplicate corpus contract');
    represented.add(contract.module);contracts.add(contract.contract);
    const listing=listings.get(contract.contract);validateListing(contract,listing);
    for (let index=0;index<listing.length;index++)
      jobs.push({contract,listing,index,row:listing[index],kind:contract.hasReport?'source-report':'synthetic-specification'});
    if (!contract.hasReport) continue;
    const reported=new Map(contract.report.map(row=>[row.name,row]));
    if (reported.size!==contract.report.length) throw new Error(`duplicate imported report name: ${contract.contract}`);
    for (const fn of contract.functions) {
      const row=reported.get(fn.name);
      if (row) {
        if (fn.sourceDecl?.declaration != null && fn.sourceDecl.declaration !== row.sourceId)
          throw new Error(`modeled/source identity mismatch: ${contract.contract}.${fn.name}`);
        continue;
      }
      if (!fn.sourceDecl?.getter) throw new Error(`uncovered modeled function: ${contract.contract}.${fn.name}`);
      const getter=getterIdentity(contract,fn.name);
      jobs.push({contract,getter:fn.name,kind:'synthetic-getter',row:{sourceId:getter.sourceId,
        function:getter.sourceName,signature:getter.sourceSignature,tag:'specified',status:'ready',
        reading:'solc',invalidSpecification:false,obligationKind:'synthetic-getter'}});
    }
    if (contract.constructor && !contract.report.some(row=>row.name==='constructor'))
      throw new Error(`uncovered constructor: ${contract.contract}`);
  }
  const missing=inventory.modules.filter(module=>!represented.has(module));
  if (missing.length) throw new Error(`uncovered modules: ${missing.join(', ')}`);
  if (listings.size!==contracts.size || [...listings.keys()].some(name=>!contracts.has(name))) throw new Error('unexpected listing');
  if (!jobs.length && !allowEmpty) throw new Error('empty corpus workload');
  const ids=new Set();
  for (const job of jobs) {
    const id=JSON.stringify([job.contract.contract,job.row.sourceId]);
    if (ids.has(id)) throw new Error(`duplicate corpus function ID: ${id}`);
    ids.add(id);
  }
  return jobs;
}
