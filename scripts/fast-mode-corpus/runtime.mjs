/** Run corpus obligations with independently attested frontend and native inputs.
 * The caller must hold the repository writer lock and provide the pinned toolchain. */
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {mkdirSync,mkdtempSync,readFileSync,rmSync,writeFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {inventory} from './inventory.mjs';
import {snapshotCorpus,assertSnapshot} from './snapshot.mjs';
import {createCertifiedRunner,leanExecutor} from './certified.mjs';
import {importedFixture,assertFixtureSnapshot,attestImportedModule} from './imported-fixture.mjs';
import {wrapper} from './wrappers.mjs';
import {getterWrapper} from './getter-wrapper.mjs';
import {createMetaRunner,leanMetaExecutor} from './meta.mjs';
import {runNativeFunction} from './native.mjs';
import {planCorpus} from './plan.mjs';
import {executePlan} from './execute.mjs';
import {rowAssumptions} from '../solidity-lean-assumptions.mjs';

const digest=value=>createHash('sha256').update(value).digest('hex');

/** Retry isolated exports only when the shared build itself failed. */
export function runWithIsolation(run, shared) {
  try { return run(shared); }
  catch (error) {
    if (!shared || error.code!=='FM_NATIVE_BUILD_FAILED') throw error;
    return run(false);
  }
}

export async function runCorpus({root,pinned,allowUnpinned=false,progress=()=>{},modules}) {
  if (typeof root!== 'string' || resolve(root)!==root || typeof progress!== 'function') throw Error('invalid corpus runtime');
  const scratch=join(root,'.lake/fast-mode-corpus');mkdirSync(scratch,{recursive:true});
  const snapshot=snapshotCorpus(root), discovered=inventory(modules), imported=new Map();
  const certified=createCertifiedRunner({scratchParent:scratch,execute:leanExecutor({root})});
  const run=(command,args)=>execFileSync(command,args,{cwd:root,encoding:'utf8',timeout:1800000,
    maxBuffer:64*1024*1024,stdio:['ignore','pipe','pipe'],env:{...process.env,LEAN_NUM_THREADS:'1'}});
  const prefix=run('lean',['--print-prefix']).trim();
  function guard(contract) {
    assertSnapshot(root,snapshot);
    if (!contract.hasReport) return;
    const state=imported.get(contract.contract);
    if (!state) throw Error('imported fixture was not attested');
    assertFixtureSnapshot(state.fixture.snapshot);
    if (digest(readFileSync(state.artifact.selected))!==state.artifact.sha256) throw Error('attested imported olean changed');
  }
  function around(contract,fn) {guard(contract);const value=fn();guard(contract);return value;}
  const plan=await planCorpus(discovered,{
    list:contract=>{
      if (contract.hasReport) {
        const fixture=importedFixture(root,contract);
        imported.set(contract.contract,{fixture,artifact:attestImportedModule(root,contract,fixture)});
      }
      return around(contract,()=>certified.list(contract));
    },
    listGetter:(contract,name)=>around(contract,()=>certified.listGetter(contract,name)),
    progress:event=>progress({phase:'listing',...event}),
  });
  // Derive the setup graph from the exact kind of Meta wrapper being checked.
  function meta(job) {
    return around(job.contract,()=>{
      const dir=mkdtempSync(join(scratch,'graph-'));
      try {
        const input=join(dir,'Case.lean'),output=join(dir,'unused.json'), id=job.row.sourceId;
        const request={mode:'readings',ids:[id],sourceId:id,output};
        writeFileSync(input,job.getter?getterWrapper(job.contract,job.getter,request):wrapper(job.contract,request));
        const graph=JSON.parse(run('python3',['scripts/fast-mode-corpus/artifact-graph.py',root,input,prefix]));
        const state=imported.get(job.contract.contract);
        if (state && (graph.oleanPaths[job.contract.module]!==state.artifact.selected ||
            graph.selectedArtifacts[state.artifact.selected]!==state.artifact.sha256))
          throw Error('meta graph does not contain the attested imported olean');
        const sources=Object.fromEntries(graph.modules.map(name=>{
          const path=name.replaceAll('.', '/')+'.lean', hash=snapshot.files[path];
          if (!hash) throw Error(`missing meta source snapshot: ${name}`);
          return [join(root,path),hash];
        }));
        const extra={...graph.selectedArtifacts,...sources,...(state?.fixture.snapshot??{})};
        return createMetaRunner({scratchParent:scratch,expectedImports:graph.modules,
          expectedImportArts:graph.importArts,expectedExtraFiles:extra,
          executor:leanMetaExecutor({root})});
      } finally {rmSync(dir,{recursive:true,force:true});}
    });
  }
  const result=await executePlan(plan,{
    pinned,allowUnpinned,
    prepare:job=>{
      let reading='solc';
      if (job.row.status==='ready' && job.row.tag!=='specified') {
        const runner=meta(job),request={sourceId:job.row.sourceId,function:job.row.function};
        const rows=around(job.contract,()=>runner.readings(job.contract,job.listing,[request]));
        if (rows.length!==1 || rows[0].sourceId!==job.row.sourceId) throw Error('missing independent function reading');
        reading=rows[0].reading;
      }
      const source=job.contract.module.replaceAll('.','/')+'.lean';
      const request={module:job.contract.module,contract:job.contract.contract,sourceId:job.row.sourceId,
        function:job.row.function,signature:job.row.signature,tag:job.row.tag,reading,kind:job.kind};
      return {source,contract:job.contract.contract,sourceSha256:snapshot.files[source],
        compilationSha256:snapshot.digest,requestSha256:digest(JSON.stringify(request)),
        assumptions:rowAssumptions({reading}),reading};
    },
    fast:(job,target)=>{
      if (!target) throw Error('prepared identity unavailable');
      // This is exactly the established fastReport treatment of frontend refusals;
      // no native obligation was executed for these rows.
      if (job.row.status!=='ready') return {...job.row,reading:target.reading,verification:'native',executionScope:'frontend-classification'};
      const request={sourceId:job.row.sourceId,function:job.row.function,signature:job.row.signature,tag:job.row.tag,reading:target.reading};
      try {return around(job.contract,()=>runWithIsolation(fullReport=>runNativeFunction({root,contract:job.contract,request,getter:job.getter,fullReport}),!job.contract.hasReport));}
      catch (error) {
        if (error.code!=='FM_EXTENDED_REQUIRED') throw error;
        const runner=meta(job);
        const rows=around(job.contract,()=>job.getter?runner.extendedGetter(job.contract,job.getter,job.listing,[request]):runner.extended(job.contract,job.listing,[request]));
        if (rows.length!==1) throw Error('missing extended native verdict');
        return rows[0];
      }
    },
    certified:(job,target)=>{
      if (!target) throw Error('prepared identity unavailable');
      const readings=new Map(job.row.status==='ready'?[[job.row.sourceId,target.reading]]:[]);
      return around(job.contract,()=>job.getter?certified.checkGetter(job.contract,job.getter,job.listing,readings):
        certified.checkOne(job.contract,job.listing,readings,job.index));
    },
    progress:event=>progress({phase:'comparison',...event}),
  });
  assertSnapshot(root,snapshot);
  return result;
}
