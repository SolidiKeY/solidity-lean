'use strict';
const {fork,spawn}=require('node:child_process');
const {join}=require('node:path');
const {mkdirSync,readFileSync,readdirSync,statSync}=require('node:fs');
const {createHash}=require('node:crypto');
const {failure}=require('./rpc.cjs');
const {trackChild,waitForClose}=require('./child-lifetime.cjs');
const {directFingerprint}=require('./direct-runtime.cjs');
const {nativeFingerprint}=require('./native-plugin.cjs');

// Cache only directory enumeration, never file identities or whole fingerprints.
// Every traversal stats the directory again; edits to existing files still pass
// through fileDigest/statSync below, even when directory metadata is unchanged.
const directoryListings=new Map();
function directoryEntries(directory,withFileTypes=false){
  const s=statSync(directory,{bigint:true});
  const identity=[s.dev,s.ino,s.size,s.mtimeNs,s.ctimeNs].map(String).join(':');
  const key=directory+'\0'+withFileTypes,old=directoryListings.get(key);
  if(old?.identity===identity)return old.entries;
  const entries=withFileTypes
    ?readdirSync(directory,{withFileTypes:true}).sort((a,b)=>a.name.localeCompare(b.name))
    :readdirSync(directory).sort();
  if(directoryListings.size>=4096)directoryListings.clear();
  directoryListings.set(key,{identity,entries});return entries;
}

const contentDigests=new Map();
function fileDigest(file){
  const s=statSync(file,{bigint:true}),identity=[s.dev,s.ino,s.size,s.mtimeNs,s.ctimeNs].map(String).join(':');
  const old=contentDigests.get(file);if(old?.identity===identity)return old.digest;
  const digest=createHash('sha256').update(readFileSync(file)).digest();
  if(contentDigests.size>32768)contentDigests.clear();contentDigests.set(file,{identity,digest});return digest;
}

/** Relevant sources and artifact identities invalidate caches and live Lean
 * environments together. Proof results are never reused across generations. */
function fingerprint(root,{sourcesOnly=false,buildInputs=false}={}){
  const hash=createHash('sha256');
  const visit=(directory,extensions,artifact=false)=>{
    if(!require('node:fs').existsSync(directory))return;
    for(const entry of directoryEntries(directory,true)){
      const path=join(directory,entry.name);
      if(entry.isDirectory()){if(!['node_modules','.git','.lake'].includes(entry.name))visit(path,extensions,artifact);}
      else if(extensions.some(e=>entry.name.endsWith(e))){
        hash.update(path);
        if(artifact){const s=statSync(path);hash.update(JSON.stringify([s.size,s.mtimeMs,s.ctimeMs,s.ino]));}
        else hash.update(fileDigest(path));
      }
    }
  };
  for(const file of ['lean-toolchain','lakefile.toml','lake-manifest.json'])hash.update(fileDigest(join(root,file)));
  // Lake records the complete transitive frontend closure. Unrelated model
  // developments cannot affect this verifier. A changed import declaration is
  // itself in this set and invalidates the generation before the next build.
  let modules;
  if(!sourcesOnly&&!buildInputs)try{
    const setup=join(root,'.lake/build/ir/Solidity/Frontend/Testing.setup.json');
    const raw=readFileSync(setup),parsed=JSON.parse(raw);
    if(!parsed.importArts||typeof parsed.importArts!=='object')throw new Error('Invalid setup');
    modules=new Set([...Object.keys(parsed.importArts).filter(n=>n.startsWith('Solidity.')),'Solidity.Frontend.Testing','Solidity.Tools.DirectRuntime']);
    hash.update(raw);
  }catch{}
  if(modules){
    for(const name of [...modules].sort()){
      const path=join(root,name.replaceAll('.','/')+'.lean');hash.update(path);
      try{hash.update(fileDigest(path));}catch{hash.update('missing');}
    }
  }else visit(join(root,'Solidity'),['.lean']);
  visit(join(root,'scripts'),['.mjs']);
  visit(join(root,'vscode/src'),['.cjs']);
  if(!sourcesOnly&&!buildInputs){
    if(modules){
      const directories=new Map();
      for(const name of [...modules].sort()){
        const stem=join(root,'.lake/build/lib/lean',name.replaceAll('.','/')),directory=require('node:path').dirname(stem),base=require('node:path').basename(stem);
        if(!directories.has(directory))try{directories.set(directory,directoryEntries(directory));}catch{directories.set(directory,[]);}
        for(const entry of directories.get(directory))if(entry===base+'.olean'||entry.startsWith(base+'.')&&entry.endsWith('.hash')){
          const file=join(directory,entry),s=statSync(file);hash.update(file);hash.update(JSON.stringify([s.size,s.mtimeMs,s.ctimeMs,s.ino]));
        }
      }
    }else visit(join(root,'.lake/build/lib/lean'),['.olean','.hash'],true);
  }
  const solkey=process.env.SOLKEY_ROOT||join(root,'../solkey');
  {
    const gradle=join(solkey,'keyext.solidity.core/build.gradle');hash.update(readFileSync(gradle));
    const name=readFileSync(gradle,'utf8').match(/ext\.soljsonFile\s*=\s*"([^"]+)"/)?.[1];
    if(name){const s=statSync(join(solkey,'keyext.solidity.core/build/soljson',name));hash.update(JSON.stringify([s.size,s.mtimeMs,s.ctimeMs,s.ino]));}
  }
  if(!sourcesOnly){hash.update(nativeFingerprint(root,process.env,{inputsOnly:buildInputs}));hash.update(directFingerprint(root));}
  return hash.digest('hex');
}

// Up to `size` workers run queued tasks at the same time; size 1 is strictly
// serial. Dispatch is fair between owners: the owner served least recently
// goes first (an owner first seen ranks just before the owner served last, so
// it neither waits behind a backlog nor overtakes owners that waited longer);
// within one owner the highest `priority` goes first, then first come first
// served. An owner is the task's source file unless the caller names one, so
// one document's split verification cannot starve another document's request. `script`/`args`
// name the worker entry (default: the verifier worker) and `retireGraceMs`
// bounds a cooperative shutdown; the defaults keep every existing caller's
// processes and deadlines.
class WorkerPool {
  constructor(root,directory,size=1,{startAfter,onSpawn,onRetire,script=join(__dirname,'lsp-worker.cjs'),args=[],retireGraceMs=1000}={}){this.root=root;this.script=script;this.args=args;this.retireGraceMs=retireGraceMs;this.spawned=0;this.directory=directory;this.size=size;this.workers=[];this.queue=[];this.next=0;this.closed=false;this.onSpawn=onSpawn;this.onRetire=onRetire;this.retiring=new Set();this.turns=new Map();this.turn=0;this.dispatched=0;this.maxWaitMs=0;this.ready=!startAfter;if(startAfter)Promise.resolve(startAfter).then(()=>{this.ready=true;this.drain();},error=>this.fail(error));}
  run(task,{signal,timeoutMs=60000,onProgress,onStart,owner=task?.source,priority=0}={}){
    if(!Number.isFinite(priority))return Promise.reject(failure('Invalid task priority',-32602));
    if(this.failure)return Promise.reject(this.failure);
    if(this.closed)return Promise.reject(failure('Worker pool closed'));
    if(signal?.aborted)return Promise.reject(failure('Request cancelled',-32800));
    return new Promise((resolve,reject)=>{
      const entry={task,resolve,reject,signal,onProgress,onStart,owner,priority,queuedAt:Date.now(),requestDeadline:Date.now()+timeoutMs};
      entry.abort=()=>this.finish(entry,failure('Request cancelled',-32800),undefined,true);
      entry.timer=setTimeout(()=>this.finish(entry,failure('Verification timed out',-32800),undefined,true),timeoutMs);
      signal?.addEventListener('abort',entry.abort,{once:true});if(!this.turns.has(owner))this.turns.set(owner,this.turn-0.5);this.queue.push(entry);this.drain();
    });
  }
  spawn(){
    const index=this.next++,directory=join(this.directory,String(index));mkdirSync(directory,{recursive:true});
    const child=fork(this.script,this.args,{cwd:this.root,detached:process.platform!=='win32',stdio:['ignore','ignore','pipe','ipc']});
    child.ownedGroup=process.platform!=='win32';
    const worker={child,directory,ordinal:this.spawned++,busy:null,stderr:'',closed:trackChild(child)};this.workers.push(worker);
    worker.closed.then(()=>{worker.exited=true;if(!worker.retiring)this.retire(worker);});
    child.stderr.on('data',chunk=>{worker.stderr=(worker.stderr+chunk).slice(-8000);});
    child.on('message',message=>{
      const entry=worker.busy;if(!entry||message.id!==entry.id)return;
      if(message.progress){entry.onProgress?.(message.progress);return;}
      this.finish(entry,message.error?Object.assign(new Error(message.error.message),{diagnostics:message.error.diagnostics}):null,message.result);
    });
    const crashed=error=>{if(worker.busy)this.finish(worker.busy,error,undefined,true);else this.retire(worker);};
    child.on('error',crashed);child.on('exit',(code,signal)=>crashed(new Error(`Verification worker exited ${code??signal}: ${worker.stderr}`)));
    try{worker.admission=Promise.resolve(this.onSpawn?.(child));}catch(error){worker.admission=Promise.reject(error);}worker.admission.catch(()=>{});
    return worker;
  }
  remove(worker){const i=this.workers.indexOf(worker);if(i>=0)this.workers.splice(i,1);}
  fail(error){this.failure=error;for(const entry of [...this.queue])this.finish(entry,error);}
  retire(worker,{graceful=false}={}){
    if(worker.retirement)return worker.retirement;worker.retiring=true;
    const deadline=Date.now()+this.retireGraceMs;let cooperative=graceful&&!worker.exited&&worker.child.connected;
    if(cooperative)try{worker.child.send({action:'shutdown',deadline},error=>{if(error)try{require('./backend.cjs').terminateTree(worker.child);}catch{}});}catch{cooperative=false;}
    const retirement=waitForClose(worker.child,{closed:worker.closed,kill:!cooperative,deadline}).then(()=>{if(cooperative&&worker.child.exitCode!==0)throw new Error('Cooperative worker retirement failed');}).catch(error=>{try{require('./backend.cjs').terminateTree(worker.child);}catch{}throw error;});worker.retirement=retirement;this.retiring.add(retirement);
    retirement.then(()=>{this.retiring.delete(retirement);this.remove(worker);try{this.onRetire?.(worker.child);}catch(error){this.fail(error);}queueMicrotask(()=>this.drain());},error=>{this.retiring.delete(retirement);this.fail(error);});return retirement;
  }
  drain(){
    if(this.closed||this.failure||!this.ready)return;
    while(this.queue.length){
      let worker=this.workers.find(w=>!w.busy&&!w.retiring);
      if(!worker){if(this.workers.length>=this.size)return;try{worker=this.spawn();}catch(error){this.fail(error);return;}}
      const entry=this.queue.splice(this.pick(),1)[0];if(entry.done)continue;
      entry.id=++this.next;entry.worker=worker;worker.busy=entry;
      if(this.turns.size>=1024)for(const owner of [...this.turns.keys()])if(!this.queue.some(e=>e.owner===owner))this.turns.delete(owner);
      this.turns.set(entry.owner,++this.turn);this.dispatched++;this.maxWaitMs=Math.max(this.maxWaitMs,Date.now()-entry.queuedAt);
      worker.admission.then(()=>{if(entry.done||worker.retiring||this.closed)return;
        // Dispatch record for callers that account for concurrent load; a throwing observer fails only its own task.
        if(entry.onStart)try{entry.onStart({worker:worker.ordinal,pid:worker.child.pid,dispatchedAt:Date.now()});}catch(error){this.finish(entry,error,undefined,true);return;}
        worker.child.send({...entry.task,id:entry.id,root:this.root,directory:worker.directory,requestDeadline:entry.requestDeadline},error=>{if(error)this.finish(entry,error,undefined,true);});},error=>this.finish(entry,error,undefined,true));
    }
  }
  // Index of the queued task to dispatch next (see the class comment).
  pick(){
    const turn=entry=>this.turns.get(entry.owner)??0;
    let first=0;for(let i=1;i<this.queue.length;i++)if(turn(this.queue[i])<turn(this.queue[first]))first=i;
    let best=first;for(let i=first+1;i<this.queue.length;i++)if(this.queue[i].owner===this.queue[first].owner&&this.queue[i].priority>this.queue[best].priority)best=i;
    return best;
  }
  // Load at this instant, for callers that report contention; never retained.
  snapshot(now=Date.now()){
    const load=new Map(),count=(owner,key)=>{const name=owner===undefined?'':String(owner);if(!load.has(name))load.set(name,{queued:0,running:0});load.get(name)[key]++;};
    for(const entry of this.queue)count(entry.owner,'queued');
    const running=this.workers.filter(w=>w.busy);for(const worker of running)count(worker.busy.owner,'running');
    return{size:this.size,workers:this.workers.length,running:running.length,queued:this.queue.length,owners:Object.fromEntries(load),dispatched:this.dispatched,maxWaitMs:this.maxWaitMs,
      oldestQueuedMs:this.queue.length?now-Math.min(...this.queue.map(e=>e.queuedAt)):0};
  }
  // Runs one verification as one task per listed obligation (see
  // splitAssertions) and merges the answers in listing order. The first
  // failure cancels the sibling tasks; `signal` cancels all of them. When a
  // worker asks for the legacy build (`deferLegacyBuild`), that request is
  // returned unmerged for the caller to build and run again.
  async runSplit(task,listing,{signal,timeoutMs=60000,recent,owner=task?.source,onProgress,onStart}={}){
    const parts=splitAssertions(task,listing,{recent});
    if(!parts.length)return this.run(task,{signal,timeoutMs,owner,onProgress,onStart});
    const controller=new AbortController(),abort=()=>controller.abort();
    if(signal?.aborted)abort();else signal?.addEventListener('abort',abort,{once:true});
    try{
      const reports=await Promise.all(parts.map(part=>this.run(part.task,{signal:controller.signal,timeoutMs,owner,priority:part.priority,onProgress,
        onStart:onStart&&(record=>onStart({...record,row:part.row}))}).catch(error=>{abort();throw error;})));
      return reports.some(report=>report?.needsLegacyBuild)?{needsLegacyBuild:true}:mergeSplit(listing,parts,reports);
    }catch(error){if(signal?.aborted&&error?.code!==-32800)throw failure('Request cancelled',-32800);throw error;}
    finally{signal?.removeEventListener('abort',abort);}
  }
  finish(entry,error,result,kill=false){
    if(entry.done)return;entry.done=true;clearTimeout(entry.timer);entry.signal?.removeEventListener('abort',entry.abort);
    const index=this.queue.indexOf(entry);if(index>=0)this.queue.splice(index,1);
    if(entry.worker){
      const worker=entry.worker;worker.busy=null;
      if(kill)this.retire(worker);
    }
    if(error)entry.reject(error);else entry.resolve(result);
    this.drain();
  }
  dispose(){
    if(this.disposal)return this.disposal;this.closed=true;
    for(const entry of [...this.queue,...this.workers.map(w=>w.busy).filter(Boolean)])this.finish(entry,failure('Worker pool closed',-32800),undefined,true);
    this.disposal=Promise.all([...this.retiring,...this.workers.map(worker=>this.retire(worker,{graceful:!worker.busy}))]).then(()=>{if(this.failure)throw this.failure;});this.disposal.catch(()=>{});return this.disposal;
  }
}
const obligation=row=>row.signature||row.function;
/** Splits one verification task into one task per proof obligation the listing
 * reports `ready`. One function is the smallest unit the verifier entry points
 * accept (`options.function`); assertions inside one function are not split.
 * assertionScheduling: obligations nearest the most recent edit (`recent`, a
 * position or range) get the highest priority; ties keep listing order. Fewer
 * than two ready obligations, a ready row that cannot be selected by contract
 * and function, a listing error or a requested precondition audit with rows
 * that are not ready leave the task whole (empty result). */
function splitAssertions(task,listing,{recent}={}){
  const ready=(listing?.results||[]).filter(row=>row?.status==='ready');
  if(ready.some(row=>typeof row.contract!=='string'||typeof obligation(row)!=='string')||listing?.errors?.length||ready.length<2||task.options?.function||task.options?.listing||task.options?.auditPreconditions&&listing.results.some(row=>row.status!=='ready'))return [];
  const line=recent?.start?.line??recent?.line,end=recent?.end?.line??line;
  const distance=row=>{
    if(!Number.isSafeInteger(line)||!Number.isSafeInteger(row.range?.start?.line)||!Number.isSafeInteger(row.range?.end?.line))return Infinity;
    return row.range.end.line<line?line-row.range.end.line:row.range.start.line>end?row.range.start.line-end:0;
  };
  const order=ready.map((row,index)=>({row,index,distance:distance(row)})).sort((a,b)=>a.distance-b.distance||a.index-b.index);
  const priority=new Map(order.map((item,rank)=>[item.row,Number.isFinite(item.distance)?order.length-rank:0]));
  return ready.map(row=>({row,priority:priority.get(row),task:{...task,options:{...task.options,contract:row.contract,function:obligation(row)}}}));
}
/** One report in listing order; every split task must answer exactly its own
 * obligation, otherwise the merged result would hide or duplicate a row. */
function mergeSplit(listing,parts,reports){
  const answers=new Map(parts.map((part,index)=>{
    const rows=(reports[index]?.results||[]).filter(r=>r.contract===part.row.contract&&obligation(r)===obligation(part.row));
    if(rows.length!==1)throw new Error('Split verification did not answer exactly its own obligation: '+part.row.contract+'.'+obligation(part.row));
    return [part.row,rows[0]];
  }));
  const backends=reports.map(report=>report?.backend).filter(Boolean);
  return{results:listing.results.map(row=>answers.get(row)??row),errors:[...new Map(reports.flatMap(report=>report?.errors||[]).map(e=>[JSON.stringify(e),e])).values()],
    ...(backends.length?{backend:{...backends[0],verificationMode:'functions',workers:[...new Map(backends.map(b=>[b.workerPid,b])).values()]}}:{})};
}
module.exports={WorkerPool,fingerprint,splitAssertions,mergeSplit};
