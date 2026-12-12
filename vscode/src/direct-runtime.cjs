'use strict';
const fs=require('node:fs'),path=require('node:path'),{createHash}=require('node:crypto');
const {requestFor,decorate}=require('./direct-model.cjs');
const {spawn}=require('node:child_process');
const {createInterface}=require('node:readline');
const {machine}=require('node:os');
const {trackChild,waitForClose}=require('./child-lifetime.cjs');
const {terminateTree}=require('./backend.cjs');
// Guard normal native-child retirement and replacement against unreaped owners.
const loaded=new Map(),nativeChildren=new Set(),runtimeOwners=new WeakMap();let checks=0,stopping=false,disposal,retirementFailure;
// The positioned trace producer (Solidity/Tools/PositionedTrace.lean): a build names it in
// manifest.exports. A build without the name has no producer and is never sent a trace request.
const traceExport='solidity_positioned_trace';let traces=Promise.resolve(),traceEpoch=0;
const sha=bytes=>createHash('sha256').update(bytes).digest('hex');
function candidates(root){return process.env.SOLIDITY_LEAN_DIRECT_DIR?[path.resolve(process.env.SOLIDITY_LEAN_DIRECT_DIR)]:[path.join(root,'.lake/direct-native'),path.join(root,'.lake/direct-runtime'),path.join(__dirname,'../runtime/native'),path.join(__dirname,'../runtime/direct')];}
function stamp(file){try{const s=fs.statSync(file,{bigint:true});return [s.dev,s.ino,s.size,s.mtimeNs,s.ctimeNs].map(String).join(':');}catch{return 'missing';}}
function directFingerprint(root){
 if(process.env.SOLIDITY_LEAN_DIRECT==='0')return 'disabled';
 const hash=createHash('sha256');
 hash.update(stamp(path.join(root,'web/browser/direct-bridge.c')));
 for(const dir of candidates(root)){
  hash.update(dir);for(const name of ['build.json','direct.js','direct.wasm','direct-check'])hash.update(stamp(path.join(dir,name)));
  try{const m=JSON.parse(fs.readFileSync(path.join(dir,'build.json'),'utf8'));for(const e of m.sourceFiles||[])hash.update(stamp(path.join(root,e.module.replaceAll('.','/')+'.lean')));}catch{}
 }
 return hash.digest('hex');
}
function retirementError(){return retirementFailure||Error(stopping?'Compiled verifier is retiring':'Compiled verifier load superseded');}
function current(owner){return !stopping&&!retirementFailure&&loaded.get(owner.key)===owner.promise;}
function runtimeCurrent(runtime){const owner=runtimeOwners.get(runtime);return !!owner&&current(owner);}
function evictOwn(runtime){const owner=runtimeOwners.get(runtime);if(owner&&loaded.get(owner.key)===owner.promise)loaded.delete(owner.key);}
async function nativeRuntime(dir,manifest,isCurrent){
 const executable=path.join(dir,'direct-check');
 if(manifest.platform!==process.platform||manifest.arch!==machine()||sha(fs.readFileSync(executable))!==manifest.executable)return null;
 if(stopping||retirementFailure||!isCurrent())throw retirementError();
 const start=performance.now(),child=spawn(executable,[],{stdio:['pipe','pipe','pipe'],windowsHide:true});
 const closed=trackChild(child);let pending,failed=false,retirement;
 const close=({deadline=Date.now()+1000}={})=>{
  if(retirement)return retirement;failed=true;pending?.reject(Error('Compiled verifier is retiring'));pending=undefined;
  retirement=(async()=>{terminateTree(child);await waitForClose(child,{closed,deadline});})().catch(error=>{retirementFailure??=error;throw error;});retirement.catch(()=>{});return retirement;
 };
 const owner={close};nativeChildren.add(owner);closed.then(()=>nativeChildren.delete(owner));
 const fail=error=>{failed=true;pending?.reject(error);pending=undefined;child.kill();};
 const lines=createInterface({input:child.stdout});
 const next=()=>new Promise((resolve,reject)=>{pending={resolve,reject};});
 const boot=next();
 lines.on('line',line=>{const p=pending;pending=undefined;if(!p){fail(new Error('Unexpected compiled verifier output'));return;}try{p.resolve(JSON.parse(line));}catch(error){p.reject(error);close().catch(()=>{});}});
 child.on('error',fail);child.on('exit',()=>fail(new Error('Compiled verifier stopped')));
 child.stdin.on('error',fail);
 // Consume bounded diagnostic output without exposing it as protocol results.
 child.stderr.on('data',()=>{});
 let timer;try{
  const ready=await Promise.race([boot,new Promise((_,reject)=>{timer=setTimeout(()=>reject(new Error('Compiled verifier startup timed out')),10000);})]);
  if(ready.ready!==true)throw new Error('Invalid compiled verifier handshake');
  if(!isCurrent())throw retirementError();
 }catch(error){await close();throw error;}finally{clearTimeout(timer);}
 return {manifest,bootMs:performance.now()-start,kind:'generated-c-native',close,async check(input){
  if(failed||pending)throw new Error('Compiled verifier is unavailable or busy');
  const result=next();child.stdin.write(JSON.stringify(input)+'\n',error=>{if(error)fail(error);});return result;
 },async trace(input){
  if(failed||pending)throw new Error('Compiled verifier is unavailable or busy');
  const result=next();child.stdin.write('trace '+JSON.stringify(input)+'\n',error=>{if(error)fail(error);});return result;
 }};
}
async function load(root){
 if(stopping||retirementFailure)throw retirementFailure||Error('Compiled verifier is retiring');
 if(process.env.SOLIDITY_LEAN_DIRECT==='0')return null;
 const key=root+':'+directFingerprint(root);if(loaded.has(key))return loaded.get(key);
 const previous=[...loaded.values()];loaded.clear();const owner={key,promise:null};
 const promise=(async()=>{
  await Promise.all(previous.map(async value=>{try{await(await value)?.close?.();}catch{if(retirementFailure)throw retirementFailure;}}));
  if(!current(owner))throw retirementError();
  for(const dir of candidates(root))try{
   if(!current(owner))throw retirementError();
   const manifest=JSON.parse(fs.readFileSync(path.join(dir,'build.json'),'utf8'));
   if(manifest.version!==1||manifest.leanCommit!=='797c613eb9b6d4ec95db23e3e00af9ac6657f24b')continue;
   if(!Array.isArray(manifest.sourceFiles)||!manifest.sourceFiles.some(e=>e.module==='Solidity.Tools.DirectRuntime'))continue;
   if(manifest.toolchain!==fs.readFileSync(path.join(root,'lean-toolchain'),'utf8').trim())continue;
   if(manifest.bridgeSha256&&sha(fs.readFileSync(path.join(root,'web/browser/direct-bridge.c')))!==manifest.bridgeSha256)continue;
   if(!manifest.sourceFiles.every(e=>typeof e.sourceSha256==='string'&&sha(fs.readFileSync(path.join(root,e.module.replaceAll('.','/')+'.lean')))===e.sourceSha256))continue;
   if(manifest.executable){const native=await nativeRuntime(dir,manifest,()=>current(owner));if(!current(owner)){await native?.close?.();throw retirementError();}if(native)return native;continue;}
   const wasm=fs.readFileSync(path.join(dir,'direct.wasm')),script=path.join(dir,'direct.js');
   if(sha(wasm)!==manifest.wasm||sha(fs.readFileSync(script))!==manifest.javascript)continue;
   delete require.cache[require.resolve(script)];const factory=require(script),start=performance.now();
   const module=await factory({wasmBinary:wasm,print:()=>{},printErr:()=>{}});
   if(!current(owner))throw retirementError();
   if(module.ccall('direct_init','number',[],[])!==0)continue;
   return {module,manifest,bootMs:performance.now()-start,kind:'generated-c-wasm'};
  }catch(error){if(!current(owner))throw retirementError();}
  return null;
 })();owner.promise=promise;loaded.set(key,promise);promise.then(runtime=>{if(runtime)runtimeOwners.set(runtime,owner);},()=>{});return promise;
}
async function checkDirect(root,contract,options){
 const input=requestFor(contract,options);if(!input)return null;
 const runtime=await load(root);if(stopping||retirementFailure)throw retirementFailure||Error('Compiled verifier is retiring');if(!runtime)return null;if(!runtimeCurrent(runtime)){await runtime.close?.();throw retirementError();}
 const start=performance.now();let result;
 try{result=runtime.check?await runtime.check(input):JSON.parse(runtime.module.ccall('direct_check','string',['string'],[JSON.stringify(input)]));}
 catch{await runtime.close?.();if(!runtimeCurrent(runtime))throw retirementError();evictOwn(runtime);return null;}
 if(!runtimeCurrent(runtime)){await runtime.close?.();throw retirementError();}
 result=decorate(contract,result);if(!result)return null;
 return {...result,timings:{backend:runtime.kind,checkSequence:++checks,checkMs:performance.now()-start,environmentImports:0},build:runtime.manifest.wasm??runtime.manifest.executable,bootMs:runtime.bootMs};
}
// The trace of one producer input {binding,source,request,counterexample}, through the runtime
// the check selects: the producer's parsed output ({binding,items}, {gap}, or null when the input
// has no counterexample), or null when no runtime is selected or the selected build lacks the
// export. A runtime that fails during the call is retired and the failure is thrown.
// The selected runtime if it carries the producer, else null. The check's own sources are
// manifest.sourceFiles (load() pins them); the producer's further sources are
// manifest.traceSourceFiles, compared with the files on every call (they are not part of
// directFingerprint), so a producer-only edit withdraws the trace at once, even from a runtime
// that is already loaded, and never retires the check.
async function traceRuntime(root){
 const runtime=await load(root);if(stopping||retirementFailure)throw retirementFailure||Error('Compiled verifier is retiring');if(!runtime)return null;if(!runtimeCurrent(runtime)){await runtime.close?.();throw retirementError();}
 const m=runtime.manifest;if(!Array.isArray(m.exports)||!m.exports.includes(traceExport))return null;
 try{if(!Array.isArray(m.traceSourceFiles)||!m.traceSourceFiles.every(e=>typeof e.sourceSha256==='string'&&sha(fs.readFileSync(path.join(root,e.module.replaceAll('.','/')+'.lean')))===e.sourceSha256))return null;}catch{return null;}
 return runtime;
}
async function traceOnce(root,input,{signal,timeoutMs=30000}={}){
 if(signal?.aborted)return null;
 const runtime=await traceRuntime(root);if(!runtime)return null;
 let result,timer;
 try{result=runtime.trace?await Promise.race([runtime.trace(input),new Promise((_,reject)=>{timer=setTimeout(()=>reject(Error('timed out')),timeoutMs);})]):JSON.parse(runtime.module.ccall('direct_trace','string',['string'],[JSON.stringify(input)]));}
 catch(error){await runtime.close?.();if(!runtimeCurrent(runtime))throw retirementError();evictOwn(runtime);throw Error('Compiled verifier failed to produce a trace: '+error.message);}
 finally{clearTimeout(timer);}
 if(!runtimeCurrent(runtime)){await runtime.close?.();throw retirementError();}
 return result;
}
// One trace at a time: a native runtime answers one request per line. A call still queued when
// its owner releases the runtimes, or whose signal is aborted, never loads one.
function traceDirect(root,input,options){const epoch=traceEpoch,run=traces.then(()=>{if(epoch!==traceEpoch)throw retirementError();return traceOnce(root,input,options);});traces=run.catch(()=>{});return run;}
// Whether traceDirect has a producer to ask, before the caller pays for building its input.
function traceAvailable(root){const epoch=traceEpoch,run=traces.then(async()=>{if(epoch!==traceEpoch)throw retirementError();return !!await traceRuntime(root);});traces=run.catch(()=>{});return run;}
// Retire the loaded runtimes without ending this module's service, for an owner (the extension
// host) that only traces: a later call loads a runtime again.
async function releaseDirect(){traceEpoch++;const held=[...loaded.values()];loaded.clear();await Promise.all(held.map(async value=>{try{await(await value)?.close?.();}catch{}}));}
function disposeDirect({deadline=Date.now()+1000}={}){
 if(disposal)return disposal;stopping=true;loaded.clear();
 disposal=Promise.all([...nativeChildren].map(owner=>owner.close({deadline}))).then(()=>{if(retirementFailure)throw retirementFailure;});disposal.catch(()=>{});return disposal;
}
module.exports={checkDirect,traceDirect,traceAvailable,releaseDirect,directFingerprint,disposeDirect};
