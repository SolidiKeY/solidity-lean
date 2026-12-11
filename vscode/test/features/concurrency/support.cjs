// Shared fixtures for the concurrency feature tests (not a test file).
'use strict';
const fs=require('node:fs'),path=require('node:path'),os=require('node:os'),{createHash}=require('node:crypto'),{pathToFileURL}=require('node:url');
const {WorkerPool}=require('../../../src/worker-pool.cjs');
const {SolidityService}=require('../../../src/lsp-server.cjs');
const repository=path.resolve(__dirname,'../../../..');
const hash=text=>createHash('sha256').update(text).digest('hex');
const tick=()=>new Promise(resolve=>setImmediate(resolve));
const sleep=ms=>new Promise(resolve=>setTimeout(resolve,ms));
const deferred=()=>{let resolve,reject;const promise=new Promise((a,b)=>{resolve=a;reject=b;});return{promise,resolve,reject};};
const settle=promise=>promise.then(value=>({value}),error=>({error}));
/** A real WorkerPool whose child processes run stub-worker.cjs. */
function stubPool(size,options={}){
  const directory=fs.mkdtempSync(path.join(os.tmpdir(),'concurrency-pool-'));
  const pool=new WorkerPool(directory,path.join(directory,'work'),size,{script:path.join(__dirname,'stub-worker.cjs'),...options});
  return{pool,directory,async dispose(){try{await pool.dispose();}finally{fs.rmSync(directory,{recursive:true,force:true});}}};
}
const overlap=(a,b)=>a.start<b.end&&b.start<a.end;
/** Largest number of {start,end} intervals open at one instant (ends before starts on ties). */
function peak(spans){
  let open=0,most=0;
  for(const [,delta] of spans.flatMap(s=>[[s.start,1],[s.end,-1]]).sort((a,b)=>a[0]-b[0]||a[1]-b[1])){open+=delta;most=Math.max(most,open);}
  return most;
}
const source=name=>'contract '+name+' { function f() external {} }';
/** Compiler-shaped answer for `source(name)`-like text, for injected analysis. */
function compiled(text){
  const name=/contract (\w+)/.exec(text)?.[1]||'A',nameAt=text.indexOf(name),fn=text.indexOf('function'),at=text.indexOf('f()',fn),bytes=Buffer.byteLength(text);
  return{sourceHash:hash(text),rawAst:{nodeType:'SourceUnit',id:100,src:'0:'+bytes+':0',nodes:[{nodeType:'ContractDefinition',id:1,name,src:'0:'+bytes+':0',nameLocation:nameAt+':'+name.length+':0',
    nodes:fn<0?[]:[{nodeType:'FunctionDefinition',id:2,name:'f',src:fn+':'+(text.length-fn-2)+':0',nameLocation:at+':1:0'}]}]},diagnostics:[],text:'{}'};
}
const provedRow=task=>({source:task.source,sourceHash:hash(task.text),contract:/contract (\w+)/.exec(task.text)?.[1]||'A',function:'f',signature:'f()',status:'proved',range:{start:{line:0,character:0},end:{line:0,character:1}}});
/** SolidityService with injected compiler/verifier boundaries (overridable). */
function service(overrides={},configuration={}){
  fs.mkdirSync(path.join(repository,'.lake'),{recursive:true});
  const root=fs.mkdtempSync(path.join(repository,'.lake','concurrency-feature-')),events=[],state={verifications:0,analyses:0,generation:'fixed'};
  const instance=new SolidityService({notify:(method,params)=>events.push({method,params:structuredClone(params)})},root,{automaticVerification:'never',projectRoot:root,...configuration},{
    fingerprint:()=>state.generation,
    analyze:async doc=>{state.analyses++;return compiled(doc.text);},
    verify:async task=>{state.verifications++;return{results:[provedRow(task)],errors:[]};},...overrides});
  const open=(name,text=source(name),session=name+'-session')=>{
    const file=path.join(root,name+'.sol');fs.writeFileSync(file,text);
    const doc=instance.open({uri:pathToFileURL(file).href,version:1,text,synchronizationId:session});clearTimeout(doc.timer);return doc;
  };
  const edit=(doc,version,text)=>{instance.change({textDocument:{uri:doc.uri,version},contentChanges:[{text}]});clearTimeout(doc.timer);};
  const of=method=>events.filter(event=>event.method===method).map(event=>event.params);
  return{root,service:instance,events,state,open,edit,of,async dispose(){await instance.dispose();fs.rmSync(root,{recursive:true,force:true});}};
}
module.exports={repository,hash,tick,sleep,deferred,settle,stubPool,overlap,peak,source,compiled,provedRow,service};
