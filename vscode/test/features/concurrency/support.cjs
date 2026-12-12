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
/** Real language server process, real compiler worker and the managed client,
 * with every JSON-RPC message of the client peers recorded in order. */
function nativeSession(configuration={}){
  const {LanguageServers}=require('../../../src/lsp-client.cjs'),{RpcPeer}=require('../../../src/rpc.cjs');
  const output=fs.mkdtempSync(path.join(os.tmpdir(),'concurrency-native-')),traffic=[];let sequence=0,onWrite=null;
  const write=RpcPeer.prototype.write,receive=RpcPeer.prototype.receive;
  RpcPeer.prototype.write=function(message){traffic.push({sequence:++sequence,direction:'client',message});const result=write.call(this,message);onWrite?.(message);return result;};
  RpcPeer.prototype.receive=function(message){traffic.push({sequence:++sequence,direction:'server',message});return receive.call(this,message);};
  const servers=new LanguageServers(()=>({backendPath:repository,nodePath:process.execPath,projectRoot:output,automaticVerification:'never',workers:1,...configuration}));
  const document=(name,text)=>{const doc={uri:pathToFileURL(path.join(output,name+'.sol')),version:1,isClosed:false,text,getText(){return this.text;}};fs.writeFileSync(doc.uri,text);return doc;};
  const session={output,servers,traffic,document,
    symbols:(doc,options)=>servers.request('textDocument/documentSymbol',doc,{},options),
    client:doc=>servers.owners.get(doc.uri.href),
    synchronization:doc=>servers.owners.get(doc.uri.href).documents.get(doc.uri.href).synchronizationId,
    async edit(doc,text,step=1){doc.version+=step;doc.text=text;await servers.owners.get(doc.uri.href).sync(doc);},
    packets:doc=>traffic.filter(row=>row.direction==='server'&&row.message.method==='textDocument/publishDiagnostics'&&row.message.params.uri===doc.uri.href).map(row=>({sequence:row.sequence,...row.message.params})),
    stats:doc=>servers.owners.get(doc.uri.href).peer.request('solidityLean/stats',{}),
    /** Resolves when the client next writes a request for `method`. */
    written:method=>new Promise(resolve=>{onWrite=message=>{if(message.method===method){onWrite=null;resolve(message);}};}),
    async dispose(){
      const children=[...servers.clients.values()].map(client=>client.child).filter(Boolean);
      try{await servers.dispose();}finally{RpcPeer.prototype.write=write;RpcPeer.prototype.receive=receive;fs.rmSync(output,{recursive:true,force:true});}
      return children;
    }};
  return session;
}
const exited=child=>child.exitCode!==null||child.signalCode!==null;
const alive=pid=>{try{process.kill(pid,0);return true;}catch{return false;}};
module.exports={nativeSession,exited,alive,repository,hash,tick,sleep,deferred,settle,stubPool,overlap,peak,source,compiled,provedRow,service};
