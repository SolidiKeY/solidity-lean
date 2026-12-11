// Shared hermetic fixtures for the retention feature tests. Every process here
// is a real OS process running production editor code (language client, server,
// worker pool, compiler worker); only the compiler module, the Lake command or
// the worker script is injected, and each test says which. Nothing here runs
// Lean, a solver or the real compiler, so no test in this directory is a native
// Dafny/VS Code parity observation.
'use strict';
const fs=require('node:fs'),os=require('node:os'),path=require('node:path'),assert=require('node:assert/strict');
const {processState,running}=require('../../../src/process-state.cjs');
const {terminateTree}=require('../../../src/backend.cjs');
const source=path.resolve(__dirname,'../../../src');
const linux=process.platform==='linux';
const tick=()=>new Promise(resolve=>setImmediate(resolve));
const sleep=ms=>new Promise(resolve=>setTimeout(resolve,ms));
async function until(predicate,label,timeoutMs=5000){const deadline=Date.now()+timeoutMs;for(;;){const value=await predicate();if(value)return value;assert.ok(Date.now()<deadline,'timed out waiting for '+label);await sleep(5);}}
function temporary(prefix){return fs.mkdtempSync(path.join(os.tmpdir(),'retention-'+prefix+'-'));}
function remove(directory){fs.rmSync(directory,{recursive:true,force:true});}
// Process identity is PID plus kernel start time; a reused PID is another process.
const identity=pid=>{const state=processState(pid);return state?{pid,birth:state.birth}:null;};
const present=owned=>{const state=processState(owned.pid);return state?.birth===owned.birth?state:null;};
const live=owned=>running(present(owned));
function kill(owned){try{if(owned&&live(owned))terminateTree({pid:owned.pid,processBirth:owned.birth});}catch{}}
function descendants(pid){const table=fs.readdirSync('/proc').filter(name=>/^\d+$/.test(name)).map(Number).map(processState).filter(Boolean),ids=new Set([pid]);let changed=true;while(changed){changed=false;for(const row of table)if(ids.has(row.ppid)&&!ids.has(row.pid)){ids.add(row.pid);changed=true;}}return table.filter(row=>ids.has(row.pid)&&row.pid!==pid);}

// Injected compiler module. Source text selects the behaviour:
//   'hang'              never returns (blocks the worker's event loop turn forever)
//   'crash'             exits the worker with code 9
//   'spawn-descendant'  starts a long-lived child of the worker and records its PID
// Any other text compiles to an empty source unit bound to the exact text hash.
const compiler=marker=>`import{spawn}from'node:child_process';import{writeFileSync,appendFileSync}from'node:fs';import{createHash}from'node:crypto';
export function compileFixture(options){const text=options.sourceBytes.toString();appendFileSync(${JSON.stringify(marker)},process.pid+'\\n');
 if(text.includes('spawn-descendant')){const child=spawn(process.execPath,['-e','setInterval(()=>{},1000)'],{stdio:'ignore'});writeFileSync(${JSON.stringify(marker+'.descendant')},String(child.pid));}
 if(text.includes('crash'))process.exit(9);
 if(text.includes('hang'))for(;;)Atomics.wait(new Int32Array(new SharedArrayBuffer(4)),0,0,1000);
 const names=[...text.matchAll(/function\\s+(\\w+)/g)].map(match=>match[1]);
 return{sourceHash:createHash('sha256').update(text).digest('hex'),diagnostics:[],fixture:text,names,rawAst:{nodeType:'SourceUnit',id:1,src:'0:'+text.length+':0',nodes:[]}};}`;
/** A backend root that passes the production startup checks and fingerprint,
 * with the compiler replaced by the fixture above. */
function backend(prefix='backend'){
 const root=temporary(prefix),marker=path.join(root,'compiled.log'),solkey=path.join(root,'solkey');
 fs.mkdirSync(path.join(root,'scripts'));fs.mkdirSync(path.join(root,'Solidity'));fs.mkdirSync(path.join(solkey,'keyext.solidity.core'),{recursive:true});
 for(const file of ['lean-toolchain','lakefile.toml','lake-manifest.json','scripts/test-solidity.mjs'])fs.writeFileSync(path.join(root,file),'');
 fs.writeFileSync(path.join(solkey,'keyext.solidity.core/build.gradle'),'// injected: no soljson pin\n');
 fs.writeFileSync(path.join(root,'scripts/source-locations.mjs'),'export const unused=true;');
 fs.writeFileSync(path.join(root,'scripts/solc-ast.mjs'),compiler(marker));
 return{root,marker,solkey,compilations:()=>fs.existsSync(marker)?fs.readFileSync(marker,'utf8').trim().split('\n').map(Number):[],descendant:()=>identity(Number(fs.readFileSync(marker+'.descendant','utf8'))),remove:()=>remove(root)};
}
/** Run `body` with the production server looking at the injected solkey root. */
async function withSolkey(fixture,body){const previous=process.env.SOLKEY_ROOT;process.env.SOLKEY_ROOT=fixture.solkey;try{return await body();}finally{if(previous===undefined)delete process.env.SOLKEY_ROOT;else process.env.SOLKEY_ROOT=previous;}}
function document(directory,name='C',text='contract C {}'){return{uri:new URL('file://'+path.join(directory,name+'.sol')),version:1,isClosed:false,text,getText(){return this.text;}};}
const task=(directory,text='contract C {}')=>({action:'analyze',source:path.join(directory,'C.sol'),text});
/** Record every worker a pool spawns together with its physical close. */
function observe(pool){const entries=[],spawn=pool.spawn.bind(pool);pool.spawn=()=>{const worker=spawn(),entry={worker,closed:false,identity:identity(worker.child.pid)};entry.close=new Promise(resolve=>worker.child.once('close',()=>{entry.closed=true;resolve();}));entries.push(entry);return worker;};return entries;}
/** Actual language client, server, pool and compiler-worker processes over the
 * injected compiler. One server per project folder, as in the extension. */
async function stack(body,{folders=['a'],configuration={}}={}){
 const fixture=backend(),project=temporary('project'),{LanguageServers}=require(path.join(source,'lsp-client.cjs')),seen=new Map();
 for(const folder of folders)fs.mkdirSync(path.join(project,folder));
 const servers=new LanguageServers(doc=>({backendPath:fixture.root,nodePath:process.execPath,projectRoot:path.dirname(require('node:url').fileURLToPath(doc.uri)),automaticVerification:'never',workers:1,...configuration}));
 const remember=pid=>{const owned=identity(pid);if(owned)seen.set(owned.pid+':'+owned.birth,owned);return owned;};
 const api={fixture,project,servers,remember,seen:()=>[...seen.values()],
  doc:(folder,text='contract C {}')=>document(path.join(project,folder),folder.toUpperCase(),text),
  client:doc=>servers.owners.get(doc.uri.toString()),
  symbols:(doc,options)=>servers.request('textDocument/documentSymbol',doc,{},options),
  edit:(doc,label)=>{doc.version++;doc.text+='\n// '+label;return doc;},
  stats:async doc=>{const client=api.client(doc),stats=await client.peer.request('solidityLean/stats',{});remember(client.child.pid);for(const pid of [...stats.workers,...stats.analysisWorkers])remember(pid);return stats;}};
 try{return await withSolkey(fixture,()=>body(api));}
 finally{const errors=[];await servers.dispose().catch(error=>errors.push(error));for(const owned of seen.values())kill(owned);fixture.remove();remove(project);}
}
/** A language-server executable that answers the protocol but never exits:
 * it replies to shutdown and ignores exit. Injected transport fixture only. */
function uncooperative(directory){
 const executable=path.join(directory,'runtime');
 fs.writeFileSync(executable,'#!'+process.execPath+'\n'+`if(process.argv.includes('--version')){console.log(process.version);process.exit(0);}const{RpcPeer}=require(${JSON.stringify(path.join(source,'rpc.cjs'))});const p=new RpcPeer(process.stdin,process.stdout);p.onRequest('initialize',()=>({capabilities:{},serverInfo:{name:'Retention fixture',version:'1.0.0'}}));p.onNotification('initialized',()=>p.notify('solidityLean/serverVersion',{name:'Retention fixture',version:'1.0.0'}));p.onRequest('shutdown',()=>null);p.onNotification('exit',()=>{});for(const m of['textDocument/didOpen','textDocument/didChange','textDocument/didClose'])p.onNotification(m,()=>{});p.onRequest('textDocument/documentSymbol',()=>[]);setInterval(()=>{},1000);`,{mode:0o700});
 return executable;
}
/** The production server driven over raw stdio by the test itself (no LanguageClient).
 * Registration requests are verified with the production identity check. */
async function raw(fixture,capabilities){
 const child=require('node:child_process').spawn(process.execPath,[path.join(source,'lsp-server.cjs')],{cwd:fixture.root,detached:true,stdio:['pipe','pipe','pipe'],env:{...process.env,SOLKEY_ROOT:fixture.solkey}});child.ownedGroup=true;
 const {RpcPeer}=require(path.join(source,'rpc.cjs')),{ownedProcess}=require(path.join(source,'process-state.cjs')),{trackChild}=require(path.join(source,'child-lifetime.cjs')),{pathToFileURL}=require('node:url');
 const closed=trackChild(child),peer=new RpcPeer(child.stdout,child.stdin),owned=new Map(),spawned=[];peer.on('close',()=>{});
 peer.onRequest('solidityLean/registerOwnedProcess',params=>{const record=ownedProcess(params,child);owned.set(record.pid,record);return true;});
 peer.onNotification('solidityLean/ownedProcess',params=>{if(params.event==='spawn')spawned.push(params);});
 for(const method of ['textDocument/publishDiagnostics','solidityLean/status','solidityLean/serverVersion','window/logMessage'])peer.onNotification(method,()=>{});
 try{await peer.request('initialize',{processId:process.pid,rootUri:pathToFileURL(fixture.root).href,capabilities,initializationOptions:{backendPath:fixture.root,settings:{automaticVerification:'never'}}},{timeoutMs:10000});peer.notify('initialized',{});}
 catch(error){try{process.kill(-child.pid,'SIGKILL');}catch{}await closed;peer.close();fixture.remove();throw error;}
 const uri=pathToFileURL(path.join(fixture.root,'C.sol')).href,open=text=>peer.notify('textDocument/didOpen',{textDocument:{uri,languageId:'solidity',version:1,text}});
 return{child,closed,peer,owned,spawned,uri,open,symbols:()=>peer.request('textDocument/documentSymbol',{textDocument:{uri}},{timeoutMs:10000})};
}
const advertised={experimental:{solidityLeanOwnedProcess:true}};
/** Run `after` once, right after the real server reply to `method` reaches the
 * client transport and before any client or manager code sees it. */
function afterReply(client,method,after){const request=client.peer.request,replies=[];client.peer.request=async function(name,...rest){const result=await request.call(this,name,...rest);if(name===method&&!replies.length){replies.push(result);after(result);}return result;};return{replies,restore:()=>{client.peer.request=request;}};}
const median=values=>{const sorted=[...values].sort((a,b)=>a-b),middle=sorted.length>>1;return sorted.length%2?sorted[middle]:(sorted[middle-1]+sorted[middle])/2;};
module.exports={afterReply,raw,advertised,stack,uncooperative,median,source,linux,tick,sleep,until,temporary,remove,identity,present,live,kill,descendants,backend,withSolkey,document,task,observe};
