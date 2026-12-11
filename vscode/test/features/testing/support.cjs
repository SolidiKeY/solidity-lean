// Shared helpers for the Testing row tests. Editor API, language service and verifier
// outcomes are injected; nothing here is rendered-UI or kernel proof evidence.
'use strict';
const assert=require('node:assert/strict'),{createHash}=require('node:crypto'),{EventEmitter}=require('node:events'),{pathToFileURL}=require('node:url');
const fs=require('node:fs'),path=require('node:path');
const {mock}=require('../../mock.cjs'),{fixture,row}=require('../../controller-fixture.cjs'),{createExtension}=require('../../../src/extension.cjs');
const tick=()=>new Promise(resolve=>setImmediate(resolve));
const sha=text=>createHash('sha256').update(text).digest('hex');
const range=(start,end,line=0)=>({start:{line,character:start},end:{line,character:end}});
const symbol=(name,kind,full,selectionRange,children=[])=>({name,kind,range:full,selectionRange,children});
const names=run=>run.calls.map(call=>call[0]);
const of=(run,name)=>run.calls.filter(call=>call[0]===name);
// Documented TestItemCollection surface only: size/forEach/get/add/delete/replace.
const children=item=>{const values=[];item.children.forEach(child=>values.push(child));return values;};
const leaves=item=>children(item).length?children(item).flatMap(leaves):[item];
const fileItem=(e,doc=e.doc)=>e.controller.items.get(doc.uri.toString());
const snapshot=item=>({id:item.id,label:item.label,range:item.range,description:item.description,children:children(item).map(snapshot)});
const idle={isCancellationRequested:false,onCancellationRequested:()=>({dispose(){}})};
const packet=(doc,rows=[row(doc)],errors=[])=>({uri:doc.uri.toString(),version:doc.version,sourceHash:sha(doc.getText()),report:{results:rows,errors}});
// One per-function progress notification, as the language service sends it.
function progress(e,doc,status='running',overrides={}){
 const r=row(doc);
 e.service.emit('status',{uri:doc.uri.toString(),version:doc.version,sourceHash:r.sourceHash,state:status==='queued'?'queued':'running',progressScope:'functions',functions:[{name:'C.f()',range:r.range,status}],...overrides});
}
// Discovery only: the tree exists, no outcome and no run.
async function listed(e,doc=e.doc){await e.api.verify(doc,{listing:true});assert.equal(e.runs.length,0,'listing must not create a test run');}
function display(e,visible){e.config.displayVerificationAsTests=visible;e.changeConfig('solidityLean.displayVerificationAsTests');}
function edit(e,doc=e.doc,suffix=' // edited'){doc.version++;doc.text+=suffix;e.events.change({document:doc,contentChanges:[{}]});}
// Every run must end exactly once and report at most one terminal outcome per item.
function wellFormed(e){
 for(const run of e.runs){
  const ended=names(run).indexOf('end');
  if(ended>=0)assert.equal(ended,run.calls.length-1,'no call may follow end: '+names(run));
  assert.ok(of(run,'end').length<=1,'run ended more than once');
  const terminal=new Map();
  for(const [name,item]of run.calls)if(['passed','failed','errored','skipped'].includes(name))terminal.set(item.id,(terminal.get(item.id)||0)+1);
  for(const [id,count]of terminal)assert.equal(count,1,'more than one terminal outcome for '+id);
 }
}
const allEnded=e=>e.runs.every(run=>of(run,'end').length===1);

// Manual runs without a language service: the profile handler drives the injected backend.
// `sources` maps file path to {contract: [function names]}.
function manual(sources={'/tmp/contract.sol':{C:['f','g']}},text='contract C {}'){
 const e=mock();e.calls=[];e.docs=new Map();e.documents=[];
 for(const fsPath of Object.keys(sources)){
  const doc=fsPath===e.doc.uri.fsPath?e.doc:{...e.doc,uri:{...e.doc.uri,fsPath}};
  doc.text=text;e.docs.set(doc.uri.toString(),doc);e.documents.push(doc);
 }
 e.rowFor=(doc,contract,name,extra={})=>({source:doc.uri.fsPath,sourceHash:sha(doc.text),contract,function:name,signature:name+'()',status:'proved',...extra});
 e.rowsFor=doc=>Object.entries(sources[doc.uri.fsPath]).flatMap(([contract,functions])=>functions.map(name=>e.rowFor(doc,contract,name)));
 e.backend=async(args,doc)=>args.listing?{results:e.rowsFor(doc).map(r=>({...r,status:'ready'})),errors:[]}:{results:[e.rowFor(doc,args.contract,args.function.split('(')[0])],errors:[]};
 e.vscode.workspace.openTextDocument=async uri=>e.docs.get(uri.toString());
 e.vscode.workspace.findFiles=async()=>e.documents.map(doc=>doc.uri);
 e.api=createExtension(e.vscode,e.context,args=>{e.calls.push(args);return e.backend(args,e.docs.get(pathToFileURL(args.source).href));});
 e.discover=async()=>{for(const doc of e.documents)await e.api.verify(doc,{listing:true});e.calls=[];};
 e.ran=()=>e.calls.map(call=>path.basename(call.source)+':'+call.contract+'.'+call.function);
 e.changeConfig=name=>e.events.configuration({affectsConfiguration:key=>key===name});
 return e;
}
// A backend whose replies the test releases by hand; `signals` records each abort signal.
function gated(e){
 const jobs=[];
 e.backend=(args,doc)=>new Promise(resolve=>jobs.push({args,signal:args.signal,finish:(extra={})=>resolve({results:[e.rowFor(doc,args.contract,args.function.split('(')[0],extra)],errors:[]})}));
 return jobs;
}
// VS Code's TestItemCollection is not iterable and is not a Map.
function strictCollections(e){
 const make=()=>{const map=new Map();return{get size(){return map.size;},forEach(fn){map.forEach(item=>fn(item));},get:id=>map.get(id),add:item=>{map.set(item.id,item);},delete:id=>{map.delete(id);},replace(items){map.clear();for(const item of items)map.set(item.id,item);}};};
 e.controller.items=make();e.controller.createTestItem=(id,label,uri)=>({id,label,uri,children:make()});
}
// The pinned upstream extension is provisioned outside git; absent means "not observed", never "equal".
const pinnedRoot=path.resolve(__dirname,'../../../../.cache/dafny-extension');
const pinnedAvailable=()=>fs.existsSync(path.join(pinnedRoot,'src/ui/verificationSymbolStatusView.ts'))&&fs.existsSync(path.join(pinnedRoot,'node_modules/typescript'));
// Real compiler DocumentSymbols for `text`, from an audited solc pin of scripts/solc-ast.mjs.
// Returns null when no audited compiler binary is provisioned beside the solkey checkout.
const auditedCompilers=[['soljson-v0.8.38+commit.1835d247.js','6c74ffba0ea4cf9521e78b16052a98208770bb7677616de08ced239f4312d390'],['soljson-v0.8.34+commit.80d5c536.js','c8649f8d57f81b3244c7d2dd662efc0620d1ae296f623b347a2c616a6cfd11d8']];
function auditedCompiler(){
 const directory=path.join(process.env.SOLKEY_ROOT||path.resolve(__dirname,'../../../../../solkey'),'keyext.solidity.core/build/soljson');
 for(const [file,sha256]of auditedCompilers)if(fs.existsSync(path.join(directory,file)))return{file:path.join(directory,file),sha256};
 return null;
}
async function compilerSymbols(text,compiler=auditedCompiler()){
 if(!compiler)return null;
 const os=require('node:os'),directory=fs.mkdtempSync(path.join(os.tmpdir(),'testing-symbols-')),source=path.join(directory,'Hierarchy.sol');
 try{
  fs.writeFileSync(source,text);
  const {compileFixture}=await import('../../../../scripts/solc-ast.mjs');
  const compiled=compileFixture({args:['--source',source,'--out',path.join(directory,'out.json'),'--no-wrapper','--compiler-file',compiler.file,'--compiler-sha256',compiler.sha256],sourceBytes:Buffer.from(text),analysisOnly:true,quiet:true});
  return{symbols:require('../../../src/language-services.cjs').index(text,compiled.rawAst).symbols,compiler:compiled.compiler,sha256:compiler.sha256};
 }finally{fs.rmSync(directory,{recursive:true,force:true});}
}
module.exports={auditedCompiler,compilerSymbols,assert,EventEmitter,mock,fixture,row,createExtension,tick,sha,range,symbol,names,of,children,leaves,fileItem,snapshot,idle,packet,progress,listed,display,edit,wellFormed,allEnded,manual,gated,strictCollections,pinnedRoot,pinnedAvailable};
