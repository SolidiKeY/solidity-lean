// Rows: behavior:frontend-vc-generation-serialization.
// The compiler front end (parse, resolve, the AST the obligations are generated
// from) runs on exactly one worker, one document at a time; proofs run on their
// own pool. Native tests use the real lsp-worker and solc; no Lean, no proofs.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {WorkerPool}=require('../../../src/worker-pool.cjs');
const projects=require('../../../src/project.cjs');
const {repository,service,deferred,settle,sleep,hash,provedRow,alive}=require('./support.cjs');

function frontend(){
  const directory=fs.mkdtempSync(path.join(os.tmpdir(),'frontend-serial-')),pool=new WorkerPool(repository,path.join(directory,'work'),1),events=[];
  const compile=(name,text,options={})=>{
    const source=path.join(directory,name+'.sol');fs.writeFileSync(source,text);
    return pool.run({action:'analyze',source,text,project:projects.snapshot(source,text,{projectRoot:directory},[])},{timeoutMs:60000,...options,onStart:record=>events.push({name,event:'start',pid:record.pid})})
      .then(result=>{events.push({name,event:'end'});return result;});
  };
  return{pool,events,compile,directory,async dispose(){try{await pool.dispose();}finally{fs.rmSync(directory,{recursive:true,force:true});}}};
}
const text=(name,functions=3)=>'// SPDX-License-Identifier: MIT\npragma solidity ^0.8.34;\ncontract '+name+' {\n'+Array.from({length:functions},(_,i)=>'  function f'+i+'() external pure returns (uint256) { return '+i+'; }').join('\n')+'\n}\n';
const contracts=compiled=>compiled.rawAst.nodes.filter(n=>n.nodeType==='ContractDefinition').map(n=>n.name);

test('native: concurrent front-end requests run one at a time, in order, on one compiler process',async()=>{
  const f=frontend(),names=['One','Two','Three','Four'];
  try{
    const results=await Promise.all(names.map(name=>f.compile(name,text(name))));
    assert.deepEqual(f.events.map(e=>e.name+':'+e.event),names.flatMap(name=>[name+':start',name+':end']),'each compile starts only after the previous one answered');
    assert.equal(new Set(f.events.filter(e=>e.event==='start').map(e=>e.pid)).size,1);assert.equal(f.pool.spawned,1);
    results.forEach((compiled,i)=>{assert.equal(compiled.sourceHash,hash(text(names[i])),'the answer belongs to its own text');assert.deepEqual(contracts(compiled),[names[i]]);assert.deepEqual(compiled.diagnostics.filter(d=>d.severity==='error'),[]);});
  }finally{await f.dispose();}
});

test('native: a compile error in one document is reported for it alone and does not disturb the next document',async()=>{
  const f=frontend();
  try{
    const [good,bad,after]=await Promise.all([settle(f.compile('Good',text('Good'))),settle(f.compile('Bad','contract Bad { function broken( }')),settle(f.compile('After',text('After')))]);
    assert.deepEqual(contracts(good.value),['Good']);assert.deepEqual(contracts(after.value),['After']);
    const failed=bad.error?bad.error.diagnostics||[{severity:'error',message:bad.error.message}]:bad.value.diagnostics;
    assert.ok(failed.some(d=>d.severity==='error'),'the broken document carries its own compiler error');
    assert.equal(f.pool.spawned,1,'a compiler error does not cost the worker process');
  }finally{await f.dispose();}
});

test('native: cancelling a queued compile leaves the running one alone; cancelling the running one replaces the worker before the next',async()=>{
  const f=frontend(),queued=new AbortController(),running=new AbortController();
  try{
    const first=settle(f.compile('First',text('First',400))),second=settle(f.compile('Second',text('Second'),{signal:queued.signal})),third=settle(f.compile('Third',text('Third')));
    queued.abort();
    assert.equal((await second).error.code,-32800);assert.deepEqual(contracts((await first).value),['First']);assert.deepEqual(contracts((await third).value),['Third']);
    assert.equal(f.pool.spawned,1,'the queued cancellation retired no process');assert.equal(f.events.some(e=>e.name==='Second'),false,'the cancelled compile never reached the compiler');
    const pid=f.events[0].pid,long=settle(f.compile('Long',text('Long',1000),{signal:running.signal})),next=settle(f.compile('Next',text('Next')));
    while(!f.events.some(e=>e.name==='Long'&&e.event==='start'))await sleep(5);
    running.abort();assert.equal((await long).error.code,-32800);
    assert.deepEqual(contracts((await next).value),['Next']);
    const replacement=f.events.find(e=>e.name==='Next'&&e.event==='start').pid;
    assert.notEqual(replacement,pid,'the next compile runs on a fresh process');assert.equal(alive(pid),false,'the cancelled compiler process was closed first');
    assert.equal(f.pool.workers.length,1,'still exactly one front-end worker');
  }finally{await f.dispose();}
});

test('the service keeps one front-end worker whatever the proof worker count, also after reconfiguration',async()=>{
  const e=service({},{workers:4});
  try{
    assert.equal(e.service.analysisPool.size,1);assert.equal(e.service.pool.size,4);assert.notEqual(e.service.analysisPool,e.service.pool);
    await e.service.reset({...e.service.settings,workers:2});
    assert.equal(e.service.analysisPool.size,1);assert.equal(e.service.pool.size,2);
  }finally{await e.dispose();}
});

test('one document compiles once however many requests need it at the same time',async()=>{
  const gate=deferred(),started=deferred(),e=service({analyze:async doc=>{e.state.analyses++;const result=require('./support.cjs').compiled(doc.text);started.resolve();await gate.promise;return result;}}),doc=e.open('A');
  try{
    const requests=[e.service.analyze(doc),e.service.language('textDocument/documentSymbol',{textDocument:{uri:doc.uri}}),e.service.verify(doc.uri),e.service.workspaceSymbols('')];
    await started.promise;await sleep(20);gate.resolve();const [compiled,symbols,report,workspace]=await Promise.all(requests);
    assert.equal(e.state.analyses,1,'four requests, one front-end run');
    assert.equal(compiled.sourceHash,hash(doc.text));assert.deepEqual(symbols.map(s=>s.name),['A']);assert.equal(report.results[0].sourceHash,hash(doc.text));assert.ok(workspace.some(s=>s.name==='A'));
  }finally{gate.resolve();await e.dispose();}
});

test('a long proof does not delay the front end of another document, and obligations are generated from the compile they were requested for',async()=>{
  const gate=deferred(),started=deferred(),tasks=[];
  const e=service({verify:async task=>{tasks.push(task);if(tasks.length===1){started.resolve();await gate.promise;}return{results:[provedRow(task)],errors:[]};}}),a=e.open('A'),b=e.open('B');
  try{
    const proving=e.service.verify(a.uri);await started.promise;
    const compiledB=await e.service.analyze(b);assert.equal(compiledB.sourceHash,hash(b.text),'B compiled while the proof of A was still running');
    assert.deepEqual((await e.service.language('textDocument/documentSymbol',{textDocument:{uri:b.uri}})).map(s=>s.name),['B']);
    const second=e.service.verify(b.uri);gate.resolve();await Promise.all([proving,second]);
    assert.deepEqual(tasks.map(t=>[t.source,t.compiled.sourceHash,hash(t.text)]),[[a.path,hash(a.text),hash(a.text)],[b.path,hash(b.text),hash(b.text)]],'each verifier task carries the compile of exactly its own text');
  }finally{gate.resolve();await e.dispose();}
});

test('the verifier refuses a compile that does not belong to the text it is asked to prove',async()=>{
  const directory=fs.mkdtempSync(path.join(os.tmpdir(),'frontend-bind-')),pool=new WorkerPool(repository,path.join(directory,'work'),1);
  try{
    const source=path.join(directory,'A.sol'),original=text('A'),edited=text('A',4);fs.writeFileSync(source,original);
    const compiled=await pool.run({action:'analyze',source,text:original,project:projects.snapshot(source,original,{projectRoot:directory},[])},{timeoutMs:60000});
    const outcome=await settle(pool.run({action:'verify',source,text:edited,compiled,options:{listing:true}},{timeoutMs:60000}));
    assert.match(outcome.error.message,/Compiler snapshot hash mismatch/,'obligations are never generated from the AST of other text');
  }finally{await pool.dispose();fs.rmSync(directory,{recursive:true,force:true});}
});
