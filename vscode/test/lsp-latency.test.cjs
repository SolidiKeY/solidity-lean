'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {mkdtempSync,rmSync,mkdirSync,writeFileSync}=require('node:fs');
const {tmpdir}=require('node:os');
const {join}=require('node:path');
const {pathToFileURL}=require('node:url');
const {createHash}=require('node:crypto');
const {SolidityService}=require('../src/lsp-server.cjs');
const hash=text=>createHash('sha256').update(text).digest('hex');
test('edit analysis coalesces superseded buffers within the editor latency allowance',async t=>{
  const root=mkdtempSync(join(tmpdir(),'solidity-latency-')),events=[],seen=[];
  const text='contract C { function f() public pure returns(uint) { return 1; } }',uri=pathToFileURL(join(root,'C.sol')).href;
  const service=new SolidityService({notify:(method,params)=>events.push({method,params})},root,{automaticVerification:'never'},
    {fingerprint:()=>'latency-test',analyze:async doc=>{seen.push(doc.text);return {
      fixture:{header:{sourceSha256:hash(doc.text)},ast:{nodes:[]}},rawAst:{nodeType:'SourceUnit',nodes:[]},diagnostics:[],text:'{}',hash:'0x0'
    };}});
  try{
    service.open({uri,version:1,text});clearTimeout(service.docs.get(uri).timer);
    t.mock.timers.enable({apis:['setTimeout']});
    service.change({textDocument:{uri,version:2},contentChanges:[{text:text+'\n// superseded'}]});
    t.mock.timers.tick(99);assert.deepEqual(seen,[],'rapid edits still coalesce');
    const latest=text+'\n// current';
    service.change({textDocument:{uri,version:3},contentChanges:[{text:latest}]});
    t.mock.timers.tick(99);assert.deepEqual(seen,[],'superseded timer cannot analyze current text early');
    t.mock.timers.tick(1);await new Promise(resolve=>setImmediate(resolve));
    assert.deepEqual(seen,[latest],'latest edit starts compilation within 100ms');
    const diagnostics=events.filter(e=>e.method==='textDocument/publishDiagnostics').at(-1).params;
    assert.equal(diagnostics.version,3);assert.equal(diagnostics.sourceHash,hash(latest));
  }finally{await service.dispose();t.mock.timers.reset();rmSync(root,{recursive:true,force:true});}
});

const {sources,percentile,summarize,assertBudgets}=require('./perf/editor-perf.cjs');
test('latency corpus discovery includes nested Solidity sources only',()=>{
  const root=mkdtempSync(join(tmpdir(),'solidity-perf-corpus-'));
  try{
    mkdirSync(join(root,'nested'));
    for(const file of ['B.sol','A.lean','A.ast.json','nested/A.sol'])writeFileSync(join(root,file),'');
    assert.deepEqual(sources(root),[join(root,'B.sol'),join(root,'nested/A.sol')]);
  }finally{rmSync(root,{recursive:true,force:true});}
});
test('latency percentiles use nearest rank without mutating samples',()=>{
  const samples=Array.from({length:20},(_,i)=>20-i);
  assert.equal(percentile(samples,.5),10);assert.equal(percentile(samples,.95),19);
  assert.equal(samples[0],20);
  const summary=summarize({hover:samples,verifyFunction:samples});
  assert.deepEqual(summary.hover,{samples:20,p50Ms:10,p95Ms:19,budgetMs:300});
  assert.equal(summary.verifyFunction.budgetMs,1000);
});
test('latency gates reject equality, missing samples, and nonfinite timing per source',()=>{
  const file=(name,feature,value)=>({file:name,features:summarize({[feature]:value})});
  const fast=file('fast.sol','hover',[1]);
  assert.doesNotThrow(()=>assertBudgets([fast,file('slow.sol','hover',[299.99])],119999));
  for(const [feature,budget] of [['hover',300],['verifyFunction',1000]]){
    assert.doesNotThrow(()=>assertBudgets([file('ok.sol',feature,[budget-.01])],1));
    for(const samples of [[budget],[budget+1],[NaN],[Infinity],[]])
      assert.throws(()=>assertBudgets([fast,file('slow.sol',feature,samples)],1),/p95 latency budget exceeded/);
  }
  assert.throws(()=>assertBudgets([],1),/No benchmark Solidity sources/);
  for(const elapsed of [120000,120001,NaN,Infinity])
    assert.throws(()=>assertBudgets([fast],elapsed),/Whole perf run/);
});

const {notificationTiming}=require('./perf/notification-timing.cjs');
test('diagnostics latency stops at accepted receipt before synchronous server work',async()=>{
  const waiters=new Set();let clock=10,compiled=false;
  const deliver=params=>{for(const receive of waiters)receive(params);};
  const receipt=await notificationTiming({waiters,now:()=>clock,
    accept:params=>params.uri==='source.sol'&&params.version===2&&compiled,
    send(){
      clock=30;deliver({uri:'source.sol',version:1});
      clock=50;deliver({uri:'source.sol',version:2}); // migrated, not compiled
      compiled=true;clock=70;deliver({uri:'other.sol',version:2});
      clock=90;deliver({uri:'source.sol',version:2});
      clock=1000; // synchronous server work after client receipt
    }});
  assert.deepEqual(receipt,{params:{uri:'source.sol',version:2},startedAt:10,receivedAt:90,elapsedMs:80});
  assert.equal(clock,1000);assert.equal(waiters.size,0);
});
test('diagnostics waiter fails closed and cleans up on timeout or send failure',async t=>{
  const waiters=new Set();t.mock.timers.enable({apis:['setTimeout']});
  try{
    const pending=notificationTiming({waiters,accept:()=>false,send(){},timeoutMs:5000});
    const rejected=assert.rejects(pending,/No post-analysis diagnostics/);
    t.mock.timers.tick(5000);await rejected;assert.equal(waiters.size,0);
    await assert.rejects(notificationTiming({waiters,accept:()=>true,send(){throw new Error('transport failed');}}),/transport failed/);
    assert.equal(waiters.size,0);
  }finally{t.mock.timers.reset();}
});
