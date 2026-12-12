// Row scenario:retention-raw-stdio-group-cleanup.
// The production language server driven over raw stdio by this test (no LanguageClient); actual
// server and compiler-worker processes; the compiler module and the frozen worker are injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {groupReadback}=require('../../../src/process-state.cjs'),{waitForClose,waitForGroup}=require('../../../src/child-lifetime.cjs');
const {raw,advertised}=s;
test('scenario:retention-raw-stdio-group-cleanup: a raw stdio owner retires the server group and every registered worker group after an ignored shutdown',{skip:!s.linux},async()=>{
 const fixture=s.backend(),e=await raw(fixture,advertised);
 try{
  e.open('contract C {} // hang');const pending=e.symbols().catch(error=>error);
  await s.until(()=>fixture.compilations().length===1,'the compiler to start');
  assert.equal(e.owned.size,1,'the worker was not registered with the raw owner');const worker=[...e.owned.values()][0];assert.equal(worker.kind,'analysis');assert.equal(groupReadback(worker).live,1);
  // The server never gets a shutdown request: the owner must retire both sessions itself.
  process.kill(e.child.pid,'SIGSTOP');
  const deadline=Date.now()+1000;
  for(const record of e.owned.values())await waitForGroup(record,{deadline,kill:true});
  await waitForClose(e.child,{closed:e.closed,kill:true,deadline});
  assert.equal(groupReadback(e.child).live,0,'server session has live members');assert.equal(groupReadback(worker).live,0,'worker session has live members');
  assert.equal(s.live({pid:worker.pid,birth:worker.processBirth}),false);
  assert.ok((await pending) instanceof Error);assert.equal(e.peer.closed,true);assert.equal(e.peer.pending.size,0);
 }finally{try{process.kill(-e.child.pid,'SIGKILL');}catch{}for(const record of e.owned.values())try{process.kill(-record.pid,'SIGKILL');}catch{}await e.closed;fixture.remove();}
});
test('scenario:retention-raw-stdio-group-cleanup: an acknowledged raw shutdown leaves both sessions empty without any forced cleanup',{skip:!s.linux},async()=>{
 const fixture=s.backend(),e=await raw(fixture,advertised);
 try{
  e.open('contract C {}');assert.deepEqual(await e.symbols(),[]);const worker=[...e.owned.values()][0];assert.ok(worker);
  assert.equal(await e.peer.request('shutdown',null,{timeoutMs:5000}),null);e.peer.notify('exit',null);
  await waitForClose(e.child,{closed:e.closed,deadline:Date.now()+1000});
  assert.equal(e.child.exitCode,0);assert.equal(e.child.signalCode,null,'cleanup was forced');
  await waitForGroup(worker,{deadline:Date.now()+1000});assert.equal(groupReadback(worker).live,0);
 }finally{try{process.kill(-e.child.pid,'SIGKILL');}catch{}for(const record of e.owned.values())try{process.kill(-record.pid,'SIGKILL');}catch{}await e.closed;fixture.remove();}
});
