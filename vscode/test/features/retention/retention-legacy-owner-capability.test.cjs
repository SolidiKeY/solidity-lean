// Row scenario:retention-legacy-owner-capability.
// The production language server driven over raw stdio; actual server and compiler-worker
// processes; the compiler module is injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {waitForClose,waitForGroup}=require('../../../src/child-lifetime.cjs'),{ownedProcess,groupReadback,processState}=require('../../../src/process-state.cjs');
const {raw,advertised}=s;
test('scenario:retention-legacy-owner-capability: an owner without the capability gets spawn notifications and no registration request',{skip:!s.linux},async()=>{
 const fixture=s.backend(),e=await raw(fixture,{});
 try{
  e.open('contract C {}');assert.deepEqual(await e.symbols(),[]);
  assert.equal(e.owned.size,0,'a legacy owner received a registration request');assert.equal(e.spawned.length,1);
  const notice=e.spawned[0],state=processState(notice.pid);
  assert.deepEqual(notice,{event:'spawn',pid:notice.pid,birth:state.birth,kind:'analysis'});assert.equal(state.ppid,e.child.pid);
  // The notified identity is enough for the legacy owner to verify and retire the worker session.
  const record=ownedProcess(notice,e.child);
  assert.equal(await e.peer.request('shutdown',null,{timeoutMs:5000}),null);e.peer.notify('exit',null);
  await waitForClose(e.child,{closed:e.closed,deadline:Date.now()+1000});await waitForGroup(record,{deadline:Date.now()+1000});
  assert.equal(groupReadback(record).live,0);assert.equal(e.child.exitCode,0);
 }finally{try{process.kill(-e.child.pid,'SIGKILL');}catch{}for(const notice of e.spawned)try{process.kill(-notice.pid,'SIGKILL');}catch{}await e.closed;fixture.remove();}
});
test('scenario:retention-legacy-owner-capability: an owner that advertises the capability must acknowledge before work is dispatched',{skip:!s.linux},async()=>{
 const fixture=s.backend(),e=await raw(fixture,advertised);let release;const requests=[];
 e.peer.onRequest('solidityLean/registerOwnedProcess',params=>new Promise(resolve=>{requests.push(params);const record=ownedProcess(params,e.child);e.owned.set(record.pid,record);release=()=>resolve(true);}));
 try{
  e.open('contract C {}');const pending=e.symbols();
  await s.until(()=>release,'the registration request');await s.sleep(50);
  assert.deepEqual(fixture.compilations(),[],'work reached the worker before its owner acknowledged it');assert.equal(e.spawned.length,0,'a capable owner also received the legacy notification');
  release();assert.deepEqual(await pending,[]);assert.deepEqual(fixture.compilations(),[requests[0].pid]);
  assert.equal(await e.peer.request('shutdown',null,{timeoutMs:5000}),null);e.peer.notify('exit',null);await waitForClose(e.child,{closed:e.closed,deadline:Date.now()+1000});
 }finally{release?.();try{process.kill(-e.child.pid,'SIGKILL');}catch{}for(const record of e.owned.values())try{process.kill(-record.pid,'SIGKILL');}catch{}await e.closed;fixture.remove();}
});
