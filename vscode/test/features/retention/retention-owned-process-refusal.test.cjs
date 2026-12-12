// Row scenario:retention-owned-process-refusal.
// Production identity check against actual processes; the candidate registrations are injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {spawn}=require('node:child_process'),{once}=require('node:events');
const {ownedProcess,processState}=require('../../../src/process-state.cjs');
const idle=options=>spawn(process.execPath,['-e','setInterval(()=>{},1000)'],{stdio:'ignore',...options});
test('scenario:retention-owned-process-refusal: registration refuses every identity that is not a live private-session child of the owner',{skip:!s.linux},async()=>{
 const owned=idle({detached:true}),shared=idle({detached:false}),parent={pid:process.pid};await Promise.all([once(owned,'spawn'),once(shared,'spawn')]);
 const birth=processState(owned.pid).birth,valid={pid:owned.pid,birth,kind:'analysis'};
 try{
  assert.equal(ownedProcess(valid,parent).pid,owned.pid,'control: the valid identity is accepted');
  const refused=[
   ['nonexistent process',{...valid,pid:2147483647}],['stale birth',{...valid,birth:String(BigInt(birth)+1n)}],
   ['shared process group',{pid:shared.pid,birth:processState(shared.pid).birth,kind:'analysis'}],
   ['the owner itself',{pid:process.pid,birth:processState(process.pid).birth,kind:'analysis'}],
   ['unknown kind',{...valid,kind:'solver'}],['non-numeric birth',{...valid,birth:'1x'}],['numeric birth',{...valid,birth:Number(birth)}],
   ['non-integer pid',{...valid,pid:owned.pid+0.5}],['negative group pid',{...valid,pid:-owned.pid}],['zero pid',{...valid,pid:0}],['missing',undefined]];
  for(const [name,params]of refused)assert.throws(()=>ownedProcess(params,parent),/Invalid owned process registration|not owned by this server/,name+' was accepted');
  assert.throws(()=>ownedProcess(valid,{pid:owned.pid}),/Invalid owned process registration/,'a process registered itself as its own owner');
  assert.throws(()=>ownedProcess(valid,{pid:shared.pid}),/not owned by this server/,'another owner claimed the child');
  // A frozen child is still a live owned process; an exited and reaped one is not
  // (an unreaped zombie candidate is not constructed here).
  process.kill(owned.pid,'SIGSTOP');await s.until(()=>processState(owned.pid).state==='T','the child to stop');assert.equal(ownedProcess(valid,parent).pid,owned.pid);
  owned.kill('SIGKILL');await once(owned,'close');
  assert.throws(()=>ownedProcess(valid,parent),/not owned by this server/,'an exited process was accepted');
 }finally{for(const child of [owned,shared])if(child.exitCode===null&&child.signalCode===null){child.kill('SIGKILL');await once(child,'close');}}
});
test('scenario:retention-owned-process-refusal: a refused registration fails the worker task and leaves no worker behind (injected owner refusal)',{skip:!s.linux},async()=>{
 const {SolidityService}=require('../../../src/lsp-server.cjs'),fixture=s.backend(),requests=[];
 const peer={ownedProcessRegistration:true,notify(){},request:async(method,params)=>{requests.push({method,params});return false;}};
 const service=new SolidityService(peer,fixture.root,{automaticVerification:'never'},{fingerprint:()=>'injected-fingerprint'}),entries=s.observe(service.analysisPool);
 try{
  await assert.rejects(service.analysisPool.run(s.task(service.directory)),error=>error.code===-32800&&/refused child registration/.test(error.message));
  assert.equal(requests[0].method,'solidityLean/registerOwnedProcess');assert.deepEqual(requests[0].params,{pid:entries[0].identity.pid,birth:entries[0].identity.birth,kind:'analysis'});
  assert.deepEqual(fixture.compilations(),[],'work was dispatched to a worker its owner refused');
  await s.until(()=>entries[0].closed,'the refused worker to close');assert.equal(s.present(entries[0].identity),null);
 }finally{await service.dispose().catch(()=>{});for(const entry of entries)s.kill(entry.identity);fixture.remove();}
});
