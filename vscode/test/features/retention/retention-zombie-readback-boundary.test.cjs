// Row scenario:retention-zombie-readback-boundary.
// Production readback and group retirement against actual processes; the process tree is an injected shell fixture.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {spawn}=require('node:child_process'),{once}=require('node:events');
const {groupMembers,groupReadback,processState,running}=require('../../../src/process-state.cjs'),{trackChild,waitForClose,waitForGroup}=require('../../../src/child-lifetime.cjs');
// The shell starts a short-lived child and then becomes a program that never waits
// for it, so the child stays a zombie entry inside the owned session.
function tree(){const child=spawn('/bin/sh',['-c','sleep 0.05 & exec sleep 30'],{detached:true,stdio:['ignore','pipe','pipe']});child.ownedGroup=true;return child;}
test('scenario:retention-zombie-readback-boundary: a zombie entry is visible in the readback but is not live work',{skip:!s.linux},async()=>{
 const child=tree(),closed=trackChild(child);
 try{
  await once(child,'spawn');
  const zombie=await s.until(()=>groupMembers(child).find(row=>row.state==='Z'),'the unreaped member');
  const readback=groupReadback(child);
  assert.equal(readback.entries.length,2);assert.equal(readback.live,1);assert.equal(readback.zombies,1);
  assert.equal(running(zombie),false);assert.equal(running(processState(child.pid)),true);
  assert.equal(readback.threads,processState(child.pid).threads,'zombie threads were counted as live');
  assert.equal(processState(zombie.pid).birth,zombie.birth,'the zombie entry stays readable by identity');
  // A stopped process is frozen, not finished: it still counts as live owned work.
  process.kill(child.pid,'SIGSTOP');await s.until(()=>processState(child.pid).state==='T','the root to stop');
  assert.equal(groupReadback(child).live,1,'a stopped process was treated as retired');
  // Retirement kills the live root; only non-running entries may remain.
  await waitForClose(child,{closed,kill:true,deadline:Date.now()+1000});
  const after=groupReadback(child);assert.equal(after.live,0);assert.equal(after.threads,0);assert.ok(after.entries.every(row=>['Z','X'].includes(row.state)));
  assert.equal(processState(child.pid),null,'the reaped root kept its entry');
 }finally{try{process.kill(-child.pid,'SIGKILL');}catch{}await closed;}
});
test('scenario:retention-zombie-readback-boundary: a session holding only zombie entries is confirmed without waiting; an expired deadline is refused',{skip:!s.linux},async()=>{
 for(const state of ['Z','X'])assert.equal(running({state,threads:1}),false,state+' is an entry, not work');assert.equal(running({state:'Z',threads:2}),true,'an exited leader with a running thread is live');
 for(const state of ['R','S','D','T','t','I'])assert.equal(running({state}),true,state+' is live');assert.equal(running(null),false);assert.equal(running(undefined),false);
 const child=tree(),closed=trackChild(child);
 try{
  await once(child,'spawn');await s.until(()=>groupMembers(child).some(row=>row.state==='Z'),'the unreaped member');
  const start=Date.now();await waitForGroup(child,{deadline:start+1000});
  assert.ok(Date.now()-start<1000);assert.equal(groupReadback(child).live,0,'group wait returned with live members');await closed;
  // With the root reaped the session is at most zombie entries: confirmation is immediate.
  const again=Date.now();await waitForGroup(child,{deadline:again+1000});assert.ok(Date.now()-again<200,'zombie-only session delayed confirmation');
  await assert.rejects(waitForGroup(child,{deadline:Date.now()-1}),/not confirmed before shutdown deadline/,'an expired deadline was confirmed');
 }finally{try{process.kill(-child.pid,'SIGKILL');}catch{}await closed;}
});
test('scenario:retention-zombie-readback-boundary: an exited thread-group leader whose thread still runs is live work, not a zombie entry',{skip:!s.linux||require('node:child_process').spawnSync('python3',['-c','import ctypes']).status!==0},async()=>{
 const child=spawn('python3',['-c','import threading,time,ctypes,sys\nthreading.Thread(target=lambda:time.sleep(30)).start()\nsys.stdout.write("r");sys.stdout.flush()\nctypes.CDLL(None).pthread_exit(None)'],{detached:true,stdio:['ignore','pipe','ignore']});child.ownedGroup=true;const closed=trackChild(child);
 try{
  await once(child.stdout,'data');const leader=await s.until(()=>{const state=processState(child.pid);return state?.state==='Z'?state:null;},'the leader thread to exit');
  assert.ok(leader.threads>=2,'the surviving thread is not visible');assert.equal(running(leader),true);
  const readback=groupReadback(child);assert.deepEqual({live:readback.live,zombies:readback.zombies},{live:1,zombies:0},'a running process was read back as quiescent');assert.ok(readback.threads>=2);
  await waitForClose(child,{closed,kill:true,deadline:Date.now()+1000});assert.equal(groupReadback(child).live,0);
 }finally{try{process.kill(-child.pid,'SIGKILL');}catch{}await closed;}
});
