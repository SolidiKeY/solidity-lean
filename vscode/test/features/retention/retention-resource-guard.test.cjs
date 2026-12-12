// Row scenario:retention-resource-guard.
// Production owned-process readback and termination against actual processes; the workload
// and the memory limit are injected. The build supervisor itself (vscode/parity) is not exercised here.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {spawn}=require('node:child_process'),{once}=require('node:events');
const {groupReadback,processState}=require('../../../src/process-state.cjs'),{terminateTree}=require('../../../src/backend.cjs'),{trackChild,waitForClose}=require('../../../src/child-lifetime.cjs');
const pageBytes=4096;
function workload(megabytes){const child=spawn(process.execPath,['-e','const b=Buffer.alloc('+megabytes+'*1048576,1);process.stdout.write("r");setInterval(()=>b[0],1000);'],{detached:true,stdio:['ignore','pipe','ignore']});child.ownedGroup=true;return child;}
test('scenario:retention-resource-guard: owned resident-memory readback attributes memory to the right session, so a limit check (made by the test) stops only that one',{skip:!s.linux},async()=>{
 const heavy=workload(96),light=workload(1),closed=[trackChild(heavy),trackChild(light)];
 try{
  await Promise.all([once(heavy.stdout,'data'),once(light.stdout,'data')]);
  const limit=(groupReadback(light).rssPages*pageBytes)+64*1048576,stopped=[];
  for(const child of [heavy,light]){const readback=groupReadback(child);assert.equal(readback.live,1);assert.ok(readback.rssPages>0,'resident memory of a live session was not read');if(readback.rssPages*pageBytes>limit){terminateTree(child);stopped.push(child);}}
  assert.deepEqual(stopped,[heavy],'the guard stopped the wrong session');
  await waitForClose(heavy,{closed:closed[0],deadline:Date.now()+1000});
  assert.deepEqual({live:groupReadback(heavy).live,rssPages:groupReadback(heavy).rssPages},{live:0,rssPages:0});assert.equal(groupReadback(light).live,1,'an unrelated owned session was stopped');
 }finally{for(const child of [heavy,light])try{process.kill(-child.pid,'SIGKILL');}catch{}await Promise.all(closed);}
});
test('scenario:retention-resource-guard: a guard cannot attribute or stop a process whose birth is not the owned one',{skip:!s.linux},async()=>{
 const child=workload(1),closed=trackChild(child);
 try{
  await once(child.stdout,'data');const birth=processState(child.pid).birth,stale={pid:child.pid,ownedGroup:true,processBirth:String(BigInt(birth)+1n)};
  assert.throws(()=>groupReadback(stale),/identity changed; refusing group cleanup/);assert.throws(()=>terminateTree(stale),/identity changed; refusing cleanup/);
  await assert.rejects(waitForClose(stale,{closed:new Promise(()=>{}),kill:true,deadline:Date.now()+200}),/identity changed/);
  assert.equal(processState(child.pid).birth,birth);assert.equal(groupReadback(child).live,1,'a stale identity stopped a live process');
 }finally{try{process.kill(-child.pid,'SIGKILL');}catch{}await closed;}
});
