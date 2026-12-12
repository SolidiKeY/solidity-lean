// Row scenario:retention-owned-process-registration.
// Actual language client, server and compiler-worker processes; injected compiler.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {spawn}=require('node:child_process'),{once}=require('node:events');
const {ownedProcess,processState}=require('../../../src/process-state.cjs');
test('scenario:retention-owned-process-registration: the server transfers each compiler worker identity to its client and releases it on confirmed close',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a');await e.symbols(doc);
 const client=e.client(doc),stats=await e.stats(doc),pid=stats.analysisWorkers[0],state=processState(pid);
 assert.deepEqual([...client.ownedProcesses.keys()],[pid],'exactly the spawned worker is registered');
 assert.deepEqual(client.ownedProcesses.get(pid),{pid,processBirth:state.birth,ownedGroup:true,kind:'analysis'});
 assert.equal(state.ppid,client.child.pid);assert.equal(state.group,pid);assert.equal(state.session,pid);
 // The injected compiler exits its worker; the closed notification releases the exact identity.
 doc.version++;doc.text='contract C {} // crash';await e.symbols(doc).catch(()=>{});
 await s.until(()=>!client.ownedProcesses.has(pid),'the closed worker to be released');
 assert.equal(s.live({pid,birth:state.birth}),false);
 doc.version++;doc.text='contract C {} // again';await e.symbols(doc);
 const next=(await e.stats(doc)).analysisWorkers[0];assert.notEqual(next,pid);
 assert.deepEqual([...client.ownedProcesses.keys()],[next]);assert.equal(client.ownedProcesses.get(next).processBirth,processState(next).birth);
 await e.servers.dispose();assert.equal(client.ownedProcesses.size,0,'disposed client retained owned process records');
}));
test('scenario:retention-owned-process-registration: a live private-session child of the owner is accepted with its exact identity',{skip:!s.linux},async()=>{
 const child=spawn(process.execPath,['-e','setInterval(()=>{},1000)'],{detached:true,stdio:'ignore'});await once(child,'spawn');const birth=processState(child.pid).birth;
 try{for(const kind of ['analysis','proof','build'])assert.deepEqual(ownedProcess({pid:child.pid,birth,kind},{pid:process.pid}),{pid:child.pid,processBirth:birth,ownedGroup:true,kind});}
 finally{child.kill('SIGKILL');await once(child,'close');}
});
