// Row scenario:retention-native-thread-readback.
// Actual language client, server and compiler-worker processes; the compiler module is injected.
// Kernel thread counts are read back per owned process. No proof worker, Lean or solver process runs.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {groupReadback,processState}=require('../../../src/process-state.cjs');
test('scenario:retention-native-thread-readback: owned thread counts read back from the kernel stay within Dafny\'s tolerance over ten edits',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a');await e.symbols(doc);
 const client=e.client(doc),stats=await e.stats(doc),worker=client.ownedProcesses.get(stats.analysisWorkers[0]);
 const read=()=>({server:groupReadback(client.child),worker:groupReadback(worker)}),before=read(),samples=[];
 assert.equal(before.server.live,1);assert.equal(before.worker.live,1);assert.equal(before.server.zombies+before.worker.zombies,0);
 assert.equal(before.server.threads,processState(client.child.pid).threads,'group readback disagrees with the process readback');assert.ok(before.server.threads>=1&&before.worker.threads>=1);
 for(let i=0;i<10;i++){e.edit(doc,'edit '+i);await e.symbols(doc);samples.push(read());}
 for(const [i,sample]of samples.entries())for(const role of ['server','worker']){
  assert.equal(sample[role].live,1,role+' process count changed at edit '+i);
  assert.ok(Math.abs(sample[role].threads-before[role].threads)<=5,role+' threads moved from '+before[role].threads+' to '+sample[role].threads+' at edit '+i);
 }
 await e.servers.dispose();
 assert.deepEqual({live:groupReadback(client.child).live,threads:groupReadback(client.child).threads},{live:0,threads:0},'server threads remained after disposal');
 assert.deepEqual({live:groupReadback(worker).live,threads:groupReadback(worker).threads},{live:0,threads:0},'worker threads remained after disposal');
}));
test('scenario:retention-native-thread-readback: the readback counts a process that really adds threads and refuses a changed identity',{skip:!s.linux},async()=>{
 const {spawn}=require('node:child_process'),{once}=require('node:events');
 const child=spawn(process.execPath,['-e','const{Worker}=require("node:worker_threads");process.stdin.once("data",()=>{for(let i=0;i<4;i++)new Worker("setInterval(()=>{},1000)",{eval:true}).once("online",()=>process.stdout.write("x"));});process.stdout.write("r");setInterval(()=>{},1000);'],{detached:true,stdio:['pipe','pipe','ignore']});
 child.ownedGroup=true;
 try{
  await once(child.stdout,'data');child.processBirth=processState(child.pid).birth;const before=groupReadback(child).threads;
  child.stdin.write('go');let online=0;await new Promise(resolve=>child.stdout.on('data',chunk=>{online+=chunk.length;if(online>=4)resolve();}));
  assert.ok(groupReadback(child).threads>=before+4,'four started threads were not read back');
  assert.throws(()=>groupReadback({pid:child.pid,ownedGroup:true,processBirth:String(BigInt(child.processBirth)+1n)}),/identity changed/);
  assert.deepEqual(groupReadback({pid:child.pid,ownedGroup:false,processBirth:child.processBirth}),{entries:[],live:0,zombies:0,threads:0,rssPages:0},'a group that is not owned was read');
 }finally{child.kill('SIGKILL');await once(child,'close');}
});
