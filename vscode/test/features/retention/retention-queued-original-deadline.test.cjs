// Row scenario:retention-queued-original-deadline.
// Production pool; the echo worker script and the admission barrier are injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {WorkerPool}=require('../../../src/worker-pool.cjs');
function echo(directory){const script=path.join(directory,'echo-worker.cjs');fs.writeFileSync(script,"process.on('message',m=>{if(m.action==='shutdown')process.exit(0);process.send({id:m.id,result:{requestDeadline:m.requestDeadline,receivedAt:Date.now()}});});");return script;}
test('scenario:retention-queued-original-deadline: work queued behind a barrier times out at its original deadline and never spawns after disposal',async()=>{
 const directory=s.temporary('barrier');let release;const pool=new WorkerPool(directory,directory,1,{script:echo(directory),startAfter:new Promise(resolve=>{release=resolve;})});
 try{
  const start=Date.now(),error=await pool.run({action:'analyze'},{timeoutMs:60}).catch(error=>error),elapsed=Date.now()-start;
  assert.equal(error.code,-32800);assert.match(error.message,/timed out/);assert.ok(elapsed>=55&&elapsed<1000,'deadline moved: '+elapsed+' ms');
  assert.equal(pool.spawned,0,'barrier-held work spawned');
  await pool.dispose();release();await s.tick();await s.tick();
  assert.equal(pool.spawned,0,'released barrier spawned after disposal');assert.equal(pool.workers.length,0);assert.equal(pool.queue.length,0);
 }finally{release();await pool.dispose().catch(()=>{});s.remove(directory);}
});
test('scenario:retention-queued-original-deadline: a delayed dispatch carries the deadline measured at the original request',async()=>{
 const directory=s.temporary('barrier');let release;const pool=new WorkerPool(directory,directory,1,{script:echo(directory),startAfter:new Promise(resolve=>{release=resolve;})});
 try{
  const admitted=Date.now(),pending=pool.run({action:'analyze'},{timeoutMs:5000});
  await s.sleep(150);const released=Date.now();release();
  const result=await pending;
  assert.ok(result.requestDeadline>=admitted+5000&&result.requestDeadline<=admitted+5050,'deadline not measured at the request');
  assert.ok(result.requestDeadline<released+5000-50,'deadline restarted when the barrier opened');assert.ok(result.receivedAt>=released);
 }finally{release();await pool.dispose().catch(()=>{});s.remove(directory);}
});
test('scenario:retention-queued-original-deadline: work queued behind a busy worker keeps its own deadline',{skip:!s.linux},async()=>{
 const fixture=s.backend(),pool=new WorkerPool(fixture.root,path.join(fixture.root,'workers'),1),entries=s.observe(pool);let first;
 try{
  first=pool.run(s.task(fixture.root,'hang')).catch(error=>error);await s.until(()=>fixture.compilations().length===1,'the compiler to start');
  const start=Date.now(),error=await pool.run(s.task(fixture.root),{timeoutMs:80}).catch(error=>error),elapsed=Date.now()-start;
  assert.equal(error.code,-32800);assert.ok(elapsed>=75&&elapsed<1000,'queued deadline moved: '+elapsed+' ms');assert.equal(entries.length,1,'queued work spawned beyond capacity');
 }finally{await pool.dispose().catch(()=>{});await first;for(const entry of entries)s.kill(entry.identity);fixture.remove();}
});
