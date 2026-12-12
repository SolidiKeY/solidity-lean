// Row scenario:native-observer-owned-retirement-identity.
// Actual compiler-worker processes of the production pool; the compiler module and the stale
// process birth are injected. No proof worker, Lean or solver process runs.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {WorkerPool}=require('../../../src/worker-pool.cjs'),{processState}=require('../../../src/process-state.cjs'),{terminateTree}=require('../../../src/backend.cjs');
test('scenario:native-observer-owned-retirement-identity: retirement rechecks the owned birth; a changed identity is not signalled and no replacement is admitted',{skip:!s.linux},async()=>{
 const fixture=s.backend(),pool=new WorkerPool(fixture.root,path.join(fixture.root,'workers'),1),entries=s.observe(pool),abort=new AbortController();let first;
 try{
  first=pool.run(s.task(fixture.root,'hang'),{signal:abort.signal}).catch(error=>error);
  await s.until(()=>fixture.compilations().length===1,'the compiler to start');
  const worker=entries[0],birth=worker.worker.child.processBirth;assert.equal(birth,worker.identity.birth,'the pool sampled the worker birth at spawn');
  // The PID now names a process with another birth, as after PID reuse.
  worker.worker.child.processBirth=String(BigInt(birth)+1n);
  const queued=pool.run(s.task(fixture.root)).catch(error=>error);abort.abort();
  assert.equal((await first).code,-32800);
  const refusal=await queued;assert.match(refusal.message,/identity changed; refusing/,'retirement did not recheck the birth');
  assert.equal(pool.failure,refusal,'an identity refusal did not stop the pool');
  assert.ok(s.live(worker.identity),'a process whose identity could not be proven was signalled');assert.notEqual(processState(worker.identity.pid).state,'T','the unproven process was stopped');
  await assert.rejects(pool.run(s.task(fixture.root)),error=>error===refusal);assert.equal(entries.length,1,'a replacement was admitted after the identity refusal');
  await assert.rejects(pool.dispose(),error=>error===refusal);assert.equal(entries.length,1);
  // With the sampled birth restored the same owner can retire it.
  worker.worker.child.processBirth=birth;terminateTree(worker.worker.child);await worker.close;assert.equal(s.present(worker.identity),null);
 }finally{for(const entry of entries){entry.worker.child.processBirth=entry.identity.birth;s.kill(entry.identity);}await pool.dispose().catch(()=>{});await first;fixture.remove();}
});
test('scenario:native-observer-owned-retirement-identity: repeated worker generations retire to quiescence and no owned entry is retained',{skip:!s.linux},async()=>{
 const fixture=s.backend(),seen=[],released=[];
 try{
  for(let generation=0;generation<3;generation++){
   const spawned=[],pool=new WorkerPool(fixture.root,path.join(fixture.root,'workers-'+generation),1,{onSpawn:child=>{spawned.push({pid:child.pid,birth:child.processBirth});},onRetire:child=>{released.push({pid:child.pid,birth:child.processBirth});}});
   await pool.run(s.task(fixture.root,'contract G'+generation+' {} // spawn-descendant'));const descendant=fixture.descendant();
   await assert.rejects(pool.run(s.task(fixture.root,'crash')),/exited 9/);await pool.run(s.task(fixture.root));
   assert.equal(spawned.length,2);for(const identity of spawned)assert.equal(processState(identity.pid)?.birth??identity.birth,identity.birth);
   await pool.dispose();assert.equal(pool.failure,undefined);assert.equal(pool.workers.length,0);assert.equal(pool.retiring.size,0);
   seen.push(...spawned,descendant);
   for(const identity of [...spawned,descendant])assert.equal(s.live(identity),false,'generation '+generation+' left process '+identity.pid);
  }
  assert.deepEqual(released,seen.filter((identity,index)=>index%3!==2),'every spawned worker is released exactly once with its sampled identity');
 }finally{for(const identity of seen)s.kill(identity);fixture.remove();}
});
