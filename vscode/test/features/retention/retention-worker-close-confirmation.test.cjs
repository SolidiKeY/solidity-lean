// Row scenario:retention-worker-close-confirmation.
// Actual compiler-worker processes of the production pool; the compiler module is injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {WorkerPool}=require('../../../src/worker-pool.cjs');
test('scenario:retention-worker-close-confirmation: disposal returns only after a busy compiler worker has physically closed',{skip:!s.linux},async()=>{
 const fixture=s.backend(),pool=new WorkerPool(fixture.root,path.join(fixture.root,'workers'),1),entries=s.observe(pool);let pending;
 try{
  pending=pool.run(s.task(fixture.root,'hang')).catch(error=>error);
  await s.until(()=>fixture.compilations().length===1,'the compiler to start');
  const owned=entries[0].identity;assert.ok(s.live(owned),'worker is live before disposal');
  await pool.dispose();
  assert.equal(entries[0].closed,true,'disposal resolved before the child close event');
  assert.equal(s.present(owned),null,'the worker process entry survived confirmed disposal');
  assert.equal((await pending).code,-32800);assert.equal(pool.workers.length,0);
 }finally{await pool.dispose().catch(()=>{});await pending;for(const entry of entries)s.kill(entry.identity);fixture.remove();}
});
test('scenario:retention-worker-close-confirmation: an idle worker retires cooperatively and is closed before disposal returns',{skip:!s.linux},async()=>{
 const fixture=s.backend(),pool=new WorkerPool(fixture.root,path.join(fixture.root,'workers'),1),entries=s.observe(pool);
 try{
  assert.equal((await pool.run(s.task(fixture.root))).fixture,'contract C {}');
  const owned=entries[0].identity,child=entries[0].worker.child;assert.ok(s.live(owned));
  const disposal=pool.dispose();assert.equal(pool.dispose(),disposal,'repeated disposal joins the same confirmation');
  await disposal;
  assert.equal(entries[0].closed,true);assert.equal(child.exitCode,0,'idle worker took the cooperative path');assert.equal(child.signalCode,null);
  assert.equal(s.present(owned),null);
  await assert.rejects(pool.run(s.task(fixture.root)),/closed/);assert.equal(entries.length,1,'a closed pool spawned again');
 }finally{await pool.dispose().catch(()=>{});for(const entry of entries)s.kill(entry.identity);fixture.remove();}
});
