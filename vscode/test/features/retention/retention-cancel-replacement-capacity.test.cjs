// Row scenario:retention-cancel-replacement-capacity.
// Actual compiler-worker processes of the production pool; the compiler module is injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {WorkerPool}=require('../../../src/worker-pool.cjs');
test('scenario:retention-cancel-replacement-capacity: a cancelled worker closes before the queued replacement spawns and capacity is never exceeded',{skip:!s.linux},async()=>{
 const fixture=s.backend(),pool=new WorkerPool(fixture.root,path.join(fixture.root,'workers'),1),entries=s.observe(pool),abort=new AbortController();let first,second;
 try{
  first=pool.run(s.task(fixture.root,'hang'),{signal:abort.signal}).catch(error=>error);
  await s.until(()=>fixture.compilations().length===1,'the compiler to start');
  const old=entries[0],spawn=pool.spawn.bind(pool);let atReplacement;
  pool.spawn=()=>{atReplacement={oldClosed:old.closed,oldLive:s.live(old.identity),registered:pool.workers.length};return spawn();};
  second=pool.run(s.task(fixture.root,'contract D {}')).catch(error=>error);
  assert.equal(entries.length,1,'queued work spawned beyond the pool size');
  abort.abort();
  const result=await second;assert.ok(!(result instanceof Error),result?.message);assert.equal(result.fixture,'contract D {}');
  assert.deepEqual(atReplacement,{oldClosed:true,oldLive:false,registered:0},'replacement started before the cancelled worker was retired');
  assert.equal((await first).code,-32800);assert.equal(entries.length,2);assert.equal(pool.workers.length,1);
  assert.notEqual(entries[1].identity.pid+':'+entries[1].identity.birth,old.identity.pid+':'+old.identity.birth);
 }finally{await pool.dispose().catch(()=>{});await first;await second;for(const entry of entries)s.kill(entry.identity);fixture.remove();}
});
