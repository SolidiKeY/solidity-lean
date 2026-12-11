// Row scenario:retention-worker-crash-descendant.
// Actual compiler-worker processes of the production pool; the compiler module (which starts the descendant and crashes) is injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {WorkerPool}=require('../../../src/worker-pool.cjs');
test('scenario:retention-worker-crash-descendant: a crashed worker\'s descendant is retired before its replacement runs',{skip:!s.linux},async()=>{
 const fixture=s.backend(),pool=new WorkerPool(fixture.root,path.join(fixture.root,'workers'),1),entries=s.observe(pool);let descendant;
 try{
  await pool.run(s.task(fixture.root,'spawn-descendant'));descendant=fixture.descendant();assert.ok(s.live(descendant),'descendant observed before the crash');
  assert.equal(s.present(descendant).ppid,entries[0].identity.pid);
  const spawn=pool.spawn.bind(pool);let atReplacement;pool.spawn=()=>{atReplacement={descendant:s.live(descendant),worker:s.live(entries[0].identity)};return spawn();};
  await assert.rejects(pool.run(s.task(fixture.root,'crash')),/exited 9/);
  assert.equal((await pool.run(s.task(fixture.root,'contract Recovered {}'))).fixture,'contract Recovered {}');
  assert.deepEqual(atReplacement,{descendant:false,worker:false},'replacement started before the crashed worker tree was retired');
  assert.equal(s.live(descendant),false,'worker descendant survived replacement');assert.equal(entries.length,2);
 }finally{s.kill(descendant);await pool.dispose().catch(()=>{});for(const entry of entries)s.kill(entry.identity);fixture.remove();}
});
