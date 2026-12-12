// Row scenario:retention-reset-admission-barrier.
// Production SolidityService in this process; actual worker processes; injected compiler and fingerprint.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {SolidityService}=require('../../../src/lsp-server.cjs');
const service=fixture=>new SolidityService({notify(){}},fixture.root,{automaticVerification:'never'},{fingerprint:()=>'injected-fingerprint'});
test('scenario:retention-reset-admission-barrier: the next generation cannot spawn until the previous generation has physically retired',{skip:!s.linux},async()=>{
 const fixture=s.backend(),instance=service(fixture),old=s.observe(instance.analysisPool);let stale,fresh;
 try{
  stale=instance.analysisPool.run(s.task(instance.directory,'hang')).catch(error=>error);
  await s.until(()=>fixture.compilations().length===1,'the compiler to start');
  const retirement=instance.reset(),next=instance.analysisPool,entries=s.observe(next);let oldAtSpawn;
  const spawn=next.spawn.bind(next);next.spawn=()=>{oldAtSpawn={closed:old[0].closed,live:s.live(old[0].identity)};return spawn();};
  assert.equal(next.ready,false,'new pool admitted work before retirement');assert.equal(instance.pool.ready,false);
  fresh=next.run(s.task(instance.directory,'contract Next {}'));
  await s.tick();assert.equal(entries.length,0,'queued work spawned through the barrier');
  await retirement;assert.equal(old[0].closed,true);
  assert.equal((await fresh).fixture,'contract Next {}');
  assert.deepEqual(oldAtSpawn,{closed:true,live:false});assert.equal((await stale).code,-32800);
 }finally{await instance.dispose().catch(()=>{});await stale;await Promise.resolve(fresh).catch(()=>{});for(const entry of old)s.kill(entry.identity);fixture.remove();}
});
