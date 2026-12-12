// Row scenario:retention-invalid-reset-atomic.
// Production SolidityService in this process; actual worker process; injected compiler and fingerprint.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {SolidityService}=require('../../../src/lsp-server.cjs');
const service=fixture=>new SolidityService({notify(){}},fixture.root,{automaticVerification:'never'},{fingerprint:()=>'injected-fingerprint'});
test('scenario:retention-invalid-reset-atomic: a refused configuration cancels nothing and replaces nothing',{skip:!s.linux},async()=>{
 const fixture=s.backend(),instance=service(fixture),entries=s.observe(instance.analysisPool);let pending,settled=false;
 try{
  const abort=new AbortController(),doc=instance.open({uri:new URL('file://'+path.join(instance.directory,'C.sol')).href,version:1,text:'contract C {}'});clearTimeout(doc.timer);doc.analysisAbort=abort;
  pending=instance.analysisPool.run(s.task(instance.directory,'hang')).catch(error=>error).finally(()=>{settled=true;});
  await s.until(()=>fixture.compilations().length===1,'the compiler to start');
  const before={analysis:instance.analysisPool,proof:instance.pool,settings:instance.settings,epoch:instance.buildEpoch,retirement:instance.retirement,generation:instance.generation};
  for(const invalid of [{workers:5},{workers:0},{timeoutMs:0},{automaticVerification:'sometimes'},{includePaths:[1]}])assert.throws(()=>instance.reset({...instance.settings,...invalid}),error=>error.code===-32602);
  await s.tick();
  assert.equal(abort.signal.aborted,false,'refused reset cancelled document work');
  assert.equal(instance.analysisPool,before.analysis);assert.equal(instance.pool,before.proof);assert.equal(instance.settings,before.settings);assert.equal(instance.buildEpoch,before.epoch);assert.equal(instance.retirement,before.retirement);assert.equal(instance.generation,before.generation);
  assert.equal(settled,false,'refused reset cancelled the running task');assert.ok(s.live(entries[0].identity),'refused reset retired the worker');assert.equal(instance.analysisPool.closed,false);
 }finally{await instance.dispose().catch(()=>{});await pending;for(const entry of entries)s.kill(entry.identity);fixture.remove();}
});
