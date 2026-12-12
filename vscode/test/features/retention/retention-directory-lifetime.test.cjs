// Row scenario:retention-directory-lifetime.
// Production SolidityService in this process; actual worker process; injected compiler and fingerprint.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {SolidityService}=require('../../../src/lsp-server.cjs');
test('scenario:retention-directory-lifetime: service disposal keeps its directory until the live compiler worker has closed',{skip:!s.linux},async()=>{
 const fixture=s.backend(),service=new SolidityService({notify(){}},fixture.root,{automaticVerification:'never'},{fingerprint:()=>'injected-fingerprint'}),entries=s.observe(service.analysisPool);let pending;
 try{
  pending=service.analysisPool.run(s.task(service.directory,'hang')).catch(error=>error);
  await s.until(()=>fixture.compilations().length===1,'the compiler to start');
  const worker=entries[0];let directoryAtClose;worker.worker.child.once('close',()=>{directoryAtClose=fs.existsSync(service.directory);});
  assert.ok(fs.existsSync(worker.worker.directory),'worker directory lives under the service directory');assert.ok(worker.worker.directory.startsWith(service.directory+path.sep));
  const disposal=service.dispose();
  assert.equal(fs.existsSync(service.directory),true,'directory removed while its worker was still live');
  await disposal;
  assert.equal(directoryAtClose,true,'directory was removed before the worker closed');
  assert.equal(worker.closed,true);assert.equal(s.present(worker.identity),null);assert.equal(fs.existsSync(service.directory),false,'directory retained after confirmed closure');
  assert.equal((await pending).code,-32800);
 }finally{await service.dispose().catch(()=>{});await pending;for(const entry of entries)s.kill(entry.identity);fixture.remove();}
});
