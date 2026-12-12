// Row scenario:retention-reset-unique-paths.
// Production SolidityService in this process; actual worker process; injected compiler and fingerprint.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {SolidityService}=require('../../../src/lsp-server.cjs');
const service=fixture=>new SolidityService({notify(){}},fixture.root,{automaticVerification:'never'},{fingerprint:()=>'injected-fingerprint'});
test('scenario:retention-reset-unique-paths: rapid reset generations never share worker directories',{skip:!s.linux},async()=>{
 const fixture=s.backend(),instance=service(fixture);
 try{
  const paths=[instance.analysisPool.directory,instance.pool.directory];
  for(let i=0;i<5;i++){instance.reset();paths.push(instance.analysisPool.directory,instance.pool.directory);}
  assert.equal(new Set(paths).size,paths.length,'two generations share a path');
  for(const directory of paths)assert.ok(directory.startsWith(instance.directory+path.sep),'generation path escapes the service directory');
  const entries=s.observe(instance.analysisPool),result=await instance.analysisPool.run(s.task(instance.directory));
  assert.equal(result.fixture,'contract C {}');assert.ok(entries[0].worker.directory.startsWith(paths.at(-2)+path.sep),'the surviving generation runs in its own directory');
  await instance.dispose();assert.equal(fs.existsSync(instance.directory),false);assert.equal(s.present(entries[0].identity),null);
 }finally{await instance.dispose().catch(()=>{});fixture.remove();}
});
