// Row scenario:retention-native-scoped-recovery.
// Actual language client, server and compiler-worker processes for two folders; the compiler module is injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
test('scenario:retention-native-scoped-recovery: restarting one folder retires only its server and workers, repeatedly',{skip:!s.linux},async()=>s.stack(async e=>{
 const a=e.doc('a'),b=e.doc('b');await e.symbols(a);await e.symbols(b);
 const healthy=e.client(b),healthyStats=await e.stats(b),healthyServer=s.identity(healthy.child.pid),healthyWorker=s.identity(healthyStats.analysisWorkers[0]);
 for(let i=0;i<3;i++){
  const old=e.client(a),oldStats=await e.stats(a),server=s.identity(old.child.pid),worker=s.identity(oldStats.analysisWorkers[0]);
  await e.servers.restart([a.uri]);
  assert.equal(s.present(server),null,'restart '+i+' left the old server');assert.equal(s.live(worker),false,'restart '+i+' left the old worker');
  assert.equal(fs.existsSync(oldStats.directory),false,'restart '+i+' left the old service directory');assert.equal(old.ownedProcesses.size,0);assert.equal(old.resourcesQuiescent(),true);
  e.edit(a,'restart '+i);await e.symbols(a);
  const fresh=e.client(a),freshStats=await e.stats(a);assert.notEqual(fresh,old);assert.notEqual(freshStats.directory,oldStats.directory);assert.equal(freshStats.analysisWorkers.length,1);
  assert.equal(e.client(b),healthy,'restart '+i+' replaced the healthy folder client');assert.equal(healthy.disposed,false);
  assert.ok(s.live(healthyServer)&&s.live(healthyWorker),'restart '+i+' touched the healthy folder processes');
  e.edit(b,'healthy '+i);await e.symbols(b);assert.deepEqual((await e.stats(b)).analysisWorkers,[healthyWorker.pid]);
 }
 assert.equal(e.servers.retirementFailures.length,0);assert.equal(e.servers.retirementKeys.size,0);
},{folders:['a','b']}));
