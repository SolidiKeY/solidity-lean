// Row scenario:retention-native-ten-edits.
// Actual language client, server and compiler-worker processes; the compiler module is injected.
// Analog of Dafny's ResourceUsageTest over ten edits. No proof worker, Lean or solver process runs.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
test('scenario:retention-native-ten-edits: ten edits reuse one server and one compiler worker and leave nothing queued',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a');await e.symbols(doc);
 const client=e.client(doc),first=await e.stats(doc),server=s.identity(client.child.pid),worker=s.identity(first.analysisWorkers[0]);
 for(let i=0;i<10;i++){
  e.edit(doc,'edit '+i);await e.symbols(doc);const stats=await e.stats(doc);
  assert.equal(e.client(doc),client,'edit '+i+' replaced the client');assert.equal(stats.pid,server.pid);
  assert.deepEqual(stats.analysisWorkers,[worker.pid],'edit '+i+' replaced or added a compiler worker');
  assert.deepEqual(stats.workers,[],'a compiler-only workload started a proof worker');assert.deepEqual(stats.retiringWorkers,[]);assert.equal(stats.queued,0);assert.equal(stats.documents,1);
  assert.deepEqual([...client.ownedProcesses.keys()],[worker.pid]);
 }
 assert.deepEqual(e.fixture.compilations(),Array(11).fill(worker.pid),'each version was compiled exactly once by the retained worker');
 assert.ok(s.live(server)&&s.live(worker));assert.equal(s.descendants(server.pid).length,1,'the server owns more than its one worker');
 assert.equal(e.seen().length,2,'more than one server and one worker were ever observed');
}));
