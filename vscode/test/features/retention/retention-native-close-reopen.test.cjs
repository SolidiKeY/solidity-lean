// Row scenario:retention-native-close-reopen.
// Actual language client, server and compiler-worker processes; the compiler module is injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
test('scenario:retention-native-close-reopen: closing and reopening a document reuses the same processes and retains no document state',{skip:!s.linux},async()=>s.stack(async e=>{
 let doc=e.doc('a');await e.symbols(doc);
 const client=e.client(doc),first=await e.stats(doc),server=s.identity(client.child.pid),worker=s.identity(first.analysisWorkers[0]);
 const synchronizations=[client.documents.get(doc.uri.href).synchronizationId];
 for(let i=0;i<3;i++){
  const closed=doc;e.servers.close(closed.uri);closed.isClosed=true;
  assert.equal(client.documents.size,0,'the client retained a closed document');assert.equal(e.servers.owners.size,0);
  await s.until(async()=>(await client.peer.request('solidityLean/stats',{})).documents===0,'the server to drop the closed document');
  await assert.rejects(e.symbols(closed),error=>error.code===-32801,'a closed document was served');
  doc={...closed,isClosed:false,version:1};await e.symbols(doc);
  const stats=await e.stats(doc);
  assert.equal(e.client(doc),client,'reopen '+i+' replaced the client');assert.equal(stats.pid,server.pid);assert.deepEqual(stats.analysisWorkers,[worker.pid],'reopen '+i+' replaced the compiler worker');
  assert.equal(stats.documents,1);assert.equal(stats.queued,0);assert.deepEqual([...client.ownedProcesses.keys()],[worker.pid]);
  synchronizations.push(client.documents.get(doc.uri.href).synchronizationId);
 }
 assert.equal(new Set(synchronizations).size,4,'a reopened document reused an earlier synchronization identity');
 assert.equal(e.fixture.compilations().length,4,'each open was compiled exactly once');assert.equal(e.seen().length,2);
 await e.servers.dispose();assert.equal(s.present(server),null);assert.equal(s.live(worker),false);assert.equal(fs.existsSync(first.directory),false);
}));
