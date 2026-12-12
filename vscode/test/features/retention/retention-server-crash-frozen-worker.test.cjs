// Row scenario:retention-server-crash-frozen-worker.
// Actual language client, server and compiler-worker processes; injected compiler; the freeze and the crash are injected faults.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
test('scenario:retention-server-crash-frozen-worker: a server crash cannot orphan a frozen compiler worker, and the folder recovers',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a');await e.symbols(doc);
 const client=e.client(doc),stats=await e.stats(doc),server=s.identity(client.child.pid),worker=s.identity(stats.analysisWorkers[0]);
 assert.ok(worker&&server);assert.ok(client.ownedProcesses.has(worker.pid),'worker ownership was not transferred to the client');
 process.kill(worker.pid,'SIGSTOP');
 await s.until(()=>s.present(worker)?.state==='T','the worker to stop');
 client.child.kill('SIGKILL');await client.closed;await client.dispose().catch(()=>{});
 assert.equal(s.live(worker),false,'frozen compiler worker survived its crashed server');assert.equal(s.present(server),null);
 e.edit(doc,'recovered');await e.symbols(doc);
 const recovered=e.client(doc),after=await e.stats(doc);
 assert.notEqual(recovered,client);assert.notEqual(recovered.child.pid,server.pid);assert.equal(after.analysisWorkers.length,1);assert.ok(s.live(s.identity(after.analysisWorkers[0])));
 assert.equal(s.live(worker),false);
}));
