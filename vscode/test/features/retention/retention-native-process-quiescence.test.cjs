// Row scenario:retention-native-process-quiescence.
// Actual language client, server and compiler-worker processes for two folders; the compiler module
// (which also starts a worker descendant) is injected. No proof worker, Lean or solver process runs.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {groupReadback}=require('../../../src/process-state.cjs');
test('scenario:retention-native-process-quiescence: after disposal no owned process, descendant, request, handler or directory remains',{skip:!s.linux},async()=>s.stack(async e=>{
 const a=e.doc('a','contract A {} // spawn-descendant'),b=e.doc('b');await e.symbols(a);await e.symbols(b);
 const descendant=e.fixture.descendant();assert.ok(s.live(descendant));e.remember(descendant.pid);
 for(let i=0;i<3;i++){e.edit(b,'edit '+i);await e.symbols(b);}
 const clients=[e.client(a),e.client(b)],directories=[(await e.stats(a)).directory,(await e.stats(b)).directory],owned=clients.flatMap(client=>[...client.ownedProcesses.values()]);
 assert.equal(e.seen().length,5,'two servers, two workers and one descendant are observed');for(const identity of e.seen())assert.ok(s.live(identity));
 assert.equal(clients.every(client=>client.resourcesQuiescent()),false,'live work reported as quiescent');
 await e.servers.dispose();
 for(const identity of e.seen())assert.equal(s.live(identity),false,'process '+identity.pid+' survived disposal');
 for(const client of clients){
  assert.equal(client.resourcesQuiescent(),true);assert.equal(client.ownedProcesses.size,0);assert.equal(client.peer.closed,true);
  assert.equal(client.peer.pending.size,0,'a request stayed pending');assert.equal(client.peer.notifications.size,0);assert.equal(client.peer.requests.size,0);
  assert.equal(groupReadback(client.child).live,0);
 }
 for(const record of owned)assert.equal(groupReadback(record).live,0,'owned worker session '+record.pid+' still has live members');
 for(const directory of directories)assert.equal(fs.existsSync(directory),false,'service directory retained');
 assert.equal(e.servers.clients.size,0);assert.equal(e.servers.owners.size,0);assert.equal(e.servers.retiring.size,0);assert.equal(e.servers.retirementKeys.size,0);assert.deepEqual(e.servers.retirementFailures,[]);
 await assert.rejects(e.symbols(b),/disposed/);
},{folders:['a','b']}));
