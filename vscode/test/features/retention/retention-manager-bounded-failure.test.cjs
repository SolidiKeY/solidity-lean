// Row scenario:retention-manager-bounded-failure.
// Production LanguageServers and LanguageClient with an actual server process that never exits (injected transport fixture).
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {LanguageServers}=require('../../../src/lsp-client.cjs');
test('scenario:retention-manager-bounded-failure: a server that never exits fails its retirement within the closure deadline, is terminated, and stays reported',{skip:!s.linux},async()=>{
 const fixture=s.backend(),executable=s.uncooperative(fixture.root),servers=new LanguageServers(()=>({backendPath:fixture.root,nodePath:executable,automaticVerification:'never'})),doc=s.document(fixture.root);let server;
 try{
  await servers.open(doc);const client=servers.owners.get(doc.uri.href);server=s.identity(client.child.pid);assert.ok(s.live(server));
  const start=Date.now(),error=await servers.restart().then(()=>null,error=>error),elapsed=Date.now()-start;
  assert.ok(error instanceof Error,'unconfirmed retirement reported success');assert.match(error.message,/closure was not confirmed before shutdown deadline/);
  assert.ok(elapsed>=900&&elapsed<1900,'retirement failure was not bounded by the 1000 ms closure deadline: '+elapsed+' ms');
  await client.closed;assert.equal(s.live(server),false,'the unconfirmed server was left running');
  assert.deepEqual(servers.retirementFailures,[error]);assert.equal(servers.restarting,null,'a failed restart left the manager blocked');
  // The key stays barred only until the terminated server is physically confirmed gone; the failure stays recorded.
  await s.until(()=>servers.retirementKeys.size===0,'the confirmed-quiescent key to be released');assert.equal(client.resourcesQuiescent(),true);assert.equal(servers.clients.size,0);assert.deepEqual(servers.retirementFailures,[error]);
  await assert.rejects(servers.dispose(),failure=>failure instanceof AggregateError&&/cleanup failed/.test(failure.message)&&failure.errors[0]===error);
 }finally{await servers.dispose().catch(()=>{});s.kill(server);fixture.remove();}
});
