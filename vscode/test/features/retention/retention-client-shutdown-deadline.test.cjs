// Row scenario:retention-client-shutdown-deadline.
// Production LanguageClient with an actual server process that never exits (injected transport fixture).
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {LanguageClient}=require('../../../src/lsp-client.cjs');
test('scenario:retention-client-shutdown-deadline: an uncooperative server rejects disposal at the 1000 ms deadline and is then terminated',{skip:!s.linux},async()=>{
 const fixture=s.backend(),client=new LanguageClient({backendPath:fixture.root,nodePath:s.uncooperative(fixture.root),automaticVerification:'never'});let server;
 try{
  await client.ready;server=s.identity(client.child.pid);
  const start=Date.now(),disposal=client.dispose();assert.equal(client.dispose(),disposal,'repeated disposal started a second shutdown');
  const error=await disposal.then(()=>null,error=>error),elapsed=Date.now()-start;
  assert.ok(error instanceof Error,'unconfirmed shutdown reported success');assert.match(error.message,/closure was not confirmed before shutdown deadline/);assert.match(error.message,/shutdown request replied/);
  assert.ok(elapsed>=950&&elapsed<1900,'deadline changed: '+elapsed+' ms');
  await client.closed;assert.equal(s.live(server),false,'server survived a failed disposal');assert.equal(client.peer.closed,true);assert.equal(client.peer.pending.size,0);
 }finally{await client.dispose().catch(()=>{});s.kill(server);fixture.remove();}
});
test('scenario:retention-client-shutdown-deadline: a cooperative server is confirmed closed well inside the same deadline',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a');await e.symbols(doc);const client=e.client(doc),stats=await e.stats(doc),server=s.identity(client.child.pid),worker=s.identity(stats.analysisWorkers[0]);
 const start=Date.now();await e.servers.dispose();const elapsed=Date.now()-start;
 assert.ok(elapsed<1000,'cooperative shutdown took '+elapsed+' ms');assert.equal(s.present(server),null);assert.equal(s.live(worker),false);assert.equal(client.resourcesQuiescent(),true);
}));
