// Row scenario:managed-request-retirement-source.
// Actual language client, server and compiler-worker processes; the compiler module is injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
test('scenario:managed-request-retirement-source: a source edit while the old server retires rejects the waiting request before any client is acquired',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a');await e.symbols(doc);const old=e.client(doc),server=s.identity(old.child.pid);
 const restart=e.servers.restart([doc.uri]);assert.equal(e.servers.clients.size,0);
 const waiting=e.servers.request('textDocument/hover',doc,{position:{line:0,character:0}}).catch(error=>error);
 await s.tick();e.edit(doc,'edited during retirement');
 await restart;const error=await waiting;
 assert.equal(error.code,-32801,'a request for the superseded source survived the retirement wait');
 assert.equal(e.servers.clients.size,0,'the rejected request started a server');assert.equal(e.servers.owners.size,0);assert.equal(s.present(server),null);
 // The current source then acquires exactly one fresh server.
 assert.deepEqual(await e.symbols(doc),[]);assert.equal(e.servers.clients.size,1);assert.notEqual(e.client(doc),old);
}));
test('scenario:managed-request-retirement-source: an unchanged source waits for the retirement and is served by the replacement',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a');await e.symbols(doc);const old=e.client(doc),server=s.identity(old.child.pid);
 const restart=e.servers.restart([doc.uri]),waiting=e.symbols(doc);
 assert.deepEqual(await waiting,[]);await restart;
 assert.equal(s.present(server),null,'the replacement was admitted before the old server was gone');assert.notEqual(e.client(doc),old);
 const cancelled=new AbortController(),second=e.servers.restart([doc.uri]),aborted=e.symbols(doc,{signal:cancelled.signal}).catch(error=>error);cancelled.abort();
 assert.equal((await aborted).code,-32800);await second;assert.equal(e.servers.clients.size,0,'a cancelled waiter started a server');
}));
