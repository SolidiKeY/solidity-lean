// Row scenario:native-observer-source-synchronization.
// Actual language client, server and compiler-worker processes; the compiler module is injected.
// Stale notifications are injected into the client transport. The proof-help observer itself
// (vscode/parity/proof-help.cjs) and real proof status are not exercised here.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {createHash}=require('node:crypto');
const sha=text=>createHash('sha256').update(text).digest('hex');
test('scenario:native-observer-source-synchronization: server observations are bound to the synchronized URI, version, text and open lifetime',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a'),uri=doc.uri.href,events=[];e.servers.on('status',event=>events.push(event));
 assert.equal(e.client(doc),undefined,'a document has an owner before it is synchronized');
 await e.symbols(doc);const client=e.client(doc),first=client.documents.get(uri);
 assert.deepEqual({version:first.version,text:first.text},{version:1,text:doc.text});assert.ok(first.synchronizationId);
 await s.until(()=>events.some(event=>event.state==='ready'),'the ready status');
 for(const event of events)assert.deepEqual({uri:event.uri,version:event.version,sourceHash:event.sourceHash,synchronizationId:event.synchronizationId},{uri,version:1,sourceHash:sha(doc.text),synchronizationId:first.synchronizationId});
 // An edit keeps the open lifetime and moves version and text hash together.
 const hashes={1:sha(doc.text)};e.edit(doc,'edit');hashes[2]=sha(doc.text);await e.symbols(doc);await s.until(()=>events.some(event=>event.state==='ready'&&event.version===2),'the ready status after the edit');
 for(const event of events)assert.deepEqual({sourceHash:event.sourceHash,synchronizationId:event.synchronizationId},{sourceHash:hashes[event.version],synchronizationId:first.synchronizationId},'an observation paired a version with another text');
 // Injected notifications: only the current open lifetime of a synchronized URI is observable.
 const inject=params=>client.peer.receive({jsonrpc:'2.0',method:'solidityLean/status',params:{uri,version:2,state:'ready',functions:[],...params}});
 events.length=0;inject({synchronizationId:'not-this-lifetime',marker:'stale'});inject({uri:e.doc('b').uri.href,synchronizationId:first.synchronizationId,marker:'unsynchronized-uri'});inject({synchronizationId:first.synchronizationId,marker:'current'});
 assert.deepEqual(events.map(event=>event.marker),['current']);
 // Close ends the lifetime: its identity is refused afterwards, and a reopen gets a new one.
 e.servers.close(doc.uri);events.length=0;inject({synchronizationId:first.synchronizationId,marker:'after-close'});assert.deepEqual(events,[]);
 const reopened={...doc,version:1};await e.symbols(reopened);const second=client.documents.get(uri);
 assert.notEqual(second.synchronizationId,first.synchronizationId,'a reopened document reused the closed lifetime identity');
 await s.until(()=>events.some(event=>event.state==='ready'),'the ready status after reopen');
 for(const event of events)assert.equal(event.synchronizationId,second.synchronizationId);
 events.length=0;inject({synchronizationId:first.synchronizationId,marker:'old-lifetime'});inject({synchronizationId:second.synchronizationId,marker:'new-lifetime'});
 assert.deepEqual(events.map(event=>event.marker),['new-lifetime']);
}));
test('scenario:native-observer-source-synchronization: an edit or close during server start-up never synchronizes the superseded source',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a'),uri=doc.uri.href,starting=e.symbols(doc).catch(error=>error);
 e.edit(doc,'edited during start-up');
 assert.equal((await starting).code,-32801);
 assert.equal(e.client(doc),undefined,'a superseded source acquired an owner');assert.equal(e.servers.clients.size,0);
 const closing=e.doc('b'),pending=e.symbols(closing).catch(error=>error);closing.isClosed=true;
 assert.equal((await pending).code,-32801);assert.equal(e.servers.clients.size,0,'a closed document started a server');assert.deepEqual(e.fixture.compilations(),[]);
 // The same race against a server that is already starting: the first open starts it, the edit lands before it is ready.
 const racing=e.symbols(doc).catch(error=>error);await s.tick();const client=e.client(doc);assert.ok(client,'the current source started a server');
 e.edit(doc,'edited while the server starts');assert.equal((await racing).code,-32801);await client.ready;assert.equal(client.documents.has(uri),false,'a superseded source was synchronized');
 await e.symbols(doc);assert.equal(e.client(doc),client);assert.deepEqual({version:client.documents.get(uri).version,text:client.documents.get(uri).text},{version:3,text:doc.text});assert.equal(e.fixture.compilations().length,1,'a superseded source was compiled');
},{folders:['a','b']}));
