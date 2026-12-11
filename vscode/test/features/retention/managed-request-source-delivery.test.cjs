// Row scenario:managed-request-source-delivery.
// Actual language client, server and compiler-worker processes; the compiler module is injected.
// The source change is injected at the exact point the real server reply reaches the client transport.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const cases=[['a version edit',doc=>{doc.version++;}],['a same-version text change',doc=>{doc.text+=' // edit';}],['a version and text edit',doc=>{doc.version++;doc.text+=' // edit';}],['a close',doc=>{doc.isClosed=true;}]];
for(const [name,mutate]of cases)test('scenario:managed-request-source-delivery: '+name+' after the server reply and before delivery rejects the request',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a');assert.deepEqual(await e.symbols(doc),[]);
 const client=e.client(doc);e.edit(doc,'next');const hook=s.afterReply(client,'textDocument/documentSymbol',()=>mutate(doc));
 try{await assert.rejects(e.symbols(doc),error=>error.code===-32801,'a reply for a superseded source was delivered');assert.equal(hook.replies.length,1,'the server reply was never produced');}
 finally{hook.restore();}
 // The manager and its processes stay usable for the current source.
 if(doc.isClosed){doc.isClosed=false;}
 assert.deepEqual(await e.symbols(doc),[]);assert.equal(e.client(doc),client,'a stale reply replaced the client');
}));
test('scenario:managed-request-source-delivery: an unchanged current source receives the server reply itself',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a');await e.symbols(doc);const client=e.client(doc);e.edit(doc,'next');let touched=false;const hook=s.afterReply(client,'textDocument/documentSymbol',()=>{touched=true;});
 try{const result=await e.symbols(doc);assert.equal(touched,true);assert.equal(result,hook.replies[0],'the delivered value is not the server reply');}finally{hook.restore();}
}));
test('scenario:managed-request-source-delivery: the manager alone rejects a source that changes after its client has accepted the reply',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a');await e.symbols(doc);const client=e.client(doc),inner=client.request;e.edit(doc,'next');let accepted=0;
 client.request=async function(...args){const result=await inner.apply(this,args);accepted++;doc.version++;return result;};
 try{await assert.rejects(e.symbols(doc),error=>error.code===-32801);assert.equal(accepted,1,'the client never accepted the reply');}finally{client.request=inner;}
}));
