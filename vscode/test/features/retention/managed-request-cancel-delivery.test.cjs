// Row scenario:managed-request-cancel-delivery.
// Actual language client, server and compiler-worker processes; the compiler module is injected.
// Cancellation is injected at the exact point the real server reply reaches the client transport.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
test('scenario:managed-request-cancel-delivery: cancellation after the server reply and before delivery cannot return success',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a');await e.symbols(doc);const client=e.client(doc),abort=new AbortController();e.edit(doc,'next');
 const hook=s.afterReply(client,'textDocument/documentSymbol',()=>abort.abort());
 try{await assert.rejects(e.symbols(doc,{signal:abort.signal}),error=>error.code===-32800,'a cancelled request delivered its reply');assert.equal(hook.replies.length,1);}
 finally{hook.restore();}
 assert.equal(client.peer.pending.size,0);assert.equal(require('node:events').getEventListeners(abort.signal,'abort').length,0,'abort listener retained');
 assert.deepEqual(await e.symbols(doc),[],'the uncancelled current request was not served');assert.equal(e.client(doc),client);
}));
test('scenario:managed-request-cancel-delivery: a reply that is both cancelled and superseded is never delivered, and an already cancelled request reaches no server',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a');await e.symbols(doc);const client=e.client(doc),abort=new AbortController();e.edit(doc,'next');
 const hook=s.afterReply(client,'textDocument/documentSymbol',()=>{abort.abort();doc.version++;});
 try{await assert.rejects(e.symbols(doc,{signal:abort.signal}),error=>[-32800,-32801].includes(error.code));}finally{hook.restore();}
 const written=client.peer.next,cancelled=new AbortController();cancelled.abort();
 await assert.rejects(e.symbols(doc,{signal:cancelled.signal}),error=>error.code===-32800);assert.equal(client.peer.next,written,'an already cancelled request was sent to the server');
}));
test('scenario:managed-request-cancel-delivery: the manager alone rejects a cancellation that lands after its client has accepted the reply',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a');await e.symbols(doc);const client=e.client(doc),inner=client.request,abort=new AbortController();e.edit(doc,'next');let accepted=0;
 client.request=async function(...args){const result=await inner.apply(this,args);accepted++;abort.abort();return result;};
 try{await assert.rejects(e.symbols(doc,{signal:abort.signal}),error=>error.code===-32800);assert.equal(accepted,1);}finally{client.request=inner;}
}));
