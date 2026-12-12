// Row scenario:managed-workspace-cancel-delivery.
// Actual language clients, servers and compiler-worker processes for two folders; the compiler module is injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
test('scenario:managed-workspace-cancel-delivery: cancellation between the server replies and delivery cannot return workspace symbols',{skip:!s.linux},async()=>s.stack(async e=>{
 const a=e.doc('a'),b=e.doc('b');await e.symbols(a);await e.symbols(b);
 assert.deepEqual(await e.servers.workspaceSymbols('f'),[],'control: both servers answer');
 const abort=new AbortController();let replied=0;const hooks=[e.client(a),e.client(b)].map(client=>s.afterReply(client,'workspace/symbol',()=>{if(++replied===2)abort.abort();}));
 try{
  await assert.rejects(e.servers.workspaceSymbols('f',{signal:abort.signal}),error=>error.code===-32800,'a cancelled workspace request delivered its result');
  assert.equal(hooks.filter(hook=>hook.replies.length===1).length,2,'cancellation happened before the server replies');
 }finally{for(const hook of hooks)hook.restore();}
 for(const client of [e.client(a),e.client(b)])assert.equal(client.peer.pending.size,0);
 const already=new AbortController();already.abort();await assert.rejects(e.servers.workspaceSymbols('f',{signal:already.signal}),error=>error.code===-32800);
 assert.deepEqual(await e.servers.workspaceSymbols('f'),[]);
},{folders:['a','b']}));
test('scenario:managed-workspace-cancel-delivery: a client set that changes between the replies and delivery rejects the stale result',{skip:!s.linux},async()=>s.stack(async e=>{
 const a=e.doc('a'),b=e.doc('b');await e.symbols(a);await e.symbols(b);let restart;
 const hook=s.afterReply(e.client(a),'workspace/symbol',()=>{restart=e.servers.restart([b.uri]);});
 try{await assert.rejects(e.servers.workspaceSymbols('f'),error=>error.code===-32801);}finally{hook.restore();}
 await restart;
},{folders:['a','b']}));
