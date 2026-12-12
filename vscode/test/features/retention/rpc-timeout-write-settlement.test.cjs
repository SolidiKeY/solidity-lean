// Row scenario:rpc-timeout-write-settlement.
// Production RpcPeer over in-process streams; the failing output stream is injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {PassThrough,Writable}=require('node:stream'),{getEventListeners}=require('node:events'),{RpcPeer}=require('../../../src/rpc.cjs');
function failingAfterFirst(){const written=[],error=Error('injected timeout write failure');let writes=0;const output=new Writable({write(chunk,encoding,done){written.push(chunk.toString());done();}}),write=output.write.bind(output);output.write=chunk=>{if(writes++)throw error;return write(chunk);};return{output,written,error};}
test('scenario:rpc-timeout-write-settlement: a timeout whose cancel notification cannot be written settles, closes the peer and retains no request state',async t=>{
 t.mock.timers.enable({apis:['setTimeout']});
 const input=new PassThrough(),{output,written,error}=failingAfterFirst(),peer=new RpcPeer(input,output),abort=new AbortController(),closes=[];peer.on('close',reason=>closes.push(reason));
 let settlements=0;const other=peer.request('injected/other',{},{timeoutMs:60000}).then(value=>({value}),reason=>({reason}));
 const pending=peer.request('injected/never-replies',{},{signal:abort.signal,timeoutMs:20}).then(value=>({value}),reason=>({reason})).finally(()=>{settlements++;});
 try{
  // The first request used the one successful write; let the second request's own write fail the same way a dead transport would.
  assert.equal(written.length,1);
  const first=await pending;assert.equal(first.reason,error,'a request that could not be written must reject with the write failure');
  assert.equal(peer.pending.size,1);assert.equal(getEventListeners(abort.signal,'abort').length,0);
  t.mock.timers.tick(19);await s.tick();assert.equal(peer.closed,false,'timed out early');
  t.mock.timers.tick(60000);const outcome=await other;
  assert.equal(outcome.reason.code,-32800);assert.equal(outcome.reason.message,'Request timed out');
  assert.equal(peer.pending.size,0);assert.equal(peer.closed,true);assert.deepEqual(closes,[error]);assert.equal(settlements,1);
  t.mock.timers.tick(120000);await s.tick();assert.equal(closes.length,1);assert.equal(written.length,1);
 }finally{peer.close();input.destroy();output.destroy();}
});
test('scenario:rpc-timeout-write-settlement: a timeout with a signal releases the abort listener, and aborting afterwards does nothing',async t=>{
 t.mock.timers.enable({apis:['setTimeout']});
 const input=new PassThrough(),output=new PassThrough(),peer=new RpcPeer(input,output),abort=new AbortController(),frames=[];output.on('data',chunk=>frames.push(chunk.toString()));
 try{
  let settlements=0;const pending=peer.request('injected/never-replies',{},{signal:abort.signal,timeoutMs:20}).then(value=>({value}),reason=>({reason})).finally(()=>{settlements++;});
  t.mock.timers.tick(20);const outcome=await pending;
  assert.equal(outcome.reason.code,-32800);assert.equal(outcome.reason.message,'Request timed out');assert.equal(peer.closed,false,'a written timeout cancel closed a healthy peer');
  assert.equal(getEventListeners(abort.signal,'abort').length,0,'abort listener retained after timeout');assert.equal(peer.pending.size,0);
  abort.abort();await s.tick();assert.equal(settlements,1);
  assert.equal(frames.join('').match(/cancelRequest/g).length,1,'the timed-out request was cancelled twice');
 }finally{peer.close();input.destroy();output.destroy();}
});
