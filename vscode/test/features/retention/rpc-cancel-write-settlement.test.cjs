// Row scenario:rpc-cancel-write-settlement.
// Production RpcPeer over in-process streams; the failing output stream is injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {PassThrough,Writable}=require('node:stream'),{getEventListeners}=require('node:events'),{RpcPeer}=require('../../../src/rpc.cjs');
// The first write (the request) succeeds; every later write (the cancel notification) throws.
function failingAfterFirst(){const written=[],error=Error('injected cancel write failure');let writes=0;const output=new Writable({write(chunk,encoding,done){written.push(chunk.toString());done();}}),write=output.write.bind(output);output.write=chunk=>{if(writes++)throw error;return write(chunk);};return{output,written,error};}
test('scenario:rpc-cancel-write-settlement: a cancel whose notification cannot be written still settles once and releases timer, listener and peer',async t=>{
 t.mock.timers.enable({apis:['setTimeout']});
 const input=new PassThrough(),{output,written,error}=failingAfterFirst(),peer=new RpcPeer(input,output),abort=new AbortController(),closes=[];peer.on('close',reason=>closes.push(reason));
 let settlements=0;const pending=peer.request('injected/never-replies',{},{signal:abort.signal,timeoutMs:60000}).then(value=>({value}),reason=>({reason})).finally(()=>{settlements++;});
 try{
  assert.equal(peer.pending.size,1);assert.equal(getEventListeners(abort.signal,'abort').length,1);assert.equal(written.length,1);
  assert.doesNotThrow(()=>abort.abort(),'the write failure escaped the abort handler');
  const outcome=await pending;
  assert.equal(outcome.reason.code,-32800);assert.equal(outcome.reason.message,'Request cancelled');
  assert.equal(peer.pending.size,0);assert.equal(getEventListeners(abort.signal,'abort').length,0,'abort listener retained');
  assert.equal(peer.closed,true,'a transport that cannot carry the cancel stayed open');assert.deepEqual(closes,[error]);
  // The request timer is gone: running the clock past the timeout changes nothing.
  t.mock.timers.tick(120000);await s.tick();
  assert.equal(settlements,1);assert.equal(closes.length,1);assert.equal(written.length,1,'a second cancel or timeout write was attempted');
  assert.equal(peer.notifications.size,0);assert.equal(peer.requests.size,0);
  await assert.rejects(peer.request('after/close',{}),/Connection closed/);
 }finally{peer.close();input.destroy();output.destroy();}
});
test('scenario:rpc-cancel-write-settlement: a successful cancel write settles the request and keeps the peer usable; a late reply is ignored',async()=>{
 const input=new PassThrough(),output=new PassThrough(),peer=new RpcPeer(input,output),abort=new AbortController(),frames=[];output.on('data',chunk=>frames.push(chunk.toString()));
 try{
  const pending=peer.request('injected/slow',{},{signal:abort.signal}).catch(error=>error);abort.abort();
  assert.equal((await pending).code,-32800);await s.tick();
  assert.match(frames.join(''),/"method":"\$\/cancelRequest","params":\{"id":1\}/);assert.equal(peer.closed,false);assert.equal(peer.pending.size,0);assert.equal(getEventListeners(abort.signal,'abort').length,0);
  const body=JSON.stringify({jsonrpc:'2.0',id:1,result:'late'});input.write('Content-Length: '+Buffer.byteLength(body)+'\r\n\r\n'+body);await s.tick();
  assert.equal(peer.closed,false,'a late reply to a cancelled request closed the peer');
  const already=new AbortController();already.abort();await assert.rejects(peer.request('injected/never-sent',{},{signal:already.signal}),error=>error.code===-32800);assert.equal(peer.next,1,'an already cancelled request was written');
 }finally{peer.close();input.destroy();output.destroy();}
});
