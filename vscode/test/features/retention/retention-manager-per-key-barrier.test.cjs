// Row scenario:retention-manager-per-key-barrier.
// Production LanguageServers manager; the retiring owner is injected in the first test,
// the second uses actual client, server and worker processes with the injected compiler.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {LanguageServers}=require('../../../src/lsp-client.cjs');
const doc=name=>({uri:new URL('file:///'+name+'/'+name+'.sol'),version:1,isClosed:false,getText:()=>'contract C {}'});
test('scenario:retention-manager-per-key-barrier: only the retiring configuration is barred, and only until its physical close',async()=>{
 const servers=new LanguageServers(document=>({folder:document.uri.pathname.split('/')[1]})),a=doc('a'),b=doc('b'),key=JSON.stringify({folder:'a'});let close,disposed=false;
 const owner={child:{pid:-1},closed:new Promise(resolve=>{close=resolve;}),dispose:async()=>{disposed=true;}};
 const created=[];servers.client=function(document){if(this.retirementKeys.has(JSON.stringify(this.configuration(document))))return LanguageServers.prototype.client.call(this,document);created.push(document);return{};};
 try{
  const retirement=servers.retire(key,owner);let aSettled=false,bSettled=false;
  const waitA=servers.settled(undefined,a).then(()=>{aSettled=true;}),waitB=servers.settled(undefined,b).then(()=>{bSettled=true;});
  await s.tick();await s.tick();
  assert.equal(disposed,true);assert.equal(bSettled,true,'an unrelated configuration waited for the retirement');assert.equal(aSettled,false,'the retiring configuration was admitted before physical close');
  assert.throws(()=>servers.client(a),error=>error.code===-32801&&/retiring/.test(error.message));assert.deepEqual(created,[]);
  servers.client(b);assert.deepEqual(created,[b],'the healthy configuration could not acquire a client');
  const abort=new AbortController(),cancelled=servers.settled(abort.signal,a);abort.abort();await assert.rejects(cancelled,error=>error.code===-32800);
  assert.deepEqual([...servers.retirementKeys.keys()],[key]);
  close();await retirement;await waitA;await waitB;
  assert.equal(servers.retirementKeys.size,0,'a confirmed retirement kept its key barred');assert.equal(servers.retiring.size,0);assert.deepEqual(servers.retirementFailures,[]);
 }finally{close();delete servers.client;servers.clients.clear();await servers.dispose();}
});
test('scenario:retention-manager-per-key-barrier: a folder restart admits its replacement server only after the old server and workers are gone',{skip:!s.linux},async()=>s.stack(async e=>{
 const a=e.doc('a'),b=e.doc('b');await e.symbols(a);await e.symbols(b);
 const old=e.client(a),healthy=e.client(b),oldStats=await e.stats(a),server=s.identity(old.child.pid),worker=s.identity(oldStats.analysisWorkers[0]);
 const restart=e.servers.restart([a.uri]);
 // Requests for the other folder are served while folder a is still retiring.
 e.edit(b,'during restart');await e.symbols(b);assert.equal(e.client(b),healthy);
 const pending=e.symbols(a);await restart;
 assert.equal(s.present(server),null,'old server survived its confirmed retirement');assert.equal(s.live(worker),false);
 await pending;const fresh=e.client(a);assert.notEqual(fresh,old);assert.notEqual(fresh.child.pid,server.pid);
 assert.equal(healthy.disposed,false);assert.ok(s.live(s.identity(healthy.child.pid)));
},{folders:['a','b']}));
