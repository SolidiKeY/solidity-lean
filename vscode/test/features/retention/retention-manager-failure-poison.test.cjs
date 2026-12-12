// Row scenario:retention-manager-failure-poison.
// Production LanguageServers manager; the failing owner is injected.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {LanguageServers}=require('../../../src/lsp-client.cjs');
const doc=name=>({uri:new URL('file:///'+name+'/'+name+'.sol'),version:1,isClosed:false,getText:()=>'contract C {}'});
test('scenario:retention-manager-failure-poison: an unconfirmed physical close keeps exactly its configuration poisoned',async()=>{
 const servers=new LanguageServers(document=>({folder:document.uri.pathname.split('/')[1]})),a=doc('a'),b=doc('b'),key=JSON.stringify({folder:'a'}),failure=Error('injected closure deadline exceeded');
 const owner={child:{pid:-1},closed:new Promise(()=>{}),dispose:async()=>{throw failure;}};
 await assert.rejects(servers.retire(key,owner),error=>error===failure);
 assert.deepEqual(servers.retirementFailures,[failure]);assert.equal(servers.retiring.size,0);assert.ok(servers.retirementKeys.has(key),'a failed retirement released its key');
 // Every later use of the poisoned configuration reports the original failure and creates no client.
 for(const method of ['textDocument/documentSymbol','textDocument/hover'])await assert.rejects(servers.request(method,a),error=>error===failure);
 await assert.rejects(servers.open(a),error=>error===failure);
 assert.throws(()=>servers.client(a),error=>error.code===-32801);assert.equal(servers.clients.size,0);assert.equal(servers.owners.size,0);
 // The unrelated configuration is not poisoned.
 await servers.settled(undefined,b);
 await assert.rejects(servers.dispose(),error=>error instanceof AggregateError&&/cleanup failed/.test(error.message)&&error.errors[0]===failure);
 assert.ok(servers.retirementKeys.has(key),'disposal cleared an unconfirmed key');
});
