// Row behavior:solver-process-retention.
// Analog of Dafny's ResourceUsageTest (owned process counts before open, after analysis and after an
// edit) over the actual language client, server and compiler-worker processes. The compiler module is
// injected and no verification runs, so the proof-worker pool, Lean and solver processes are not
// observed here; retention.test.cjs holds the opt-in real-backend observations.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
test('behavior:solver-process-retention: owned process counts are stable across open, edit, cancel, close and reopen, and zero after disposal',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a'),live=()=>e.seen().filter(s.live);
 assert.equal(e.servers.clients.size,0,'a server exists before any document is opened');
 await e.symbols(doc);const client=e.client(doc),opened=await e.stats(doc),server=s.identity(client.child.pid),worker=s.identity(opened.analysisWorkers[0]);
 const expected=[server,worker].map(identity=>identity.pid+':'+identity.birth).sort(),observed=()=>live().map(identity=>identity.pid+':'+identity.birth).sort();
 assert.deepEqual(observed(),expected);assert.deepEqual(opened.workers,[],'no proof worker exists without verification');
 e.edit(doc,'edit');await e.symbols(doc);await e.stats(doc);assert.deepEqual(observed(),expected,'an edit changed the owned processes');
 // A cancelled request may or may not win its race; either way no process is added or leaked.
 e.edit(doc,'cancelled');const abort=new AbortController(),pending=e.symbols(doc,{signal:abort.signal}).catch(error=>error);abort.abort();const outcome=await pending;
 assert.ok(!(outcome instanceof Error)||[-32800,-32801].includes(outcome.code),outcome?.message);
 e.edit(doc,'after cancel');await e.symbols(doc);const afterCancel=await e.stats(doc);
 assert.equal(afterCancel.analysisWorkers.length,1);assert.equal(afterCancel.retiringWorkers.length,0);assert.equal(live().length,2,'cancellation leaked or added a process');assert.equal(s.descendants(server.pid).length,1);
 e.servers.close(doc.uri);const reopened={...doc,version:1};await e.symbols(reopened);await e.stats(reopened);
 assert.equal(live().length,2,'close and reopen changed the owned process count');assert.equal(e.client(reopened),client);
 await e.servers.dispose();assert.deepEqual(live(),[],'owned processes survived disposal');assert.equal(client.resourcesQuiescent(),true);
}));
