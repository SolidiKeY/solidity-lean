// Row behavior:thread-retention.
// Analog of Dafny's ThreadUsageTest (thread count before and after ten edits, tolerance 5) over the
// actual language client, server and compiler-worker processes of two folders. The compiler module is
// injected: no proof worker, Lean or solver thread is measured, so this is not the paired native observation.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {groupReadback}=require('../../../src/process-state.cjs');
test('behavior:thread-retention: total owned threads stay within tolerance over ten edits per folder and return to zero on disposal',{skip:!s.linux},async()=>s.stack(async e=>{
 const docs=[e.doc('a'),e.doc('b')];for(const doc of docs)await e.symbols(doc);
 const owned=[];for(const doc of docs){const client=e.client(doc);await e.stats(doc);owned.push(client.child,...client.ownedProcesses.values());}
 const total=()=>owned.reduce((sum,child)=>sum+groupReadback(child).threads,0),processes=()=>owned.reduce((sum,child)=>sum+groupReadback(child).live,0);
 const before=total();assert.equal(processes(),4);assert.ok(before>=4);
 const samples=[];for(let i=0;i<10;i++){for(const doc of docs){e.edit(doc,'edit '+i);await e.symbols(doc);}samples.push(total());assert.equal(processes(),4,'the owned process set changed at edit '+i);}
 for(const [i,threads]of samples.entries())assert.ok(Math.abs(threads-before)<=5,'threads moved from '+before+' to '+threads+' at edit '+i);
 for(const doc of docs){const client=e.client(doc);assert.equal(owned.includes(client.child),true);assert.equal(client.ownedProcesses.size,1);}
 await e.servers.dispose();assert.equal(total(),0,'owned threads remained after disposal');assert.equal(processes(),0);
},{folders:['a','b']}));
