// Row scenario:retention-native-compiler-latency.
// Actual language client, server and compiler-worker processes; the compiler module is injected,
// so the timings measure process retention (no respawn per edit), not the real compiler or a proof.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {performance}=require('node:perf_hooks');
test('scenario:retention-native-compiler-latency: warm edits are served by the retained worker without paying process start-up again',{skip:!s.linux},async()=>s.stack(async e=>{
 const doc=e.doc('a'),timed=async()=>{const start=performance.now();await e.symbols(doc);return performance.now()-start;};
 const cold=await timed(),worker=(await e.stats(doc)).analysisWorkers[0],warm=[];
 for(let i=0;i<10;i++){e.edit(doc,'edit '+i);warm.push(await timed());}
 assert.deepEqual(e.fixture.compilations(),Array(11).fill(worker),'a warm edit was not compiled by the retained worker');
 const median=s.median(warm),slowest=Math.max(...warm);
 assert.ok(median<cold,'warm median '+median.toFixed(1)+' ms is not below the cold start '+cold.toFixed(1)+' ms');
 assert.ok(slowest<5000,'a warm edit took '+slowest.toFixed(1)+' ms');
 // An unchanged document is answered from the retained analysis without another compilation.
 await timed();assert.equal(e.fixture.compilations().length,11,'an unchanged version was compiled again');
}));
