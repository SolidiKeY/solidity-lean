// Rows: behavior:launch-and-concurrency, scenario:parallel-verification.
// Real WorkerPool child processes (stub-worker.cjs) and the real SolidityService
// verification splitter; the compiler and the verifier are stubbed (no proofs).
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),path=require('node:path');
const {WorkerPool}=require('../../../src/worker-pool.cjs');
const {stubPool,overlap,peak,deferred,settle,sleep,service,hash}=require('./support.cjs');
const alive=pid=>{try{process.kill(pid,0);return true;}catch{return false;}};

test('workers launch lazily, never exceed the configured size and run that many tasks at once',async()=>{
  const e=stubPool(3);
  try{
    assert.equal(e.pool.workers.length,0,'no process before the first task');
    const results=await Promise.all(Array.from({length:7},(_,i)=>e.pool.run({label:'t'+i,delayMs:60},{owner:'o'+i})));
    assert.equal(e.pool.spawned,3);assert.equal(new Set(results.map(r=>r.pid)).size,3);
    assert.equal(peak(results),3,'exactly three tasks run at one instant');
    for(const pid of new Set(results.map(r=>r.pid)))assert.equal(results.filter(r=>r.pid===pid).every((a,_,all)=>all.every(b=>a===b||!overlap(a,b))),true,'one worker never runs two tasks at once');
  }finally{await e.dispose();}
});

test('a pool of size one is strictly serial on one process',async()=>{
  const e=stubPool(1);
  try{
    const results=await Promise.all(Array.from({length:5},(_,i)=>e.pool.run({label:'t'+i,delayMs:15})));
    assert.equal(new Set(results.map(r=>r.pid)).size,1);
    for(let i=1;i<results.length;i++)assert.ok(results[i].start>=results[i-1].end,'task '+i+' starts after its predecessor ended');
  }finally{await e.dispose();}
});

test('launch waits for the previous generation to retire and for spawn admission',async()=>{
  const gate=deferred(),admission=deferred(),spawned=[],retired=[],e=stubPool(2,{startAfter:gate.promise,onSpawn:child=>{spawned.push(child.pid);return admission.promise;},onRetire:child=>retired.push(child.pid)});
  try{
    let started=false;const pending=e.pool.run({label:'gated',delayMs:1},{onStart:()=>{started=true;}});
    await sleep(40);assert.equal(e.pool.workers.length,0,'nothing launches before the predecessor retired');
    gate.resolve();await sleep(40);assert.equal(spawned.length,1);assert.equal(started,false,'no task reaches a worker before its owner admitted the process');
    admission.resolve();const result=await pending;assert.equal(started,true);assert.equal(result.pid,spawned[0]);
    await e.pool.dispose();assert.deepEqual(retired,spawned);assert.equal(alive(spawned[0]),false,'the worker process is gone after disposal');
  }finally{gate.resolve();admission.resolve();await e.dispose();}
});

test('a refused spawn admission fails only that task and the pool launches a replacement',async()=>{
  let refuse=true;const e=stubPool(1,{onSpawn:()=>{if(refuse){refuse=false;throw new Error('owner refused');}}});
  try{
    assert.match((await settle(e.pool.run({label:'refused'}))).error.message,/owner refused/);
    const result=await e.pool.run({label:'accepted'});assert.equal(result.label,'accepted');assert.equal(e.pool.spawned,2);
  }finally{await e.dispose();}
});

test('a crashed worker fails its task, is replaced, and concurrent tasks on other workers finish',async()=>{
  const e=stubPool(2);
  try{
    const slow=e.pool.run({label:'slow',delayMs:150},{owner:'A'}),victim=settle(e.pool.run({label:'victim',delayMs:5000},{owner:'B'}));
    await sleep(60);const busy=e.pool.workers.find(w=>w.busy?.task.label==='victim');process.kill(busy.child.pid,'SIGKILL');
    assert.match((await victim).error.message,/exited/);assert.equal((await slow).label,'slow');
    const after=await e.pool.run({label:'after'});assert.notEqual(after.pid,busy.child.pid);
  }finally{await e.dispose();}
});

test('disposal with running and queued tasks rejects them all and leaves no process',async()=>{
  const e=stubPool(2);
  const work=Array.from({length:5},(_,i)=>settle(e.pool.run({label:'t'+i,delayMs:5000},{owner:'o'+i})));
  await sleep(60);const pids=e.pool.workers.map(w=>w.child.pid);assert.equal(pids.length,2);
  await e.dispose();
  for(const outcome of await Promise.all(work))assert.equal(outcome.error.code,-32800);
  assert.deepEqual(pids.map(alive),[false,false]);
  await assert.rejects(e.pool.run({label:'late'}),/closed/);
});

// scenario:parallel-verification — the service splits one verification into one
// task per function and the pool proves them on separate processes at the same time.
const four='contract P { function a() external {} function b() external {} function c() external {} function d() external {} }';
function parallelService(workers){
  const e=service({verify:undefined},{workers});
  e.service.pool.dispose();
  e.service.pool=new WorkerPool(e.root,path.join(e.service.directory,'stub-proof'),workers,{script:path.join(__dirname,'stub-worker.cjs')});
  const run=e.service.pool.run.bind(e.service.pool);
  // The service's task carries no delay; every stub task takes long enough to observe overlap.
  e.service.pool.run=(task,options)=>run({...task,delayMs:task.options.listing?1:150,compiled:undefined},options);
  return e;
}
test('two workers verify the functions of one contract at the same time and the report keeps declaration order',async()=>{
  const e=parallelService(2),doc=e.open('P',four);
  try{
    const report=await e.service.verify(doc.uri);
    assert.deepEqual(report.results.map(r=>r.function),['a','b','c','d']);assert.equal(report.results.every(r=>r.status==='proved'&&r.sourceHash===hash(four)),true);
    assert.equal(report.backend.verificationMode,'functions');assert.equal(report.backend.workers.length,2);
    const spans=report.results.map(r=>({start:r.startedAt,end:r.endedAt,pid:r.workerPid}));
    assert.equal(new Set(spans.map(s=>s.pid)).size,2,'two verifier processes');
    assert.equal(peak(spans),2,'two obligations are proved at the same time, never more than the worker limit');
    assert.equal(e.of('solidityLean/report').length,1);assert.equal(e.of('solidityLean/status').at(-1).state,'complete');
  }finally{await e.dispose();}
});
test('one worker verifies the same contract in one whole-contract task',async()=>{
  const e=parallelService(1),doc=e.open('P',four);
  try{
    const report=await e.service.verify(doc.uri);
    assert.deepEqual(report.results.map(r=>r.function),['a','b','c','d']);assert.equal(new Set(report.results.map(r=>r.workerPid)).size,1);
    assert.equal(e.service.pool.spawned,1);assert.equal(e.service.pool.dispatched,1,'no split with a single worker');
  }finally{await e.dispose();}
});
test('cancelling a parallel verification stops every split task and the edit that follows verifies only new source',async()=>{
  const e=parallelService(2),doc=e.open('P',four),abort=new AbortController();
  try{
    const first=settle(e.service.verify(doc.uri,{},abort.signal));
    await sleep(120);abort.abort();assert.equal((await first).error.code,-32800);
    assert.equal(e.service.pool.snapshot().queued,0,'no split task stays queued after cancellation');
    const next=four.replace('function d()','function e()');e.edit(doc,2,next);
    const report=await e.service.verify(doc.uri);
    assert.deepEqual(report.results.map(r=>r.function),['a','b','c','e']);assert.equal(report.results.every(r=>r.sourceHash===hash(next)),true);
    assert.equal(e.of('solidityLean/report').length,1,'the cancelled run published no report');
  }finally{await e.dispose();}
});
