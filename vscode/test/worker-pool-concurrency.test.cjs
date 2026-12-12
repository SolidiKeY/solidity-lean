'use strict';
// Concurrent execution in WorkerPool with a caller-chosen worker script. Forked
// with --pool-fixture this file is that worker; otherwise it is the test.
if(process.argv.includes('--pool-fixture')&&process.send){
  let shutdownDelayMs=0;
  process.on('message',task=>{
    if(task.action==='shutdown'){setTimeout(()=>process.exit(0),shutdownDelayMs);return;}
    if(task.action==='crash')process.exit(3);
    if(task.action==='fail'){process.send({id:task.id,error:{message:'fixture refused',diagnostics:{code:'FIXTURE'}}});return;}
    if(task.slowShutdownMs)shutdownDelayMs=task.slowShutdownMs;
    const startedAt=Date.now();
    if(task.progress)process.send({id:task.id,progress:{label:task.label}});
    setTimeout(()=>process.send({id:task.id,result:{label:task.label,pid:process.pid,startedAt,finishedAt:Date.now(),directory:task.directory,root:task.root}}),task.ms??0);
  });
  process.on('disconnect',()=>process.exit(0));
}else{
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const {WorkerPool}=require('../src/worker-pool.cjs');
const {overlap}=require('./perf/editor-perf.cjs');
// Outside every directory the server fingerprint hashes.
function fixture(t,size,options={}){
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'pool-concurrency-'));
  const pool=new WorkerPool(root,path.join(root,'workers'),size,{script:__filename,args:['--pool-fixture'],...options});
  t.after(async()=>{try{await pool.dispose();}catch{}fs.rmSync(root,{recursive:true,force:true});});
  return {root,pool};
}
const sleep=(label,ms=400)=>({action:'sleep',label,ms});

test('default pool options keep the verifier worker, no extra arguments and the one-second retirement',()=>{
  const pool=new WorkerPool('/nonexistent','/nonexistent/workers');
  assert.equal(pool.script,path.join(__dirname,'../src/lsp-worker.cjs'));
  assert.deepEqual(pool.args,[]);assert.equal(pool.retireGraceMs,1000);assert.equal(pool.size,1);assert.equal(pool.spawned,0);
});
test('a pool of three runs three tasks at once and returns results in request order',async t=>{
  const {root,pool}=fixture(t,3),starts=[];
  const results=await Promise.all(['a','b','c','d','e','f'].map(label=>pool.run(sleep(label,1000),{onStart:info=>starts.push({label,...info})})));
  assert.deepEqual(results.map(r=>r.label),['a','b','c','d','e','f']);
  const lap=overlap(results);
  assert.equal(lap.peak,3,'three workers overlap');assert.ok(lap.rows.every(r=>r.max<=3));
  assert.equal(new Set(results.map(r=>r.pid)).size,3);assert.equal(pool.spawned,3);
  // Dispatch records name the worker that ran each task.
  assert.deepEqual(starts.map(s=>s.label),['a','b','c','d','e','f'],'first come first served');
  assert.deepEqual([...new Set(starts.map(s=>s.worker))].sort(),[0,1,2]);
  for(const start of starts){
    const result=results.find(r=>r.label===start.label);
    assert.equal(start.pid,result.pid);assert.ok(start.dispatchedAt<=result.finishedAt);
    assert.equal(result.root,root);assert.ok(result.directory.startsWith(path.join(root,'workers')));
  }
  // Each worker keeps its own directory.
  assert.equal(new Set(results.map(r=>r.directory)).size,3);
});
test('a pool of one stays strictly serial and first come first served',async t=>{
  const {pool}=fixture(t,1),starts=[];
  const results=await Promise.all(['a','b','c','d'].map(label=>pool.run(sleep(label,80),{onStart:info=>starts.push(info.worker)})));
  assert.equal(overlap(results).peak,1,'no two tasks overlap');
  assert.equal(new Set(results.map(r=>r.pid)).size,1);assert.equal(pool.spawned,1);assert.deepEqual(starts,[0,0,0,0]);
  for(let i=1;i<results.length;i++)assert.ok(results[i].startedAt>=results[i-1].finishedAt,'next task starts after the previous one finished');
});
test('a task without a dispatch observer runs as before and progress still reaches its caller',async t=>{
  const {pool}=fixture(t,2),progress=[];
  const [plain,observed]=await Promise.all([pool.run(sleep('plain',20)),pool.run({...sleep('observed',20),progress:true},{onProgress:p=>progress.push(p)})]);
  assert.equal(plain.label,'plain');assert.equal(observed.label,'observed');assert.deepEqual(progress,[{label:'observed'}]);
});
test('a failing task rejects alone with its diagnostics while the other workers finish',async t=>{
  const {pool}=fixture(t,2);
  const [failed,ok]=await Promise.allSettled([pool.run({action:'fail'}),pool.run(sleep('ok',150))]);
  assert.equal(failed.status,'rejected');assert.equal(failed.reason.message,'fixture refused');assert.deepEqual(failed.reason.diagnostics,{code:'FIXTURE'});
  assert.equal(ok.status,'fulfilled');assert.equal(ok.value.label,'ok');
  assert.equal((await pool.run(sleep('later',10))).label,'later','the pool keeps serving');
});
test('a crashed worker rejects its task and is replaced for the next one',async t=>{
  const {pool}=fixture(t,2);
  const [crashed,ok]=await Promise.allSettled([pool.run({action:'crash'}),pool.run(sleep('ok',150))]);
  assert.equal(crashed.status,'rejected');assert.match(crashed.reason.message,/Verification worker exited 3/);
  assert.equal(ok.status,'fulfilled');
  const next=await pool.run(sleep('next',10));assert.equal(next.label,'next');
});
test('a throwing dispatch observer fails only its own task',async t=>{
  const {pool}=fixture(t,2);
  const [bad,good]=await Promise.allSettled([pool.run(sleep('bad',10),{onStart(){throw new Error('observer failed');}}),pool.run(sleep('good',50))]);
  assert.equal(bad.status,'rejected');assert.match(bad.reason.message,/observer failed/);
  assert.equal(good.status,'fulfilled');
});
test('the request deadline still counts from enqueue, so queued callers must budget for the queue',async t=>{
  const {pool}=fixture(t,1);
  const [first,second]=await Promise.allSettled([pool.run(sleep('first',400),{timeoutMs:5000}),pool.run(sleep('second',400),{timeoutMs:500})]);
  assert.equal(first.status,'fulfilled');
  assert.equal(second.status,'rejected');assert.match(second.reason.message,/timed out/);
});
test('cancelling stops queued and running tasks of a concurrent pool',async t=>{
  const {pool}=fixture(t,2),abort=new AbortController();
  const all=Promise.allSettled(['a','b','c'].map(label=>pool.run(sleep(label,2000),{signal:abort.signal})));
  await new Promise(resolve=>setTimeout(resolve,200));abort.abort();
  for(const outcome of await all){assert.equal(outcome.status,'rejected');assert.match(outcome.reason.message,/cancelled/);}
});
test('cooperative retirement waits for the configured grace and no longer',async t=>{
  const patient=fixture(t,2,{retireGraceMs:4000});
  await Promise.all([patient.pool.run({...sleep('a',10),slowShutdownMs:1500}),patient.pool.run({...sleep('b',10),slowShutdownMs:1500})]);
  await patient.pool.dispose();
  const strict=fixture(t,1);
  await strict.pool.run({...sleep('a',10),slowShutdownMs:1500});
  await assert.rejects(strict.pool.dispose(),/shutdown deadline|retirement/);
});
}
