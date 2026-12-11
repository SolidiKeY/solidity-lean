// Rows: behavior:scheduling-fairness-and-contention.
// Real WorkerPool with real child processes (stub-worker.cjs); no compiler or verifier.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const {stubPool,settle,sleep}=require('./support.cjs');

// Submits tasks and records the order in which the pool dispatches them.
function recorder(pool){
  const order=[];
  return{order,run:(label,options={},task={})=>pool.run({label,delayMs:20,...task},{timeoutMs:20000,...options,onStart:()=>order.push(label)})};
}

test('one owner with a deep queue cannot starve another owner (round robin between owners)',async()=>{
  const e=stubPool(1),r=recorder(e.pool);
  try{
    const work=[...['a1','a2','a3','a4'].map(label=>r.run(label,{owner:'A'})),r.run('b1',{owner:'B'}),r.run('c1',{owner:'C'})];
    await Promise.all(work);
    // a1 was dispatched while it was alone; B and C then get their turn before A's backlog.
    assert.deepEqual(r.order,['a1','b1','c1','a2','a3','a4']);
  }finally{await e.dispose();}
});

test('the owner defaults to the task source, so two documents alternate without caller changes',async()=>{
  const e=stubPool(1),r=recorder(e.pool);
  try{
    const work=[r.run('x1',{},{source:'/p/X.sol'}),r.run('x2',{},{source:'/p/X.sol'}),r.run('x3',{},{source:'/p/X.sol'}),r.run('y1',{},{source:'/p/Y.sol'}),r.run('y2',{},{source:'/p/Y.sol'})];
    await Promise.all(work);
    assert.deepEqual(r.order,['x1','y1','x2','y2','x3']);
  }finally{await e.dispose();}
});

test('tasks of one owner and tasks without an owner keep first-come-first-served order',async()=>{
  const e=stubPool(1),r=recorder(e.pool);
  try{
    await Promise.all(['t1','t2','t3','t4','t5'].map(label=>r.run(label)));
    assert.deepEqual(r.order,['t1','t2','t3','t4','t5']);
    r.order.length=0;
    await Promise.all(['s1','s2','s3'].map(label=>r.run(label,{owner:'same'})));
    assert.deepEqual(r.order,['s1','s2','s3']);
  }finally{await e.dispose();}
});

test('priority orders the tasks of one owner and never lets one owner overtake another owner turn',async()=>{
  const e=stubPool(1),r=recorder(e.pool);
  try{
    const work=[r.run('first',{owner:'A'}),r.run('low',{owner:'A',priority:-1}),r.run('normal',{owner:'A'}),r.run('other',{owner:'B'}),r.run('high',{owner:'A',priority:2}),r.run('urgent',{owner:'A',priority:5})];
    await Promise.all(work);
    assert.deepEqual(r.order,['first','other','urgent','high','normal','low']);
    r.order.length=0;
    // Owner A's urgent backlog does not push owner B behind it.
    await Promise.all([r.run('a1',{owner:'A',priority:9}),r.run('a2',{owner:'A',priority:9}),r.run('a3',{owner:'A',priority:9}),r.run('b1',{owner:'B',priority:-9})]);
    assert.deepEqual(r.order,['a1','b1','a2','a3']);
    await assert.rejects(e.pool.run({label:'bad'},{priority:NaN}),error=>error.code===-32602);
  }finally{await e.dispose();}
});

test('an owner that already waited is not overtaken by a stream of owners seen for the first time',async()=>{
  const e=stubPool(1),r=recorder(e.pool);
  try{
    await r.run('a0',{owner:'A'});
    const work=[r.run('x0',{owner:'X0'},{delayMs:60}),r.run('a1',{owner:'A'})];
    // New owners keep arriving, one after every dispatch, while a1 waits.
    for(let i=1;i<=6;i++){await sleep(25);work.push(r.run('x'+i,{owner:'X'+i},{delayMs:60}));}
    await Promise.all(work);
    assert.ok(r.order.indexOf('a1')<=2,'a1 ran after at most the owners queued before the next dispatch: '+r.order);
    assert.deepEqual(r.order.slice(-4),['x3','x4','x5','x6'],'later owners run in arrival order after it');
  }finally{await e.dispose();}
});

test('a continuous stream from one owner alternates with a waiting backlog instead of overtaking it',async()=>{
  const e=stubPool(1),r=recorder(e.pool);
  try{
    const backlog=['b1','b2','b3'].map(label=>r.run(label,{owner:'B'}));
    // A resubmits as soon as its previous task finishes.
    const stream=(async()=>{for(const label of ['a1','a2','a3'])await r.run(label,{owner:'A'});})();
    await Promise.all([...backlog,stream]);
    assert.deepEqual(r.order,['b1','a1','b2','a2','b3','a3']);
  }finally{await e.dispose();}
});

test('fairness holds with several workers: every owner runs before any owner runs twice more',async()=>{
  const e=stubPool(2),r=recorder(e.pool);
  try{
    const work=[...['a1','a2','a3','a4','a5'].map(label=>r.run(label,{owner:'A'})),r.run('b1',{owner:'B'}),r.run('c1',{owner:'C'})];
    await Promise.all(work);
    assert.deepEqual(r.order.slice(0,2),['a1','a2']);
    assert.deepEqual(r.order.slice(2,4).sort(),['b1','c1']);assert.deepEqual(r.order.slice(4),['a3','a4','a5'],'the backlog follows in arrival order');
    assert.equal(e.pool.workers.length,2);
  }finally{await e.dispose();}
});

test('contention is observable: queued and running load per owner, wait time and dispatch count',async()=>{
  const e=stubPool(1);
  try{
    assert.deepEqual(e.pool.snapshot(),{size:1,workers:0,running:0,queued:0,owners:{},dispatched:0,maxWaitMs:0,oldestQueuedMs:0});
    const work=[e.pool.run({label:'a1',delayMs:120},{owner:'A'}),e.pool.run({label:'a2',delayMs:10},{owner:'A'}),e.pool.run({label:'b1',delayMs:10},{owner:'B'}),e.pool.run({label:'n1',delayMs:10})];
    await sleep(40);
    const busy=e.pool.snapshot();
    assert.deepEqual({size:busy.size,workers:busy.workers,running:busy.running,queued:busy.queued,dispatched:busy.dispatched},{size:1,workers:1,running:1,queued:3,dispatched:1});
    assert.deepEqual(busy.owners,{A:{queued:1,running:1},B:{queued:1,running:0},'':{queued:1,running:0}});
    assert.ok(busy.oldestQueuedMs>=30,'the oldest queued task has waited since submission');
    await Promise.all(work);
    const idle=e.pool.snapshot();
    assert.deepEqual({running:idle.running,queued:idle.queued,dispatched:idle.dispatched,owners:idle.owners,oldestQueuedMs:idle.oldestQueuedMs},{running:0,queued:0,dispatched:4,owners:{},oldestQueuedMs:0});
    assert.ok(idle.maxWaitMs>=100,'the longest queue wait covers the blocking task');
  }finally{await e.dispose();}
});

test('cancelling a queued task under contention frees its turn without retiring the busy worker',async()=>{
  const e=stubPool(1),r=recorder(e.pool),abort=new AbortController();
  try{
    const running=r.run('a1',{owner:'A'},{delayMs:80}),cancelled=settle(r.run('b1',{owner:'B',signal:abort.signal})),next=r.run('c1',{owner:'C'});
    await sleep(20);const pid=e.pool.workers[0].child.pid;abort.abort();
    assert.equal((await cancelled).error.code,-32800);
    assert.equal((await running).pid,pid);assert.equal((await next).pid,pid,'the same worker serves the next owner');
    assert.deepEqual(r.order,['a1','c1']);assert.equal(e.pool.spawned,1);
  }finally{await e.dispose();}
});

test('a queued task that times out under contention is rejected and never dispatched',async()=>{
  const e=stubPool(1),r=recorder(e.pool);
  try{
    const running=r.run('a1',{owner:'A'},{delayMs:150}),late=settle(r.run('b1',{owner:'B',timeoutMs:40}));
    assert.match((await late).error.message,/timed out/);await running;
    assert.deepEqual(r.order,['a1']);assert.equal(e.pool.snapshot().queued,0);
  }finally{await e.dispose();}
});

test('the owner turn table stays bounded and keeps the turns of owners that still wait',async()=>{
  const e=stubPool(1),r=recorder(e.pool);
  try{
    for(let i=0;i<1100;i++)e.pool.turns.set('gone-'+i,i+1);e.pool.turn=1100;
    const work=[r.run('a1',{owner:'A'}),r.run('a2',{owner:'A'}),r.run('b1',{owner:'B'})];
    await Promise.all(work);
    assert.deepEqual(r.order,['a1','b1','a2']);assert.ok(e.pool.turns.size<=3,'owners without queued work are forgotten');
  }finally{await e.dispose();}
});
