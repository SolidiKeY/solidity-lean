// Rows: behavior:assertion-splitting-and-task-scheduling.
// splitAssertions/mergeSplit/WorkerPool.runSplit with real child processes
// (stub-worker.cjs); verifier answers are stubbed. The split unit is one proof
// obligation (one function): the verifier has no entry point for one assertion.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const {splitAssertions,mergeSplit}=require('../../../src/worker-pool.cjs');
const {stubPool,settle,sleep,peak}=require('./support.cjs');
const range=line=>({start:{line,character:2},end:{line:line+2,character:3}});
const row=(name,line,extra={})=>({source:'/p/C.sol',contract:'C',function:name,signature:name+'()',status:'ready',range:range(line),...extra});
const listing=(...rows)=>({results:rows,errors:[]});
const task=(rows,extra={})=>({action:'verify',source:'/p/C.sol',rows:rows.map(r=>({...r})),options:{timeoutMs:20000},...extra});
const rows=[row('a',10),row('b',20),row('c',30),row('d',40)];

test('one verification is split into one task per ready obligation, selecting exactly that function',()=>{
  const parts=splitAssertions(task(rows),listing(...rows));
  assert.deepEqual(parts.map(p=>[p.task.options.contract,p.task.options.function]),[['C','a()'],['C','b()'],['C','c()'],['C','d()']]);
  assert.equal(parts.every(p=>p.task.action==='verify'&&p.task.options.timeoutMs===20000&&p.priority===0),true,'without a recent edit all obligations have equal priority');
  const mixed=listing(row('a',10),row('s',20,{status:'skipped'}),row('c',30),row('i',40,{status:'internal'}));
  assert.deepEqual(splitAssertions(task(rows),mixed).map(p=>p.row.function),['a','c'],'only ready obligations become tasks');
});

test('a task is left whole when splitting cannot help or would lose evidence',()=>{
  assert.deepEqual(splitAssertions(task(rows),listing(rows[0])),[],'a single obligation');
  assert.deepEqual(splitAssertions(task(rows),{results:rows,errors:[{reason:'import gap'}]}),[],'a listing error');
  assert.deepEqual(splitAssertions(task(rows,{options:{function:'a()'}}),listing(...rows)),[],'an already selected function');
  assert.deepEqual(splitAssertions(task(rows,{options:{listing:true}}),listing(...rows)),[],'a listing request');
  assert.deepEqual(splitAssertions(task(rows,{options:{auditPreconditions:true}}),listing(rows[0],rows[1],row('s',50,{status:'skipped'}))),[],'a precondition audit with rows that are not ready');
  assert.equal(splitAssertions(task(rows,{options:{auditPreconditions:true}}),listing(...rows)).length,4);
  assert.deepEqual(splitAssertions(task(rows),null),[]);
  assert.deepEqual(splitAssertions(task(rows),listing(rows[0],rows[1],row('x',50,{contract:undefined}))),[],'a ready obligation that cannot be selected: splitting would leave it unverified');
  assert.deepEqual(splitAssertions(task(rows),listing(rows[0],rows[1],{status:'ready',contract:'C'})),[],'a ready obligation without a function name');
});

test('scheduling order: obligations nearest the most recent edit get the highest priority',()=>{
  const priorities=recent=>Object.fromEntries(splitAssertions(task(rows),listing(...rows),{recent}).map(p=>[p.row.function,p.priority]));
  assert.deepEqual(priorities({line:33,character:0}),{c:4,d:3,b:2,a:1},'the nearest function first, then by line distance');
  assert.deepEqual(priorities({start:{line:0,character:0},end:{line:0,character:5}}),{a:4,b:3,c:2,d:1});
  assert.deepEqual(priorities({start:{line:21,character:0},end:{line:41,character:0}}),{b:4,c:3,d:2,a:1},'a multi-line edit covers every function it touches; ties keep listing order');
  const unlocated=[row('a',10,{range:undefined}),row('b',20)];
  assert.deepEqual(Object.fromEntries(splitAssertions(task(unlocated),listing(...unlocated),{recent:{line:20}}).map(p=>[p.row.function,p.priority])),{a:0,b:2},'an obligation without a range is scheduled last');
});

test('merging keeps listing order, keeps unsplit rows and rejects a task that answered another obligation',()=>{
  const all=listing(row('a',10),row('s',20,{status:'skipped'}),row('c',30)),parts=splitAssertions(task(rows),all);
  const report=name=>({results:[row(name,0,{status:'proved'})],errors:[{reason:'shared warning'}],backend:{workerPid:name==='a'?1:2,kind:'stub'}});
  const merged=mergeSplit(all,parts,[report('a'),report('c')]);
  assert.deepEqual(merged.results.map(r=>[r.function,r.status]),[['a','proved'],['s','skipped'],['c','proved']]);
  assert.deepEqual(merged.errors,[{reason:'shared warning'}],'identical errors are reported once');
  assert.deepEqual(merged.backend,{workerPid:1,kind:'stub',verificationMode:'functions',workers:[{workerPid:1,kind:'stub'},{workerPid:2,kind:'stub'}]});
  assert.throws(()=>mergeSplit(all,parts,[report('a'),report('a')]),/did not answer exactly its own obligation: C\.c\(\)/);
  assert.throws(()=>mergeSplit(all,parts,[report('a'),{results:[],errors:[]}]),/own obligation/);
  assert.throws(()=>mergeSplit(all,parts,[report('a'),{results:[row('c',0,{status:'proved'}),row('c',0,{status:'refuted'})],errors:[]}]),/own obligation/);
});

test('runSplit proves the obligations on several workers at once and answers one report in listing order',async()=>{
  const e=stubPool(2);
  try{
    const report=await e.pool.runSplit(task(rows,{delayMs:120}),listing(...rows),{timeoutMs:20000});
    assert.deepEqual(report.results.map(r=>[r.function,r.status]),[['a','proved'],['b','proved'],['c','proved'],['d','proved']]);
    assert.equal(peak(report.results.map(r=>({start:r.startedAt,end:r.endedAt}))),2);
    assert.equal(report.backend.workers.length,2);assert.equal(e.pool.dispatched,4);
  }finally{await e.dispose();}
});

test('runSplit dispatches in scheduling order: the edited function is verified first',async()=>{
  const e=stubPool(1),order=[];
  try{
    // A blocking task of another owner lets all four split tasks queue before the first dispatch.
    const blocker=e.pool.run({label:'blocker',delayMs:60},{owner:'other'});
    const report=await e.pool.runSplit(task(rows,{delayMs:5}),listing(...rows),{recent:{line:41,character:0},onStart:record=>order.push(record.row.function)});
    await blocker;
    assert.deepEqual(order,['d','c','b','a']);assert.deepEqual(report.results.map(r=>r.function),['a','b','c','d'],'the report keeps declaration order');
  }finally{await e.dispose();}
});

test('a refuted or pending obligation is reported for its own row only',async()=>{
  const e=stubPool(2),answers=[row('a',10),row('b',20,{answer:'refuted'}),row('c',30,{answer:'pending'}),row('d',40)];
  try{
    const report=await e.pool.runSplit(task(answers),listing(...rows));
    assert.deepEqual(report.results.map(r=>r.status),['proved','refuted','pending','proved']);
  }finally{await e.dispose();}
});

test('the first failing split task cancels its siblings and frees the pool',async()=>{
  const e=stubPool(2);
  try{
    const run=e.pool.run.bind(e.pool);
    e.pool.run=(part,options)=>run(part.options?.function==='b()'?{...part,fail:'verifier crashed',delayMs:30}:{...part,delayMs:5000},options);
    const started=Date.now(),outcome=await settle(e.pool.runSplit(task(rows),listing(...rows)));
    assert.match(outcome.error.message,/verifier crashed/);assert.ok(Date.now()-started<3000,'siblings do not run to completion');
    assert.deepEqual({queued:e.pool.snapshot().queued,running:e.pool.snapshot().running},{queued:0,running:0});
    e.pool.run=run;assert.equal((await e.pool.run({label:'after'})).label,'after');
  }finally{await e.dispose();}
});

test('cancelling the caller cancels every split task with the cancellation code',async()=>{
  const e=stubPool(2),abort=new AbortController();
  try{
    const pending=settle(e.pool.runSplit(task(rows,{delayMs:5000}),listing(...rows),{signal:abort.signal}));
    await sleep(80);assert.equal(e.pool.snapshot().running,2);abort.abort();
    assert.equal((await pending).error.code,-32800);assert.equal(e.pool.snapshot().queued,0);assert.equal(e.pool.snapshot().running,0);
    const already=new AbortController();already.abort();
    assert.equal((await settle(e.pool.runSplit(task(rows),listing(...rows),{signal:already.signal}))).error.code,-32800);
  }finally{await e.dispose();}
});

test('a worker that asks for the legacy build is reported to the caller instead of a merged report',async()=>{
  const e=stubPool(2);
  try{
    const run=e.pool.run.bind(e.pool);
    e.pool.run=(part,options)=>part.options?.function==='c()'?Promise.resolve({needsLegacyBuild:true}):run(part,options);
    assert.deepEqual(await e.pool.runSplit(task(rows),listing(...rows)),{needsLegacyBuild:true});
  }finally{await e.dispose();}
});

test('split tasks ordered by a recent edit still take turns with another document',async()=>{
  const e=stubPool(1),order=[];
  try{
    const split=e.pool.runSplit(task(rows,{delayMs:15}),listing(...rows),{recent:{line:41,character:0},onStart:record=>order.push(record.row.function)});
    const other=e.pool.run({label:'other',source:'/p/Other.sol',delayMs:5},{onStart:()=>order.push('other')});
    await Promise.all([split,other]);
    // 'a' was dispatched while it was alone in the queue; then the other document, then edit order.
    assert.deepEqual(order,['a','other','d','c','b']);
  }finally{await e.dispose();}
});

test('a listing that cannot be split runs as the one whole task',async()=>{
  const e=stubPool(2);
  try{
    const report=await e.pool.runSplit(task([rows[0]]),listing(rows[0]));
    assert.deepEqual(report.results.map(r=>[r.function,r.status]),[['a','proved']]);assert.equal(e.pool.dispatched,1);
  }finally{await e.dispose();}
});

test('split tasks of one document do not starve another document (shared owner turn)',async()=>{
  const e=stubPool(1),order=[];
  try{
    const split=e.pool.runSplit(task(rows,{delayMs:15}),listing(...rows),{onStart:record=>order.push(record.row.function)});
    const other=e.pool.run({label:'other',source:'/p/Other.sol',delayMs:5},{onStart:()=>order.push('other')});
    await Promise.all([split,other]);
    assert.deepEqual(order,['a','other','b','c','d']);
  }finally{await e.dispose();}
});
