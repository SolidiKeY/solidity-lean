'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {mkdtempSync,rmSync,mkdirSync,writeFileSync}=require('node:fs');
const {tmpdir}=require('node:os');
const {join}=require('node:path');
const {pathToFileURL}=require('node:url');
const {createHash}=require('node:crypto');
const {SolidityService}=require('../src/lsp-server.cjs');
const hash=text=>createHash('sha256').update(text).digest('hex');
test('edit analysis coalesces superseded buffers within the editor latency allowance',async t=>{
  const root=mkdtempSync(join(tmpdir(),'solidity-latency-')),events=[],seen=[];
  const text='contract C { function f() public pure returns(uint) { return 1; } }',uri=pathToFileURL(join(root,'C.sol')).href;
  const service=new SolidityService({notify:(method,params)=>events.push({method,params})},root,{automaticVerification:'never'},
    {fingerprint:()=>'latency-test',analyze:async doc=>{seen.push(doc.text);return {
      fixture:{header:{sourceSha256:hash(doc.text)},ast:{nodes:[]}},rawAst:{nodeType:'SourceUnit',nodes:[]},diagnostics:[],text:'{}',hash:'0x0'
    };}});
  try{
    service.open({uri,version:1,text});clearTimeout(service.docs.get(uri).timer);
    t.mock.timers.enable({apis:['setTimeout']});
    service.change({textDocument:{uri,version:2},contentChanges:[{text:text+'\n// superseded'}]});
    t.mock.timers.tick(99);assert.deepEqual(seen,[],'rapid edits still coalesce');
    const latest=text+'\n// current';
    service.change({textDocument:{uri,version:3},contentChanges:[{text:latest}]});
    t.mock.timers.tick(99);assert.deepEqual(seen,[],'superseded timer cannot analyze current text early');
    t.mock.timers.tick(1);await new Promise(resolve=>setImmediate(resolve));
    assert.deepEqual(seen,[latest],'latest edit starts compilation within 100ms');
    const diagnostics=events.filter(e=>e.method==='textDocument/publishDiagnostics').at(-1).params;
    assert.equal(diagnostics.version,3);assert.equal(diagnostics.sourceHash,hash(latest));
  }finally{await service.dispose();t.mock.timers.reset();rmSync(root,{recursive:true,force:true});}
});

const {sources,percentile,summarize,assertBudgets}=require('./perf/editor-perf.cjs');
test('latency corpus discovery includes nested Solidity sources only',()=>{
  const root=mkdtempSync(join(tmpdir(),'solidity-perf-corpus-'));
  try{
    mkdirSync(join(root,'nested'));
    for(const file of ['B.sol','A.lean','A.ast.json','nested/A.sol'])writeFileSync(join(root,file),'');
    assert.deepEqual(sources(root),[join(root,'B.sol'),join(root,'nested/A.sol')]);
  }finally{rmSync(root,{recursive:true,force:true});}
});
test('latency percentiles use nearest rank without mutating samples',()=>{
  const samples=Array.from({length:20},(_,i)=>20-i);
  assert.equal(percentile(samples,.5),10);assert.equal(percentile(samples,.95),19);
  assert.equal(samples[0],20);
  const summary=summarize({hover:samples,verifyFunction:samples});
  assert.deepEqual(summary.hover,{samples:20,p50Ms:10,p95Ms:19,budgetMs:300});
  assert.equal(summary.verifyFunction.budgetMs,1000);
});
test('latency gates require every feature and enforce fixed budgets per source',()=>{
  const names=['hover','completion','signatureHelp','definition','codeLens','diagnosticsAfterEdit','counterexampleView','verifyFunction'];
  const file=()=>({file:'source.sol',features:summarize(Object.fromEntries(names.map(name=>[name,Array(20).fill(1)])))});
  assert.doesNotThrow(()=>assertBudgets([file()],119999));
  for(const name of names){
    const valid=file(),budget=name==='verifyFunction'?1000:300;
    valid.features[name]=summarize({[name]:Array(20).fill(budget-.01)})[name];
    assert.doesNotThrow(()=>assertBudgets([valid],1));
    for(const value of [budget,budget+1,NaN,Infinity,-1]){
      const invalid=file();invalid.features[name]=summarize({[name]:Array(20).fill(value)})[name];
      assert.throws(()=>assertBudgets([file(),invalid],1));
    }
    const missing=file();delete missing.features[name];assert.throws(()=>assertBudgets([missing],1),/all eight/);
    const short=file();short.features[name].samples=19;assert.throws(()=>assertBudgets([short],1),/20 recorded samples/);
    const relaxed=file();relaxed.features[name].budgetMs=budget+1;assert.throws(()=>assertBudgets([relaxed],1),/cannot be overridden/);
  }
  assert.throws(()=>assertBudgets([{file:'empty.sol',features:{}}],1),/all eight/);
  assert.throws(()=>assertBudgets([],1),/No benchmark Solidity sources/);
  for(const elapsed of [-1,120000,120001,NaN,Infinity])
    assert.throws(()=>assertBudgets([file()],elapsed),/Whole perf run/);
});

const {notificationTiming}=require('./perf/notification-timing.cjs');
test('diagnostics latency stops at accepted receipt before synchronous server work',async()=>{
  const waiters=new Set();let clock=10,compiled=false;
  const deliver=params=>{for(const receive of waiters)receive(params);};
  const receipt=await notificationTiming({waiters,now:()=>clock,
    accept:params=>params.uri==='source.sol'&&params.version===2&&compiled,
    send(){
      clock=30;deliver({uri:'source.sol',version:1});
      clock=50;deliver({uri:'source.sol',version:2}); // migrated, not compiled
      compiled=true;clock=70;deliver({uri:'other.sol',version:2});
      clock=90;deliver({uri:'source.sol',version:2});
      clock=1000; // synchronous server work after client receipt
    }});
  assert.deepEqual(receipt,{params:{uri:'source.sol',version:2},startedAt:10,receivedAt:90,elapsedMs:80});
  assert.equal(clock,1000);assert.equal(waiters.size,0);
});
test('diagnostics waiter fails closed and cleans up on timeout or send failure',async t=>{
  const waiters=new Set();t.mock.timers.enable({apis:['setTimeout']});
  try{
    const pending=notificationTiming({waiters,accept:()=>false,send(){},timeoutMs:5000});
    const rejected=assert.rejects(pending,/No post-analysis diagnostics/);
    t.mock.timers.tick(5000);await rejected;assert.equal(waiters.size,0);
    await assert.rejects(notificationTiming({waiters,accept:()=>true,send(){throw new Error('transport failed');}}),/transport failed/);
    assert.equal(waiters.size,0);
  }finally{t.mock.timers.reset();}
});

const language=require('../src/language-services.cjs');
test('index range memoization preserves independent coordinates and source boundaries',()=>{
  const text='é\r\nx',node={nodeType:'Identifier',src:'0:2:0'};
  const index=language.index(text,{nodeType:'SourceUnit',id:1,src:'0:5:0',nodes:[node]});
  const expected={start:{line:0,character:0},end:{line:0,character:1}};
  assert.deepEqual(index.nodeRange(node),expected);
  const first=index.nodeRange(node);first.start.line=99;first.end.character=99;
  assert.deepEqual(index.nodeRange(node),expected,'cached coordinates cannot be mutated by callers');
  for(const src of ['1:1:0','2:1:0','3:1:0','0:6:0','0:2:1','invalid']){
    assert.equal(index.nodeRange(node,src),null,src);
    assert.equal(index.nodeRange(node,src),null,'repeated invalid range '+src);
  }
  assert.deepEqual(index.nodeRange(node,'4:1:0'),{start:{line:1,character:0},end:{line:1,character:1}});
  node.src='4:1:0';assert.deepEqual(index.nodeRange(node),index.nodeRange(node,'4:1:0'));
});
test('range caches isolate origins and edited indexes, including equal source offsets',()=>{
  const main={nodeType:'Identifier',src:'2:1:0'},foreign={nodeType:'Identifier',src:'2:1:1'};
  const ast={nodeType:'SourceUnit',id:1,src:'0:3:0',nodes:[main]};
  const other={nodeType:'SourceUnit',id:2,src:'0:3:1',nodes:[foreign]};
  const index=language.index('abc',ast,{asts:{main:ast,other},files:{
    main:{text:'abc',path:'/main.sol'},other:{text:'a\nb',path:'/other.sol'}
  }});
  const inline={start:{line:0,character:2},end:{line:0,character:3}};
  const newline={start:{line:1,character:0},end:{line:1,character:1}};
  assert.deepEqual(index.nodeRange(main),inline);assert.deepEqual(index.nodeRange(foreign),newline);
  assert.equal(index.nodeRange(main,foreign.src),null,'foreign source ids stay rejected');
  const edited=language.index('a\nb',ast);
  assert.deepEqual(edited.nodeRange(main),newline);assert.deepEqual(index.nodeRange(main),inline);
  // Origin metadata is exposed by the index; changing it must not reuse stale coordinates.
  index.origins.get(main).text='a\nb';assert.deepEqual(index.nodeRange(main),newline);
  index.origins.get(main).sourceId=2;assert.equal(index.nodeRange(main),null);
  assert.deepEqual(index.nodeRange(main,'2:1:2'),newline);
});


test('cached offsets retain UTF-16 and mixed-newline boundaries across source changes',()=>{
  const mixed='a\r\né\rb\n😀';
  for(let trial=0;trial<3;trial++){
    assert.equal(language.offset('',{line:0,character:0}),0);
    for(const [line,character,expected] of [[0,0,0],[0,1,1],[1,0,3],[1,1,4],[2,1,6],[3,0,7],[3,1,8],[3,2,9]])
      assert.equal(language.offset(mixed,{line,character}),expected);
    for(const position of [{line:4,character:0},{line:0,character:2},{line:-1,character:0},{line:0,character:NaN},{line:Infinity,character:0}])
      assert.throws(()=>language.offset(mixed,position));
    assert.equal(language.offset('a\nb',{line:1,character:1}),3);
    assert.throws(()=>language.offset('ab\n',{line:1,character:1}),'equal lengths do not share tables');
    assert.equal(language.offset('\r\n',{line:1,character:0}),2);
    assert.throws(()=>language.offset('\r\n',{line:0,character:1}));
  }
});


test('cached fingerprint traversal immediately observes source and artifact mutations',()=>{
  const fs=require('node:fs'),{fingerprint}=require('../src/worker-pool.cjs');
  const base=mkdtempSync(join(tmpdir(),'latency-fingerprint-')),root=join(base,'repo');
  const previous=process.env.SOLKEY_ROOT;process.env.SOLKEY_ROOT=join(base,'compiler');
  try{
    const source=join(root,'Solidity'),artifacts=join(root,'.lake/build/lib/lean/Solidity');
    const compiler=join(process.env.SOLKEY_ROOT,'keyext.solidity.core');
    for(const dir of [source,artifacts,join(compiler,'build/soljson'),join(root,'scripts')])mkdirSync(dir,{recursive:true});
    for(const name of ['lean-toolchain','lakefile.toml','lake-manifest.json'])writeFileSync(join(root,name),'fixture');
    writeFileSync(join(compiler,'build.gradle'),'ext.soljsonFile = "stub.cjs"');
    writeFileSync(join(compiler,'build/soljson/stub.cjs'),'compiler');
    const file=join(source,'A.lean'),artifact=join(artifacts,'A.olean');
    writeFileSync(file,'-- first');writeFileSync(artifact,'built');
    const changed=mutate=>{const before=fingerprint(root);assert.equal(fingerprint(root),before);mutate();assert.notEqual(fingerprint(root),before);};
    const unchanged=mutate=>{const before=fingerprint(root);mutate();assert.equal(fingerprint(root),before);};
    changed(()=>{const s=fs.statSync(file);writeFileSync(file,'-- other');fs.utimesSync(file,s.atime,s.mtime);});
    changed(()=>writeFileSync(join(source,'B.lean'),'-- added'));
    changed(()=>fs.renameSync(join(source,'B.lean'),join(source,'C.lean')));
    changed(()=>rmSync(join(source,'C.lean')));
    changed(()=>{mkdirSync(join(source,'Nested'));writeFileSync(join(source,'Nested/D.lean'),'-- nested');});
    changed(()=>{fs.renameSync(join(source,'Nested'),join(source,'Old'));mkdirSync(join(source,'Nested'));writeFileSync(join(source,'Nested/E.lean'),'-- replacement');rmSync(join(source,'Old'),{recursive:true});});
    unchanged(()=>writeFileSync(join(source,'ignored.txt'),'irrelevant'));
    changed(()=>writeFileSync(join(root,'scripts/new.mjs'),'// source'));
    changed(()=>writeFileSync(artifact,'rebuilt'));
    changed(()=>writeFileSync(join(artifacts,'A.olean.hash'),'hash'));
    changed(()=>rmSync(join(artifacts,'A.olean.hash')));
    // Repeat membership checks on the setup-closure enumeration path.
    const setup=join(root,'.lake/build/ir/Solidity/Frontend');mkdirSync(setup,{recursive:true});
    writeFileSync(join(setup,'Testing.setup.json'),JSON.stringify({importArts:{'Solidity.A':{}}}));
    changed(()=>writeFileSync(join(artifacts,'A.extra.hash'),'new hash'));
    changed(()=>rmSync(join(artifacts,'A.extra.hash')));
    changed(()=>{rmSync(artifact);writeFileSync(artifact,'replacement');});
    changed(()=>writeFileSync(file,'-- changed with stable directory membership'));
    unchanged(()=>writeFileSync(join(artifacts,'Unrelated.olean'),'not in closure'));
  }finally{
    if(previous===undefined)delete process.env.SOLKEY_ROOT;else process.env.SOLKEY_ROOT=previous;
    rmSync(base,{recursive:true,force:true});
  }
});


test('raw accounting rejects omitted, duplicated, corrupted and misattributed measurements',()=>{
  const {assertAccounting}=require('./perf/editor-perf.cjs');
  const names=['hover','completion','signatureHelp','definition','codeLens','diagnosticsAfterEdit','counterexampleView','verifyFunction'];
  const samples=Object.fromEntries(names.map(name=>[name,[...Array(20).fill(1),...Array(20).fill(2)]]));
  const rows=['a.sol','b.sol'].map((file,i)=>({file,features:summarize(Object.fromEntries(names.map(name=>[name,samples[name].slice(i*20,(i+1)*20)])))}));
  assert.doesNotThrow(()=>assertAccounting(rows,['a.sol','b.sol'],samples));
  assert.throws(()=>assertAccounting(rows.slice(0,1),['a.sol','b.sol'],samples),/exactly match/);
  assert.throws(()=>assertAccounting([rows[0],rows[0]],['a.sol','b.sol'],samples),/exactly match/);
  assert.throws(()=>assertAccounting(rows.toReversed(),['a.sol','b.sol'],samples),/exactly match/);
  assert.throws(()=>assertAccounting(rows,['a.sol','b.sol'],{...samples,hover:samples.hover.slice(1)}),/denominator/);
  for(const value of [NaN,Infinity,-1]){
    const corrupt=[...samples.hover];corrupt[39]=value;
    assert.throws(()=>assertAccounting(rows,['a.sol','b.sol'],{...samples,hover:corrupt}),/Invalid raw/);
  }
  const mislabeled=structuredClone(rows);[mislabeled[0].file,mislabeled[1].file]=[mislabeled[1].file,mislabeled[0].file];
  assert.throws(()=>assertAccounting(mislabeled,['a.sol','b.sol'],samples),/exactly match/);
  const forged=structuredClone(rows);forged[0].features.hover.p95Ms=0;
  assert.throws(()=>assertAccounting(forged,['a.sol','b.sol'],samples),/match raw samples/);
});

// Keep preparatory provenance refusal checks in the standard editor test suite.
require('./perf/corpus.test.cjs');

test('coverage disclosure never reports a partial, subset or unverified run as original-corpus acceptance',()=>{
  const {originalCoverage}=require('./perf/editor-perf.cjs');
  const originals=['B/a.lean','B/b.lean','B/c.lean'];
  const one=originalCoverage(originals,['B/b.lean'],{equivalenceComplete:true});
  assert.deepEqual({...one,statement:undefined},{originalInputs:3,measuredInputs:1,unmeasuredInputs:2,unmeasured:['B/a.lean','B/c.lean'],
    subset:false,originalEquivalenceComplete:true,originalCorpusAcceptance:false,statement:undefined});
  assert.match(one.statement,/not original-corpus acceptance/);
  assert.equal(originalCoverage(originals,[],{equivalenceComplete:true}).originalCorpusAcceptance,false);
  assert.equal(originalCoverage(originals,originals,{equivalenceComplete:false}).originalCorpusAcceptance,false);
  assert.equal(originalCoverage(originals,originals).originalCorpusAcceptance,false);
  assert.equal(originalCoverage(originals,originals,{equivalenceComplete:'yes'}).originalCorpusAcceptance,false);
  assert.equal(originalCoverage(originals,originals,{subset:true,equivalenceComplete:true}).originalCorpusAcceptance,false);
  assert.equal(originalCoverage([],[],{equivalenceComplete:true}).originalCorpusAcceptance,false);
  const full=originalCoverage(originals,originals.toReversed(),{equivalenceComplete:true});
  assert.equal(full.originalCorpusAcceptance,true);assert.deepEqual(full.unmeasured,[]);
  assert.throws(()=>originalCoverage(originals,['B/a.lean','B/a.lean']),/Duplicate measured/);
  assert.throws(()=>originalCoverage(['B/a.lean','B/a.lean'],[]),/Duplicate original/);
  assert.throws(()=>originalCoverage(originals,['B/z.lean']),/not an original corpus input/);
});
test('CI wrapper refuses mode and subset arguments before starting any run',()=>{
  const {spawnSync}=require('node:child_process');
  const script=join(__dirname,'../../scripts/ci/editor-perf.sh');
  for(const args of [['--prepared'],['--workloads'],['--input','Solidity/Examples/Benchmark/Counter.lean'],['']]){
    const result=spawnSync('bash',[script,...args],{encoding:'utf8',timeout:10000});
    assert.equal(result.status,2,args.join(' '));assert.equal(result.stdout,'');assert.match(result.stderr,/takes no arguments/);
  }
});

test('shifted expectations reject coordinates answered from an index older than the edit',()=>{
  const {moved}=require('./perf/editor-perf.cjs');
  const range={start:{line:4,character:2},end:{line:6,character:1}},point={line:4,character:9};
  assert.deepEqual(moved(range,0),range);assert.notEqual(moved(range,0),range);
  assert.deepEqual(moved(range,3),{start:{line:7,character:2},end:{line:9,character:1}});
  assert.deepEqual(moved(point,2),{line:6,character:9});
  assert.deepEqual(range,{start:{line:4,character:2},end:{line:6,character:1}},'expectation source is not mutated');
  // A stale answer keeps the pre-edit lines; it must differ after any insertion.
  for(const lines of [1,2,20])assert.notDeepEqual(range,moved(range,lines));
  for(const lines of [-1,1.5,NaN,'1'])assert.throws(()=>moved(range,lines),/line shift/);
});

// ---- Concurrent load mode (H10013) ---------------------------------------
test('concurrent mode is an explicit option and the default selection stays serial',()=>{
  const {cliOptions}=require('./perf/editor-perf.cjs');
  assert.deepEqual(cliOptions([]),{prepared:false,only:undefined});
  assert.deepEqual(cliOptions(['--workloads','--input','a']),{prepared:false,workloads:true,only:'a'});
  assert.deepEqual(cliOptions(['--workloads','--input','a','--input','b']),{prepared:false,workloads:true,only:['a','b']});
  assert.deepEqual(cliOptions(['--concurrent']),{prepared:false,only:undefined,concurrent:true});
  assert.deepEqual(cliOptions(['--concurrent','3','--workloads']),{prepared:false,workloads:true,only:undefined,concurrent:3});
  assert.deepEqual(cliOptions(['--concurrent=4']),{prepared:false,only:undefined,concurrent:4});
  assert.deepEqual(cliOptions(['--concurrent','--input','a','--prepared']),{prepared:true,only:'a',concurrent:true});
  for(const args of [['--concurrent=0'],['--concurrent','0'],['--concurrent='],['--concurrent=two'],['--concurrent=1.5'],['--concurrent','2x'],['--concurrent','--concurrent=2']])
    assert.throws(()=>cliOptions(args),/--concurrent/,args.join(' '));
  assert.throws(()=>cliOptions(['--input']),/--input needs/);
});
test('load labels state the measured mode and never describe concurrent rows as serial',()=>{
  const {loadLabel,loadText}=require('./perf/editor-perf.cjs');
  const serial=loadLabel({workers:1,peak:1,loadavgStart:[0,0,0],loadavgEnd:[0,0,0]});
  assert.equal(serial.mode,'serial');assert.equal(serial.workers,1);assert.equal(serial.observedPeakConcurrency,1);
  assert.match(serial.statement,/serial, one input at a time/);assert.ok(!Object.hasOwn(serial,'requestedWorkers'));
  const concurrent=loadLabel({workers:4,requestedWorkers:4,peak:4,loadavgStart:[0,0,0],loadavgEnd:[1,0,0]});
  assert.equal(concurrent.mode,'concurrent');assert.equal(concurrent.workers,4);assert.equal(concurrent.processesPerWorker,2);
  assert.match(concurrent.statement,/measured under concurrent load of 4 workers; not serial latencies \(at most 4 inputs were measured at once/);
  assert.equal(loadText(concurrent),'measured under concurrent load of 4 workers; not serial latencies');
  // A single input requested concurrently was measured alone: it is serial, and says what was asked.
  const alone=loadLabel({workers:1,requestedWorkers:4,peak:1,loadavgStart:[0,0,0]});
  assert.equal(alone.mode,'serial');assert.equal(alone.requestedWorkers,4);
  // Labels must describe load that existed.
  assert.throws(()=>loadLabel({workers:4,peak:1,loadavgStart:[0,0,0]}),/at least two inputs measured at the same time/);
  assert.throws(()=>loadLabel({workers:1,peak:2,loadavgStart:[0,0,0]}),/one input at a time/);
  for(const workers of [0,1.5,NaN,'4'])assert.throws(()=>loadLabel({workers,peak:1,loadavgStart:[0,0,0]}),/worker count/);
});
test('measuring overlap is computed per input from wall-clock intervals',()=>{
  const {overlap}=require('./perf/editor-perf.cjs');
  const at=(startedAt,finishedAt)=>({startedAt,finishedAt});
  assert.deepEqual(overlap([at(0,10),at(10,20),at(20,30)]),{rows:[{min:1,max:1},{min:1,max:1},{min:1,max:1}],peak:1});
  assert.deepEqual(overlap([at(0,10),at(0,10),at(5,30),at(12,20)]),{rows:[{min:2,max:3},{min:2,max:3},{min:1,max:3},{min:2,max:2}],peak:3});
  assert.deepEqual(overlap([]),{rows:[],peak:0});
  for(const bad of [at(5,1),at(NaN,1),at(0,Infinity)])assert.throws(()=>overlap([bad]),/Invalid measuring interval/);
});
test('worker measurements merge in dispatch order and refuse foreign, short or misattributed results',()=>{
  const {mergeMeasurements,assertAccounting,labelRows,assertLabels,loadLabel,assertBudgets}=require('./perf/editor-perf.cjs');
  const names=['hover','completion','signatureHelp','definition','codeLens','diagnosticsAfterEdit','counterexampleView','verifyFunction'];
  const outcome=(file,value,startedAt,finishedAt,worker)=>{
    const raw=Object.fromEntries(names.map(name=>[name,Array(20).fill(value)]));
    return {row:{file,features:summarize(raw)},samples:raw,diagnosticPhases:[{file,trial:0}],backendCalls:42,measuring:{startedAt,finishedAt},worker,pid:100+worker};
  };
  const outcomes=()=>[outcome('a.sol',1,1000,2000,0),outcome('b.sol',2,1100,2100,1),outcome('c.sol',3,2000,3000,0)];
  const merged=mergeMeasurements(['a.sol','b.sol','c.sol'],outcomes());
  assert.deepEqual(merged.perFile.map(r=>r.file),['a.sol','b.sol','c.sol']);assert.equal(merged.backendCalls,126);
  assert.deepEqual(merged.samples.hover,[...Array(20).fill(1),...Array(20).fill(2),...Array(20).fill(3)]);
  assert.doesNotThrow(()=>assertAccounting(merged.perFile,['a.sol','b.sol','c.sol'],merged.samples));
  // The unchanged accounting rule still catches a worker whose summary disagrees with its raw samples.
  const forged=outcomes();forged[1].row.features.hover.p95Ms=0;
  const forgedMerge=mergeMeasurements(['a.sol','b.sol','c.sol'],forged);
  assert.throws(()=>assertAccounting(forgedMerge.perFile,['a.sol','b.sol','c.sol'],forgedMerge.samples),/match raw samples/);
  assert.throws(()=>mergeMeasurements(['a.sol','b.sol','c.sol'],outcomes().slice(0,2)),/One measurement per dispatched input/);
  assert.throws(()=>mergeMeasurements(['a.sol','b.sol','c.sol'],outcomes().toReversed()),/different input than dispatched/);
  const duplicated=outcomes();duplicated[2]=duplicated[0];
  assert.throws(()=>mergeMeasurements(['a.sol','b.sol','c.sol'],duplicated),/different input than dispatched/);
  const short=outcomes();short[0].samples.hover.pop();assert.throws(()=>mergeMeasurements(['a.sol','b.sol','c.sol'],short),/20 recorded samples/);
  const missing=outcomes();delete missing[0].samples.verifyFunction;assert.throws(()=>mergeMeasurements(['a.sol','b.sol','c.sol'],missing),/all features/);
  const foreign=outcomes();foreign[0].diagnosticPhases[0].file='b.sol';assert.throws(()=>mergeMeasurements(['a.sol','b.sol','c.sol'],foreign),/belong to the dispatched input/);

  // Labels: every row and phase carries the mode and head; overlap is per row.
  const head={commit:'0123456789abcdef',dirty:false,sourceFingerprint:'f'},list=outcomes();
  const load=loadLabel({workers:2,requestedWorkers:2,peak:2,loadavgStart:[0,0,0]});
  labelRows(merged.perFile,merged.diagnosticPhases,list,load,head,1000);
  assert.deepEqual(merged.perFile.map(r=>r.load),Array(3).fill({mode:'concurrent',workers:2}));
  assert.deepEqual(merged.perFile.map(r=>r.head),Array(3).fill({commit:'0123456789abcdef',dirty:false}));
  assert.deepEqual(merged.perFile.map(r=>r.concurrency),[
    {worker:0,pid:100,startedMs:0,finishedMs:1000,minInFlight:1,maxInFlight:2},
    {worker:1,pid:101,startedMs:100,finishedMs:1100,minInFlight:2,maxInFlight:2},
    {worker:0,pid:100,startedMs:1000,finishedMs:2000,minInFlight:1,maxInFlight:2}]);
  assert.ok(merged.diagnosticPhases.every(p=>p.load.mode==='concurrent'&&p.load.workers===2));
  assert.doesNotThrow(()=>assertLabels(merged.perFile,load,head));
  // Relabelling a concurrently measured row as serial is refused, as is a missing or foreign label.
  const serial=loadLabel({workers:1,peak:1,loadavgStart:[0,0,0]});
  assert.throws(()=>assertLabels(merged.perFile,serial,head),/labelled with the load mode/);
  const relabelled=structuredClone(merged.perFile);for(const row of relabelled)row.load={mode:'serial',workers:1};
  assert.throws(()=>assertLabels(relabelled,serial,head),/serial row cannot have been measured under concurrent load/);
  assert.throws(()=>labelRows(structuredClone(merged.perFile),[],list,serial,head,1000),/Load label must match the measured overlap/);
  const unlabelled=structuredClone(merged.perFile);delete unlabelled[1].load;assert.throws(()=>assertLabels(unlabelled,load,head),/load mode/);
  const otherHead=structuredClone(merged.perFile);otherHead[2].head.commit='other';assert.throws(()=>assertLabels(otherHead,load,head),/tested head/);
  assert.throws(()=>assertLabels(merged.perFile,{...load,mode:'serial'},head),/agree with the worker count/);

  // Budgets are the same under load, and a failure names the load it was measured under.
  assert.doesNotThrow(()=>assertBudgets(merged.perFile,119999,load));
  assert.throws(()=>assertBudgets(merged.perFile,120000,load),/Whole perf run/);
  const slow=structuredClone(merged.perFile);slow[1].features.hover=summarize({hover:Array(20).fill(300)}).hover;
  assert.throws(()=>assertBudgets(slow,1,load),error=>/measured under concurrent load of 2 workers; not serial latencies/.test(error.message)&&
    error.actual[0].file==='b.sol'&&error.actual[0].load.mode==='concurrent');
  assert.throws(()=>assertBudgets(slow,1,serial),/serial, one input at a time/);
});
test('tested head names the commit and dirtiness, or says why it is unknown',()=>{
  const {headLabel}=require('./perf/editor-perf.cjs'),{execFileSync}=require('node:child_process');
  const repository=join(__dirname,'../..'),head=headLabel(repository,'fp');
  assert.equal(head.commit,execFileSync('git',['rev-parse','HEAD'],{cwd:repository,encoding:'utf8'}).trim());
  assert.equal(typeof head.dirty,'boolean');assert.equal(head.sourceFingerprint,'fp');
  // A directory inside the work tree is not the tested repository root.
  assert.deepEqual(headLabel(__dirname,'fp'),{commit:null,dirty:null,reason:'repository root is not a git work tree',sourceFingerprint:'fp'});
  const outside=mkdtempSync(join(tmpdir(),'perf-head-'));
  try{assert.deepEqual(headLabel(outside,'fp'),{commit:null,dirty:null,reason:'git head unavailable',sourceFingerprint:'fp'});}
  finally{rmSync(outside,{recursive:true,force:true});}
});
test('CI wrapper admits only --concurrent with an optional positive worker count',()=>{
  const {spawnSync}=require('node:child_process');
  const script=join(__dirname,'../../scripts/ci/editor-perf.sh');
  for(const args of [['--concurrent','0'],['--concurrent','x'],['--concurrent','2','3'],['--concurrent','--workloads'],['--concurrent','--input'],['--workloads','--concurrent'],['--concurrent=2'],['--serial']]){
    const result=spawnSync('bash',[script,...args],{encoding:'utf8',timeout:10000});
    assert.equal(result.status,2,args.join(' '));assert.equal(result.stdout,'');assert.match(result.stderr,/takes no arguments except --concurrent \[N\]/);
  }
  const text=require('node:fs').readFileSync(script,'utf8');
  assert.match(text,/timeout --signal=TERM --kill-after=5s 620s node vscode\/test\/perf\/editor-perf\.cjs --corpus --batches \$/,'the gate measures all batches under one outer limit in both modes');
  assert.equal(text.split('\n').filter(line=>/^\s*(timeout|node)\b/.test(line)).length,1,'one runner invocation, always under the limit');
});

// ---- Batches of the whole corpus (H15079) ----------------------------------
test('the five batches are the corpus in order, and no option changes them',()=>{
  const {batchCount,batchRows,cliOptions,discoverCorpus,selectCorpus}=require('./perf/editor-perf.cjs');
  const rows=selectCorpus(discoverCorpus()),batches=Array.from({length:batchCount},(_,i)=>batchRows(rows,i+1));
  assert.equal(batchCount,5);assert.equal(rows.length,152);assert.deepEqual(batches.flat(),rows);assert.deepEqual(batches.map(b=>b.length),[30,30,31,30,31]);
  for(const number of [0,6,1.5,'1',undefined])assert.throws(()=>batchRows(rows,number),/from 1 to 5/);
  assert.deepEqual(cliOptions(['--corpus','--batches','--concurrent','4']),{prepared:false,corpusMode:true,batches:true,only:undefined,concurrent:4});
  assert.deepEqual(cliOptions(['--corpus','--batch','2']),{prepared:false,corpusMode:true,batch:2,only:undefined});
  for(const args of [['--batches'],['--batch','1'],['--prepared','--batches'],['--corpus','--batches','--batch','1'],['--corpus','--batches','--input','a'],['--corpus','--batch','1','--input','a']])assert.throws(()=>cliOptions(args),/need --corpus alone/);
  for(const args of [['--batch'],['--batch','0'],['--batch','6'],['--batch','1','--batch','2']])assert.throws(()=>cliOptions(['--corpus',...args]),/from 1 to 5/);
});
test('batch reports become one result only when each is complete, fast, and of the same sources',async()=>{
  const {batchCount,batchRows,mergeBatches,runBatches,run,discoverCorpus,selectCorpus,headLabel,harnessDigest,selectedDigest}=require('./perf/editor-perf.cjs');
  const names=['hover','completion','signatureHelp','definition','codeLens','diagnosticsAfterEdit','counterexampleView','verifyFunction'];
  const ownRows=Array.from({length:11},(_,i)=>({input:'I'+i,file:'f'+i+'.sol',route:'v2',workload:{n:i},sha256:'sha'+i})),rows=ownRows,ownHead={commit:'c',dirty:false,sourceFingerprint:'s'},load={mode:'serial',workers:1};
  const report=(number,rows=ownRows,head=ownHead,harness='h')=>{const own=batchRows(rows,number),samples=Object.fromEntries(names.map(n=>[n,Array(own.length*20).fill(1)]));
    return {batch:{number,of:batchCount,harness},corpusMode:true,head,load,elapsedMs:119999,samples,corpusSelections:own.map(({input,route,workload})=>({input,route,workload})),
      files:own.map(r=>({file:r.file,sourceSha256:r.sha256,features:summarize(Object.fromEntries(names.map(n=>[n,Array(20).fill(1)]))),load,head:{commit:head.commit,dirty:head.dirty},concurrency:{maxInFlight:1}}))};};
  const all=()=>Array.from({length:batchCount},(_,i)=>report(i+1)),merge=reports=>mergeBatches(rows,reports,f=>f);
  const merged=merge(all());assert.deepEqual(merged.files.map(f=>f.file),rows.map(r=>r.file));assert.equal(merged.samples.hover.length,220);assert.deepEqual(merged.elapsedMs,Array(5).fill(119999));
  const refused=(edit,reason)=>{const reports=structuredClone(all());const changed=edit(reports)??reports;assert.throws(()=>merge(changed),reason);};
  refused(r=>r.slice(1),/Every batch must have run/);refused(r=>[...r,r[0]],/Every batch must have run/);
  refused(r=>[r[1],r[0],...r.slice(2)],/batches in order/);refused(r=>[r[0],r[0],...r.slice(2)],/batches in order/);
  // A batch that took two minutes fails, however fast the others were.
  refused(r=>{r[2].elapsedMs=120000;for(const i of [0,1,3,4])r[i].elapsedMs=1;},/under two minutes/);
  refused(r=>{r[1].corpusSelections.pop();},/exactly its own inputs/);refused(r=>{r[1].corpusSelections[0].route='prepared';},/exactly its own inputs/);refused(r=>{r[1].corpusSelections[0].workload.n=9;},/exactly its own inputs/);
  refused(r=>{r[3].files.pop();},/exactly match discovered corpus/);refused(r=>{r[3].samples.hover.pop();},/raw sample denominator/);
  refused(r=>{r[3].samples.hover[0]=5000;r[3].samples.hover[1]=5000;},/match raw samples/);
  refused(r=>{r[3].files[0].features.hover=summarize({hover:Array(20).fill(300)}).hover;r[3].samples.hover.fill(300,0,20);},/p95 latency budget exceeded/);
  refused(r=>{r[4].head={...ownHead,commit:'d'};},/same sources/);refused(r=>{r[4].head={...ownHead,sourceFingerprint:'t'};},/same sources/);
  refused(r=>{r[2].files[1].sourceSha256='edited';},/catalogued source bytes/);refused(r=>{delete r[2].files[1].sourceSha256;},/catalogued source bytes/);
  refused(r=>{r[4].batch.harness='other';},/same harness/);refused(r=>{for(const x of r)delete x.batch.harness;},/same harness/);
  refused(r=>{r[4].corpusMode=false;},/measures the corpus/);refused(r=>{r[4].files[0].load={mode:'concurrent',workers:2};},/labelled with the load mode/);
  refused(r=>{r[4].load={mode:'concurrent',workers:2};},/same load mode/);
  // The whole run, with injected reports of the real corpus and the real head.
  const repository=join(__dirname,'../..'),{fingerprint}=require('../src/worker-pool.cjs'),{relative}=require('node:path');
  const discovery=discoverCorpus(),real=selectCorpus(discovery).map(r=>JSON.parse(JSON.stringify({...r,file:relative(repository,r.file),sha256:selectedDigest(r,discovery)}))),realHead=headLabel(repository,fingerprint(repository,{sourcesOnly:true}));
  const go=async(edit,concurrent=false)=>{
    const out=[],err=[],started=[],workers=[],saved=[console.log,console.error];let error;
    console.log=s=>out.push(JSON.parse(s));console.error=s=>err.push(s);
    try{await runBatches({concurrent},async(number,count)=>{started.push(number);workers.push(count);const r=JSON.parse(JSON.stringify(report(number,real,realHead,harnessDigest())));edit?.(r,number);return r;});}catch(e){error=e;}
    finally{[console.log,console.error]=saved;}
    return {out,err,started,workers,error};
  };
  const good=await go();assert.equal(good.error,undefined,good.error?.stack);assert.deepEqual(good.started,[1,2,3,4,5]);
  assert.equal(good.out.length,1);assert.equal(good.out[0].kind,'corpus-batches');assert.equal(good.out[0].files.length,152);assert.equal(good.out[0].coverage.measuredInputs,152);assert.equal(good.out[0].coverage.subset,false);
  // The wall time is the parent's own, not the sum of what the batches reported.
  assert.deepEqual(good.out[0].elapsedMs,Array(5).fill(119999));assert.ok(good.out[0].wallMs>0&&good.out[0].wallMs<5*119999);assert.match(good.err.at(-1),/together 600\.0s; wall time of the whole check [0-9.]+s$/);
  // Any admitted worker count gives all batches the same one, at most the smallest batch.
  for(const [asked,given] of [[1,1],[4,4],[30,30],[31,30],[500,30]]){const many=await go(undefined,asked);assert.equal(many.error,undefined,many.error?.stack);assert.deepEqual(many.workers,Array(5).fill(given));assert.equal(many.out[0].requestedWorkers,asked);}
  // The first failing batch ends the run, and what was measured is still printed as a failure.
  const second=await go((r,n)=>{if(n===2)throw Object.assign(new Error('batch 2 failed'),{report:{partial:true}});});
  assert.match(second.error.message,/batch 2 failed/);assert.deepEqual(second.started,[1,2]);assert.equal(second.out[0].kind,'corpus-batches-failed');assert.equal(second.out[0].batches.length,1);assert.deepEqual(second.out[0].failedBatch,{partial:true});
  for(const [edit,reason] of [[r=>{r.elapsedMs=120000;},/under two minutes/],[r=>{r.head={...r.head,sourceFingerprint:'old'};for(const f of r.files)f.head={commit:r.head.commit,dirty:r.head.dirty};},/Sources changed during the run/],
    [r=>{r.batch.harness='old';},/harness or a measured source changed during the run/],[(r,n)=>{if(n===4)r.files.pop();},/exactly match discovered corpus/]]){
    const bad=await go(edit);assert.match(bad.error?.message??'',reason);assert.equal(bad.out.length,1);assert.equal(bad.out[0].kind,'corpus-batches-failed');
  }
  // Code edited while the parent is still starting: its own copy is already loaded, and
  // every batch and the final check see the new text. Only the first read is the old one.
  const fs=require('node:fs'),readFile=fs.readFileSync;
  const edited=join(repository,'vscode/test/perf/view.cjs');let reads=0;
  fs.readFileSync=function(name,...rest){const value=readFile.call(this,name,...rest);return name===edited&&++reads>1?Buffer.concat([Buffer.from(value),Buffer.from('\n')]):value;};
  try{const late=await go();assert.ok(reads>1);assert.match(late.error?.message??'',/harness or a measured source changed/);}
  finally{fs.readFileSync=readFile;}
  for(const options of [{batches:true},{batch:1},{corpusMode:true,batches:true,only:'a'},{corpusMode:true,batches:true,batch:1}])await assert.rejects(()=>run(options),/need --corpus alone/);
});

test('a batch process counts only when it ends by itself, successfully and with one report',async()=>{
  const {spawnBatch,harnessDigest,batchWorkers}=require('./perf/editor-perf.cjs');
  const directory=mkdtempSync(join(tmpdir(),'perf-batch-')),script=join(directory,'child.cjs');
  const batch=(body,options={})=>{writeFileSync(script,body);return spawnBatch(3,2,{script,limitMs:20000,...options});};
  try{
    assert.deepEqual(await batch('console.log(JSON.stringify(process.argv.slice(2)))'),['--corpus','--batch','3','--concurrent=2']);
    await assert.rejects(()=>batch('console.log("{\\"late\\":1}");process.exitCode=1'),e=>/Batch 3 of 5 failed: exit 1/.test(e.message)&&e.report.late===1);
    await assert.rejects(()=>batch(''),/no report/);await assert.rejects(()=>batch('console.log("{}");console.log("{}")'),/no report/);
    await assert.rejects(()=>batch('process.kill(process.pid,"SIGKILL")'),/ended by SIGKILL/);
    // Stopped at the limit: refused even if it then reports success, and killed if it ignores the signal.
    const alive='setInterval(()=>{},1000);';
    await assert.rejects(()=>batch(alive+'process.on("SIGTERM",()=>{console.log("{}");process.exit(0)})',{limitMs:1500}),/failed: stopped/);
    await assert.rejects(()=>batch(alive+'process.on("SIGTERM",()=>{})',{limitMs:1500}),/failed: stopped/);
    // A signal to the parent reaches the batch.
    const running=batch(alive);setTimeout(()=>process.emit('SIGTERM'),1000);await assert.rejects(running,/failed: stopped/);
    // Any edit of the harness or its catalogs changes the digest.
    const before=harnessDigest(directory);writeFileSync(join(directory,'catalog.json'),'{}');const added=harnessDigest(directory);
    writeFileSync(script,'edited');const edited=harnessDigest(directory);writeFileSync(join(directory,'A.sol'),'contract A {}');
    assert.equal(new Set([before,added,edited,harnessDigest(directory)]).size,4);
    // The workloads beside the harness directory count as well.
    const perf=join(directory,'perf');mkdirSync(perf);mkdirSync(join(directory,'editor-workloads'));const alone=harnessDigest(perf);
    writeFileSync(join(directory,'editor-workloads/Caller.sol'),'contract C {}');assert.notEqual(harnessDigest(perf),alone);
    const inputs=Array(152).fill(0);assert.equal(batchWorkers(false,inputs,64),false);assert.equal(batchWorkers(true,inputs,4),4);assert.equal(batchWorkers(true,inputs,64),30);assert.equal(batchWorkers(31,inputs,4),30);
  }finally{rmSync(directory,{recursive:true,force:true});}
});

test('the catalogs give every measured file one digest, and other bytes are never measured',async()=>{
  const {discoverCorpus,selectCorpus,selectedDigest,run}=require('./perf/editor-perf.cjs'),{readFileSync}=require('node:fs'),{createHash}=require('node:crypto');
  const discovery=discoverCorpus(),selected=selectCorpus(discovery);
  for(const entry of selected)assert.equal(selectedDigest(entry,discovery),createHash('sha256').update(readFileSync(entry.file)).digest('hex'),entry.input);
  assert.throws(()=>selectedDigest({...selected[0],file:'/elsewhere.sol'},discovery),/one catalog digest/);
  // An edit after discovery and before the source is opened: the read is intercepted
  // at its last moment, as a concurrent edit in an already dirty tree would appear.
  const fs=require('node:fs'),original=fs.readFileSync,entry=selected.find(e=>e.route==='prepared'),saved=[console.log,console.error];let reads=0;
  const before=(()=>{fs.readFileSync=function(file,...rest){if(file===entry.file)reads++;return original.call(this,file,...rest);};try{selectCorpus(discoverCorpus());return reads;}finally{fs.readFileSync=original;}})();
  assert.ok(before>0);reads=0;console.log=console.error=()=>{};
  fs.readFileSync=function(file,...rest){const value=original.call(this,file,...rest);if(file!==entry.file||++reads<=before)return value;const edited=Buffer.concat([Buffer.from(value),Buffer.from('\n')]);return rest.length?edited.toString('utf8'):edited;};
  try{await assert.rejects(()=>run({corpusMode:true,only:entry.input}),/Measured bytes differ from the selected source/);}
  finally{fs.readFileSync=original;[console.log,console.error]=saved;}
});

// Opt-in measured smoke with the real compiler (about 25 s): two registered
// workloads in two workers, under the unchanged budgets. Never acceptance.
if(process.env.EDITOR_PERF_CONCURRENT_SMOKE==='1')test('concurrent run labels every row and fails closed on a refused input',()=>{
  const {spawnSync}=require('node:child_process'),runner=join(__dirname,'perf/editor-perf.cjs');
  const base='Solidity/Examples/Benchmark/',measured=['Inheritance/ConstructorArgs','Inheritance/UsingFor'].map(n=>base+n+'.lean');
  const run=inputs=>spawnSync(process.execPath,[runner,'--workloads','--concurrent=2',...inputs.flatMap(i=>['--input',i])],{encoding:'utf8',timeout:117000,killSignal:'SIGKILL',maxBuffer:16*1024*1024});
  const passed=run(measured);assert.equal(passed.status,0,passed.stderr);
  const report=JSON.parse(passed.stdout);
  assert.equal(report.schemaVersion,4);assert.equal(report.load.mode,'concurrent');assert.equal(report.load.workers,2);assert.equal(report.load.observedPeakConcurrency,2);
  assert.equal(report.subset,true);assert.equal(report.coverage.originalCorpusAcceptance,false);
  assert.equal(report.files.length,2);assert.match(report.head.commit,/^[0-9a-f]{40}$/);
  for(const row of report.files){
    assert.deepEqual(row.load,{mode:'concurrent',workers:2});assert.equal(row.head.commit,report.head.commit);
    assert.equal(row.concurrency.maxInFlight,2);assert.equal(Object.keys(row.features).length,8);
    for(const feature of Object.values(row.features))assert.equal(feature.samples,20);
  }
  assert.equal(new Set(report.files.map(r=>r.concurrency.pid)).size,2);assert.equal(report.workerSessions.length,2);
  assert.ok(report.diagnosticPhases.length===40&&report.diagnosticPhases.every(p=>p.load.mode==='concurrent'));
  for(const line of passed.stderr.split('\n').filter(l=>!l.startsWith('{')&&/p95=|whole run|coverage/.test(l)))assert.match(line,/\[concurrent, 2 workers, head [0-9a-f]{12}/,line);
  // One input alone is measured, and labelled, serially even when concurrency was requested.
  const alone=run(measured.slice(0,1));assert.equal(alone.status,0,alone.stderr);
  const single=JSON.parse(alone.stdout);assert.deepEqual(single.files[0].load,{mode:'serial',workers:1});assert.equal(single.load.requestedWorkers,2);
  // A refused workload fails the whole run with its record and publishes nothing.
  const refused=run([measured[0],base+'Coin.lean']);assert.equal(refused.status,1);assert.equal(refused.stdout.trim(),'');
  assert.match(refused.stderr,/unknown ledger state/);assert.ok(refused.stderr.includes("code: 'UNMET_FUNCTIONAL_PREREQUISITES'"),refused.stderr);
  assert.ok(refused.stderr.split('\n').some(l=>l.startsWith('{"kind":"unmet-prerequisites"')));
});
