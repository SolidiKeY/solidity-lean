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
