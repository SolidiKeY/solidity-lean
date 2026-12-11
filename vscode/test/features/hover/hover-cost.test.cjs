// Verification-cost hover (behavior:assertion-batch-hover-cost).
// In-process: the production server feature on a SolidityService with injected
// analysis and verification, and the production client hook on a recording
// editor API. No kernel proof, no rendered hover widget.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const support=require('./support.cjs'),{src,hash}=support;
const serverFeature=require(path.join(src,'server-features/hover-cost.cjs')),clientFeature=require(path.join(src,'features/hover-cost.cjs'));
const range=(a,b,c,d)=>({start:{line:a,character:b},end:{line:c,character:d}});
const row=(name,line,elapsedMs,extra={})=>({contract:'C',function:name,signature:name+'()',status:'proved',range:range(line,2,line,40),sourceId:line,elapsedMs,...extra});
const report={results:[row('cheap',3,5),row('costly',4,1500),row('middle',5,40),row('untimed',6,null),row('pending',7,undefined,{status:'pending'})],errors:[]};
const at=(line,character=10)=>({line,character});

test('the cost of the obligation under the cursor is its time, rank and share of the file',()=>{
  const value=serverFeature.verificationCost(report,at(5));
  assert.deepEqual(value.range,range(5,2,5,40));
  assert.deepEqual(value.verificationCost,{label:'C.middle()',status:'proved',elapsedMs:40,rank:2,measured:3,obligations:5,totalMs:1545,
    costliest:[{label:'C.costly()',elapsedMs:1500,line:4},{label:'C.middle()',elapsedMs:40,line:5},{label:'C.cheap()',elapsedMs:5,line:3}]});
  assert.equal(serverFeature.verificationCost(report,at(4)).verificationCost.rank,1);
  assert.equal(serverFeature.verificationCost(report,at(5),1).verificationCost.costliest.length,1);
});
test('an obligation without a reported time has no invented cost or rank',()=>{
  for(const line of [6,7]){const cost=serverFeature.verificationCost(report,at(line)).verificationCost;assert.equal(cost.elapsedMs,null);assert.equal(cost.rank,null);assert.equal(cost.measured,3);assert.equal(cost.totalMs,1545);}
  assert.equal(serverFeature.verificationCost(report,at(7)).verificationCost.status,'pending');
  for(const elapsedMs of [-1,NaN,Infinity,'12'])assert.equal(serverFeature.verificationCost({results:[row('f',1,elapsedMs)]},at(1)).verificationCost.elapsedMs,null,String(elapsedMs));
});
test('no obligation, no report, malformed rows and invalid positions give no hover',()=>{
  assert.equal(serverFeature.verificationCost(report,at(20)),null);
  assert.equal(serverFeature.verificationCost(report,{line:3,character:1}),null,'outside the obligation range on its line');
  for(const value of [null,undefined,{},{results:'rows'}])assert.equal(serverFeature.verificationCost(value,at(3)),null);
  for(const position of [null,{line:-1,character:0},{line:3},{line:3.5,character:1}])assert.equal(serverFeature.verificationCost(report,position),null);
  const malformed={results:[null,{contract:'C',function:'f',status:'proved',elapsedMs:1},{...row('g',3,2),contract:7},{...row('h',3,2),range:range(3,5,3,1)},{...row('i',3,2),status:undefined}]};
  assert.equal(serverFeature.verificationCost(malformed,at(3)),null);
});
test('a declaration is preferred to the synthesized constructor that spans its contract',()=>{
  const spanning={results:[{...row('constructor',0,9),sourceId:-1,range:range(0,0,9,1)},row('f',3,2)]};
  assert.equal(serverFeature.verificationCost(spanning,at(3)).verificationCost.label,'C.f()');
  assert.equal(serverFeature.verificationCost(spanning,at(8)).verificationCost.label,'C.constructor()');
});

test('the request reads only the retained report of the current document version',async()=>{
  let analyses=0,proofs=0;const analyze=support.analyzer();
  const text=support.text('hover-cases'),declaration=support.point(text,'function helper',{at:true}),rowRange={start:declaration,end:{line:declaration.line,character:declaration.character+60}};
  const s=support.service({analyze:async doc=>{analyses++;return analyze(doc);},verify:async task=>{proofs++;return {results:[{source:task.source,sourceHash:hash(task.text),contract:'HoverCases',function:'helper',signature:'helper(uint256)',status:'proved',range:rowRange,sourceId:1,elapsedMs:12},
    {source:task.source,sourceHash:hash(task.text),contract:'HoverCases',function:'run',signature:'run()',status:'pending',range:{start:{line:7,character:2},end:{line:7,character:40}},sourceId:2,elapsedMs:30}],errors:[]};}});
  try{
    const doc=s.open('hover-cases'),query=version=>serverFeature.forDocument(s.service,{textDocument:{uri:doc.uri,version},position:{line:declaration.line,character:declaration.character+9}});
    assert.equal(query(doc.version),null,'no report before verification');assert.equal(analyses,0,'a cost hover never starts analysis');
    await s.service.verify(doc.uri,{});const counts=[analyses,proofs];
    const value=query(doc.version);assert.equal(value.verificationCost.label,'HoverCases.helper(uint256)');assert.equal(value.verificationCost.elapsedMs,12);assert.equal(value.verificationCost.rank,2);assert.equal(value.verificationCost.totalMs,42);
    assert.deepEqual(value.range,rowRange);assert.deepEqual([analyses,proofs],counts,'a cost hover never starts analysis or verification');
    for(const version of [doc.version+1,doc.version-1,undefined,'1'])assert.equal(query(version),null,'stale or missing version: '+version);
    assert.equal(serverFeature.forDocument(s.service,{textDocument:{uri:doc.uri+'.other',version:1},position:declaration}),null);
    s.service.change({textDocument:{uri:doc.uri,version:doc.version+1},contentChanges:[{text:text+'\n// edited\n'}]});clearTimeout(doc.timer);
    assert.equal(query(doc.version),null,'an edit retires the report, so the old cost is not shown for new text');
  }finally{s.dispose();}
});
test('the feature registry discovers the request and serves it from the service',async()=>{
  const registry=require(path.join(src,'server-features/index.cjs')),requests=new Map(),s=support.service();
  try{
    const doc=s.open('hover-cases');doc.report=structuredClone(report);
    const registered=await registry.register({closed:false,requests,notify(){},onRequest(method,handler){requests.set(method,handler);}},s.service);
    assert.ok(registered.requests.includes('solidityLean/hoverCost'));
    const value=await requests.get('solidityLean/hoverCost')({textDocument:{uri:doc.uri,version:doc.version},position:at(4)},1);
    assert.equal(value.verificationCost.label,'C.costly()');
    await registered.dispose();assert.equal(requests.has('solidityLean/hoverCost'),false);
  }finally{s.dispose();}
});

function client(response){
  const e=support.editor(),requests=[];
  const handle=clientFeature.activate({subscriptions:[]},{vscode:e.vscode,output:e.output,client:{request:(method,doc,params,options)=>{requests.push({method,doc,params,options});return typeof response==='function'?response(options):Promise.resolve(response);}}});
  return {...e,requests,handle,hover:(token)=>e.providers.hover[0].provider.provideHover(e.doc,at(5),token)};
}
test('the client hook asks the server once and renders source-derived names as escaped text',async()=>{
  const hostile=structuredClone(serverFeature.verificationCost(report,at(5)));hostile.verificationCost.label='C.[x](command:bad)()';hostile.verificationCost.costliest[0].label='<img src=x>';
  const c=client(hostile),hover=await c.hover();
  assert.equal(c.requests.length,1);assert.equal(c.requests[0].method,clientFeature.METHOD);assert.deepEqual(c.requests[0].params,{position:at(5)});
  assert.deepEqual(hover.range,new c.vscode.Range(5,2,5,40));
  const markup=hover.contents.calls.filter(([kind])=>kind==='markdown').map(([,value])=>value).join('');
  assert.doesNotMatch(markup,/command:|<img|C\./,'only fixed text is Markdown');assert.equal(hover.contents.isTrusted,false);assert.equal(hover.contents.supportHtml,false);
  const shown=hover.contents.calls.filter(([kind])=>kind==='text').map(([,value])=>value);
  assert.deepEqual(shown,['C.[x](command:bad)()','40 ms (proved)','Rank 2 of 3 timed obligations; 1.5 s in total for 5 obligations in this file.','<img src=x> — 1.5 s (line 5)','C.middle() — 40 ms (line 6)','C.cheap() — 5 ms (line 4)']);
  c.handle.dispose();assert.equal(c.providers.hover[0].disposed,true);
});
test('an untimed or single obligation shows no rank or ranking list',async()=>{
  const untimed=await client(serverFeature.verificationCost(report,at(7))).hover();
  assert.deepEqual(untimed.contents.calls.filter(([kind])=>kind==='text').map(([,value])=>value).slice(0,2),['C.pending()','time unavailable (pending)']);
  assert.ok(!untimed.contents.value.includes('Rank'));
  const single=await client(serverFeature.verificationCost({results:[row('only',5,20000)]},at(5))).hover();
  assert.deepEqual(single.contents.calls,[['markdown','**Verification cost** — '],['text','C.only()'],['markdown',': '],['text','20 s (proved)']]);
});
test('null, stale, cancelled, disposed and invalid answers never produce a hover',async()=>{
  assert.equal(await client(null).hover(),null);
  const value=serverFeature.verificationCost(report,at(5));
  for(const change of [doc=>{doc.version++;},doc=>{doc.text+=' ';},doc=>{doc.isClosed=true;}]){
    let finish;const c=client(()=>new Promise(resolve=>{finish=()=>resolve(value);})),pending=c.hover();await Promise.resolve();change(c.doc);finish();assert.equal(await pending,null);
  }
  {let finish,signal;const c=client(options=>{signal=options.signal;return new Promise(resolve=>{finish=()=>resolve(value);});}),source=c.token(),pending=c.hover(source.token);await Promise.resolve();source.cancel();assert.equal(signal.aborted,true);finish();assert.equal(await pending,null);}
  {let finish,signal;const c=client(options=>{signal=options.signal;return new Promise(resolve=>{finish=()=>resolve(value);});}),pending=c.hover();await Promise.resolve();c.handle.dispose();assert.equal(signal.aborted,true);finish();assert.equal(await pending,null);assert.equal(await c.hover(),null);assert.equal(c.requests.length,1,'a disposed hook sends nothing');}
  {const source=support.editor().token();source.cancel();const c=client(value);assert.equal(await c.hover(source.token),null);assert.equal(c.requests.length,0);}
  for(const broken of [{range:value.range},{...value,range:null},{...value,verificationCost:{...value.verificationCost,costliest:[{label:1}]}},{...value,verificationCost:{...value.verificationCost,elapsedMs:'12'}}]){
    const c=client(broken);assert.equal(await c.hover(),null);assert.equal(await c.hover(),null);assert.deepEqual(c.logs,['Verification cost hover unavailable: Invalid verification cost response'],'reported once');
  }
  for(const code of [-32800,-32801,'CANCELLED']){const c=client(()=>Promise.reject(Object.assign(new Error('gone'),{code})));assert.equal(await c.hover(),null);assert.deepEqual(c.logs,[]);}
  {const c=client(()=>Promise.reject(new Error('Method not found')));assert.equal(await c.hover(),null);assert.deepEqual(c.logs,['Verification cost hover unavailable: Method not found']);}
});
test('non-Solidity documents are never sent to the server',async()=>{
  const c=client(serverFeature.verificationCost(report,at(5)));c.doc.languageId='plaintext';assert.equal(await c.hover(),null);assert.equal(c.requests.length,0);
});
test('both hooks are in the discovered feature directories',()=>{
  for(const [directory,entry]of [['features','activate'],['server-features','register']]){assert.ok(fs.readdirSync(path.join(src,directory)).includes('hover-cost.cjs'));assert.equal(typeof require(path.join(src,directory,'hover-cost.cjs'))[entry],'function');}
});
