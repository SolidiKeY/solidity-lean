// scenario:testing-hierarchy-* rows of behavior:verification-tests, one test per inventory row.
// Compiler symbols are injected unless a test says it uses the real compiler; verification
// outcomes are always injected. The tree is display-only: none of this is proof evidence.
'use strict';
const {test}=require('node:test');
const {assert,fixture,row,tick,range,symbol,names,of,children,leaves,fileItem,snapshot,packet,display,edit,wellFormed,strictCollections,compilerSymbols,auditedCompiler,pinnedAvailable,mock}=require('./support.cjs');
const tree=require('../../../src/testing-tree.cjs');
const F0='function f() external {}',F1='function f(uint x) external {}',G='function g() external {}';
const C=`contract C { ${F0} ${F1} }`,D=`contract D { ${G} }`,TEXT=C+' '+D;
const span=(text,part)=>{const start=text.indexOf(part);assert.ok(start>=0,part);return range(start,start+part.length);};
const fnSym=(text,part)=>{const full=span(text,part),name=part.match(/function (\w+)/)[1],start=full.start.character+'function '.length;return symbol(name,12,full,range(start,start+name.length));};
const ctSym=(text,part,members=[])=>{const full=span(text,part),name=part.match(/(?:contract|library|interface) (\w+)/)[1],start=full.start.character+part.indexOf(name);return symbol(name,5,full,range(start,start+name.length),members);};
const symbols=()=>[ctSym(TEXT,C,[fnSym(TEXT,F0),fnSym(TEXT,F1)]),ctSym(TEXT,D,[fnSym(TEXT,G)])];
const rows=(doc,status='ready')=>[
 {...row(doc),contract:'C',function:'f',signature:'f()',range:span(TEXT,F0),status},
 {...row(doc),contract:'C',function:'f',signature:'f(uint256)',range:span(TEXT,F1),status},
 {...row(doc),contract:'D',function:'g',signature:'g()',range:span(TEXT,G),status}];
// Counts verifier calls; the answer is the requested obligation as last displayed, now proved.
function setup(configure){
 const proofs=[],known=[],e=fixture(async args=>{
  proofs.push(args.contract+'.'+args.function);
  const shownRow=known.findLast(r=>r.contract===args.contract&&r.signature===args.function&&r.source===args.document.uri.fsPath);
  return{results:[shownRow?{...shownRow,status:'proved'}:{...row(args.document),contract:args.contract,function:args.function.split('(')[0],signature:args.function}],errors:[]};
 },e=>{e.vscode.TestTag=class{constructor(id){this.id=id;}};configure?.(e);});
 e.doc.text=TEXT;e.proofs=proofs;e.known=known;e.requests=0;return e;
}
const serve=(e,value)=>{e.service.request=async(method,doc)=>{assert.equal(method,'textDocument/documentSymbol');e.requests++;return typeof value==='function'?value(doc):value;};};
async function shown(e,symbolValue=symbols(),rowValues=rows(e.doc)){e.known.push(...rowValues);serve(e,symbolValue);e.service.emit('report',packet(e.doc,rowValues));await tick();return fileItem(e);}
const outline=item=>[item.label,...(children(item).length?[children(item).map(outline)]:[])];

test('scenario:testing-hierarchy-current-symbols',async()=>{
 const e=setup();try{
  const file=await shown(e),[c,d]=children(file);
  assert.deepEqual(outline(file).slice(1),[[['C',[['C.f()'],['C.f(uint256)']]],['D',[['D.g()']]]]]);
  // Parents are the compiler's declarations: selection range and an explicit provenance description.
  assert.deepEqual([c.range.start,c.range.end],[{line:0,character:9},{line:0,character:10}]);
  assert.deepEqual(d.range.start,{line:0,character:TEXT.indexOf('contract D')+9});
  for(const parent of [c,d])assert.equal(parent.description,'Current compiler symbol');
  // Leaves keep the accepted row's own range and status.
  assert.deepEqual(leaves(c)[1].range.start,span(TEXT,F1).start);assert.equal(leaves(c)[1].description,'ready');
  // A free function has no contract parent: its leaf sits directly under the file.
  const FREE='function free() pure returns (uint) { return 1; }',text=TEXT+' '+FREE;e.doc.text=text;e.doc.version++;
  const free={...row(e.doc),contract:'free',function:'free',signature:'free()',range:span(text,FREE),status:'ready'};
  const again=await shown(e,[...symbols(),fnSym(text,FREE)],[...rows(e.doc),free]);
  assert.deepEqual(children(again).map(item=>item.label),['C','D','free.free()']);
  // Building and refreshing the hierarchy is display-only.
  assert.equal(e.runs.length,0);assert.equal(e.proofs.length,0);assert.equal(e.calls.restarts,0);
 }finally{await e.api.dispose();}
});

test('scenario:testing-hierarchy-fallback-contracts',async()=>{
 const expected=[[['C',[['C.f()'],['C.f(uint256)']]],['D',[['D.g()']]]]];
 const fallback=file=>{
  assert.deepEqual(outline(file).slice(1),expected);
  for(const group of children(file)){assert.equal(group.range,undefined,'no invented source range');assert.equal(group.description,'Accepted result grouping; current symbol match unavailable');}
 };
 // Before the symbol reply arrives.
 let e=setup();try{
  let release;e.service.request=()=>new Promise(resolve=>{release=resolve;});
  e.service.emit('report',packet(e.doc,rows(e.doc)));fallback(fileItem(e));await tick();fallback(fileItem(e));
  // When it arrives the same leaves move under compiler parents.
  const before=leaves(fileItem(e));release(symbols());await tick();
  assert.deepEqual(leaves(fileItem(e)),before);assert.equal(children(fileItem(e))[0].description,'Current compiler symbol');
 }finally{await e.api.dispose();}
 // Provider failure, unusable replies and a client without symbol requests.
 for(const reply of ['throw',null,undefined,{},'symbols',[null],'no-request']){
  e=setup();try{
   if(reply==='throw')e.service.request=async()=>{throw Error('injected symbol failure');};
   else if(reply!=='no-request')serve(e,reply);
   e.service.emit('report',packet(e.doc,rows(e.doc)));await tick();
   fallback(fileItem(e));
   assert.equal(e.logs.some(line=>line.includes('Testing symbols unavailable: injected symbol failure')),reply==='throw');
   // Fallback leaves are still exact obligations and can be run by hand.
   await e.controller.run({include:[children(fileItem(e))[1]]},null);
   assert.deepEqual(e.proofs,['D.g()']);assert.deepEqual(names(e.runs[0]),['enqueued','started','passed','end']);
  }finally{await e.api.dispose();}
 }
});

test('scenario:testing-hierarchy-overloaded-identities',async()=>{
 const e=setup();try{
  const file=await shown(e),[c]=children(file),[f0,f1]=leaves(c);
  assert.notEqual(f0.id,f1.id);assert.deepEqual([f0.label,f1.label],['C.f()','C.f(uint256)']);
  assert.ok(f0.id.endsWith('#C:f()'));assert.ok(f1.id.endsWith('#C:f(uint256)'));
  assert.deepEqual([f0.range.start.character,f1.range.start.character],[TEXT.indexOf(F0),TEXT.indexOf(F1)]);
  // A manual run asks for the exact signature and reports on the exact item.
  await e.controller.run({include:[f1]},null);
  assert.deepEqual(e.proofs,['C.f(uint256)']);assert.deepEqual(e.runs[0].calls.map(call=>call[1]).filter(Boolean),[f1,f1,f1]);
  // An automatic outcome for one overload lands on that overload only.
  const [r0,r1,r2]=rows(e.doc);
  e.service.emit('report',packet(e.doc,[{...r0,status:'pending'},{...r1,status:'proved'},r2]));await tick();
  const automatic=e.runs.at(-1);
  assert.deepEqual(automatic.calls.map(call=>[call[0],call[1]?.id]),[['failed',f0.id],['end',undefined]],'f(uint256) was already shown proved by the manual run');
  // The items survive re-rendering with their identity; only descriptions change.
  assert.deepEqual(leaves(children(fileItem(e))[0]),[f0,f1]);assert.deepEqual([f0.description,f1.description],['pending','proved']);
  // A report naming one identity twice is refused before the tree changes.
  const before=snapshot(fileItem(e));e.service.emit('report',packet(e.doc,[r0,r0]));
  assert.match(e.notices.at(-1),/duplicate obligation identities/);assert.deepEqual(snapshot(fileItem(e)),before);
  wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-hierarchy-inherited-context',async()=>{
 const BF='function f() public {}',BASE=`contract Base { ${BF} }`,DERIVED='contract Derived is Base {}',text=BASE+' '+DERIVED;
 const e=setup();try{
  e.doc.text=text;const body=span(text,BF);
  const inherited={...row(e.doc),contract:'Derived',range:body,status:'ready'},own={...row(e.doc),contract:'Base',range:body,status:'ready'};
  const file=await shown(e,[ctSym(text,BASE,[fnSym(text,BF)]),ctSym(text,DERIVED)],[own,inherited]);
  // Both verification contexts of the one declaration sit under its declaring contract.
  assert.deepEqual(outline(file).slice(1),[[['Base',[['Base.f()'],['Derived.f()']]]]]);
  const [declared,context]=leaves(file);
  assert.equal(declared.description,'ready');
  assert.equal(context.description,'ready; declared in Base; verification context Derived');
  // Derived declares nothing itself, so it gets no empty parent.
  assert.equal(children(file).some(item=>item.label==='Derived'),false);
  // Running the inherited leaf verifies in the derived context, not the declaring one.
  await e.controller.run({include:[context]},null);assert.deepEqual(e.proofs,['Derived.f()']);
  // Excluding the declaring parent blocks both contexts.
  e.proofs.length=0;await e.controller.run({include:[declared,context],exclude:[children(fileItem(e))[0]]},null);assert.equal(e.proofs.length,0);
  // The label of the context survives an outcome update.
  assert.match(leaves(fileItem(e))[1].description,/^proved; declared in Base; verification context Derived$/);
 }finally{await e.api.dispose();}
});

test('scenario:testing-hierarchy-no-parent-proof-results',async()=>{
 const e=setup();try{
  const file=await shown(e,symbols(),rows(e.doc,'proved'));await tick();
  const parents=[file,...children(file)],leafItems=leaves(file),ids=new Set(leafItems.map(item=>item.id));
  // Automatic outcomes name leaves only.
  assert.equal(e.runs.length,1);assert.deepEqual(names(e.runs[0]),['passed','passed','passed','end']);
  for(const call of e.runs[0].calls)if(call[1])assert.ok(ids.has(call[1].id));
  // Manual runs of parents queue, start and settle leaves only.
  await e.controller.run({include:parents},null);
  for(const call of e.runs[1].calls)if(call[1])assert.ok(ids.has(call[1].id),call[1].id);
  assert.equal(of(e.runs[1],'passed').length,3);
  // Parents carry no outcome text and no runnable-obligation tag; leaves carry both.
  for(const parent of children(file)){assert.equal(parent.description,'Current compiler symbol');assert.deepEqual(parent.tags,[]);}
  assert.equal(file.description,undefined);assert.deepEqual(file.tags,[]);
  for(const leaf of leafItems){assert.equal(leaf.description,'proved');assert.deepEqual(leaf.tags.map(tag=>tag.id),['solidityLean.discoveredObligation']);}
  // The run profile is restricted to that tag, so a parent alone is never an obligation.
  // Compiler-only declarations (no accepted rows) are not obligations at all.
  edit(e);serve(e,[]);await e.controller.resolveHandler();
  assert.ok(fileItem(e));assert.equal(children(fileItem(e)).length,0);
  await e.controller.run({},null);assert.deepEqual(names(e.runs.at(-1)),['end']);
  wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-hierarchy-parent-exclusions',async()=>{
 const e=setup();try{
  const file=await shown(e),[c,d]=children(file),[f0,f1]=leaves(c),[g]=leaves(d);
  const run=async request=>{e.proofs.length=0;await e.controller.run(request,null);return[...e.proofs];};
  // A compiler parent excludes all of its leaves, also when they are included directly.
  assert.deepEqual(await run({include:[file,f0,f1],exclude:[c]}),['D.g()']);
  assert.deepEqual(await run({include:[f0,f1],exclude:[c]}),[]);assert.deepEqual(names(e.runs.at(-1)),['end']);
  // The file excludes everything; a sibling parent excludes nothing here.
  assert.deepEqual(await run({include:[c,d,g],exclude:[file]}),[]);
  assert.deepEqual(await run({include:[c],exclude:[d]}),['C.f()','C.f(uint256)']);
  // One overload excluded, its sibling overload still runs.
  assert.deepEqual(await run({include:[c],exclude:[f1]}),['C.f()']);
  // Exclusions are by current identity: an equal-looking stranger excludes nothing.
  assert.deepEqual(await run({include:[d],exclude:[{id:'file:///elsewhere.sol',children:{forEach(){}}},{...c,id:c.id+'x'}]}),['D.g()']);
  // After the leaves move from fallback groups to compiler parents, the old group is no parent of them.
  wellFormed(e);
 }finally{await e.api.dispose();}
 const e2=setup();try{
  let release;e2.service.request=()=>new Promise(resolve=>{release=resolve;});
  e2.service.emit('report',packet(e2.doc,rows(e2.doc)));await tick();const oldGroup=children(fileItem(e2))[0];
  release(symbols());await tick();const c=children(fileItem(e2))[0];assert.notEqual(c,oldGroup);
  await e2.controller.run({include:[c],exclude:[oldGroup]},null);assert.deepEqual(e2.proofs,['C.f()','C.f(uint256)']);
  e2.proofs.length=0;await e2.controller.run({include:[oldGroup]},null);assert.equal(e2.proofs.length,0,'a retired parent selects nothing');
 }finally{await e2.api.dispose();}
});

test('scenario:testing-hierarchy-parent-deduplication',async()=>{
 const e=setup();try{
  const file=await shown(e),[c,d]=children(file),[f0,f1]=leaves(c),[g]=leaves(d);
  await e.controller.run({include:[c,f1,file,c,f0,d,g,file]},null);
  assert.deepEqual(e.proofs,['C.f()','C.f(uint256)','D.g()'],'each exact leaf once, signatures unchanged');
  assert.equal(e.runs.length,1,'no automatic run beside the manual one');
  assert.deepEqual(e.runs[0].calls.map(call=>[call[0],call[1]?.id]),[['enqueued',f0.id],['enqueued',f1.id],['enqueued',g.id],['started',f0.id],['passed',f0.id],['started',f1.id],['passed',f1.id],['started',g.id],['passed',g.id],['end',undefined]]);
  // Child first, then its parent: still once, in first-seen order.
  e.proofs.length=0;await e.controller.run({include:[g,file]},null);assert.deepEqual(e.proofs,['D.g()','C.f()','C.f(uint256)']);
  // The service's echo of the manual outcomes is not replayed as an automatic run.
  e.service.emit('report',packet(e.doc,rows(e.doc,'proved')));assert.equal(e.runs.length,2);
  wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-hierarchy-recursive-removal',async()=>{
 const e=setup();try{
  const file=await shown(e),[c,d]=children(file),[f0,f1]=leaves(c),[g]=leaves(d),all=rows(e.doc);
  // D.g() disappears: its leaf and its now-empty compiler parent go; C is untouched.
  serve(e,symbols().slice(0,1));e.service.emit('report',packet(e.doc,all.slice(0,2)));await tick();
  assert.deepEqual(outline(fileItem(e)).slice(1),[[['C',[['C.f()'],['C.f(uint256)']]]]]);
  assert.deepEqual(leaves(fileItem(e)),[f0,f1],'surviving items keep their identity');
  await e.controller.run({include:[g,d]},null);assert.equal(e.proofs.length,0);assert.deepEqual(names(e.runs.at(-1)),['end']);
  // An exclusion naming a removed parent does not block live leaves.
  await e.controller.run({include:[f0],exclude:[d,g]},null);assert.deepEqual(e.proofs,['C.f()']);await tick();
  // One overload goes: the parent stays for the other.
  e.proofs.length=0;e.service.emit('report',packet(e.doc,all.slice(0,1)));await tick();
  assert.deepEqual(leaves(fileItem(e)),[f0]);await e.controller.run({include:[f1,c]},null);assert.deepEqual(e.proofs,['C.f()']);
  // Everything goes: only the file item remains and nothing below it is runnable.
  e.proofs.length=0;e.service.emit('report',packet(e.doc,[]));await tick();
  assert.equal(children(fileItem(e)).length,0);
  await e.controller.run({include:[file,c,d,f0,f1,g]},null);assert.equal(e.proofs.length,0);
  // The same obligation coming back is a fresh item, and the old object stays dead.
  e.service.emit('report',packet(e.doc,all.slice(2)));await tick();
  const back=leaves(fileItem(e))[0];assert.equal(back.id,g.id);assert.notEqual(back,g);
  await e.controller.run({include:[g]},null);assert.equal(e.proofs.length,0);
  await e.controller.run({include:[back]},null);assert.deepEqual(e.proofs,['D.g()']);wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-hierarchy-historical-rejection',async()=>{
 const outdated=[
  ['root',s=>{s[0].detail='Outdated: previous compile';}],
  ['sibling root',s=>{s[1].detail='Outdated: previous compile';}],
  ['nested function',s=>{s[0].children[1].detail='Outdated: previous compile';}]];
 for(const [where,mark]of outdated){
  const e=setup();try{
   const value=symbols();mark(value);const file=await shown(e,value);
   // One historical symbol anywhere disqualifies the whole reply: no partial "current" parents.
   for(const group of children(file)){assert.equal(group.description,'Accepted result grouping; current symbol match unavailable',where);assert.equal(group.range,undefined,where);}
   assert.equal(leaves(file).length,3,where);
   // Historical declarations never appear as compiler-only items either.
   edit(e);await e.controller.resolveHandler();assert.equal(e.controller.items.size,0,where);
   assert.equal(e.runs.length,0);assert.equal(e.proofs.length,0);
  }finally{await e.api.dispose();}
 }
 // The validator itself: historical or malformed input yields no symbols, and never a filtered subset.
 assert.equal(tree.currentSymbols(symbols().map(s=>({...s,detail:'Outdated: x'})),TEXT),null);
 assert.deepEqual(tree.currentSymbols(symbols().map(s=>({...s,detail:'not outdated: x'})),TEXT).length,2);
 // A later current reply replaces the fallback grouping.
 const e=setup();try{
  const stale=symbols();stale[0].detail='Outdated: previous compile';await shown(e,stale);
  const leafItems=leaves(fileItem(e));await shown(e);
  assert.equal(children(fileItem(e))[0].description,'Current compiler symbol');assert.deepEqual(leaves(fileItem(e)),leafItems);
 }finally{await e.api.dispose();}
});

test('scenario:testing-hierarchy-unmatched-symbols',async()=>{
 const grouping='Accepted result grouping; current symbol match unavailable';
 const variants=[
  ['other name',s=>{s[1].children[0].name='h';}],
  ['not a function',s=>{s[1].children[0].kind=13;}],
  ['range does not contain the row',s=>{s[1].children[0].range=range(s[1].children[0].range.start.character,s[1].children[0].range.end.character-1);s[1].children[0].selectionRange=range(s[1].children[0].range.start.character,s[1].children[0].range.start.character+1);}],
  ['no declaration at all',s=>{s[1].children=[];}],
  ['ambiguous: two declarations match',s=>{s[1].children.push(structuredClone(s[1].children[0]));}]];
 for(const [why,change]of variants){
  const e=setup();try{
   const value=symbols();change(value);const file=await shown(e,value),groups=children(file);
   // D.g() has no unique current declaration: it stays in an explicit result grouping.
   const d=groups.find(item=>item.label==='D');
   assert.equal(d.description,grouping,why);assert.equal(d.range,undefined,why);assert.deepEqual(leaves(d).map(item=>item.label),['D.g()'],why);
   // Matched leaves are unaffected, and the unmatched compiler contract creates no empty parent.
   const c=groups.find(item=>item.label==='C');assert.equal(c.description,'Current compiler symbol',why);assert.equal(leaves(c).length,2,why);
   assert.equal(groups.length,2,why);
   // The unmatched leaf is still runnable as the exact obligation.
   await e.controller.run({include:[d]},null);assert.deepEqual(e.proofs,['D.g()'],why);
  }finally{await e.api.dispose();}
 }
 // A symbol set that matches nothing adds nothing to the tree.
 const e=setup();try{
  const file=await shown(e,[symbol('Unrelated',5,range(0,TEXT.length),range(0,1),[symbol('z',12,range(2,9),range(2,3))])]);
  assert.deepEqual(children(file).map(item=>[item.label,item.description]),[['C',grouping],['D',grouping]]);
 }finally{await e.api.dispose();}
});

test('scenario:testing-hierarchy-missing-locations',async()=>{
 const e=setup();try{
  const [r0,,r2]=rows(e.doc);
  const synthetic={...row(e.doc),contract:'C',function:'constructor',signature:'constructor()',sourceId:-1,range:span(TEXT,C),status:'ready'};
  const missing={...row(e.doc),contract:'C',function:'missing',signature:'missing()',range:undefined,status:'ready'};
  const invalid=[{start:{line:0,character:5},end:{line:0,character:1}},{start:{line:-1,character:0},end:{line:0,character:1}},{start:{line:0,character:0}},'0:0',null]
   .map((bad,index)=>({...row(e.doc),contract:'D',function:'bad'+index,signature:'bad'+index+'()',range:bad,status:'ready'}));
  const file=await shown(e,symbols(),[r0,synthetic,missing,...invalid,r2]),groups=children(file);
  // Located rows sit under compiler parents; the others get a result grouping without a range.
  const compilerC=groups.find(item=>item.label==='C'&&item.description==='Current compiler symbol'),fallbackC=groups.find(item=>item.label==='C'&&item!==compilerC),fallbackD=groups.find(item=>item.label==='D'&&item.description!=='Current compiler symbol');
  assert.deepEqual(leaves(compilerC).map(item=>item.label),['C.f()']);
  assert.deepEqual(leaves(fallbackC).map(item=>item.label),['C.constructor()','C.missing()']);assert.equal(fallbackC.range,undefined);
  assert.deepEqual(leaves(fallbackD).map(item=>item.label),invalid.map(r=>'D.'+r.signature));assert.equal(fallbackD.range,undefined);
  // The synthetic constructor keeps the range the verifier reported; a missing or invalid range is never invented.
  assert.deepEqual(leaves(fallbackC)[0].range.end,span(TEXT,C).end);
  for(const leaf of [leaves(fallbackC)[1],...leaves(fallbackD)])assert.equal(leaf.range,undefined,leaf.label);
  // Leaves without a location are still exact, runnable obligations and receive automatic outcomes.
  await e.controller.run({include:[leaves(fallbackC)[1]]},null);assert.deepEqual(e.proofs,['C.missing()']);
  e.service.emit('report',packet(e.doc,[r0,synthetic,missing,...invalid.map((r,index)=>index?r:{...r,status:'pending'}),r2]));await tick();
  assert.deepEqual(e.runs.at(-1).calls.map(call=>[call[0],call[1]?.label]),[['failed','D.bad0()'],['end',undefined]]);wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-hierarchy-stale-async-source',async()=>{
 const causes={
  edit:e=>edit(e),
  'text change without event':e=>{e.doc.text+=' ';},
  'version change without event':e=>{e.doc.version++;},
  'newer report':e=>e.service.emit('report',packet(e.doc,rows(e.doc).slice(2))),
  invalidated:e=>e.service.emit('invalidated',{uri:e.doc.uri.toString(),version:e.doc.version})};
 for(const [cause,act]of Object.entries(causes)){
  const e=setup(),jobs=[];try{
   e.service.request=(method,doc,params,options)=>new Promise(resolve=>jobs.push({resolve,signal:options.signal}));
   e.service.emit('report',packet(e.doc,rows(e.doc)));await tick();assert.equal(jobs.length,1,cause);
   act(e);await tick();const after=fileItem(e)?snapshot(fileItem(e)):null;
   // The reply computed for the earlier source arrives now.
   jobs[0].resolve(symbols());await tick();
   assert.deepEqual(fileItem(e)?snapshot(fileItem(e)):null,after,cause+': a stale reply changes nothing');
   if(fileItem(e))for(const group of children(fileItem(e)))assert.notEqual(group.description,'Current compiler symbol',cause);
   if(['edit','newer report','invalidated'].includes(cause))assert.equal(jobs[0].signal.aborted,true,cause+': the request is cancelled');
   assert.equal(e.runs.length,0,cause);assert.equal(e.proofs.length,0,cause);
  }finally{await e.api.dispose();}
 }
 // Symbols whose ranges do not fit the current text are refused as a whole.
 const e=setup();try{
  const beyond=symbols();beyond[1].range=range(beyond[1].range.start.character,TEXT.length+1);
  assert.equal(tree.currentSymbols(beyond,TEXT),null);
  const file=await shown(e,beyond);assert.ok(children(file).every(group=>group.range===undefined));
 }finally{await e.api.dispose();}
});

test('scenario:testing-hierarchy-reopen-session',async()=>{
 const e=setup(),jobs=[];try{
  e.service.request=(method,doc,params,options)=>new Promise(resolve=>jobs.push({doc,resolve,signal:options.signal}));
  e.service.emit('report',packet(e.doc,rows(e.doc)));await tick();jobs[0].resolve(symbols());await tick();
  const old=e.doc,oldFile=fileItem(e),oldItems=[oldFile,...children(oldFile),...leaves(oldFile)];
  // A second symbol request is in flight when the document closes.
  e.service.emit('report',packet(e.doc,rows(e.doc)));await tick();assert.equal(jobs.length,2);
  old.isClosed=true;e.events.close(old);
  assert.equal(e.controller.items.size,0,'closing removes the whole subtree');assert.equal(jobs[1].signal.aborted,true);
  // Reopen: same URI, version and text; a new document object.
  const reopened={...old,isClosed:false};e.doc=reopened;e.events.open(reopened);await tick();
  jobs[1].resolve(symbols());await tick();
  assert.equal(e.controller.items.size,0,'the old session cannot restore its tree');
  // Every item of the old session is dead for selection and exclusion.
  await e.controller.run({include:oldItems},null);assert.equal(e.proofs.length,0);assert.deepEqual(names(e.runs.at(-1)),['end']);
  // The new session builds its own tree from its own report and symbols.
  e.service.emit('report',packet(reopened,rows(reopened)));await tick();assert.equal(jobs.at(-1).doc,reopened);jobs.at(-1).resolve(symbols());await tick();
  const file=fileItem(e,reopened);assert.notEqual(file,oldFile);
  assert.deepEqual(outline(file).slice(1),[[['C',[['C.f()'],['C.f(uint256)']]],['D',[['D.g()']]]]]);
  for(const item of [...children(file),...leaves(file)])assert.ok(!oldItems.includes(item));
  // If the editor still hands out the closed document, the new leaf is skipped rather than verified against it.
  await e.controller.run({include:[leaves(file)[2]]},null);assert.equal(e.proofs.length,0);assert.deepEqual(names(e.runs.at(-1)),['enqueued','skipped','end']);
  e.vscode.workspace.openTextDocument=async()=>reopened;
  await e.controller.run({include:[leaves(file)[2]]},null);assert.deepEqual(e.proofs,['D.g()']);
  // Exclusion is by obligation identity, so an old item naming the same obligation still excludes it:
  // a stale exclusion can only narrow a run, never widen it.
  e.proofs.length=0;await e.controller.run({include:[leaves(file)[2]],exclude:oldItems},null);assert.equal(e.proofs.length,0);wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-hierarchy-config-restart',async()=>{
 for(const cause of ['scoped setting','restart command']){
  const e=setup(),jobs=[];try{
   const [a,b]=e.documents;b.text=TEXT;
   e.service.request=(method,doc,params,options)=>new Promise(resolve=>jobs.push({doc,resolve,signal:options.signal}));
   for(const doc of [a,b]){e.service.emit('report',packet(doc,rows(doc)));await tick();jobs.at(-1).resolve(symbols());await tick();}
   const oldA=[fileItem(e,a),...leaves(fileItem(e,a))],keptB=snapshot(fileItem(e,b));
   // Symbol requests are in flight for both files.
   for(const doc of [a,b])e.service.emit('report',packet(doc,rows(doc)));await tick();const [ja,jb]=jobs.slice(-2);
   if(cause==='scoped setting'){
    e.changeConfig('solidityLean.includePaths',a.uri);await tick();
    assert.equal(e.calls.restarts,1);assert.equal(fileItem(e,a),undefined);assert.equal(ja.signal.aborted,true);
    // The other file's session, tree and request are untouched.
    assert.equal(jb.signal.aborted,false);jb.resolve(symbols());await tick();assert.deepEqual(snapshot(fileItem(e,b)),keptB);
   }else{
    await e.commands.get('solidityLean.restartServer')();
    assert.equal(e.calls.restarts,1);assert.equal(e.controller.items.size,0);assert.deepEqual([ja.signal.aborted,jb.signal.aborted],[true,true]);
    jb.resolve(symbols());await tick();assert.equal(e.controller.items.size,0);
   }
   // The pre-restart reply and the pre-restart items are both dead.
   ja.resolve(symbols());await tick();assert.equal(fileItem(e,a),undefined);
   await e.controller.run({include:oldA},null);assert.equal(e.proofs.length,0);
   // The restarted session rebuilds the hierarchy from its own data.
   e.service.emit('report',packet(a,rows(a)));await tick();jobs.at(-1).resolve(symbols());await tick();
   assert.equal(children(fileItem(e,a))[0].description,'Current compiler symbol');assert.ok(!oldA.includes(fileItem(e,a)));
   assert.equal(e.runs.length,1,'only the explicit manual attempt above');
  }finally{await e.api.dispose();}
 }
});

test('scenario:testing-hierarchy-visibility-disposal',async()=>{
 const e=setup(),jobs=[];try{
  e.service.request=(method,doc,params,options)=>new Promise(resolve=>jobs.push({resolve,signal:options.signal}));
  e.service.emit('report',packet(e.doc,rows(e.doc)));await tick();jobs[0].resolve(symbols());await tick();
  const shownTree=snapshot(fileItem(e)),old=[fileItem(e),...children(fileItem(e)),...leaves(fileItem(e))];
  e.service.emit('report',packet(e.doc,rows(e.doc)));await tick();
  // Hide: the tree goes, the symbol request is cancelled, a late reply restores nothing.
  display(e,false);
  assert.equal(e.controller.items.size,0);assert.equal(jobs[1].signal.aborted,true);
  jobs[1].resolve(symbols());await tick();assert.equal(e.controller.items.size,0);
  await e.controller.run({include:old},null);assert.equal(e.proofs.length,0);
  // A report accepted while hidden is not shown.
  e.service.emit('report',packet(e.doc,rows(e.doc)));await tick();assert.equal(e.controller.items.size,0);assert.equal(jobs.length,2,'no symbol request while hidden');
  // Show: the accepted report is displayed again, first as fallback, then under current symbols.
  display(e,true);
  assert.ok(children(fileItem(e)).every(group=>group.range===undefined));
  await tick();jobs.at(-1).resolve(symbols());await tick();
  assert.deepEqual(snapshot(fileItem(e)),shownTree);assert.ok(!old.includes(fileItem(e)));
  assert.equal(e.runs.length,1);assert.deepEqual(names(e.runs[0]),['end'],'visibility never creates an outcome');
  // Dispose with a request in flight: tree and metadata go at once, and stay gone.
  e.service.emit('report',packet(e.doc,rows(e.doc)));await tick();const last=jobs.at(-1),kept=[fileItem(e),...leaves(fileItem(e))];
  const disposing=e.api.dispose();
  assert.equal(e.controller.items.size,0);assert.equal(last.signal.aborted,true);
  last.resolve(symbols());await disposing;await tick();assert.equal(e.controller.items.size,0);
  await e.controller.run({include:kept},null);assert.equal(e.proofs.length,0);
  e.service.emit('report',packet(e.doc,rows(e.doc)));assert.equal(e.controller.items.size,0);
 }finally{await e.api.dispose();}
 // The tree module alone: clearing a file forgets every descendant.
 const m=mock(),metadata=new Map(),local=tree.install(m.vscode,m.controller,metadata);m.doc.text=TEXT;
 local.render(m.doc,{results:rows(m.doc),errors:[]},symbols());assert.equal(metadata.size,6);
 const leaf=local.leaves(m.doc.uri)[0];assert.ok(local.live(leaf));
 local.clear(m.doc.uri);assert.equal(metadata.size,0);assert.equal(m.controller.items.size,0);assert.equal(local.live(leaf),null);assert.equal(local.leaves(m.doc.uri),null);
});

test('scenario:testing-hierarchy-automatic-manual-overlap',async()=>{
 // Automatic run pending while its leaf moves from the fallback grouping to a compiler parent.
 let e=setup(),jobs=[];try{
  e.service.request=()=>new Promise(resolve=>jobs.push(resolve));
  const [r0,r1,r2]=rows(e.doc);e.service.emit('report',packet(e.doc,[r0,r1,r2]));await tick();
  const [f0,f1,g]=leaves(fileItem(e)),fallback=children(fileItem(e))[0];
  e.service.emit('status',{uri:e.doc.uri.toString(),version:e.doc.version,sourceHash:r0.sourceHash,state:'running',progressScope:'functions',functions:[{name:'C.f()',range:r0.range,status:'running'},{name:'C.f(uint256)',range:r1.range,status:'queued'}]});
  assert.deepEqual(e.runs[0].calls,[['started',f0],['enqueued',f1]]);
  jobs[0](symbols());await tick();
  assert.deepEqual(leaves(fileItem(e)),[f0,f1,g],'moving keeps item identity');assert.notEqual(children(fileItem(e))[0],fallback);
  assert.deepEqual(names(e.runs[0]),['started','enqueued'],'moving neither ends nor restarts the run');
  e.service.emit('report',packet(e.doc,[{...r0,status:'proved'},{...r1,status:'pending'},r2]));await tick();
  assert.deepEqual(e.runs[0].calls.map(call=>[call[0],call[1]?.id]),[['started',f0.id],['enqueued',f1.id],['passed',f0.id],['failed',f1.id],['end',undefined]]);
  assert.equal(e.runs.length,1);wellFormed(e);
 }finally{await e.api.dispose();}
 // Manual run in flight while its leaf moves; service echoes do not open an automatic run.
 let finish;jobs=[];
 e=setup(e=>{});try{
  const backend=args=>new Promise(resolve=>{finish=()=>resolve({results:[{...row(args.document),contract:args.contract,function:'f',signature:args.function,range:span(TEXT,F0)}],errors:[]});});
  await e.api.dispose();e=fixture(backend);e.doc.text=TEXT;
  e.service.request=()=>new Promise(resolve=>jobs.push(resolve));
  const [r0]=rows(e.doc);e.service.emit('report',packet(e.doc,[r0]));await tick();const leaf=leaves(fileItem(e))[0];
  const running=e.controller.run({include:[children(fileItem(e))[0]]},null);await tick();
  assert.deepEqual(names(e.runs[0]),['enqueued','started']);
  jobs[0]([symbols()[0]]);await tick();
  assert.equal(leaves(fileItem(e))[0],leaf);assert.equal(children(fileItem(e))[0].description,'Current compiler symbol');
  e.service.emit('status',{uri:e.doc.uri.toString(),version:e.doc.version,sourceHash:r0.sourceHash,state:'running',progressScope:'functions',functions:[{name:'C.f()',range:r0.range,status:'running'}]});
  assert.equal(e.runs.length,1,'the manual run owns the file');
  finish();await running;await tick();
  assert.deepEqual(e.runs[0].calls.map(call=>[call[0],call[1]?.id]),[['enqueued',leaf.id],['started',leaf.id],['passed',leaf.id],['end',undefined]]);
  assert.equal(e.runs.length,1);assert.equal(leaves(fileItem(e))[0],leaf);assert.equal(leaf.description,'proved');wellFormed(e);
 }finally{finish?.();await e.api.dispose();}
});

test('scenario:testing-hierarchy-documented-collection-api',async()=>{
 // Collections expose only size/forEach/get/add/delete/replace, as VS Code documents; they are
 // not iterable and have no values()/keys().
 const e=setup(strictCollections);try{
  assert.throws(()=>[...e.controller.items],TypeError);
  const file=await shown(e),[c,d]=children(file);
  assert.equal(e.notices.length,0);assert.deepEqual(outline(file).slice(1),[[['C',[['C.f()'],['C.f(uint256)']]],['D',[['D.g()']]]]]);
  // Run all (no include list), parent exclusion and parent inclusion.
  await e.controller.run({},null);assert.deepEqual(e.proofs,['C.f()','C.f(uint256)','D.g()']);
  e.proofs.length=0;await e.controller.run({exclude:[c]},null);assert.deepEqual(e.proofs,['D.g()']);
  e.proofs.length=0;await e.controller.run({include:[c,d],exclude:[leaves(c)[0]]},null);assert.deepEqual(e.proofs,['C.f(uint256)','D.g()']);
  // Automatic projection, removal and compiler-only display.
  e.service.emit('report',packet(e.doc,rows(e.doc).slice(0,1).map(r=>({...r,status:'pending'}))));await tick();
  assert.deepEqual(names(e.runs.at(-1)),['failed','end']);assert.deepEqual(outline(fileItem(e)).slice(1),[[['C',[['C.f()']]]]]);
  edit(e);assert.equal(e.controller.items.size,0);
  serve(e,[symbol('C',5,range(0,e.doc.text.length),range(9,10),[symbol('f',12,range(13,37),range(22,23))])]);await e.controller.resolveHandler();
  assert.deepEqual(outline(fileItem(e)).slice(1),[[['C',[['f']]]]]);
  // Hide/show and disposal.
  display(e,false);assert.equal(e.controller.items.size,0);display(e,true);await tick();assert.equal(e.controller.items.size,1);
  await e.api.dispose();assert.equal(e.controller.items.size,0);assert.equal(e.notices.length,0);wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-hierarchy-native-compiler-provenance',async t=>{
 const source=['pragma solidity ^0.8.34;','contract Base {','  function f() public pure returns (uint) { return 1; }','  function f(uint x) public pure returns (uint) { return x; }','}','contract Derived is Base {','  function g() public pure returns (uint) { return 2; }','}','function free() pure returns (uint) { return 3; }',''].join('\n');
 if(!auditedCompiler()){t.skip('no audited solc binary is provisioned beside the solkey checkout; compiler provenance is not observed here');return;}
 const compiled=await compilerSymbols(source);
 t.diagnostic('compiler '+compiled.compiler.version+' sha256 '+compiled.sha256);
 const e=setup();try{
  e.doc.text=source;
  // Rows carry exactly the compiler's function ranges; outcomes stay injected.
  const find=(nodes,name,nth=0)=>nodes.filter(node=>node.name===name)[nth];
  const base=find(compiled.symbols,'Base'),derived=find(compiled.symbols,'Derived'),free=find(compiled.symbols,'free');
  assert.deepEqual(compiled.symbols.map(node=>[node.name,node.kind,node.children.map(child=>child.name)]),[['Base',5,['f','f']],['Derived',5,['g']],['free',12,[]]]);
  const make=(contract,signature,node)=>({...row(e.doc),contract,function:signature.split('(')[0],signature,range:node.range,status:'ready'});
  const all=[make('Base','f()',find(base.children,'f',0)),make('Base','f(uint256)',find(base.children,'f',1)),make('Derived','f()',find(base.children,'f',0)),make('Derived','g()',find(derived.children,'g')),make('free','free()',free),
   {...row(e.doc),contract:'Derived',function:'constructor',signature:'constructor()',sourceId:-1,range:derived.range,status:'ready'}];
  const file=await shown(e,compiled.symbols,all);
  assert.deepEqual(outline(file).slice(1),[[['Base',[['Base.f()'],['Base.f(uint256)'],['Derived.f()']]],['Derived',[['Derived.g()']]],['free.free()'],['Derived',[['Derived.constructor()']]]]]);
  const [baseItem,derivedItem,,grouping]=children(file);
  // Parent ranges are the compiler's selection ranges, on the lines the compiler reported.
  assert.deepEqual([baseItem.range.start,baseItem.range.end],[base.selectionRange.start,base.selectionRange.end]);assert.equal(baseItem.range.start.line,1);
  assert.deepEqual(derivedItem.range.start,derived.selectionRange.start);assert.equal(derivedItem.description,'Current compiler symbol');
  assert.match(leaves(baseItem)[2].description,/declared in Base; verification context Derived/);
  // The synthesized constructor has no compiler declaration: explicit grouping, no compiler range.
  assert.equal(grouping.range,undefined);assert.match(grouping.description,/current symbol match unavailable/);
  // The validator accepts the compiler's own reply unchanged, and refuses it for other text.
  assert.deepEqual(tree.currentSymbols(compiled.symbols,source),compiled.symbols);
  assert.equal(tree.currentSymbols(compiled.symbols,source.split('\n').slice(0,3).join('\n')),null);
  // Without accepted rows the same symbols give declaration-only items that cannot be run.
  edit(e,e.doc,'\n');const recompiled=await compilerSymbols(e.doc.text);serve(e,recompiled.symbols);await e.controller.resolveHandler();
  assert.deepEqual(outline(fileItem(e)).slice(1),[[['Base',[['f'],['f']]],['Derived',[['g']]],['free']]]);
  await e.controller.run({},null);assert.equal(e.proofs.length,0);assert.equal(e.runs.flatMap(run=>of(run,'passed')).length,0);
 }finally{await e.api.dispose();}
});

test('scenario:testing-hierarchy-pinned-comparison',async t=>{
 // Local half of vscode/parity/testing-reference.cjs: one proved row at a name range, against
 // matched, unmatched, missing and historical symbol input.
 const leafRange=range(3,4),text='c C{f(){}}  ',fnSymbol=symbol('f',12,range(2,8),leafRange),roots=[symbol('C',5,range(0,10),range(0,1),[fnSymbol])];
 const local=input=>{const m=mock(),metadata=new Map(),installed=tree.install(m.vscode,m.controller,metadata);m.doc.text=text;
  installed.render(m.doc,{results:[{contract:'C',function:'f',signature:'f()',range:leafRange,status:'proved'}],errors:[]},tree.currentSymbols(input,text));
  const strip=item=>({label:item.label,range:item.range?[item.range.start.character,item.range.end.character]:null,description:item.description,children:children(item).map(strip)});
  return children(m.controller.items.get(m.doc.uri.toString())).map(strip);};
 const leaf={label:'C.f()',range:[3,4],description:'proved',children:[]},grouping=[{label:'C',range:null,description:'Accepted result grouping; current symbol match unavailable',children:[leaf]}];
 assert.deepEqual(local(roots),[{label:'C',range:[0,1],description:'Current compiler symbol',children:[leaf]}]);
 assert.deepEqual(local([{...roots[0],children:[]}]),grouping);
 assert.deepEqual(local(undefined),grouping);
 assert.deepEqual(local([{...roots[0],detail:'Outdated: previous'}]),grouping);
 await t.test('pinned upstream view places the same leaf under the same matched symbol',{skip:pinnedAvailable()?false:'pinned Dafny extension checkout is not provisioned here; correspondence is not observed'},()=>{
  const comparison=require('../../../parity/testing-reference.cjs').compare(),flat=nodes=>nodes.flatMap(node=>[node,...flat(node.children)]);
  assert.deepEqual(comparison.hierarchy.map(entry=>entry.label),['matched','unmatched','missing','historical']);
  const matched=comparison.hierarchy[0];
  // Both sides show one leaf for the verifiable and the symbol C as an ancestor of it.
  for(const side of [matched.pinned,matched.local]){assert.ok(flat(side).some(node=>node.label==='C'||node.label?.includes('C')));assert.equal(flat(side).filter(node=>!node.children.length).length,1);}
 });
});
