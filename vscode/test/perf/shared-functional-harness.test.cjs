'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const language=require('../../src/language-services.cjs');
const {sources,owedOriginals,originalCoverage,cliOptions,discoverPrepared,selectPrepared,adaptFunctional,sourceLinkedResult,assertSourceLinkedResult,viewEvidence}=require('./editor-perf.cjs');
const {view,assertViewEvidence}=require('./view.cjs');
// Small synthetic ASTs test adapter decisions, not compiler or verifier execution.
function indexed({parameter=true,storage=false,call=true,initializer,receiver}={}){
  const text='contract C { uint stored'+(initializer===undefined?'':' = '+initializer)+'; function f(uint x) public { } function g() public { '+(receiver?receiver+'.':'')+'f(0); } }';
  let id=1;
  const node=(nodeType,start,length,extra={})=>({nodeType,id:id++,src:start+':'+length+':0',...extra});
  const variable=node('VariableDeclaration',text.indexOf('uint stored'),text.indexOf(';')-text.indexOf('uint stored'),{name:'stored',nameLocation:text.indexOf('stored')+':6:0',stateVariable:true,typeDescriptions:{typeString:'uint256'},...(initializer===undefined?{}:{value:node('Literal',text.indexOf(' = ')+3,initializer.length,{kind:'number',value:initializer})})});
  const param=node('VariableDeclaration',text.indexOf('uint x'),6,{name:'x',nameLocation:text.indexOf('x)')+':1:0',typeDescriptions:{typeString:'uint256'}});
  const fn=node('FunctionDefinition',text.indexOf('function f'),text.indexOf(' function g')-text.indexOf('function f'),{name:'f',nameLocation:text.indexOf('f(')+':1:0',parameters:node('ParameterList',text.indexOf('(uint'),8,{parameters:parameter?[param]:[]}),body:node('Block',text.indexOf('{ }'),3)});
  const nameAt=text.lastIndexOf('f(0)'),callStart=nameAt-(receiver?receiver.length+1:0);
  const expression=receiver?node('MemberAccess',callStart,receiver.length+2,{memberName:'f',memberLocation:nameAt+':1:0',referencedDeclaration:fn.id,expression:node('Identifier',callStart,receiver.length,{name:receiver,referencedDeclaration:-1})}):node('Identifier',nameAt,1,{name:'f',referencedDeclaration:fn.id});
  const caller=node('FunctionDefinition',text.indexOf('function g'),text.lastIndexOf('}')-text.indexOf('function g')-1,{name:'g',parameters:{parameters:[]},body:node('Block',text.lastIndexOf('{'),9+(receiver?receiver.length+1:0),{statements:call?[node('FunctionCall',callStart,nameAt+4-callStart,{expression,arguments:[node('Literal',text.lastIndexOf('f(0)')+2,1,{kind:'number',value:'0'})]})]:[]})});
  const owner=node('ContractDefinition',0,text.length,{name:'C',nameLocation:'9:1:0',nodes:[...(storage?[variable]:[]),fn,caller]});
  if(receiver==='C')expression.expression.referencedDeclaration=owner.id;
  const ast=node('SourceUnit',0,text.length,{nodes:[owner]});
  return {text,index:language.index(text,ast),fn,param,variable};
}
// A runnable copy of the corpus in which one owed input, without a published
// workload, has lost its fixture: it stays an input, so every mode must refuse.
const repository=path.resolve(__dirname,'../../..');
function missingFixtureTree(t){
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'editor-missing-fixture-'));t.after(()=>fs.rmSync(root,{recursive:true,force:true}));
  for(const p of ['Solidity/Examples/Benchmark','tests/migration/solkey','tests/migration/solkey.pin.json','vscode/test/perf','vscode/test/editor-workloads']){fs.mkdirSync(path.dirname(path.join(root,p)),{recursive:true});fs.cpSync(path.join(repository,p),path.join(root,p),{recursive:true});}
  for(const p of ['scripts','vscode/src','vscode/package.json'])fs.symlinkSync(path.join(repository,p),path.join(root,p));
  const perf=path.join(root,'vscode/test/perf'),read=file=>JSON.parse(fs.readFileSync(path.join(perf,file),'utf8'));
  const published=new Set(read('workload-manifest.json').fragments.flatMap(f=>read(f.path).workloads.map(row=>row.input)));
  for(const fragment of read('corpus-current.json').fragments){
    const rows=read(fragment),entry=rows.find(e=>e.kind==='reconstructed'&&!e.constructCorrespondence&&!published.has(e.input));
    if(!entry)continue;
    fs.unlinkSync(path.join(perf,entry.fixture));Object.assign(entry,{kind:'unresolved',fixture:null,fixtureSha256:null,openQuestion:'TEST-MISSING-FIXTURE'});
    fs.writeFileSync(path.join(perf,fragment),JSON.stringify(rows));return {root,perf,input:entry.input};
  }
  assert.fail('No reconstructed input without a workload');
}
test('CLI refuses a missing input argument',()=>{
  assert.throws(()=>cliOptions(['--prepared','--input']),/needs an original input path/);
  assert.throws(()=>cliOptions(['--input','--prepared']),/needs an original input path/);
});
test('prepared discovery retains authenticated full mapping and missing fixtures',t=>{
  const d=discoverPrepared();assert.equal(d.entries.length,152);
  assert.deepEqual(d.entries.map(e=>e.input),d.manifest.inputs.map(e=>e.input));
  for(const entry of d.entries){assert.equal(entry.file,entry.provenance.fixture===null?null:path.join(__dirname,entry.provenance.fixture));}
  // Every owed input has its fixture; one that loses it refuses the whole run.
  assert.deepEqual(selectPrepared(d),d.entries);assert.ok(d.entries.every(e=>e.file));
  const lost=missingFixtureTree(t),broken=discoverPrepared(lost.root,lost.perf),unmet=[{input:lost.input,reason:'no prepared physical fixture'}];
  assert.equal(broken.entries.length,152);assert.equal(broken.entries.find(e=>e.input===lost.input).file,null);
  for(const only of [undefined,lost.input])assert.throws(()=>selectPrepared(broken,only),e=>{assert.equal(e.code,'UNMET_PREPARED_PREREQUISITES');assert.deepEqual(e.missing,unmet);return true;});
  const physical=d.entries.find(e=>e.file);assert.deepEqual(selectPrepared(d,physical.input),[physical]);
  assert.throws(()=>selectPrepared(d,'invented'),/identify one prepared mapping/);
  assert.equal(d.provenance.inputs,152);assert.equal(d.provenance.originalCoverageComplete,false);
});
test('supported resolved call adapts exact source identity and actual scalar literal',()=>{
  const f=indexed(),a=adaptFunctional(f.index,f.text);
  assert.equal(a.fn,f.fn);assert.equal(a.parent.name,'C');assert.equal(a.signature,'f(uint256)');
  const options={contract:'C',function:a.signature},row=sourceLinkedResult(f.index,f.text,'/C.sol',options);
  assertSourceLinkedResult(row,f.index,f.text,'/C.sol',options);
  assert.deepEqual(row.counterexample.arguments,[{type:'uint',value:'0',modelName:'p0',sourceName:'x',sourceType:'uint256',paramIndex:0}]);
  assert.deepEqual(row.range,f.index.nodeRange(f.fn));
  assert.equal(row.counterexample.certified,false);assert.equal(row.counterexample.outcome,undefined);
  assert.equal(row.counterexample.certificateDeclaration,undefined);
  const origin=f.index.origins.get(f.fn);origin.uri='file:///C.sol';
  assert.throws(()=>sourceLinkedResult(f.index,f.text,'/Other.sol',options),/path must match parsed index/);
  assert.throws(()=>sourceLinkedResult(f.index,f.text+'changed','/C.sol',options),/match parsed index/);
  assert.match(row.counterexample.lines[0],/INJECTED.*not a verifier result/);
});
test('call adaptation locates opening parentheses after whitespace and comments',()=>{
  const f=indexed(),start=f.text.lastIndexOf('f(0)'),text=f.text.slice(0,start+1)+' /* (ignored) */ '+f.text.slice(start+1);
  // Move only the call/containing source extents for this synthetic AST case.
  const ast=f.index.parents.get(f.index.parents.get(f.fn)),delta=text.length-f.text.length;
  for(const node of f.index.nodes){if(['SourceUnit','ContractDefinition','FunctionDefinition','Block','FunctionCall'].includes(node.nodeType)){const [a,b,c]=node.src.split(':').map(Number);if(a+b>start)node.src=[a,b+delta,c].join(':');}}
  const index=language.index(text,ast),adapted=adaptFunctional(index,text);
  assert.equal(language.offset(text,adapted.signaturePoint),text.lastIndexOf('(0)')+1);
});
test('missing positive call and eligible source state are explicit prerequisites',()=>{
  for(const options of [{call:false},{parameter:false}]){
    const f=indexed(options);assert.throws(()=>adaptFunctional(f.index,f.text),e=>e.code==='UNMET_FUNCTIONAL_PREREQUISITES'&&/Unmet positive-call prerequisites/.test(e.message));
  }
  const f=indexed({parameter:false,storage:true});assert.equal(adaptFunctional(f.index,f.text).fn,f.fn);
  const row=sourceLinkedResult(f.index,f.text,'/C.sol',{contract:'C',function:'f()'});assert.equal(row.counterexample.initialStorage,'stored = 0');
  f.variable.constant=true;assert.throws(()=>adaptFunctional(f.index,f.text),/no eligible/);
});
test('invalid evidence, hashes, identities, ranges and unsupported state are rejected',()=>{
  const f=indexed(),options={contract:'C',function:'f(uint256)'},row=sourceLinkedResult(f.index,f.text,'/C.sol',options);
  for(const mutate of [r=>r.sourceHash='0'.repeat(64),r=>r.source='/Other.sol',r=>r.contract='Other',r=>r.signature='f(bool)',r=>r.range.end.character++,r=>r.counterexample.arguments[0].sourceName='invented',r=>r.counterexample.arguments[0].value='-1',r=>r.counterexample.initialStorage='invented = 9']){
    const invalid=structuredClone(row);mutate(invalid);assert.throws(()=>assertSourceLinkedResult(invalid,f.index,f.text,'/C.sol',options));
  }
  assert.throws(()=>sourceLinkedResult(f.index,f.text,'/C.sol',{contract:'Other',function:'f(uint256)'}),/exact source function/);
});
test('actual counterexample view populates tree and decorations then invalidates',async()=>{
  const f=indexed(),options={contract:'C',function:'f(uint256)'},row=sourceLinkedResult(f.index,f.text,'/C.sol',options),uri='file:///C.sol';
  const rpc={request:async method=>{assert.equal(method,'textDocument/documentSymbol');return [{name:'C',range:f.index.nodeRange(f.index.parents.get(f.fn)),children:[{name:'f',range:row.range}]}];}};
  const v=view(rpc,uri,f.text,row.range.start),report={uri,version:1,sourceHash:row.sourceHash,report:{results:[row]}};
  try{
    v.receive(report);const shown=await v.show();assert.equal(shown.tree[0].children[0].label,'x');
    assert.match(shown.decorations[0].renderOptions.after.contentText,/x = 0/);
    v.update(f.text+'\n',2);await v.show({populated:false});
    v.receive(report);await v.show({populated:false});
    const invalid=structuredClone(report);invalid.version=2;invalid.sourceHash=require('./corpus.cjs').sha256(f.text+'\n');invalid.report.results[0].counterexample.arguments[0].value='-1';
    v.receive(invalid);assert.match(v.snapshot().errors.join(' '),/invalid certified/);await v.show({populated:false});
  }finally{v.dispose();}
});

test('state values come from actual literals and reject constructor, inheritance and dynamic initialization',()=>{
  const initialized=indexed({parameter:false,storage:true,initializer:'7'});
  const initialRow=sourceLinkedResult(initialized.index,initialized.text,'/C.sol',{contract:'C',function:'f()'});
  assert.equal(initialRow.counterexample.initialStorage,'stored = 7');
  const f=indexed({storage:true}),call=f.index.nodes.find(n=>n.nodeType==='FunctionCall');
  const original=f.text,changed=original.replace('f(0)','f(7)');call.arguments[0].value='7';
  const ast=f.index.parents.get(f.index.parents.get(f.fn)),index=language.index(changed,ast);
  const row=sourceLinkedResult(index,changed,'/C.sol',{contract:'C',function:'f(uint256)'});
  assert.equal(row.counterexample.arguments[0].value,'7');
  // A nonliteral argument supplies no invented parameter value.
  call.arguments[0].nodeType='Identifier';delete call.arguments[0].value;
  for(const kind of ['inheritance','constructor','dynamic initializer']){
    const g=indexed({parameter:false,storage:true}),o=g.index.parents.get(g.fn);
    if(kind==='inheritance')o.baseContracts=[{}];
    else if(kind==='constructor')o.nodes.push({nodeType:'FunctionDefinition',kind:'constructor'});
    else g.variable.value={nodeType:'FunctionCall'};
    assert.throws(()=>adaptFunctional(g.index,g.text),/no eligible/);
  }
  const dynamicIndex=language.index(changed,ast),dynamic=sourceLinkedResult(dynamicIndex,changed,'/C.sol',{contract:'C',function:'f(uint256)'});
  assert.deepEqual(dynamic.counterexample.arguments,[]);assert.equal(dynamic.counterexample.initialStorage,'stored = 0');
  // Narrow integer parameter bounds are enforced rather than truncated.
  f.param.typeDescriptions.typeString='uint8';call.arguments[0].nodeType='Literal';call.arguments[0].kind='number';call.arguments[0].value='256';
  const narrow=sourceLinkedResult(language.index(changed,ast),changed,'/C.sol',{contract:'C',function:'f(uint8)'});
  assert.deepEqual(narrow.counterexample.arguments,[]);
});

test('member call queries select the function name rather than its receiver',()=>{
  for(const receiver of ['this','C']){
    const f=indexed({receiver}),a=adaptFunctional(f.index,f.text);
    const call=f.index.nodes.find(n=>n.nodeType==='FunctionCall');
    assert.deepEqual(a.point,f.index.nameRange(call.expression).start);
    assert.equal(f.index.target(a.point),f.fn);
    assert.equal(language.offset(f.text,a.signaturePoint),f.text.lastIndexOf('f(0)')+2);
  }
});

test('literal arguments remain usable while unsupported storage is visibly unavailable',async()=>{
  for(const reason of ['constructor','dynamic initializer']){
    const f=indexed({storage:true}),owner=f.index.parents.get(f.fn);
    if(reason==='constructor')owner.nodes.push({nodeType:'FunctionDefinition',kind:'constructor'});
    else f.variable.value={nodeType:'FunctionCall'};
    const a=adaptFunctional(f.index,f.text),options={contract:'C',function:a.signature};
    const row=sourceLinkedResult(f.index,f.text,'/C.sol',options);
    assert.equal(row.counterexample.arguments[0].value,'0');
    assert.match(row.counterexample.initialStorage,/^Unavailable:/);
    assert.equal(row.counterexample.storageAnnotationCount,undefined,'Eligibility metadata is internal, not a wire schema change');
    const rpc={request:async method=>{assert.equal(method,'textDocument/documentSymbol');return f.index.symbols;}};
    const v=view(rpc,'file:///C.sol',f.text,row.range.start);
    try{
      v.receive({uri:'file:///C.sol',version:1,sourceHash:row.sourceHash,report:{results:[row]}});
      const shown=await v.show(),storage=shown.tree.find(n=>n.label==='Initial storage');
      assert.match(storage.value,/^Unavailable:/);assert.deepEqual(storage.children,[]);
      assert.ok(shown.decorations.every(d=>/x = 0/.test(d.renderOptions.after.contentText)),'Only the source-backed argument is decorated');
      assert.ok(shown.decorations.every(d=>!d.renderOptions.after.contentText.includes('stored')));
    }finally{v.dispose();}
  }
});


test('result helper refuses storage evidence without a positive source call',()=>{
  const f=indexed({parameter:false,storage:true,call:false});
  assert.throws(()=>sourceLinkedResult(f.index,f.text,'/C.sol',{contract:'C',function:'f()'}),/resolved positive call/);
});

test('view evidence checks exact tree values and declaration line decorations',async()=>{
  const f=indexed({storage:true}),options={contract:'C',function:'f(uint256)'};
  const row=sourceLinkedResult(f.index,f.text,'/C.sol',options),uri='file:///C.sol';
  const expected=viewEvidence(f.index,f.fn,row);
  const v=view({request:async()=>f.index.symbols},uri,f.text,row.range.start);
  try{
    v.receive({uri,version:1,sourceHash:row.sourceHash,report:{results:[row]}});
    const shown=await v.show();assertViewEvidence(shown,expected,f.text);
    for(const mutate of [s=>s.tree[0].children[0].value='9',s=>s.tree[4].children[0].value='9',
      s=>s.decorations[0].range.end.character++,s=>s.decorations[0].renderOptions.after.contentText='invented = 0',
      s=>s.decorations.pop()]){
      const invalid=structuredClone(shown);mutate(invalid);
      assert.throws(()=>assertViewEvidence(invalid,expected,f.text));
    }
    v.invalidate();await v.show({populated:false});
  }finally{v.dispose();}
});


test('unsupported forwarding prerequisites retain source hash and exact call identity',()=>{
  const f=indexed({storage:false}),call=f.index.nodes.find(n=>n.nodeType==='FunctionCall');
  call.arguments[0].nodeType='Identifier';delete call.arguments[0].value;
  assert.throws(()=>adaptFunctional(f.index,f.text),error=>{
    assert.equal(error.code,'UNMET_FUNCTIONAL_PREREQUISITES');assert.equal(error.missing.length,1);
    const missing=error.missing[0];
    assert.equal(missing.sourceHash,require('./corpus.cjs').sha256(f.text));
    assert.equal(missing.contract,'C');assert.equal(missing.signature,'f(uint256)');
    assert.deepEqual(missing.functionRange,f.index.nodeRange(f.fn));
    assert.deepEqual(missing.callRange,f.index.nodeRange(call));
    assert.ok(missing.prerequisites.includes('parameter 0 needs an in-range scalar literal at this call; found Identifier'));
    assert.ok(missing.prerequisites.includes('no eligible scalar storage declaration'));
    return true;
  });
  for(const kind of ['constructor','inheritance','dynamic initializer']){
    const g=indexed({parameter:false,storage:true}),owner=g.index.parents.get(g.fn);
    if(kind==='constructor')owner.nodes.push({nodeType:'FunctionDefinition',kind:'constructor'});
    else if(kind==='inheritance')owner.baseContracts=[{}];
    else g.variable.value={nodeType:'FunctionCall'};
    assert.throws(()=>adaptFunctional(g.index,g.text),error=>{
      assert.equal(error.code,'UNMET_FUNCTIONAL_PREREQUISITES');
      assert.ok(error.missing[0].prerequisites.some(reason=>reason.includes(kind==='inheritance'?'inherited':kind==='dynamic initializer'?'initializer':'constructor')));
      return true;
    });
  }
});


test('CLI emits complete machine-readable prerequisite records and fails closed',t=>{
  const {spawnSync}=require('node:child_process');
  const lost=missingFixtureTree(t);
  const result=spawnSync(process.execPath,[path.join(lost.perf,'editor-perf.cjs'),'--prepared'],{encoding:'utf8',maxBuffer:4*1024*1024});
  assert.equal(result.error,undefined);assert.equal(result.status,1);
  const record=JSON.parse(result.stderr.split('\n').find(line=>line.startsWith('{"kind":"unmet-prerequisites"')));
  assert.equal(record.code,'UNMET_PREPARED_PREREQUISITES');
  assert.match(record.message,/Unmet prepared-fixture prerequisites/);
  assert.deepEqual(record.missing,[{input:lost.input,reason:'no prepared physical fixture'}]);
});

test('workload mode is explicit, separate from prepared and refuses absent family selections',t=>{
  assert.deepEqual(cliOptions(['--workloads','--input','original']),{prepared:false,workloads:true,only:'original'});
  assert.throws(()=>cliOptions(['--prepared','--workloads']),/separate modes/);
  const {spawnSync}=require('node:child_process');
  const {discoverWorkloads}=require('./workloads.cjs'),lost=missingFixtureTree(t);
  // The published tree, then the copy in which an owed input also lacks its fixture.
  for(const {root,perf,input} of [{root:repository,perf:__dirname},lost]){
    const discovery=discoverWorkloads(root,perf),present=new Set(discovery.rows.map(r=>r.input));
    const expected=discovery.baseline.inputs.filter(e=>!present.has(e.input)).map(e=>({input:e.input,reason:'no preparatory workload'}));
    assert.deepEqual(discovery.baseline.inputs.filter(e=>e.fixture===null).map(e=>e.input),input?[input]:[]);
    if(input)assert.ok(expected.some(m=>m.input===input),'null baselines remain unmet before measurements');
    const result=spawnSync(process.execPath,[path.join(perf,'editor-perf.cjs'),'--workloads'],{encoding:'utf8',maxBuffer:4*1024*1024});
    assert.equal(result.status,1);
    const records=result.stderr.split('\n').filter(s=>s.startsWith('{')).map(s=>JSON.parse(s));
    assert.equal(records.find(r=>r.kind==='prepared-discovery').mapping.length,152);
    const missing=records.find(r=>r.kind==='unmet-prerequisites');assert.equal(missing.code,'UNMET_WORKLOAD_PREREQUISITES');assert.deepEqual(missing.missing,expected);
  }
});
test('coverage owes every corpus module except the checked exclusion',t=>{
  const lost=missingFixtureTree(t),helper='Solidity/Examples/Benchmark/Algorithms/LeafKit.lean',owed=owedOriginals(lost.root,lost.perf);
  const all=sources(path.join(lost.root,'Solidity/Examples/Benchmark'),'.lean').map(file=>path.relative(lost.root,file).split(path.sep).join('/'));
  // Modules on no list are admitted only without a contract of their own, and owe nothing.
  const listed=new Set(discoverPrepared(lost.root,lost.perf).entries.map(e=>e.input));assert.equal(listed.size,152);
  assert.deepEqual(owed,all.filter(input=>listed.has(input)));assert.ok(all.includes(helper)&&!owed.includes(helper));
  // A lost fixture stays owed and is reported as unmeasured.
  assert.deepEqual(originalCoverage(owed,owed.filter(input=>input!==lost.input),{equivalenceComplete:true}).unmeasured,[lost.input]);
  // The rule is checked here too: a proof edit of the helper changes nothing, but it
  // may not gain Solidity, and no unlisted module may bring a contract.
  fs.appendFileSync(path.join(lost.root,helper),'\n-- changed\n');assert.deepEqual(owedOriginals(lost.root,lost.perf),owed);
  const extra=path.join(lost.root,'Solidity/Examples/Benchmark/Extra.lean');fs.writeFileSync(extra,'def E : Contract := contract!{ uint x; }\n');
  assert.throws(()=>owedOriginals(lost.root,lost.perf),/Unlisted module defines a contract/);fs.unlinkSync(extra);
  fs.appendFileSync(path.join(lost.root,helper),'\ndef E : Contract := contract!{ uint x; }\n');assert.throws(()=>owedOriginals(lost.root,lost.perf),/Excluded module contains Solidity text/);
});
test('workload view checks actual declaration values and retains unsupported address UI refusal',async()=>{
  const f=indexed(),options={contract:'C',function:'f(uint256)'},row=sourceLinkedResult(f.index,f.text,'/C.sol',options);
  const ui=view({request:async()=>[{name:'C',range:f.index.nodeRange(f.index.parents.get(f.fn)),children:[{name:'f',range:row.range}]}]},'file:///C.sol',f.text,f.index.nodeRange(f.fn).start);
  ui.receive({uri:'file:///C.sol',version:1,sourceHash:row.sourceHash,report:{results:[row]}});
  try{
    const shown=await ui.show(),expected=viewEvidence(f.index,f.fn,row),binding={arguments:row.counterexample.arguments};
    const {assertWorkloadViewEvidence}=require('./view.cjs');assertWorkloadViewEvidence(shown,expected,f.text,binding);
    const bad=structuredClone(binding);bad.arguments[0].sourceName='different';assert.throws(()=>assertWorkloadViewEvidence(shown,expected,f.text,bad),/declaration binding/);
    bad.arguments[0].sourceType='address';assert.throws(()=>assertWorkloadViewEvidence(shown,expected,f.text,bad),/unsupported address UI/);
  }finally{ui.dispose();}
});
