'use strict';
const {test}=require('node:test'),assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {pathToFileURL}=require('node:url');
const {sha256,loadManifest}=require('./corpus.cjs');
const {discoverWorkloads,selectWorkloads,bindWorkload}=require('./workloads.cjs');
const language=require('../../src/language-services.cjs');
const repository=path.resolve(__dirname,'../../..');
const input='Solidity/Examples/Benchmark/SimpleStorage.lean';
function fixture(t){
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'editor-workloads-'));t.after(()=>fs.rmSync(root,{recursive:true,force:true}));
  for(const p of ['Solidity/Examples/Benchmark','tests/migration/solkey','tests/migration/solkey.pin.json','vscode/test/perf']){fs.mkdirSync(path.dirname(path.join(root,p)),{recursive:true});fs.cpSync(path.join(repository,p),path.join(root,p),{recursive:true});}
  const perf=path.join(root,'vscode/test/perf'),source=path.join(root,'vscode/test/editor-workloads/Test/Caller.sol');fs.mkdirSync(path.dirname(source),{recursive:true});
  const text='// 😀 Unicode span control\npragma solidity ^0.8.34; import "../../perf/fixtures/SimpleStorage.sol"; contract Caller { SimpleStorage target; function scenario(uint x) public { target.set(x); } function run() public { scenario(7); } }';fs.writeFileSync(source,text);
  return {root,perf,source,text};
}
async function record(f,{originalInput=input,originalName='set',originalContract='SimpleStorage'}={}){
  const {compileFixture}=await import('../../../scripts/solc-ast.mjs');
  const compiled=compileFixture({args:['--source',f.source,'--out',path.join(f.root,'compiler.json'),'--no-wrapper','--project-root',f.root],analysisOnly:true,quiet:true});
  const index=language.index(f.text,compiled.rawAst,{asts:compiled.rawAsts,files:compiled.project.files,uri:pathToFileURL(f.source).href});
  const ref=n=>{const o=index.origins.get(n),rel=path.relative(f.root,require('node:url').fileURLToPath(o.uri)).split(path.sep).join('/');return {source:rel.startsWith('vscode/test/perf/')?{root:'baseline',path:rel.slice('vscode/test/perf/'.length)}:{root:'workload',path:rel.slice('vscode/test/editor-workloads/'.length)},sha256:sha256(o.text),id:n.id,src:n.src,nameSrc:n.nodeType==='FunctionCall'?(n.expression.memberLocation??n.expression.nameLocation??n.expression.src):(n.nameLocation??null),range:index.nodeRange(n),nameRange:index.nameRange(n.nodeType==='FunctionCall'?n.expression:n)};};
  const fn=index.nodes.find(n=>n.nodeType==='FunctionDefinition'&&n.name==='scenario'),original=index.allNodes.find(n=>n.nodeType==='FunctionDefinition'&&n.name===originalName);
  const call=index.nodes.find(n=>n.nodeType==='FunctionCall'&&n.expression?.referencedDeclaration===fn.id),operation=index.nodes.find(n=>n.nodeType==='FunctionCall'&&n.expression?.referencedDeclaration===original.id);
  const base=loadManifest(f.perf).inputs.find(e=>e.input===originalInput);
  const row={input:originalInput,baseline:Object.fromEntries(['inputRevision','inputSha256','fixture','fixtureSha256'].map(k=>[k,base[k]])),workload:{source:{root:'workload',path:'Test/Caller.sol'},sha256:sha256(f.text)},sources:[{source:{root:'workload',path:'Test/Caller.sol'},sha256:sha256(f.text),role:'caller'},{source:{root:'baseline',path:base.fixture},sha256:base.fixtureSha256,role:'unchanged-baseline'}],scenario:{contract:'Caller',signature:'scenario('+fn.parameters.parameters.map(p=>p.typeDescriptions.typeString).join(',')+')',definition:ref(fn),call:ref(call)},originalCalleeRefs:[{contract:originalContract,signature:originalName+'('+original.parameters.parameters.map(p=>p.typeDescriptions.typeString).join(',')+')',call:ref(operation),definition:ref(original),scenarioParameter:ref(fn.parameters.parameters[0]),argumentIndex:0}]};
  return {row,index,fn,call,operation,original,compiled};
}
function publish(f,rows){const fragment={schemaVersion:1,family:'Test',workloads:rows},bytes=JSON.stringify(fragment);fs.mkdirSync(path.join(f.perf,'workload-corpus'),{recursive:true});fs.writeFileSync(path.join(f.perf,'workload-corpus/Test.json'),bytes);fs.writeFileSync(path.join(f.perf,'workload-manifest.json'),JSON.stringify({schemaVersion:1,corpusRevision:loadManifest(f.perf).corpusRevision,fragments:[{family:'Test',path:'workload-corpus/Test.json',sha256:sha256(bytes)}]}));}
function selection(f,row){publish(f,[row]);return selectWorkloads(discoverWorkloads(f.root,f.perf),row.input)[0];}
test('published catalog retains all 152 identities as registered family workloads arrive',()=>{
  const d=discoverWorkloads();assert.equal(d.baseline.inputs.length,152);assert.deepEqual(d.baseline,loadManifest(__dirname));
  const present=new Set(d.rows.map(r=>r.input)),missing=d.baseline.inputs.filter(e=>!present.has(e.input)).map(e=>({input:e.input,reason:'no preparatory workload'}));
  if(missing.length)assert.throws(()=>selectWorkloads(d),e=>{assert.equal(e.code,'UNMET_WORKLOAD_PREREQUISITES');assert.deepEqual(e.missing,missing);return true;});
  else assert.deepEqual(selectWorkloads(d).map(s=>s.input),d.baseline.inputs.map(e=>e.input));
  assert.throws(()=>selectWorkloads(d,'unknown'),/unknown original/);assert.throws(()=>selectWorkloads({...d}),/authenticated discovery/);
});
test('isolated empty catalog refuses every original without constraining the published catalog',t=>{
  const f=fixture(t);fs.unlinkSync(f.source);publish(f,[]);
  const d=discoverWorkloads(f.root,f.perf);assert.equal(d.rows.length,0);
  assert.throws(()=>selectWorkloads(d),e=>{assert.equal(e.code,'UNMET_WORKLOAD_PREREQUISITES');assert.deepEqual(e.missing,d.baseline.inputs.map(e=>({input:e.input,reason:'no preparatory workload'})));assert.equal(e.missing.length,152);return true;});
});
test('catalog versions, fragment authentication and duplicate families fail closed',t=>{
  const f=fixture(t);fs.unlinkSync(f.source);publish(f,[]);
  const catalogFile=path.join(f.perf,'workload-manifest.json');
  const fragmentFile=path.join(f.perf,'workload-corpus/Test.json');
  const catalog=JSON.parse(fs.readFileSync(catalogFile)),fragment=JSON.parse(fs.readFileSync(fragmentFile));
  for(const [mutate,reason] of [
    [c=>c.schemaVersion=2,/unknown catalog version/],
    [c=>c.unreviewed=true,/catalog fields/],
    [c=>c.fragments.push({...c.fragments[0]}),/duplicate family/],
    [c=>c.fragments[0].sha256='0'.repeat(64),/fragment hash/],
    [c=>c.fragments[0].path='../Test.json',/canonical fragment path/],
  ]){
    const changed=structuredClone(catalog);mutate(changed);
    fs.writeFileSync(catalogFile,JSON.stringify(changed));
    assert.throws(()=>discoverWorkloads(f.root,f.perf),reason);
  }
  for(const [mutate,reason] of [
    [c=>c.schemaVersion=2,/unknown fragment version/],
    [c=>c.unreviewed=true,/fragment fields/],
    [c=>c.family='Other',/Other/],
  ]){
    const changed=structuredClone(fragment);mutate(changed);const bytes=JSON.stringify(changed);
    fs.writeFileSync(fragmentFile,bytes);
    const authenticated=structuredClone(catalog);authenticated.fragments[0].sha256=sha256(bytes);
    fs.writeFileSync(catalogFile,JSON.stringify(authenticated));
    assert.throws(()=>discoverWorkloads(f.root,f.perf),reason);
  }
  publish(f,[]);assert.equal(discoverWorkloads(f.root,f.perf).rows.length,0);
});
test('actual pinned compiler authenticates imported operation, scalar literal and immutable selection',async t=>{
  const f=fixture(t),r=await record(f),s=selection(f,r.row),bound=bindWorkload(s,r.index);
  assert.equal(bound.fn,r.fn);assert.equal(bound.call,r.call);assert.equal(bound.arguments[0].value,'7');assert.equal(bound.arguments[0].sourceName,'x');assert.equal(s.mode,'preparatory-workload');
  assert.ok(Object.isFrozen(s.scenarioTarget));const discovery=discoverWorkloads(f.root,f.perf);assert.equal(discovery.baseline.inputs.length,152);
  assert.throws(()=>selectWorkloads(discovery),e=>e.code==='UNMET_WORKLOAD_PREREQUISITES'&&e.missing.length===151&&e.missing.every(m=>m.input!==input));
  assert.throws(()=>bindWorkload({...s},r.index),/authenticated selection/);
  t.diagnostic('Actual compiler '+r.compiled.compiler.version+'; source/AST authentication only, no verifier or EVM execution');
});
test('catalog refuses duplicate/unknown records, altered baseline identity, paths, hashes and undeclared sources',async t=>{
  const f=fixture(t),{row}=await record(f);
  publish(f,[row,row]);assert.throws(()=>discoverWorkloads(f.root,f.perf),/duplicate workload/);
  const duplicateMain=structuredClone(row);duplicateMain.input='Solidity/Examples/Benchmark/Counter.lean';publish(f,[row,duplicateMain]);assert.throws(()=>discoverWorkloads(f.root,f.perf),/duplicate workload main/);
  const mutations=[r=>r.input='unknown',r=>r.baseline.inputSha256='0'.repeat(64),r=>r.originalEquivalence=true,r=>r.workload.source.path='../escape.sol',r=>r.workload.source.root='unknown',r=>r.sources[0].sha256='0'.repeat(64),r=>r.sources.pop(),r=>r.sources.push(r.sources[0]),r=>r.sources[0].source.path='/tmp/escape.sol',r=>r.scenario.definition.source=r.sources[1].source];
  for(const mutate of mutations){const bad=structuredClone(row);mutate(bad);publish(f,[bad]);assert.throws(()=>discoverWorkloads(f.root,f.perf));}
  publish(f,[row]);const extra=path.join(path.dirname(f.source),'Extra.sol');fs.writeFileSync(extra,'contract Extra {}');assert.throws(()=>discoverWorkloads(f.root,f.perf),/undeclared workload/);fs.unlinkSync(extra);
  fs.renameSync(f.source,f.source+'.saved');fs.symlinkSync(f.source+'.saved',f.source);assert.throws(()=>discoverWorkloads(f.root,f.perf),/symlink/);fs.unlinkSync(f.source);fs.renameSync(f.source+'.saved',f.source);
  const before=fs.readFileSync(path.join(f.perf,'fixtures/SimpleStorage.sol'));fs.appendFileSync(path.join(f.perf,'fixtures/SimpleStorage.sol'),'\n');assert.throws(()=>discoverWorkloads(f.root,f.perf));fs.writeFileSync(path.join(f.perf,'fixtures/SimpleStorage.sol'),before);
});
test('compiler identities, overloads, UTF-8/UTF-16 spans, URI, dataflow and missing bodies fail closed',async t=>{
  const f=fixture(t),r=await record(f);
  for(const mutate of [x=>x.scenario.definition.id++,x=>x.scenario.definition.src='0:1:0',x=>x.scenario.definition.range.start.character++,x=>x.scenario.definition.nameSrc='0:1:0',x=>x.scenario.call.nameRange.start.character++,x=>x.originalCalleeRefs[0].call.nameSrc='0:1:0',x=>x.scenario.signature='scenario(bool)',x=>x.originalCalleeRefs[0].signature='set(bool)',x=>x.originalCalleeRefs[0].contract='Other',x=>x.originalCalleeRefs[0].argumentIndex=1,x=>x.originalCalleeRefs[0].scenarioParameter=x.scenario.definition,x=>x.scenario.call.sha256='0'.repeat(64)]){
    const bad=structuredClone(r.row);mutate(bad);assert.throws(()=>bindWorkload(selection(f,bad),r.index));
  }
  const s=selection(f,r.row),origin=r.index.origins.get(r.fn),old=origin.uri;origin.uri='file:///substitution.sol';assert.throws(()=>bindWorkload(s,r.index),/closure substitution|URI/);origin.uri=old;
  const body=r.fn.body;r.fn.body=null;assert.throws(()=>bindWorkload(s,r.index),/callable body/);r.fn.body=body;
  const argument=r.operation.arguments[0],id=argument.referencedDeclaration;argument.referencedDeclaration=-1;assert.throws(()=>bindWorkload(s,r.index),/dataflow|unbound operation argument/);argument.referencedDeclaration=id;
  const targetBody=r.original.body;r.original.body={statements:[]};assert.throws(()=>bindWorkload(s,r.index),/callable body/);r.original.body=targetBody;
  for(const field of ['initialBalance','initialLedger','monetaryOperand']){const bad=structuredClone(r.row);bad[field]='7';assert.throws(()=>selection(f,bad),/fields/);}
});

test('compiler-index fault injection refuses ignored and guard-only original operand links',async t=>{
  const f=fixture(t),r=await record(f),s=selection(f,r.row);
  const assignment=r.original.body.statements[0].expression,operand=assignment.rightHandSide;
  const fixtureFile=path.join(f.perf,r.row.baseline.fixture),before=fs.readFileSync(fixtureFile);
  bindWorkload(s,r.index);
  // Synthetic index corruption exercises refusal branches, not compilation of
  // alternate baseline sources or evidence of any original operation executing.
  const declaration=operand.referencedDeclaration;
  try{operand.referencedDeclaration=-1;assert.throws(()=>bindWorkload(s,r.index),/ignored or guard-only original argument/);}
  finally{operand.referencedDeclaration=declaration;}
  const nodeType=assignment.nodeType;
  try{assignment.nodeType='IfStatement';assert.throws(()=>bindWorkload(s,r.index),/ignored or guard-only original argument/);}
  finally{assignment.nodeType=nodeType;}
  bindWorkload(s,r.index);
  assert.deepEqual(fs.readFileSync(fixtureFile),before);
  assert.equal(sha256(before),r.row.baseline.fixtureSha256);
});
test('real compiler scenarios refuse reassignment, guards, modifiers, padding and transformations',async t=>{
  const f=fixture(t),base=f.text;
  for(const body of ['x = 99; target.set(x);','if (false) target.set(x);','target.set(x + 1);','target.set(99);','target.set(x); scenario(x);','target.set(x++);']){
    f.text=base.replace('target.set(x);',body);fs.writeFileSync(f.source,f.text);const r=await record(f);assert.throws(()=>bindWorkload(selection(f,r.row),r.index));
  }
  for(const prefix of ['return; ','revert(); ']){f.text=base.replace('scenario(7);',prefix+'scenario(7);');fs.writeFileSync(f.source,f.text);const r=await record(f);assert.throws(()=>bindWorkload(selection(f,r.row),r.index),/direct modifier-free caller/);}
  f.text=base.replace('scenario(7);','if (false) scenario(7);');fs.writeFileSync(f.source,f.text);const unreachable=await record(f);assert.throws(()=>bindWorkload(selection(f,unreachable.row),unreachable.index),/direct modifier-free caller/);
  f.text=base.replace('function scenario','modifier never() { if (false) _; } function scenario').replace('scenario(uint x) public','scenario(uint x) public never');fs.writeFileSync(f.source,f.text);const r=await record(f);assert.throws(()=>bindWorkload(selection(f,r.row),r.index),/modifiers unsupported/);
});
test('address zero, one and max160 are bounded but remain refused without truthful UI; dynamic conversions refused',async t=>{
  const f=fixture(t),base=f.text;
  for(const value of ['0','1',String((1n<<160n)-1n),'uint160(block.timestamp)']){
    f.text=base.replace('scenario(uint x)','scenario(address x)').replace('target.set(x)','target.set(uint160(x))').replace('scenario(7)','scenario(address('+value+'))');fs.writeFileSync(f.source,f.text);
    const r=await record(f);assert.throws(()=>bindWorkload(selection(f,r.row),r.index),value.includes('timestamp')?/unsupported address literal/:/visible address label/);
  }
  for(const value of ['-1',String(1n<<160n)]){
    f.text=base.replace('scenario(uint x)','scenario(address x)').replace('target.set(x)','target.set(uint160(x))').replace('scenario(7)','scenario(address('+value+'))');fs.writeFileSync(f.source,f.text);
    await assert.rejects(()=>record(f)); // the actual compiler itself rejects these casts
  }
});
for(const [inherited,eol] of [[false,'\n'],[true,'\n'],[true,'\r\n'],[true,'\r']])test('real LSP and workload view preserve URI/version ownership and edited-snapshot refusal'+(inherited?' through imported inheritance '+JSON.stringify(eol):''),async t=>{
  const f=fixture(t);
  if(inherited){f.text=f.text.replace('contract Caller { SimpleStorage target;','contract Caller is SimpleStorage {').replace('target.set(x)','set(x)');fs.writeFileSync(f.source,f.text);}
  if(eol!=='\n'){f.text=(f.text+'\n').replaceAll('\n',eol);fs.writeFileSync(f.source,f.text);}
  const r=await record(f),s=selection(f,r.row);
  const {PassThrough}=require('node:stream'),{startServer}=require('../../src/lsp-server.cjs'),{RpcPeer}=require('../../src/rpc.cjs');
  const incoming=new PassThrough(),outgoing=new PassThrough(),server=startServer(incoming,outgoing),rpc=new RpcPeer(outgoing,incoming);
  const uri=pathToFileURL(f.source).href,request=(method,params)=>rpc.request(method,params,{timeoutMs:10000});
  const {sourceLinkedResult,viewEvidence}=require('./editor-perf.cjs'),{view,assertWorkloadViewEvidence}=require('./view.cjs');let ui;
  try{
    await request('initialize',{rootUri:pathToFileURL(f.root).href,capabilities:{},initializationOptions:{backendPath:repository,settings:{projectRoot:f.root,automaticVerification:'never',workers:1}}});rpc.notify('initialized',{});
    rpc.notify('textDocument/didOpen',{textDocument:{uri,languageId:'solidity',version:1,text:f.text}});
    await request('textDocument/documentSymbol',{textDocument:{uri,version:1}});
    const doc=server.service.docs.get(uri),bound=bindWorkload(s,doc.index),options={contract:'Caller',function:'scenario(uint256)'};
    server.service.testing.verify=async task=>({results:[sourceLinkedResult(doc.index,task.text,task.source,task.options,s)],errors:[]});
    const point=doc.index.nameRange(bound.call.expression).start;
    const definition=await request('textDocument/definition',{textDocument:{uri,version:1},position:point});assert.equal(definition.uri,uri);assert.deepEqual(definition.range,doc.index.nameRange(bound.fn));
    const report=await request('solidityLean/verify',{textDocument:{uri,version:1},options});assert.equal(report.results.length,1);
    ui=view(rpc,uri,f.text,doc.index.nodeRange(bound.fn).start);
    ui.receive({uri,version:1,sourceHash:sha256(f.text),report});
    if(inherited)assert.equal(server.service.docs.has(pathToFileURL(path.join(f.perf,'fixtures/SimpleStorage.sol')).href),false);
    const shown=await ui.show();assertWorkloadViewEvidence(shown,viewEvidence(doc.index,bound.fn,report.results[0]),f.text,bound);
    if(inherited){
      assert.equal(shown.decorations[0].range.end.character,f.text.split(eol)[1].length,'decoration range excludes the actual line terminator');
      const dependency=path.join(f.perf,'fixtures/SimpleStorage.sol'),dependencyUri=pathToFileURL(dependency).href,original=fs.readFileSync(dependency,'utf8');
      assert.equal(server.service.docs.has(dependencyUri),true,'view opens the actual imported declaration document');
      const originalDefinition=await request('textDocument/definition',{textDocument:{uri,version:1},position:r.index.nameRange(r.operation.expression).start});assert.equal(originalDefinition.uri,dependencyUri);assert.deepEqual(originalDefinition.range,r.index.nameRange(r.original));
      const opened=await ui.openDocument(dependencyUri);assert.equal(opened.uri.toString(),dependencyUri);assert.equal(opened.version,1);assert.equal(opened.getText(),original);
      assert.equal(server.service.docs.get(dependencyUri).text,original);assert.equal(r.index.origins.get(r.original).uri,dependencyUri);
      ui.updateDependency(dependencyUri,original+'\n',2);assert.equal(ui.snapshot().decorations.length,0);await ui.show({populated:false});
      assert.equal((await ui.openDocument(dependencyUri)).version,2,'reopening must not reset an edited buffer');
      await request('textDocument/documentSymbol',{textDocument:{uri,version:1}});assert.throws(()=>bindWorkload(s,doc.index),/snapshot mismatch/);
      assert.equal(fs.readFileSync(dependency,'utf8'),original,'in-memory dependency edit never modifies authenticated baseline');
      ui.updateDependency(dependencyUri,original,3);await request('textDocument/documentSymbol',{textDocument:{uri,version:1}});const rebound=bindWorkload(s,doc.index);
      const restored=await request('solidityLean/verify',{textDocument:{uri,version:1},options});ui.receive({uri,version:1,sourceHash:sha256(f.text),report:restored});
      assertWorkloadViewEvidence(await ui.show(),viewEvidence(doc.index,rebound.fn,restored.results[0]),f.text,rebound);
      ui.closeDependency(dependencyUri);assert.equal(opened.isClosed,true);assert.equal(ui.snapshot().decorations.length,0);await ui.show({populated:false});
      await request('textDocument/documentSymbol',{textDocument:{uri,version:1}});assert.equal(server.service.docs.has(dependencyUri),false);bindWorkload(s,doc.index);
    }
    ui.invalidate();assert.equal(ui.snapshot().decorations.length,0);
    rpc.notify('textDocument/didChange',{textDocument:{uri,version:2},contentChanges:[{text:f.text+'\n'}]});
    await request('textDocument/documentSymbol',{textDocument:{uri,version:2}});assert.throws(()=>bindWorkload(s,doc.index),/snapshot mismatch/);
    rpc.notify('textDocument/didChange',{textDocument:{uri,version:3},contentChanges:[{text:f.text}]});
    await request('textDocument/documentSymbol',{textDocument:{uri,version:3}});bindWorkload(s,doc.index);
    const dependency=path.join(f.perf,'fixtures/SimpleStorage.sol'),dependencyUri=pathToFileURL(dependency).href;
    rpc.notify('textDocument/didOpen',{textDocument:{uri:dependencyUri,version:1,languageId:'solidity',text:fs.readFileSync(dependency,'utf8')+'\n'}});
    await request('textDocument/documentSymbol',{textDocument:{uri,version:3}});
    assert.throws(()=>bindWorkload(s,doc.index),/snapshot mismatch/);
    rpc.notify('textDocument/didClose',{textDocument:{uri:dependencyUri}});
    rpc.notify('textDocument/didClose',{textDocument:{uri}});
  }finally{ui?.dispose();await request('shutdown',{});rpc.close();server.peer.close();incoming.destroy();outgoing.destroy();}
});

// Opt-in measured smoke preserves the real strict budgets and 20 trials. It is
// deliberately separate from correctness tests and is never full DP3 acceptance.
if(process.env.WORKLOAD_RUNNER_SMOKE==='1')test('full preparatory workload runner smoke (all eight features, twenty measurements)',async t=>{
  const f=fixture(t),r=await record(f);publish(f,[r.row]);
  await require('./editor-perf.cjs').run({workloads:true,only:input,repositoryRoot:f.root,backendRoot:repository});
});


test('real WrappedEther withdrawal refuses unknown ledger state despite direct scalar forwarding',async t=>{
  const f=fixture(t);f.text=f.text.replace('fixtures/SimpleStorage.sol','fixtures/Defi/WrappedEther.sol').replace('SimpleStorage target','WrappedEther target').replace('target.set(x)','target.withdraw(x)');fs.writeFileSync(f.source,f.text);
  const r=await record(f,{originalInput:'Solidity/Examples/Benchmark/Defi/WrappedEther.lean',originalName:'withdraw',originalContract:'WrappedEther'}),s=selection(f,r.row);
  const refusal=e=>e.code==='UNMET_FUNCTIONAL_PREREQUISITES'&&e.missing[0].reason==='unknown ledger state'&&/transfer/.test(e.missing[0].detail);
  assert.throws(()=>bindWorkload(s,r.index),refusal);
  // Model-state labels and synthetic zeros must never substitute for refusal.
  assert.throws(()=>require('./editor-perf.cjs').sourceLinkedResult(r.index,f.text,f.source,{contract:'Caller',function:'scenario(uint256)'},s),refusal);
  assert.equal(sha256(fs.readFileSync(path.join(f.perf,'fixtures/Defi/WrappedEther.sol'))),r.row.baseline.fixtureSha256);
});


test('real internal forwarding to inherited Wallet withdrawal retains unknown-ledger refusal',async t=>{
  const f=fixture(t);f.text=f.text.replace('fixtures/SimpleStorage.sol','fixtures/Swc/WalletOk.sol').replace('SimpleStorage target','WalletEditorCalls target').replace('target.set(x)','target.withdrawForEditor(x)');fs.writeFileSync(f.source,f.text);
  const r=await record(f,{originalInput:'Solidity/Examples/Benchmark/Swc/WalletOk.lean',originalName:'withdrawForEditor',originalContract:'WalletEditorCalls'});
  // Existing preparatory helper is a negative case, not an original-operation
  // admission or a newly permitted family source.
  assert.throws(()=>bindWorkload(selection(f,r.row),r.index),e=>e.code==='UNMET_FUNCTIONAL_PREREQUISITES'&&/transfer/.test(e.missing[0].detail));
});
test('compiler-derived effect controls cover modifier arguments, bodies, virtual dispatch and opaque calls',async t=>{
  const f=fixture(t),base=f.text,{assertLedgerIndependent}=require('./workloads.cjs');
  const cases=[
    ['function op(uint x) public payable { stored=x; }',/payable/],
    ['function op(uint x) public { stored=x+address(this).balance; }',/balance/],
    ['modifier gate(uint y) { require(y>0); _; } function op(uint x) public gate(address(this).balance) { stored=x; }',/balance/],
    ['modifier gate() { require(address(this).balance>0); _; } function op(uint x) public gate { stored=x; }',/balance/],
    ['function effect(uint x) internal virtual { stored=x; } function op(uint x) public { effect(x); }',/virtual/],
    ['function effect(uint x) internal { payable(msg.sender).transfer(x); } function op(uint x) public { stored=x; effect(x); }',/transfer/],
    ['function op(uint x) public { stored=x; address(this).call{value:x}(""); }',/call options|monetary/],
    ['function op(uint x) public { stored=x; assembly { pop(call(gas(),caller(),x,0,0,0,0)) } }',/assembly/],
    ['Effect other; function op(uint x) public { stored=x; other.op(x); }',/external call/]
  ];
  for(const [body,reason] of cases){
    f.text=base+' contract Effect { uint stored; '+body+' }';fs.writeFileSync(f.source,f.text);const r=await record(f);
    const target=r.index.nodes.find(n=>n.nodeType==='FunctionDefinition'&&n.name==='op');
    assert.throws(()=>assertLedgerIndependent(r.index,target,'synthetic compiler control'),e=>e.code==='UNMET_FUNCTIONAL_PREREQUISITES'&&reason.test(e.missing[0].detail));
  }
  f.text=base+' contract Effect { uint stored; modifier gate(uint y) { require(y>0); _; } function effect(uint x) internal { stored=x; } function op(uint x) public gate(1) { effect(x); } }';fs.writeFileSync(f.source,f.text);const r=await record(f);
  assertLedgerIndependent(r.index,r.index.nodes.find(n=>n.nodeType==='FunctionDefinition'&&n.name==='op'),'synthetic compiler control');
});


test('scenario and literal caller cannot hide monetary override dispatch or payable state',async t=>{
  const f=fixture(t),base=f.text;
  const sources=[
    base.replace('scenario(uint x) public','scenario(uint x) public virtual')+' contract Derived is Caller { function scenario(uint x) public override { payable(msg.sender).transfer(x); } }',
    base.replace('run() public','run() public virtual')+' contract Derived is Caller { function run() public override { payable(msg.sender).transfer(7); } }',
    base.replace('scenario(uint x) public','scenario(uint x) public payable'),
    base.replace('run() public','run() public payable')
  ];
  for(const text of sources){f.text=text;fs.writeFileSync(f.source,text);const r=await record(f);assert.throws(()=>bindWorkload(selection(f,r.row),r.index),e=>e.code==='UNMET_FUNCTIONAL_PREREQUISITES'&&e.missing[0].reason==='unknown ledger state');}
});


test('unchanged ERC4626 operations and conversion helpers refuse unknown token ledger state',async t=>{
  const f=fixture(t),{sha256:hash}=require('./corpus.cjs');
  const ownerState='unsupported persistent owner state mapping(address => uint256)';
  // The first refused effect of each operation: redeem reaches its token transfer first.
  for(const [name,detail] of [['deposit',ownerState],['redeem','monetary or external account operation transfer'],['_convertToShares',ownerState],['_convertToAssets',ownerState]]){
    f.text='pragma solidity 0.8.34; import "../../perf/fixtures/Defi/ERC4626.sol"; contract Caller is ERC4626 { function scenario(uint x) public { '+name+'(x); } function run() public { scenario(7); } }';fs.writeFileSync(f.source,f.text);
    const r=await record(f,{originalInput:'Solidity/Examples/Benchmark/Defi/ERC4626.lean',originalName:name,originalContract:'ERC4626'}),selected=selection(f,r.row);
    assert.throws(()=>bindWorkload(selected,r.index),e=>e.code==='UNMET_FUNCTIONAL_PREREQUISITES'&&e.missing[0].reason==='unknown ledger state'&&e.missing[0].detail===detail);
    assert.equal(hash(fs.readFileSync(path.join(f.perf,'fixtures/Defi/ERC4626.sol'))),r.row.baseline.fixtureSha256);
  }
});
test('compiler-derived owner-state refusal uses types, inheritance and ambient context rather than ledger names',async t=>{
  const f=fixture(t),base=f.text,{assertLedgerIndependent}=require('./workloads.cjs');
  const cases=[
    'contract Effect { mapping(address=>uint) records; uint stored; function op(uint x) public { stored=x; } }',
    'contract Effect { mapping(uint=>uint) renamed; uint stored; function op(uint x) public { stored=x; } }',
    'contract LedgerParent { mapping(address=>uint) records; } contract Effect is LedgerParent { uint stored; function op(uint x) public { stored=x; } }',
    'contract Effect { uint[] items; uint stored; function op(uint x) public { stored=x; } }',
    'contract Effect { address account; uint stored; function op(uint x) public { stored=x; } }',
    'contract Effect { struct S { uint n; } S aggregate; uint stored; function op(uint x) public { stored=x; } }',
    'contract Effect { uint stored; function op(uint x) public { require(msg.sender==address(1)); stored=x; } }',
    'contract Effect { uint stored; function op(uint x) public { require(tx.origin==address(1)); stored=x; } }',
    'contract Effect { uint stored; function op(uint x) public { stored=x+tx.gasprice; } }',
    'contract Effect { uint stored; function op(uint x) public { stored=x+uint160(address(block.coinbase)); } }',
    'contract Effect { uint stored; function op(uint x) public { stored=x+block.basefee; } }',
    'contract Effect { uint stored; function op(uint x) public { stored=x+block.blobbasefee; } }'
  ];
  for(const source of cases){f.text=base+source;fs.writeFileSync(f.source,f.text);const r=await record(f);const target=r.index.nodes.find(n=>n.nodeType==='FunctionDefinition'&&n.name==='op');assert.throws(()=>assertLedgerIndependent(r.index,target,'compiler-derived state control'),e=>e.code==='UNMET_FUNCTIONAL_PREREQUISITES'&&/persistent|account identity/.test(e.missing[0].detail));}
  f.text=base+' contract ScalarParent { uint inheritedCount; } contract Effect is ScalarParent { int signedCount; bool flag; uint stored; function op(uint x) public { stored=x; } }';fs.writeFileSync(f.source,f.text);const r=await record(f);assertLedgerIndependent(r.index,r.index.nodes.find(n=>n.nodeType==='FunctionDefinition'&&n.name==='op'),'compiler-derived scalar positive control');
});

// These tests require the retained family checkpoint and catalog to be composed.
// A catalog-only checkout must fail, rather than silently skip admission checks.
const inheritanceHash='87ac12e17ae66e01e4417f26a8975dfb8a9f04b1a4b7bd5ae70f7aa6425355a8';
function inheritanceFixture(t){
  const f=fixture(t);fs.rmSync(path.dirname(f.source),{recursive:true});
  fs.cpSync(path.join(repository,'vscode/test/editor-workloads'),path.join(f.root,'vscode/test/editor-workloads'),{recursive:true});
  f.fragmentFile=path.join(f.perf,'workload-corpus/Inheritance.json');
  f.catalogFile=path.join(f.perf,'workload-manifest.json');
  f.fragment=JSON.parse(fs.readFileSync(f.fragmentFile));
  return f;
}
function publishInheritance(f,fragment){
  const bytes=JSON.stringify(fragment);fs.writeFileSync(f.fragmentFile,bytes);
  const catalog=JSON.parse(fs.readFileSync(f.catalogFile));catalog.fragments.find(r=>r.family==='Inheritance').sha256=sha256(bytes);
  fs.writeFileSync(f.catalogFile,JSON.stringify(catalog));
}
test('retained Inheritance records bind exact compiler operations and parameter dataflow',async t=>{
  const f=inheritanceFixture(t),d=discoverWorkloads(f.root,f.perf);
  assert.deepEqual(d.catalog.fragments.find(r=>r.family==='Inheritance'),{family:'Inheritance',path:'workload-corpus/Inheritance.json',sha256:inheritanceHash});
  assert.equal(sha256(fs.readFileSync(f.fragmentFile)),inheritanceHash);
  assert.equal(d.baseline.inputs.length,152);
  // ConstructorOrder and ModifierOrder are callers kept as recorded refusals.
  assert.deepEqual(f.fragment.workloads.map(r=>r.input),['ConstructorArgs','UsingFor','ConstructorOrder','ModifierOrder'].map(n=>'Solidity/Examples/Benchmark/Inheritance/'+n+'.lean'));
  const {compileFixture}=await import('../../../scripts/solc-ast.mjs');
  for(const [i,row] of f.fragment.workloads.slice(0,2).entries()){
    const name=i===0?'ConstructorArgs':'UsingFor',signature=i===0?'BaseBase_constructor(uint256)':'D_double(uint256)';
    const source=path.join(f.root,'vscode/test/editor-workloads',row.workload.source.path),text=fs.readFileSync(source,'utf8');
    assert.deepEqual(row.sources.map(s=>s.source),[{root:'baseline',path:'fixtures/Inheritance/'+name+'.sol'},{root:'workload',path:'Inheritance/'+name+'Caller.sol'}]);
    assert.equal(row.scenario.signature,'scenario(uint256)');assert.equal(row.originalCalleeRefs.length,1);
    const link=row.originalCalleeRefs[0];assert.equal(link.signature,signature);assert.equal(link.contract,i===0?'Derived':'C');
    assert.deepEqual([row.scenario.definition.id,row.scenario.call.id,link.call.id,link.definition.id,link.scenarioParameter.id],[14,19,11,37,6]);
    assert.equal(link.definition.src,i===0?'344:62:1':'321:71:1');
    const compiled=compileFixture({args:['--source',source,'--out',path.join(f.root,name+'.json'),'--no-wrapper','--project-root',f.root],analysisOnly:true,quiet:true});
    const index=language.index(text,compiled.rawAst,{asts:compiled.rawAsts,files:compiled.project.files,uri:pathToFileURL(source).href});
    const bound=bindWorkload(selectWorkloads(d,row.input)[0],index);
    assert.equal(bound.arguments[0].value,'7');assert.equal(bound.arguments[0].sourceName,'value');
    // Rehashing an edited fragment cannot authorize stale compiler identities/spans.
    for(const mutate of [r=>r.originalCalleeRefs[0].definition.id++,r=>r.originalCalleeRefs[0].definition.src='0:1:1']){
      const changed=structuredClone(f.fragment);mutate(changed.workloads[i]);publishInheritance(f,changed);
      assert.throws(()=>bindWorkload(selectWorkloads(discoverWorkloads(f.root,f.perf),row.input)[0],index));
    }
    // A real, hash-valid but uncompiled dependency is still a closure substitution.
    const changed=structuredClone(f.fragment),extra=d.baseline.inputs.find(r=>r.fixture==='fixtures/SimpleStorage.sol');
    changed.workloads[i].sources.push({source:{root:'baseline',path:extra.fixture},sha256:extra.fixtureSha256,role:'unchanged-baseline'});
    publishInheritance(f,changed);
    assert.throws(()=>bindWorkload(selectWorkloads(discoverWorkloads(f.root,f.perf),row.input)[0],index),/compiler closure substitution/);
    publishInheritance(f,f.fragment);
  }
});
test('Inheritance registration refuses either half alone, stale bytes and missing declared imports',t=>{
  const f=inheritanceFixture(t);discoverWorkloads(f.root,f.perf);
  const family=path.join(f.root,'vscode/test/editor-workloads/Inheritance');
  fs.renameSync(family,family+'-held');
  assert.throws(()=>discoverWorkloads(f.root,f.perf));fs.renameSync(family+'-held',family);
  const catalog=fs.readFileSync(f.catalogFile),without=JSON.parse(catalog);
  without.fragments=without.fragments.filter(r=>r.family!=='Inheritance');fs.writeFileSync(f.catalogFile,JSON.stringify(without));
  assert.throws(()=>discoverWorkloads(f.root,f.perf),/undeclared workload sources/);fs.writeFileSync(f.catalogFile,catalog);
  const bytes=fs.readFileSync(f.fragmentFile);fs.appendFileSync(f.fragmentFile,' ');
  assert.throws(()=>discoverWorkloads(f.root,f.perf),/fragment hash/);fs.writeFileSync(f.fragmentFile,bytes);
  for(const row of f.fragment.workloads){
    const changed=structuredClone(f.fragment);changed.workloads.find(r=>r.input===row.input).sources.shift();publishInheritance(f,changed);
    assert.throws(()=>discoverWorkloads(f.root,f.perf),/undeclared import/);
  }
  publishInheritance(f,f.fragment);discoverWorkloads(f.root,f.perf);
});
test('uninvocable literal callers and branch-guarded original uses are refused',async t=>{
  const f=fixture(t),base=f.text,run='function run() public { scenario(7); }';
  for(const [from,to,reason] of [
    [run,'function run() private { scenario(7); }',/externally callable parameterless/],
    [run,'function run(uint) public { scenario(7); }',/externally callable parameterless/],
    [run,'constructor() { scenario(7); }',/externally callable parameterless/],
    [run+' }','} function run(Caller c) { c.scenario(7); }',/externally callable parameterless/],
    [run+' }','} contract Other is Caller { function run() public { scenario(7); } }',/deployable scenario contract/],
    ['contract Caller','abstract contract Caller',/deployable scenario contract/]]){
    assert.ok(base.includes(from));f.text=base.replace(from,to);fs.writeFileSync(f.source,f.text);const r=await record(f);assert.throws(()=>bindWorkload(selection(f,r.row),r.index),reason);
  }
  // OZMath.ceilDiv uses its operands only under a branch or a conditional.
  f.text='pragma solidity ^0.8.34; import "../../perf/fixtures/SolkeyOz/OZMath.sol"; contract Caller is OZMath { function scenario(uint a,uint b) public { ceilDiv(a,b); } function run() public { scenario(4,6); } }';fs.writeFileSync(f.source,f.text);
  const guarded=await record(f,{originalInput:'Solidity/Examples/Benchmark/SolkeyOz/OZMath.lean',originalName:'ceilDiv',originalContract:'OZMath'});
  assert.throws(()=>bindWorkload(selection(f,guarded.row),guarded.index),/ignored or guard-only original argument/);
  // Relative roots resolve to the same authenticated closure.
  f.text=base;fs.writeFileSync(f.source,f.text);const ok=await record(f);publish(f,[ok.row]);
  const cwd=process.cwd();try{process.chdir(path.dirname(f.root));const name=path.basename(f.root);assert.equal(discoverWorkloads(name,path.join(name,'vscode/test/perf')).rows.length,1);}finally{process.chdir(cwd);}
});
test('unsupported value shapes refuse with the functional prerequisite code',async t=>{
  const f=fixture(t),base=f.text;
  for(const [from,to,reason] of [['scenario(uint x)','scenario(uint x, bytes32 y)',/unsupported source type/],['scenario(uint x)','scenario(uint x, address y)',/unsupported address conversion/]]){
    f.text=base.replace(from,to).replace('scenario(7)',to.includes('bytes32')?'scenario(7, bytes32(0))':'scenario(7, msg.sender)');fs.writeFileSync(f.source,f.text);const r=await record(f);
    assert.throws(()=>bindWorkload(selection(f,r.row),r.index),e=>reason.test(e.message)&&e.code==='UNMET_FUNCTIONAL_PREREQUISITES');
  }
});
// The catalog keeps rows the v1 contract cannot admit as recorded refusals
// (H6812). Every published row either binds or refuses for its pinned reason.
const recordedRefusals={
  'Algorithms/BinarySearch':'unsupported source type',
  'Algorithms/FindIndex':'unsupported source type',
  'Algorithms/InsertionSort':'unsupported source type',
  'Algorithms/LinearSearch':'unsupported source type',
  'Algorithms/Maximum':'unsupported source type',
  'Algorithms/Sum':'unsupported source type',
  'Bytes/ByteAt':'Unmet workload prerequisites: unknown ledger state (unsupported persistent state reference)',
  'Bytes/ConcatLength':'unsupported source type',
  'Bytes/EncodePackedLength':'unsupported source type',
  'Bytes/SliceCopy':'unsupported source type',
  'Bytes/StringEquality':'unsupported source type',
  Coin:'Unmet workload prerequisites: unknown ledger state (unsupported ambient account identity or monetary context)',
  'DataStructures/BitMap':'Unmet workload prerequisites: unknown ledger state (unsupported persistent state reference)',
  'DataStructures/EnumerableSet':'Unmet workload prerequisites: unknown ledger state (unresolved or external call effects)',
  'DataStructures/LinkedList':'Unmet workload prerequisites: unknown ledger state (unsupported persistent state reference)',
  'DataStructures/Queue':'unsupported source type',
  'DataStructures/RingBuffer':'unsupported source type',
  'DataStructures/Stack':'Unmet workload prerequisites: unknown ledger state (unresolved or external call effects)',
  'Defi/ERC4626':'Unmet workload prerequisites: unknown ledger state (unsupported persistent owner state mapping(address => uint256))',
  'Defi/Escrow':'Address numeric encoding lacks a supported visible address label',
  'Defi/FixedRateVault':'Unmet workload prerequisites: unknown ledger state (monetary or external account operation transfer)',
  'Defi/PaymentSplitter':'unsupported address literal',
  'Defi/RefundEscrow':'Address numeric encoding lacks a supported visible address label',
  'Defi/StakingPool':'Unmet workload prerequisites: unknown ledger state (unsupported persistent owner state contract IERC20)',
  'Defi/VestingWallet':'Unmet workload prerequisites: unknown ledger state (monetary or external account operation balance)',
  'Defi/WrappedEther':'Unmet workload prerequisites: unknown ledger state (monetary or external account operation transfer)',
  ERC20:'Unmet workload prerequisites: unknown ledger state (unsupported persistent state reference)',
  EtherWallet:'Unmet workload prerequisites: unknown ledger state (monetary or external account operation transfer)',
  'FixedPoint/RayMath':'Unmet workload prerequisites: unknown ledger state (unresolved or external call effects)',
  'Governance/AccessControl':'Address numeric encoding lacks a supported visible address label',
  'Governance/GovernorCounting':'Unmet workload prerequisites: unknown ledger state (unsupported persistent state reference)',
  'Governance/Multisig':'Unmet workload prerequisites: unknown ledger state (unsupported ambient account identity or monetary context)',
  'Governance/Ownable':'Address numeric encoding lacks a supported visible address label',
  'Governance/Ownable2Step':'Address numeric encoding lacks a supported visible address label',
  'Governance/Timelock':'Unmet workload prerequisites: unknown ledger state (unsupported ambient account identity or monetary context)',
  'Governance/Voting':'Unmet workload prerequisites: unknown ledger state (unsupported persistent state reference)',
  'Inheritance/ConstructorOrder':'Unmet workload prerequisites: unknown ledger state (unresolved or external call effects)',
  'Inheritance/ModifierOrder':'Unmet workload prerequisites: unknown ledger state (unresolved or external call effects)',
  Mapping:'Unmet workload prerequisites: unknown ledger state (unsupported persistent state reference)',
  'MathLib/MulDiv64':'Unmet workload prerequisites: unknown ledger state (unresolved or external call effects)',
  'MathLib/Saturating':'Unmet workload prerequisites: unknown ledger state (unresolved or external call effects)',
  'MemoryAlgorithms/ArrayEquals':'unsupported source type',
  'MemoryAlgorithms/BubbleSort':'unsupported source type',
  'MemoryAlgorithms/CountOccurrences':'unsupported source type',
  'MemoryAlgorithms/Dedupe':'unsupported source type',
  'MemoryAlgorithms/IsSorted':'unsupported source type',
  'MemoryAlgorithms/PairSum':'unsupported source type',
  'MemoryAlgorithms/PrefixSums':'unsupported source type',
  'MemoryAlgorithms/Rotate':'unsupported source type',
  'Patterns/CommitReveal':'unsupported source type',
  'Patterns/RateLimiter':'Unmet workload prerequisites: unknown ledger state (monetary or external account operation transfer)',
  'Patterns/TwoStepOwnership':'Address numeric encoding lacks a supported visible address label',
  Purchase:'Unmet workload prerequisites: unknown ledger state (unsupported ambient account identity or monetary context)',
  'SolcVerify/OldExpr':'Address numeric encoding lacks a supported visible address label',
  'SolcVerify/Storage':'Address numeric encoding lacks a supported visible address label',
  'SolcVerify/StructMapping':'Unmet workload prerequisites: unknown ledger state (unsupported persistent state reference)',
  'SolkeyBench/AccessRestriction':'Address numeric encoding lacks a supported visible address label',
  'SolkeyBench/SendingEther':'unsupported address literal',
  'SolkeyBench/Todos':'Unmet workload prerequisites: unknown ledger state (unsupported persistent state reference)',
  'SolkeyData/ArrayRemoveByShifting':'Unmet workload prerequisites: unknown ledger state (unresolved or external call effects)',
  'SolkeyData/ArrayRemoveByShiftingOpen':'Unmet workload prerequisites: unknown ledger state (unresolved or external call effects)',
  'SolkeyData/ArrayReplaceFromEnd':'Unmet workload prerequisites: unknown ledger state (unresolved or external call effects)',
  'SolkeyData/Enum':'unsupported source type',
  'SolkeyData/IterableMapping':'Unmet workload prerequisites: unknown ledger state (unresolved or external call effects)',
  'SolkeyData/NestedMapping':'Address numeric encoding lacks a supported visible address label',
  'SolkeyGames/SendEther':'unsupported address literal',
  'SolkeyMisc/DocsBallot':'Address numeric encoding lacks a supported visible address label',
  'SolkeyMisc/FunctionModifier':'Unmet workload prerequisites: unknown ledger state (unsupported persistent owner state address)',
  'SolkeyMisc/TimeLock':'Unmet workload prerequisites: unknown ledger state (unsupported persistent state reference)',
  'SolkeyMisc/WETH9':'Unmet workload prerequisites: unknown ledger state (monetary or external account operation transfer)',
  'SolkeyOz/OZNonces':'Address numeric encoding lacks a supported visible address label',
  'SolkeyOz/OZOwnable2Step':'Address numeric encoding lacks a supported visible address label',
  'SolkeyOz/SolmateOwned':'Address numeric encoding lacks a supported visible address label',
  'Swc/MultiOwnedFixed':'Address numeric encoding lacks a supported visible address label',
  'Swc/MultiOwnedVulnerable':'Address numeric encoding lacks a supported visible address label',
  'Swc/WalletOk':'Unmet workload prerequisites: unknown ledger state (monetary or external account operation transfer)',
  'Swc/WalletRefundNoSub':'Unmet workload prerequisites: unknown ledger state (monetary or external account operation transfer)',
  'TokenExtensions/AllowanceDelta':'Address numeric encoding lacks a supported visible address label',
  'TokenExtensions/Burnable':'Address numeric encoding lacks a supported visible address label',
  'TokenExtensions/CappedSupply':'Address numeric encoding lacks a supported visible address label',
  'TokenExtensions/FeeOnTransfer':'Address numeric encoding lacks a supported visible address label',
  'TokenExtensions/RoleMint':'Address numeric encoding lacks a supported visible address label',
  'TokenExtensions/VestingWallet':'Unmet workload prerequisites: unknown ledger state (unsupported persistent owner state address)',
  'Tokens/ERC1155':'Address numeric encoding lacks a supported visible address label',
  'Tokens/ERC1155Supply':'Unmet workload prerequisites: unknown ledger state (unsupported persistent state reference)',
  'Tokens/ERC20':'Address numeric encoding lacks a supported visible address label',
  'Tokens/ERC20Burnable':'Address numeric encoding lacks a supported visible address label',
  'Tokens/ERC20Capped':'Address numeric encoding lacks a supported visible address label',
  'Tokens/ERC20Pausable':'Address numeric encoding lacks a supported visible address label',
  'Tokens/ERC721':'Unmet workload prerequisites: unknown ledger state (unsupported persistent state reference)',
  'Tokens/ERC721Burnable':'Unmet workload prerequisites: unknown ledger state (unsupported persistent state reference)',
  'Tokens/HardhatToken':'Address numeric encoding lacks a supported visible address label',
  'Tokens/SolmateERC20':'Address numeric encoding lacks a supported visible address label'};
test('every published row binds or keeps its recorded refusal reason',async t=>{
  const out=fs.mkdtempSync(path.join(os.tmpdir(),'editor-workload-rows-'));t.after(()=>fs.rmSync(out,{recursive:true,force:true}));
  const {compileFixture}=await import('../../../scripts/solc-ast.mjs');
  const d=discoverWorkloads(),refused={};
  for(const selected of selectWorkloadsFor(d)){
    const text=fs.readFileSync(selected.sourceFile,'utf8'),name=selected.input.slice('Solidity/Examples/Benchmark/'.length,-'.lean'.length);
    const compiled=compileFixture({args:['--source',selected.sourceFile,'--out',path.join(out,'row.json'),'--no-wrapper','--project-root',repository],analysisOnly:true,quiet:true});
    const index=language.index(text,compiled.rawAst,{asts:compiled.rawAsts,files:compiled.project.files,uri:pathToFileURL(selected.sourceFile).href});
    try{assert.ok(bindWorkload(selected,index).arguments.length,name);}
    catch(error){assert.equal(error.code,'UNMET_FUNCTIONAL_PREREQUISITES',name+': '+error.message);refused[name]=error.message;}
  }
  assert.deepEqual(refused,recordedRefusals);
});
function selectWorkloadsFor(d){return d.rows.map(r=>selectWorkloads(d,r.input)[0]);}

// Exercise published selections through the actual CLI, independently of the
// constructed fixture smoke. Strict budgets remain active; this opt-in check is
// preparatory runner conformance, never full-corpus or native acceptance.
if(process.env.WORKLOAD_CATALOG_RUNNER==='1')test('published catalog selections retain actual CLI admission and refusal',async t=>{
  const {spawnSync}=require('node:child_process'),d=discoverWorkloads();
  for(const row of d.rows)await t.test(row.input,()=>{
    const name=row.input.slice('Solidity/Examples/Benchmark/'.length,-'.lean'.length);
    const result=spawnSync(process.execPath,[path.join(__dirname,'editor-perf.cjs'),'--workloads','--input',row.input],
      {encoding:'utf8',timeout:117000,killSignal:'SIGKILL',maxBuffer:16*1024*1024});
    assert.equal(result.error,undefined,'runner process must finish within the bounded subprocess limit');
    const discovery=JSON.parse(result.stderr.split('\n').find(line=>line.startsWith('{"kind":"prepared-discovery"')));
    assert.deepEqual(discovery.mapping,d.baseline.inputs,'selection retains the complete authenticated baseline');
    if(Object.hasOwn(recordedRefusals,name)){
      assert.equal(result.status,1);
      assert.ok(result.stderr.includes('Error: '+path.join(repository,'vscode/test/editor-workloads',row.workload.source.path)+': '+recordedRefusals[name]+'\n'),result.stderr);
      assert.ok(result.stderr.includes("code: 'UNMET_FUNCTIONAL_PREREQUISITES'"),result.stderr);
      assert.equal(result.stdout.trim(),'','refused rows must not publish measurements');
    }else{
      assert.equal(result.status,0,result.stderr);
      const report=JSON.parse(result.stdout);
      assert.equal(report.workloadMode,true);assert.equal(report.subset,true);
      assert.deepEqual(report.preparedMapping,d.baseline.inputs);
      assert.deepEqual(report.workloadSelections.map(s=>s.input),[row.input]);
      assert.deepEqual(report.files.map(f=>f.file),['vscode/test/editor-workloads/'+row.workload.source.path]);
      assert.equal(report.trialsPerFile,20);assert.equal(Object.keys(report.results).length,8);
      assert.ok(report.backendCalls>0,'selected workload reaches injected backend transport');
    }
  });
});
