'use strict';
const {test}=require('node:test'),assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {pathToFileURL}=require('node:url');
const {sha256,loadManifest}=require('./corpus.cjs');
const {discoverWorkloads,selectWorkloads,v2Directory}=require('./workloads.cjs');
const {discoverWorkloadsV2,selectWorkloadsV2,bindWorkloadV2,operationState,storageVariables,reachesResult}=require('./declared-state-workloads.cjs');
const {discoverCorpus,selectCorpus,adaptFunctional,sourceLinkedResult,assertSourceLinkedResult,cliOptions,run}=require('./editor-perf.cjs');
const {view,assertDeclaredStateViewEvidence}=require('./view.cjs');
const {modelTree}=require('../../src/features/counterexample-view.cjs');
const language=require('../../src/language-services.cjs');
const repository=path.resolve(__dirname,'../../..'),prefix='Solidity/Examples/Benchmark/',purchase=prefix+'SolkeyBench/SendContract.lean';
const code='UNMET_FUNCTIONAL_PREREQUISITES';
let compileFixture;
async function compile(file,root=repository){
  compileFixture??=(await import('../../../scripts/solc-ast.mjs')).compileFixture;
  const out=fs.mkdtempSync(path.join(os.tmpdir(),'declared-state-ast-'));
  try{
    const text=fs.readFileSync(file,'utf8'),o=compileFixture({args:['--source',file,'--out',path.join(out,'ast.json'),'--no-wrapper','--project-root',root],analysisOnly:true,quiet:true});
    return {text,index:language.index(text,o.rawAst,{asts:o.rawAsts,files:o.project?.files,uri:pathToFileURL(file).href})};
  }finally{fs.rmSync(out,{recursive:true,force:true});}
}
// A private copy whose v2 catalog holds one row, republished after every change.
function tree(t,input){
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'declared-state-'));t.after(()=>fs.rmSync(root,{recursive:true,force:true}));
  for(const p of ['Solidity/Examples/Benchmark','tests/migration/solkey','tests/migration/solkey.pin.json','vscode/test/perf','vscode/test/editor-workloads']){fs.mkdirSync(path.dirname(path.join(root,p)),{recursive:true});fs.cpSync(path.join(repository,p),path.join(root,p),{recursive:true});}
  const perf=path.join(root,'vscode/test/perf'),known=discoverWorkloads(root,perf);
  const row=structuredClone(discoverWorkloadsV2(root,perf,known).rows.find(r=>r.input===input)),family=row.workload.path.split('/')[0];
  const directory=path.join(root,v2Directory),file=path.join(directory,row.workload.path),text=fs.readFileSync(file,'utf8');
  fs.rmSync(directory,{recursive:true});
  const write=(value,edit)=>{fs.mkdirSync(path.dirname(file),{recursive:true});fs.writeFileSync(file,value);if(edit)edit.workload.sha256=sha256(value);};write(text);
  const publish=(rows,change=x=>x)=>{
    const fragment=JSON.stringify({schemaVersion:2,family,workloads:rows});fs.writeFileSync(path.join(perf,'workload-declared-state',family+'.json'),fragment);
    fs.writeFileSync(path.join(perf,'workload-declared-state.json'),JSON.stringify(change({schemaVersion:2,corpusRevision:known.baseline.corpusRevision,workloadV1:[],fragments:[{family,path:'workload-declared-state/'+family+'.json',sha256:sha256(fragment)}]})));
    return discoverWorkloadsV2(root,perf,known);
  };
  const bind=async edited=>bindWorkloadV2(selectWorkloadsV2(publish([edited]),input)[0],(await compile(file,root)).index);
  return {root,perf,row,text,file,write,publish,bind};
}
async function snippet(t,source){
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'declared-state-snippet-'));t.after(()=>fs.rmSync(root,{recursive:true,force:true}));
  const file=path.join(root,'S.sol');fs.writeFileSync(file,'pragma solidity 0.8.34; '+source);const {index}=await compile(file,root);
  const owner=index.allNodes.filter(n=>n.nodeType==='ContractDefinition').at(-1),fn=index.allNodes.find(n=>n.nodeType==='FunctionDefinition'&&n.name==='f');
  return ()=>[...operationState(index,owner,fn)].map(v=>v.name);
}

test('every published v2 row binds its original operation and a complete typed starting state',async()=>{
  const discovery=discoverWorkloadsV2(),baseline=new Map(discovery.baseline.inputs.map(e=>[e.input,e]));
  assert.ok(discovery.rows.length);
  for(const row of discovery.rows){
    const selection=selectWorkloadsV2(discovery,row.input)[0],{text,index}=await compile(selection.sourceFile),bound=bindWorkloadV2(selection,index);
    assert.equal(bound.signature,'scenario()',row.input);assert.deepEqual(bound.arguments,[]);assert.equal(bound.used.length>0,!bound.treeOnly,row.input);
    // The fixture is the authenticated original, not a copy.
    assert.ok(row.operations.every(o=>index.allNodes.some(n=>n.nodeType==='ContractDefinition'&&n.name===o.contract&&index.origins.get(n).text===fs.readFileSync(path.join(__dirname,baseline.get(row.input).fixture),'utf8'))));
    const adapted=adaptFunctional(index,text,bound),options={contract:row.contract,function:'scenario()'};
    assert.equal(adapted.fn,bound.fn);
    const result=sourceLinkedResult(index,text,selection.sourceFile,options,selection);
    assertSourceLinkedResult(result,index,text,selection.sourceFile,options,selection);
    assert.equal(result.counterexample.certified,false);assert.match(result.counterexample.lines.join(' '),/not a verifier result.*No reachability/);
    // The independent reading of the declared state is the tree the editor builds.
    const node=({label,text:value,children})=>({label,value,children:children.map(node)});
    assert.deepEqual(modelTree(result)[4].children,bound.storage.map(node),row.input);
  }
});
test('contract v1 still refuses inputs that v2 admits, and neither takes the discovery of the other',async()=>{
  const v1=discoverWorkloads(),v2=discoverWorkloadsV2();
  assert.throws(()=>selectWorkloadsV2(v1),/authenticated discovery/);assert.throws(()=>selectWorkloads(v2),/authenticated discovery/);
  const {bindWorkload}=require('./workloads.cjs');
  for(const input of ['Mapping','SolkeyData/NestedMapping','DataStructures/Stack'].map(n=>prefix+n+'.lean')){
    assert.ok(v2.rows.some(r=>r.input===input));const selection=selectWorkloads(v1,input)[0],{index}=await compile(selection.sourceFile);
    assert.throws(()=>bindWorkload(selection,index),e=>e.code===code,input);
  }
});
test('catalog and declared state fail closed on every altered field',async t=>{
  const f=tree(t,purchase),{row}=f;await f.bind(row);
  const refused=async(edit,reason)=>{const changed=structuredClone(row);edit(changed);await assert.rejects(()=>f.bind(changed),reason);};
  await refused(r=>{delete r.state.storage.mostSent;},/list every state variable/);
  await refused(r=>{r.state.storage.invented='1';},/list every state variable/);
  await refused(r=>{r.state.storage=Object.fromEntries(Object.entries(r.state.storage).reverse());},/layout order/);
  for(const value of ['01','-1',5,'0x1',(1n<<160n).toString()])await refused(r=>{r.state.storage.richest=value;},/decimal address/);
  for(const value of ['-1',(1n<<256n).toString(),7,null])await refused(r=>{r.state.storage.mostSent=value;},/out of range/);
  await refused(r=>{delete r.state.ledger;},/declared state/);await refused(r=>{r.state.ledger=null;},/declared ledger/);
  await refused(r=>{r.state.ledger=[{address:'3',amount:'0'},{address:'3',amount:'1'}];},/duplicate ledger/);
  await refused(r=>{r.state.transaction.origin='1';},/declared transaction/);await refused(r=>{r.state.transaction.msgSender='x';},/declared msgSender/);
  await refused(r=>{r.state.balance='4';},/hold the value sent/);
  await refused(r=>{r.state.balance=(1n<<256n).toString();},/declared balance/);
  await refused(r=>{r.operations=[];},/original operations required/);await refused(r=>{r.operations.push(r.operations[0]);},/unreviewed scenario calls/);
  await refused(r=>{r.operations[0].signature='other()';},/original overload/);await refused(r=>{r.operations[0].contract='Other';},/original contract/);
  await refused(r=>{r.contract='Other';},/scenario contract/);await refused(r=>{r.comment='x';},/v2 workload record/);
  await refused(r=>{r.baseline.fixtureSha256='0'.repeat(64);},/authenticated baseline/);await refused(r=>{r.workload.sha256='0'.repeat(64);},/source hash mismatch/);
  await refused(r=>{r.input=prefix+'Invented.lean';},/unknown original input/);
  for(const [change,reason] of [[c=>({...c,schemaVersion:1}),/unknown v2 catalog version/],[c=>({...c,fragments:[...c.fragments,c.fragments[0]]}),/duplicate family/],
    [c=>({...c,workloadV1:[purchase]}),/beside a v2 row/],[c=>({...c,workloadV1:['x']}),/unknown input/],[c=>({...c,fragments:[{...c.fragments[0],sha256:'0'.repeat(64)}]}),/fragment hash/]])assert.throws(()=>f.publish([row],change),reason);
  assert.throws(()=>f.publish([row,row]),/duplicate workload input/);assert.throws(()=>f.publish([]),/undeclared v2 workload sources/);
  // Edited bytes are never bound, and an unlisted input stays unmet.
  const selection=selectWorkloadsV2(f.publish([row]),purchase)[0],{index}=await compile(f.file,f.root);bindWorkloadV2(selection,index);
  fs.appendFileSync(f.file,'// edited\n');assert.throws(()=>bindWorkloadV2(selection,index),/source hash mismatch/);f.write(f.text);
  assert.throws(()=>selectWorkloadsV2(f.publish([row]),prefix+'Coin.lean'),e=>e.code==='UNMET_WORKLOAD_PREREQUISITES'&&e.missing[0].reason==='no v2 workload');
  assert.throws(()=>bindWorkloadV2({...selection},index),/authenticated selection/);
});
test('the caller holds one plain scenario, and nothing in it can stand for the original',async t=>{
  const f=tree(t,purchase);
  const refused=async(from,to,reason)=>{assert.ok(f.text.includes(from),from);const changed=structuredClone(f.row);f.write(f.text.replace(from,to),changed);await assert.rejects(()=>f.bind(changed),reason);};
  await refused('becomeRichest();','becomeRichest(); becomeRichest();',/unreviewed scenario calls/);
  await refused('becomeRichest();','if (true) { becomeRichest(); }',/straight-line/);
  await refused('scenario();\n','scenario(); scenario();\n',/exactly the scenario/);
  await refused('function run()','function helper() public {}\n    function run()',/exactly scenario\(\) and run\(\)/);
  await refused('function scenario() public payable','function scenario() public payable virtual',/plain callable/);
  await refused('function scenario() public payable','uint256 unused;\n    function scenario() public payable',/list every state variable/);
  await refused('function scenario() public payable','uint256 constant unused = 1;\n    function scenario() public payable',/plain state variables/);
  await refused('public payable','public',/payable exactly when/);
  await refused('function scenario()','constructor() { mostSent = 9; }\n    function scenario()',/must be empty/);
  await refused('function scenario()','uint256 transient left;\n    function scenario()',/transient storage/);
  await refused('import ','import "./Other.sol";\nimport ',/exactly the original fixture/);
  await refused('contract SendContractState','contract Second {}\ncontract SendContractState',/exactly the scenario contract/);
  const changed=structuredClone(f.row);changed.state.storage={...changed.state.storage,unused:'0'};f.write(f.text.replace('function scenario() public payable','uint256 unused;\n    function scenario() public payable'),changed);
  await assert.rejects(()=>f.bind(changed),/unused caller variable/);
  // The caller's own function is no original operation.
  f.write(f.text.replace('        becomeRichest();','        run();').replace('external payable','public payable'),changed);
  changed.state=structuredClone(f.row.state);await assert.rejects(()=>f.bind(changed),/selected original fixture/);
});
test('value and sender of the declared transaction agree with the scenario',async t=>{
  const f=tree(t,prefix+'EtherWallet.lean');await f.bind(f.row);
  const sender=structuredClone(f.row);sender.state.transaction.msgSender='1';await assert.rejects(()=>f.bind(sender),/sent by the contract itself/);
  const value=structuredClone(f.row);value.state.transaction.msgValue='1';await assert.rejects(()=>f.bind(value),/not payable/);
});
test('an operand counts when it reaches a result through locals, loops or conversions',async t=>{
  const check=async source=>{
    const root=fs.mkdtempSync(path.join(os.tmpdir(),'workloads-v2-flow-'));t.after(()=>fs.rmSync(root,{recursive:true,force:true}));
    const file=path.join(root,'S.sol');fs.writeFileSync(file,'pragma solidity 0.8.34; contract C { uint s; uint[] list; function g(uint x) internal pure returns (uint) { return 1; } '+source+' }');
    const {index}=await compile(file,root),fn=index.allNodes.find(n=>n.nodeType==='FunctionDefinition'&&n.name==='f');
    return fn.parameters.parameters.map(p=>reachesResult(index,fn,p));
  };
  for(const [source,expected] of [
    ['function f(uint a) public pure returns (uint) { uint x = a; uint y; y = x; return y; }',[true]],
    ['function f(uint a) public pure returns (uint r) { while (r < a) { r++; } }',[true]],
    ['function f(uint a) public pure returns (uint r) { for (uint i = 0; i < a; i++) { r += 2; } }',[true]],
    ['function f(uint a) public pure returns (bool) { if (a > 1) { return true; } return false; }',[true]],
    ['function f(uint a) public pure returns (bytes32) { return keccak256(abi.encode(bytes32(a))); }',[true]],
    ['function f(uint a) public { uint x = a; s = x; }',[true]],
    ['function f(uint a, uint[] memory out) public pure { out[a] = 1; }',[true,true]],
    ['function f(uint[] memory xs) public pure { xs[0] = 1; }',[true]],
    // Unused, guard only, or only in locals that no result depends on.
    ['function f(uint a) public pure returns (uint) { return 1; }',[false]],
    ['function f(uint a) public pure returns (uint) { require(a > 1); return 1; }',[false]],
    ['function f(uint a) public pure returns (uint) { uint x = a; x++; return 1; }',[false]],
    ['function f(uint a) public pure returns (uint) { for (uint i = a; i < 3; i++) {} return 1; }',[false]],
    ['function f(uint a, uint b) public pure returns (uint r) { uint x = a; r = b; x = r; }',[false,true]],
    // Overwritten, or lost in a call whose result need not depend on it.
    ['function f(uint a) public pure returns (uint) { a = 5; return a; }',[false]],
    ['function f(uint a) public pure returns (uint) { delete a; return a; }',[false]],
    ['function f(uint a) public pure returns (uint) { return g(a); }',[false]],
    ['function f(uint a) public pure returns (uint) { uint x = g(a) + 1; return x; }',[false]],
    ['function f(uint[] memory xs) public pure { xs = new uint[](1); xs[0] = 1; }',[false]],
    ['function f(uint a, uint[] memory xs) public pure { xs = new uint[](1); xs[0] = a; }',[false,false]],
    // A return without a value is a result only of a function that returns one.
    ['function f(uint a) public pure { if (a > 1) return; }',[false]],
    ['function f(uint a) public pure returns (uint r) { if (a > 1) return r; r = 2; }',[true]],
    // Tuples flow component by component.
    ['function f(uint a, uint b) public pure returns (uint) { (uint x, uint y) = (a, b); y; return x; }',[true,false]],
    ['function f(uint a, uint b) public pure returns (uint r) { uint y; (r, y) = (a, b); }',[true,false]],
  ])assert.deepEqual(await check(source),expected,source);
  // The same decision through the published binding.
  const f=tree(t,prefix+'Algorithms/FindIndex.lean');await f.bind(f.row);
  const h=tree(t,prefix+'Defi/UniswapV2Library.lean');await h.bind(h.row);
  const s=tree(t,prefix+'Algorithms/Gcd.lean');await s.bind(s.row);
  const changed=structuredClone(s.row);s.write(s.text.replace('gcd(left, right)','gcd(left + 1, right)'),changed);await assert.rejects(()=>s.bind(changed),/literal or a declared state variable/);
});
test('the binding refuses an original argument that reaches no result',async t=>{
  const f=tree(t,prefix+'Algorithms/Gcd.lean'),selection=()=>selectWorkloadsV2(f.publish([f.row]),f.row.input)[0];
  const bound=bindWorkloadV2(selection(),(await compile(f.file,f.root)).index);assert.deepEqual(bound.used,['left','right']);
  const saved=selection(),{index}=await compile(f.file,f.root);
  // Drop from the compiled tree the declaration that carries b into the loop.
  const kept=index.allNodes.filter(n=>!(n.nodeType==='VariableDeclarationStatement'&&n.declarations[0].name==='y'));assert.equal(kept.length,index.allNodes.length-1);
  assert.throws(()=>bindWorkloadV2(saved,Object.assign(Object.create(Object.getPrototypeOf(index)),index,{allNodes:kept})),e=>e.code===code&&/ignored or guard-only original argument b/.test(e.message));
});
test('a scenario without storage is admitted only when the original has nothing to show at a source line',async t=>{
  const discovery=discoverWorkloadsV2(),only=[];
  for(const row of discovery.rows){const selection=selectWorkloadsV2(discovery,row.input)[0];if(bindWorkloadV2(selection,(await compile(selection.sourceFile)).index).treeOnly)only.push(row.input.slice(prefix.length,-5));}
  assert.deepEqual(only.sort(),['Inheritance/AbstractHook','Inheritance/ExplicitBase','SolcVerify/DoWhile','SolcVerify/LoopInvar','Swc/HashForEther','Swc/HashForEtherFixed']);
  // documented() has no parameters, but packedValues() of the same original has.
  const f=tree(t,prefix+'Bytes/EncodePackedLength.lean'),changed=structuredClone(f.row);changed.state.storage={};changed.operations[0].signature='documented()';
  f.write(f.text.replace(/    int16 first;[^]*?third;\n\n/,'').replace('packedValues(first, second, third)','documented()'),changed);
  await assert.rejects(()=>f.bind(changed),e=>e.code===code&&/uses no declared storage/.test(e.message));
  // Nor do operands that are only written in the call open the way to the tree.
  const literals=structuredClone(f.row);literals.state.storage={};f.write(f.text.replace(/    int16 first;[^]*?third;\n\n/,'').replace('first, second, third','1, 0x42, 3'),literals);
  await assert.rejects(()=>f.bind(literals),e=>e.code===code&&/uses no declared storage/.test(e.message));
  // Its view is the whole tree and no decoration at all.
  const selection=selectWorkloadsV2(discovery,prefix+'Swc/HashForEther.lean')[0],{text,index}=await compile(selection.sourceFile),bound=bindWorkloadV2(selection,index);
  const row=sourceLinkedResult(index,text,selection.sourceFile,{contract:bound.parent.name,function:'scenario()'},selection),shown={tree:modelTree(row),decorations:[],beside:{}};
  assertDeclaredStateViewEvidence(shown,bound,index);
  assert.equal(shown.tree[1].children[0].value,'4294967296');
  const decoration={range:{start:{line:1,character:0},end:{line:1,character:1}},renderOptions:{after:{contentText:'x = 1'}}};
  assert.throws(()=>assertDeclaredStateViewEvidence({...shown,decorations:[decoration]},bound,index),/caller/);
  assert.throws(()=>assertDeclaredStateViewEvidence({...shown,beside:{'file:///x.sol':[decoration]}},bound,index),/original/);
  assert.throws(()=>assertDeclaredStateViewEvidence({...shown,tree:[]},bound,index),/Tree matches/);
  assert.throws(()=>assertDeclaredStateViewEvidence(shown,{...bound,treeOnly:false},index),/must decorate/);
});
test('the view harness expects exactly the tree of a tree-only scenario, and decorations of any other',async()=>{
  const discovery=discoverWorkloadsV2();
  for(const [input,treeOnly] of [['Swc/HashForEther',true],['MemoryAlgorithms/IsSorted',false]]){
    const selection=selectWorkloadsV2(discovery,prefix+input+'.lean')[0],{text,index}=await compile(selection.sourceFile),bound=bindWorkloadV2(selection,index),uri=pathToFileURL(selection.sourceFile).href;
    const row=sourceLinkedResult(index,text,selection.sourceFile,{contract:bound.parent.name,function:'scenario()'},selection);
    // Both states are held by the caller itself, so its own symbols are enough.
    const symbol=(n,kind,children=[])=>({name:n.name,kind,range:index.nodeRange(n),selectionRange:index.nameRange(n),children});
    const symbols=[symbol(bound.parent,5,bound.parent.nodes.filter(n=>n.name).map(n=>symbol(n,n.nodeType==='VariableDeclaration'?13:12)))];
    const rpc={notify(){},request:async method=>method==='textDocument/documentSymbol'?symbols:null};
    const show=async option=>{const v=view(rpc,uri,text,index.nodeRange(bound.fn).start,{beside:true,treeOnly:option});
      try{v.receive({uri,version:1,sourceHash:sha256(text),report:{results:[row],errors:[]}});return await v.show();}finally{v.dispose();}};
    assert.equal(bound.treeOnly,treeOnly);const shown=await show(treeOnly);assert.equal(shown.decorations.length>0,!treeOnly);
    await assert.rejects(()=>show(!treeOnly),/did not populate tree and/,input);
  }
});
test('declared values are checked against structs, enums, arrays, mappings and bytes',async t=>{
  const f=tree(t,prefix+'Patterns/CommitReveal.lean');await f.bind(f.row);
  const refused=async(edit,reason)=>{const changed=structuredClone(f.row);edit(changed.state.storage);await assert.rejects(()=>f.bind(changed),reason);};
  await refused(s=>{s.ended='false';},/needs a boolean/);await refused(s=>{s.commits={entries:[]};},/fields/);
  await refused(s=>{s.commits.entries.push(s.commits.entries[0]);},/repeats a key/);await refused(s=>{s.commits.entries[0]=['1'];},/\[key, value\]/);
  await refused(s=>{delete s.commits.default.revealed;},/fields/);await refused(s=>{s.commits.default.extra='1';},/fields/);
  await refused(s=>{s.hash=(1n<<256n).toString();},/out of range for bytes32/);
  const e=tree(t,prefix+'SolkeyData/Enum.lean');const changed=structuredClone(e.row);changed.state.storage.status='5';await assert.rejects(()=>e.bind(changed),/no member of Status/);
  const b=tree(t,prefix+'Bytes/ByteAt.lean'),bytes=structuredClone(b.row);bytes.state.storage.data=['256'];await assert.rejects(()=>b.bind(bytes),/byte values/);
});
test('effects that the declared state does not describe are refused',async t=>{
  const refuses=async(source,reason)=>assert.throws(await snippet(t,source),e=>{assert.equal(e.code,code);assert.match(e.message,reason);return true;},source);
  assert.deepEqual((await snippet(t,'contract C { uint x; uint y; uint constant k = 1; modifier m() { y += 1; _; } function g() internal { x = k; } function f() public m { g(); } }'))().sort(),['x','y']);
  assert.deepEqual((await snippet(t,'contract C { uint x; function f() public payable { x = msg.value + block.timestamp; payable(msg.sender).transfer(address(this).balance); (bool ok,) = msg.sender.call{value: 1}(""); require(ok); } }'))(),['x']);
  await refuses('contract C { function f() public { assembly { sstore(0, 1) } } }',/opaque assembly/);
  await refuses('contract D {} contract C { function f() public { new D(); } }',/deployment/);
  await refuses('interface I { function g() external; } contract C { I i; function f() public { i.g(); } }',/external call effects/);
  await refuses('contract C { uint immutable x = 1; function f() public view returns (uint) { return x; } }',/undeclared immutable x/);
  await refuses('contract C { function f() public view returns (uint) { return block.number; } }',/undeclared ambient value number/);
  await refuses('contract C { function f() public view returns (address) { return tx.origin; } }',/undeclared ambient value origin/);
  await refuses('contract C { function f() public view returns (uint) { return address(1).code.length; } }',/undeclared account state code/);
  await refuses('contract C { uint x; function f(address a) public { x = a.balance; } }',/balance of another account/);
  await refuses('contract C { uint x; function f(address a) public { (bool ok,) = a.call(abi.encodeWithSignature("g()")); require(ok); x = 1; } }',/call with data/);
  await refuses('contract C { function f() public { address(1).delegatecall(""); } }',/unresolved or external/);
  await refuses('contract C { function f() public view returns (uint) { return gasleft(); } }',/unresolved or external/);
  await refuses('contract C { function (uint) internal g; function f() public { g(1); } }',/unresolved or external/);
  await refuses('contract B { uint x; function f() public virtual { x = 1; } } contract C is B { function f() public override {} }',/overridden virtual target/);
  await refuses('contract B { uint x; modifier m() virtual { _; } function f() public m { x = 1; } } contract C is B { modifier m() override { x = 2; _; } }',/overridden virtual target/);
  // A virtual function that nothing overrides has exactly one target.
  assert.deepEqual((await snippet(t,'contract B { uint x; function f() public virtual { x = 1; } } contract C is B {}'))(),['x']);
});
test('view evidence covers the whole declared state at its declarations',async()=>{
  const discovery=discoverWorkloadsV2(),input=prefix+'MemoryAlgorithms/IsSorted.lean',selection=selectWorkloadsV2(discovery,input)[0],{text,index}=await compile(selection.sourceFile),bound=bindWorkloadV2(selection,index);
  const line=text.split('\n').findIndex(l=>l.includes('uint256[] values;')),row=sourceLinkedResult(index,text,selection.sourceFile,{contract:bound.parent.name,function:'scenario()'},selection);
  const shown={tree:modelTree(row),decorations:[{range:{start:{line,character:0},end:{line,character:text.split('\n')[line].length}},renderOptions:{after:{contentText:'values = [1, 2, 3]'}}}],beside:{}};
  assertDeclaredStateViewEvidence(shown,bound,index);
  for(const edit of [s=>{s.tree[4].children[0].value='[1, 2]';},s=>{s.tree[4].children[0].children.pop();},s=>{s.tree[1].children[0].value='9';},s=>{s.tree[2].value='9';},s=>{s.tree[3].children.push({label:'1',value:'1',children:[]});}]){const c=structuredClone(shown);edit(c);assert.throws(()=>assertDeclaredStateViewEvidence(c,bound,index),/Tree matches/);}
  for(const edit of [s=>{s.decorations=[];},s=>{s.decorations[0].range.start.line++;}]){const c=structuredClone(shown);edit(c);assert.throws(()=>assertDeclaredStateViewEvidence(c,bound,index),/caller/);}
  assert.throws(()=>assertDeclaredStateViewEvidence({...shown,beside:{'file:///x.sol':shown.decorations}},bound,index),/original/);
  assert.equal(storageVariables(index,bound.parent).length,1);
});
test('declared storage is spelled as the backend prints it',async()=>{
  // Written out from Solidity/Tools/Show.lean (fmtFold), not taken from the binder.
  const discovery=discoverWorkloadsV2();
  for(const [name,expected] of [
    ['Patterns/CommitReveal','hash = 9; winner = 0; reward = 0; ended = false; commits = {4097: {solutionHash: 9, commitTime: 3, revealed: false}, _: {solutionHash: 0, commitTime: 0, revealed: false}}'],
    ['SolkeyBench/Todos','todos = [{text: [104, 105], completed: false}]'],['SolcVerify/OldExpr','owner = 4097; counter = -2; counter2 = 3'],
    ['SolkeyData/NestedMapping','nested = {4099: {1: true, _: false}, _: {_: false}}'],['SolkeyData/Enum','status = 1'],['Bytes/ByteAt','data = [104, 105]']]){
    const selection=selectWorkloadsV2(discovery,prefix+name+'.lean')[0];
    assert.equal(bindWorkloadV2(selection,(await compile(selection.sourceFile)).index).counterexample.initialStorage,expected,name);
  }
});
test('inherited declared state is decorated in the original beside the caller',async()=>{
  const selection=selectWorkloadsV2(discoverWorkloadsV2(),prefix+'Counter.lean')[0],{text,index}=await compile(selection.sourceFile),bound=bindWorkloadV2(selection,index);
  const file=path.join(__dirname,'fixtures/Counter.sol'),lines=fs.readFileSync(file,'utf8').split('\n'),line=lines.findIndex(l=>l.includes('uint256 public count;'));assert.ok(line>0);
  const row=sourceLinkedResult(index,text,selection.sourceFile,{contract:bound.parent.name,function:'scenario()'},selection);
  const decoration={range:{start:{line,character:0},end:{line,character:lines[line].length}},renderOptions:{after:{contentText:'count = 4'}}};
  const shown={tree:modelTree(row),decorations:[],beside:{[pathToFileURL(file).href]:[decoration]}};assertDeclaredStateViewEvidence(shown,bound,index);
  assert.throws(()=>assertDeclaredStateViewEvidence({...shown,beside:{}},bound,index),/original/);
  assert.throws(()=>assertDeclaredStateViewEvidence({...shown,decorations:[decoration],beside:{}},bound,index),/caller/);
});
test('a whole-corpus selection names one route for each of the 152 inputs',async()=>{
  const d=discoverCorpus(),selected=selectCorpus(d);
  assert.equal(selected.length,152);assert.deepEqual(selected.map(s=>s.input),d.manifest.inputs.map(e=>e.input));assert.equal(new Set(selected.map(s=>s.file)).size,152);
  // No input is open: each one is prepared by its fixture or bound by its row.
  for(const s of selected.filter(s=>s.route==='prepared')){const {text,index}=await compile(s.file);assert.ok(adaptFunctional(index,text),s.input);}
  assert.deepEqual(selected.filter(s=>s.route==='v2').map(s=>s.input).sort(),d.v2.rows.map(r=>r.input).sort());
  assert.deepEqual(selected.filter(s=>s.route==='v1').map(s=>s.input).sort(),[...d.v2.catalog.workloadV1].sort());
  for(const s of selected)assert.equal(s.workload?.contractVersion??(s.workload?1:0),{v2:2,v1:1,prepared:0}[s.route]);
  assert.deepEqual(cliOptions(['--corpus','--input','x']),{prepared:false,corpusMode:true,only:'x'});
  assert.throws(()=>cliOptions(['--corpus','--prepared']),/separate modes/);await assert.rejects(()=>run({corpusMode:true,workloads:true}),/separate modes/);
});
