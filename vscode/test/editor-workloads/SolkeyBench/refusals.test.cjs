'use strict';
// SolkeyBench preparatory workloads: every original input is an authentic
// refusal under the v1 workload contract. This pins each exact reason so a
// later contract extension (ledger/mapping prestate, address labels,
// parameterless operations) shows up here as a changed refusal rather than a
// silent row. The three direct-forwarding candidates are published as
// registered callers (their binding refusals are also pinned by
// workloads.test.cjs); parameterless originals have no caller row.
const {test}=require('node:test'),assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {pathToFileURL,fileURLToPath}=require('node:url');
const repository=path.resolve(__dirname,'../../../..');
const perfDir=path.join(repository,'vscode/test/perf');
const {sha256,loadManifest}=require(path.join(perfDir,'corpus.cjs'));
const W=require(path.join(perfDir,'workloads.cjs'));
const language=require(path.join(repository,'vscode/src/language-services.cjs'));
const family='SolkeyBench',prefix='Solidity/Examples/Benchmark/SolkeyBench/';
const inputs=['AccessRestriction','Fund','SendContract','SendingEther','SimpleAuction','Todos','WithdrawalContract'];

function caller(fixture,contract,parameter,body,literal){
  return ['// SPDX-License-Identifier: UNLICENSED','pragma solidity 0.8.34;','',
    'import "../../perf/fixtures/SolkeyBench/'+fixture+'.sol";','',
    'contract '+contract+'Workload is '+contract+' {',
    '    function scenario('+parameter+') public {','        '+body+';','    }','',
    '    function run() external {','        scenario('+literal+');','    }','}',''].join('\n');
}
// Direct parameter-forwarding candidates; each is refused at binding.
const candidates=[
  {name:'AccessRestriction',contract:'AccessRestriction',operation:'changeOwner',text:caller('AccessRestriction','AccessRestriction','address newOwner','changeOwner(newOwner)','address(1)'),
    refusal:{code:'UNMET_FUNCTIONAL_PREREQUISITES',message:/^Address numeric encoding lacks a supported visible address label$/}},
  {name:'SendingEther',contract:'SendEther',operation:'sendViaTransfer',text:caller('SendingEther','SendEther','address payable to','sendViaTransfer(to)','payable(address(1))'),
    refusal:{code:'UNMET_FUNCTIONAL_PREREQUISITES',message:/^unsupported address literal$/}},
  {name:'Todos',contract:'Todos',operation:'toggleCompleted',text:caller('Todos','Todos','uint256 index','toggleCompleted(index)','0'),
    refusal:{code:'UNMET_FUNCTIONAL_PREREQUISITES',message:/unknown ledger state \(unsupported persistent state reference\)/}},
];
// Originals whose every callable operation takes no argument: v1
// originalCalleeRefs needs a scenario parameter flowing into an argument.
// Each operation also fails the ledger-independence check with this detail.
const payable='payable original operation',money=m=>'monetary or external account operation '+m;
const parameterless={
  Fund:{'withdraw()':money('transfer')},
  SendContract:{'becomeRichest()':payable},
  SimpleAuction:{'auctionEnd()':money('transfer'),'bid()':payable,'withdraw()':money('send')},
  WithdrawalContract:{'becomeRichest()':payable,'withdraw()':money('transfer')},
};

test('published SolkeyBench fragment registers the three candidate callers; parameterless originals stay unmet',()=>{
  const fragment=JSON.parse(fs.readFileSync(path.join(perfDir,'workload-corpus/SolkeyBench.json'),'utf8'));
  assert.equal(fragment.family,family);assert.deepEqual(fragment.workloads.map(r=>r.input),candidates.map(c=>prefix+c.name+'.lean'));
  const d=W.discoverWorkloads();
  assert.ok(d.catalog.fragments.some(e=>e.family===family),'SolkeyBench fragment registered');
  assert.deepEqual(d.baseline.inputs.filter(e=>e.input.startsWith(prefix)).map(e=>e.input).sort(),inputs.map(n=>prefix+n+'.lean'));
  assert.deepEqual([...candidates.map(c=>c.name),...Object.keys(parameterless)].sort(),inputs);
  for(const c of candidates){
    assert.equal(fs.readFileSync(path.join(__dirname,c.name+'Caller.sol'),'utf8'),c.text,c.name+' published caller text');
    assert.equal(W.selectWorkloads(d,prefix+c.name+'.lean').length,1);
  }
  for(const name of Object.keys(parameterless))assert.throws(()=>W.selectWorkloads(d,prefix+name+'.lean'),e=>{
    assert.equal(e.code,'UNMET_WORKLOAD_PREREQUISITES');assert.deepEqual(e.missing,[{input:prefix+name+'.lean',reason:'no preparatory workload'}]);return true;});
  assert.deepEqual(fs.readdirSync(__dirname).filter(f=>f.endsWith('.sol')).sort(),candidates.map(c=>c.name+'Caller.sol').sort(),'only registered SolkeyBench workload sources');
});

function tree(t){
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'solkeybench-refusals-'));t.after(()=>fs.rmSync(root,{recursive:true,force:true}));
  for(const p of ['Solidity/Examples/Benchmark','tests/migration/solkey','tests/migration/solkey.pin.json','vscode/test/perf'])
    fs.cpSync(path.join(repository,p),path.join(root,p),{recursive:true});
  return {root,perf:path.join(root,'vscode/test/perf')};
}
async function compile(root,file){
  const {compileFixture}=await import(pathToFileURL(path.join(repository,'scripts/solc-ast.mjs')).href);
  const text=fs.readFileSync(file,'utf8');
  const compiled=compileFixture({args:['--source',file,'--out',path.join(root,'compiler.json'),'--no-wrapper','--project-root',root],analysisOnly:true,quiet:true});
  return language.index(text,compiled.rawAst,compiled.project?{asts:compiled.rawAsts,files:compiled.project.files,uri:pathToFileURL(file).href}:{uri:pathToFileURL(file).href});
}
const signature=f=>f.name+'('+f.parameters.parameters.map(p=>p.typeDescriptions.typeString).join(',')+')';

test('direct forwarding candidates pass checkRow but bindWorkload refuses each with its exact reason',async t=>{
  const {root,perf}=tree(t),base=loadManifest(perf),rows=[],indexes=new Map();
  for(const c of candidates){
    const rel=family+'/'+c.name+'Caller.sol',file=path.join(root,'vscode/test/editor-workloads',rel);
    fs.mkdirSync(path.dirname(file),{recursive:true});fs.writeFileSync(file,c.text);
    const index=await compile(root,file);indexes.set(c.name,index);
    const ref=n=>{const o=index.origins.get(n),r=path.relative(root,fileURLToPath(o.uri)).split(path.sep).join('/');
      return {source:r.startsWith('vscode/test/perf/')?{root:'baseline',path:r.slice('vscode/test/perf/'.length)}:{root:'workload',path:r.slice('vscode/test/editor-workloads/'.length)},
        sha256:sha256(o.text),id:n.id,src:n.src,nameSrc:n.nodeType==='FunctionCall'?(n.expression.memberLocation??n.expression.nameLocation??n.expression.src):(n.nameLocation??null),
        range:index.nodeRange(n),nameRange:index.nameRange(n.nodeType==='FunctionCall'?n.expression:n)};};
    const owner=n=>index.parents.get(n)?.name,defs=index.allNodes.filter(n=>n.nodeType==='FunctionDefinition');
    const fn=defs.filter(n=>n.name==='scenario'&&owner(n)===c.contract+'Workload'),original=defs.filter(n=>n.name===c.operation&&owner(n)===c.contract);
    assert.equal(fn.length,1);assert.equal(original.length,1);
    const call=index.allNodes.filter(n=>n.nodeType==='FunctionCall'&&n.expression?.referencedDeclaration===fn[0].id);
    const operation=index.allNodes.filter(n=>n.nodeType==='FunctionCall'&&n.expression?.referencedDeclaration===original[0].id);
    assert.equal(call.length,1);assert.equal(operation.length,1);
    const e=base.inputs.find(e=>e.input===prefix+c.name+'.lean'),h=sha256(fs.readFileSync(file));
    rows.push({input:e.input,baseline:Object.fromEntries(['inputRevision','inputSha256','fixture','fixtureSha256'].map(k=>[k,e[k]])),
      workload:{source:{root:'workload',path:rel},sha256:h},
      sources:[{source:{root:'workload',path:rel},sha256:h,role:'caller'},{source:{root:'baseline',path:e.fixture},sha256:e.fixtureSha256,role:'unchanged-baseline'}],
      scenario:{contract:c.contract+'Workload',signature:signature(fn[0]),definition:ref(fn[0]),call:ref(call[0])},
      originalCalleeRefs:[{contract:c.contract,signature:signature(original[0]),call:ref(operation[0]),definition:ref(original[0]),scenarioParameter:ref(fn[0].parameters.parameters[0]),argumentIndex:0}]});
  }
  // The published rows are exactly these compiler-derived candidate rows.
  assert.deepEqual(rows,JSON.parse(fs.readFileSync(path.join(perfDir,'workload-corpus',family+'.json'),'utf8')).workloads);
  const bytes=JSON.stringify({schemaVersion:1,family,workloads:rows});
  fs.writeFileSync(path.join(perf,'workload-corpus',family+'.json'),bytes);
  fs.writeFileSync(path.join(perf,'workload-manifest.json'),JSON.stringify({schemaVersion:1,corpusRevision:base.corpusRevision,fragments:[{family,path:'workload-corpus/'+family+'.json',sha256:sha256(bytes)}]}));
  const d=W.discoverWorkloads(root,perf);assert.equal(d.rows.length,candidates.length);
  for(const c of candidates){
    const s=W.selectWorkloads(d,prefix+c.name+'.lean')[0];
    assert.throws(()=>W.bindWorkload(s,indexes.get(c.name)),e=>{assert.equal(e.code,c.refusal.code);assert.match(e.message,c.refusal.message);return true;},c.name);
  }
});

test('parameterless originals offer no argument link and refuse unknown ledger state',async t=>{
  const {root,perf}=tree(t);
  for(const [name,expected] of Object.entries(parameterless)){
    const index=await compile(root,path.join(perf,'fixtures',family,name+'.sol'));
    const defs=index.allNodes.filter(n=>n.nodeType==='FunctionDefinition'&&n.kind==='function');
    assert.deepEqual(defs.map(signature).sort(),Object.keys(expected).sort(),name+' callable operations');
    for(const fn of defs)assert.throws(()=>W.assertLedgerIndependent(index,fn,prefix+name+'.lean'),e=>{
      assert.equal(e.code,'UNMET_FUNCTIONAL_PREREQUISITES');assert.equal(e.missing[0].reason,'unknown ledger state');assert.equal(e.missing[0].detail,expected[signature(fn)]);return true;},name+'.'+fn.name);
  }
});
