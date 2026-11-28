import test from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync,readFileSync,rmSync,writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {createCertifiedRunner,validateListing} from './certified.mjs';
const contract={module:'Solidity.Examples.Benchmark.Counter',contract:'Solidity.Examples.Benchmark.Counter.Counter',hasReport:false,constructor:true,functions:[{name:'inc',skip:false},{name:'dec',skip:true}],report:[]};
const listed=[{sourceId:1,function:'inc',signature:'inc()',tag:'specified',status:'ready',reading:'solc',invalidSpecification:false},
 {sourceId:2,function:'dec',signature:'dec()',tag:'skip',status:'skip',reading:'solc',invalidSpecification:false},
 {sourceId:-1,function:'constructor',signature:'constructor()',tag:'specified',status:'ready',reading:'solc',invalidSpecification:false}];
function fixture(fn) {const dir=mkdtempSync(join(tmpdir(),'certified-unit-'));try {fn(dir);} finally {rmSync(dir,{recursive:true,force:true});}}
function runner(dir,mutate=()=>{}) {return createCertifiedRunner({scratchParent:dir,execute:({source,output,request})=>{
  const input=readFileSync(source,'utf8'); assert.match(input,/#solkey_test/);
  const rows=request.mode==='listing'?listed:listed.filter(row=>row.sourceId===request.sourceId).map(row=>({...row,status:row.status==='ready'?'proved':row.status,reason:''}));
  mutate(rows,request);writeFileSync(output,JSON.stringify(rows));
}});}
test('lists exact inventory and verifies each function including skip and constructor',()=>fixture(dir=>{
  const r=runner(dir),rows=r.list(contract), results=r.check(contract,rows,new Map([[1,'solc'],[-1,'solc']]));
  assert.equal(results.length,3); assert.deepEqual(results.map(row=>row.status),['proved','skip','proved']);
  assert.ok(results.every(row=>row.verification==='certified'));
}));
test('rejects missing or reordered inventory and duplicate identities',()=>{
  assert.throws(()=>validateListing(contract,listed.slice(0,2)),/count/);
  assert.throws(()=>validateListing(contract,[listed[1],listed[0],listed[2]]),/identity/);
  assert.throws(()=>validateListing(contract,[listed[0],listed[0],listed[2]]),/listing row/);
});
test('rejects wrong rows, errors, incomplete readings and proof mode markers',()=>fixture(dir=>{
  for (const mutate of [(rows,req)=>{if(req.mode!=='listing')rows[0].status='error';},
    (rows,req)=>{if(req.mode!=='listing')rows[0].signature='wrong()';},
    (rows,req)=>{if(req.mode!=='listing')rows[0].verification='native';}]) {
    const r=runner(dir,mutate), l=r.list(contract);
    assert.throws(()=>r.check(contract,l,new Map([[1,'solc'],[-1,'solc']])));
  }
  const r=runner(dir);assert.throws(()=>r.check(contract,r.list(contract),new Map([[1,'solc']])),/readings/);
}));
test('ignores checkpoint output when Lean fails or times out',()=>fixture(dir=>{
  const r=createCertifiedRunner({scratchParent:dir,execute:({output})=>{writeFileSync(output,JSON.stringify(listed));throw new Error('timed out');}});
  assert.throws(()=>r.list(contract),/timed out/);
}));
test('retains imported report order and source signatures',()=>{
  const imported={...contract,constructor:false,functions:[],hasReport:true,report:[{name:'mangled',sourceName:'real',sourceSignature:'real(uint256)',params:[['x','uint256']],sourceId:5,status:'elaborated',tag:'specified',reason:''}]};
  const rows=[{sourceId:5,function:'real',signature:'real(uint256)',tag:'specified',status:'ready',reading:'solc',invalidSpecification:false}];
  assert.deepEqual(validateListing(imported,rows),rows);assert.throws(()=>validateListing(imported,[{...rows[0],function:'mangled'}]),/identity/);
});
test('selects imported overloads by report index and retains admission refusals',()=>fixture(dir=>{
  const imported={...contract,constructor:false,functions:[],hasReport:true,report:[
    {name:'f_1',sourceName:'f',sourceSignature:'f(uint256)',params:[['x','uint256']],sourceId:7,status:'elaborated',tag:'specified',reason:''},
    {name:'f_2',sourceName:'f',sourceSignature:'f(address)',params:[['x','address']],sourceId:8,status:'unsupported',tag:'specified',reason:'unsupported input'}]};
  const rows=[{sourceId:7,function:'f',signature:'f(uint256)',tag:'specified',status:'ready',reading:'solc',invalidSpecification:false},
    {sourceId:8,function:'f',signature:'f(address)',tag:'specified',status:'unsupported',reading:'solc',invalidSpecification:false}];
  const seen=[];
  const r=createCertifiedRunner({scratchParent:dir,execute:({source,output,request})=>{
    if(request.mode==='listing') {writeFileSync(output,JSON.stringify(rows));return;}
    seen.push(request.index);assert.match(readFileSync(source,'utf8'),new RegExp(`from ${request.index} count 1`));
    writeFileSync(output,JSON.stringify([{...rows[request.index],status:request.index?'unsupported':'pending',reason:''}]));
  }});
  const result=r.check(imported,r.list(imported),new Map([[7,'solc']]));
  assert.deepEqual(seen,[0,1]);assert.deepEqual(result.map(row=>row.status),['pending','unsupported']);
}));

test('an explicitly empty handwritten contract has no verification rows',()=>fixture(dir=>{
  const empty={...contract,constructor:false,functions:[]};
  const r=createCertifiedRunner({scratchParent:dir,execute:()=>{throw new Error('unexpected Lean call');}});
  assert.deepEqual(r.list(empty),[]);
  assert.deepEqual(r.check(empty,[],new Map()),[]);
}));

test('ready verdicts and certified refutation metadata fail closed',()=>fixture(dir=>{
  for(const status of ['skip','skipped','internal','excluded']) {
    const r=runner(dir,(rows,req)=>{if(req.mode!=='listing' && req.sourceId===1)rows[0].status=status;});
    assert.throws(()=>r.check(contract,r.list(contract),new Map([[1,'solc'],[-1,'solc']])),/invalid verdict/);
  }
  const witness={certified:true,goalKind:'fmlValid',certificateDeclaration:'C.inc.refuted',arguments:[],axioms:[]};
  for(const value of [undefined,{...witness,certified:false},{...witness,goalKind:'wrong'},
      {...witness,certificateDeclaration:'C.inc'}, {...witness,arguments:null}, {...witness,axioms:['sorryAx']}]) {
    const r=runner(dir,(rows,req)=>{if(req.mode!=='listing' && req.sourceId===1){rows[0].status='refuted';if(value!==undefined)rows[0].counterexample=value;}});
    assert.throws(()=>r.check(contract,r.list(contract),new Map([[1,'solc'],[-1,'solc']])),/invalid certified refutation/);
  }
  const valid=runner(dir,(rows,req)=>{if(req.mode!=='listing' && req.sourceId===1){rows[0].status='refuted';rows[0].counterexample=witness;}});
  assert.equal(valid.check(contract,valid.list(contract),new Map([[1,'solc'],[-1,'solc']]))[0].status,'refuted');
  const stray=runner(dir,(rows,req)=>{if(req.mode!=='listing' && req.sourceId===1)rows[0].counterexample=witness;});
  assert.throws(()=>stray.check(contract,stray.list(contract),new Map([[1,'solc'],[-1,'solc']])),/unexpected witness/);
}));

test('single-function checks preserve the selected row',()=>fixture(dir=>{
  const r=runner(dir), rows=r.list(contract), readings=new Map([[1,'solc'],[-1,'solc']]);
  assert.equal(r.checkOne(contract,rows,readings,0).function,'inc');
  assert.equal(r.checkOne(contract,rows,new Map([[1,'solc']]),0).function,'inc');
  assert.throws(()=>r.checkOne(contract,rows,new Map(),0),/missing selected/);
  assert.equal(r.checkOne(contract,rows,readings,2).function,'constructor');
  assert.throws(()=>r.checkOne(contract,rows,readings,3),/invalid single-function/);
}));

const importedGetter={module:'Solidity.Examples.Benchmark.Defi.StakingPool',contract:'Solidity.Examples.Benchmark.Defi.StakingPool.StakingRewards',hasReport:true,constructor:false,
  functions:[{name:'balanceOf_model',skip:false,sourceDecl:{declaration:42,name:'balanceOf',signature:'balanceOf(address)',getter:true}}],
  report:[{name:'stake',sourceName:'stake',sourceSignature:'stake(uint256)',params:[['x','uint256']],sourceId:50,status:'elaborated',tag:'specified',reason:''}]};
const getterListing={sourceId:42,function:'balanceOf',signature:'balanceOf(address)',tag:'specified',status:'ready',reading:'solc',invalidSpecification:false};
function getterRunner(dir,mutate=()=>{}) {return createCertifiedRunner({scratchParent:dir,execute:({source,output,request,modelName})=>{
  assert.equal(modelName,'balanceOf_model');
  const lean=readFileSync(source,'utf8');assert.match(lean,/#guard match Solidity\.Semantics\.lookupBy "balanceOf_model"/);
  assert.match(lean,/from 1 count 1/);
  const row={...getterListing,...(request.mode==='listing'?{}:{status:'proved',reason:''})};
  mutate(row,request);writeFileSync(output,JSON.stringify([row]));
}});}
test('lists and checks a modeled getter as a synthetic specified obligation',()=>fixture(dir=>{
  const r=getterRunner(dir), listing=r.listGetter(importedGetter,'balanceOf_model');
  assert.equal(listing.length,1);assert.equal(listing[0].obligationKind,'synthetic-getter');
  const result=r.checkGetter(importedGetter,'balanceOf_model',listing,new Map([[42,'solc']]));
  assert.equal(result.status,'proved');assert.equal(result.verification,'certified');assert.equal(result.obligationKind,'synthetic-getter');
}));
test('getter checks reject identity, reading, status and refutation faults',()=>fixture(dir=>{
  for (const mutate of [row=>{row.sourceId=43;},row=>{row.function='wrong';},row=>{row.signature='balanceOf(uint256)';},row=>{row.tag='box';},row=>{row.status='unsupported';},row=>{row.reading='clean';},row=>{row.invalidSpecification=true;}]) {
    const r=getterRunner(dir,(row,request)=>{if(request.mode==='listing')mutate(row);});
    assert.throws(()=>r.listGetter(importedGetter,'balanceOf_model'),/getter listing identity/);
  }
  const r=getterRunner(dir),listing=r.listGetter(importedGetter,'balanceOf_model');
  assert.throws(()=>r.checkGetter(importedGetter,'balanceOf_model',listing,new Map([[42,'clean']])),/solc reading/);
  assert.throws(()=>r.checkGetter(importedGetter,'balanceOf_model',[{...listing[0],obligationKind:'source'}],new Map([[42,'solc']])),/getter listing identity/);
  const bad=getterRunner(dir,(row,request)=>{if(request.mode==='certified'){row.status='refuted';row.counterexample={certified:false};}});
  assert.throws(()=>bad.checkGetter(importedGetter,'balanceOf_model',bad.listGetter(importedGetter,'balanceOf_model'),new Map([[42,'solc']])),/invalid certified refutation/);
}));
test('getter executor failures never accept partial checkpoints',()=>fixture(dir=>{
  const r=createCertifiedRunner({scratchParent:dir,execute:({output})=>{writeFileSync(output,JSON.stringify([getterListing]));throw new Error('timed out');}});
  assert.throws(()=>r.listGetter(importedGetter,'balanceOf_model'),/timed out/);
}));

test('frontend error detail remains visible without accepting a verdict',()=>fixture(dir=>{
  const r=runner(dir,(rows,req)=>{if(req.mode!=='listing' && req.sourceId===1){rows[0].status='error';rows[0].reason='original heartbeat budget exhausted';}});
  assert.throws(()=>r.checkOne(contract,r.list(contract),new Map([[1,'solc']]),0),/invalid verdict.*original heartbeat budget exhausted/);
}));
