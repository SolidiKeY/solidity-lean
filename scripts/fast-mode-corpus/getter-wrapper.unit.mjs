import test from 'node:test';
import assert from 'node:assert/strict';
import {getterIdentity,getterWrapper} from './getter-wrapper.mjs';
const contract={module:'Solidity.Examples.Benchmark.Defi.StakingPool',contract:'Solidity.Examples.Benchmark.Defi.StakingPool.StakingRewards',hasReport:true,constructor:true,
  functions:[{name:'balanceOf',skip:false,sourceDecl:{declaration:42,name:'balanceOf',signature:'balanceOf(address)',getter:true}}],
  report:[{name:'stake',sourceId:50,sourceSignature:'stake(uint256)'}]};
test('ties synthetic getter to retained source identity and actual parameters',()=>{
  const identity=getterIdentity(contract,'balanceOf');assert.equal(identity.sourceId,42);
  const lean=getterWrapper(contract,'balanceOf',{mode:'listing',output:'/tmp/result.json'});
  assert.match(lean,/def «FastModeCorpus».«Getter_42» : Solidity\.Contract :=/);
  assert.match(lean,/#guard match Solidity\.Semantics\.lookupBy "balanceOf"/);
  assert.match(lean,/!decl\.spec\.skip && info\.declaration == some \(42 : Int\)/);
  assert.match(lean,/info\.signature == some "balanceOf\(address\)"/);
  assert.match(lean,/match info\.callable with \| \.getter _ => true/);
  assert.match(lean,/sourceName := "balanceOf", sourceSignature := "balanceOf\(address\)", sourceId := 42, tag := \.specified/);
  assert.match(lean,/params := \(\(Solidity\.Semantics\.lookupBy "balanceOf" .*\.funs\)\.map fun d => d\.params\.map/);
  assert.match(lean,/#solkey_test .* from 1 count 1 listing to/);
  assert.equal(lean,getterWrapper(contract,'balanceOf',{mode:'listing',output:'/tmp/result.json'}));
});
test('emits each existing frontend mode and keeps sentinel unselected',()=>{
  assert.match(getterWrapper(contract,'balanceOf',{mode:'native',sourceId:42}),/#fast_export «FastModeCorpus».«Getter_42»/);
  assert.match(getterWrapper(contract,'balanceOf',{mode:'certified',sourceId:42,index:0,output:'/tmp/x'}),/from 1 count 1 counterexamples/);
  for (const [mode,command] of [['readings','fast_readings'],['extended','fast_meta']])
    assert.match(getterWrapper(contract,'balanceOf',{mode,ids:[42],output:'/tmp/x'}),new RegExp(`#${command} .* ids "\\[42\\]"`));
});
test('rejects spoofed, duplicate, already reported, invalid and skipped getters',()=>{
  assert.throws(()=>getterIdentity(contract,'notPresent'));
  assert.throws(()=>getterIdentity({...contract,hasReport:false},'balanceOf'));
  assert.throws(()=>getterIdentity({...contract,functions:[{...contract.functions[0],skip:true}]},'balanceOf'));
  assert.throws(()=>getterIdentity({...contract,functions:[{...contract.functions[0],sourceDecl:{...contract.functions[0].sourceDecl,declaration:-1}}]},'balanceOf'));
  assert.throws(()=>getterIdentity({...contract,functions:[{...contract.functions[0],sourceDecl:{...contract.functions[0].sourceDecl,name:'other'}}]},'balanceOf'));
  assert.throws(()=>getterIdentity({...contract,functions:[{...contract.functions[0],sourceDecl:{...contract.functions[0].sourceDecl,signature:'balanceOf(address))evil('}}]},'balanceOf'));
  assert.throws(()=>getterIdentity({...contract,functions:[{...contract.functions[0],sourceDecl:{...contract.functions[0].sourceDecl,signature:'balanceOf()(address)'}}]},'balanceOf'));
  assert.throws(()=>getterIdentity({...contract,report:[...contract.report,{name:'mangled',sourceName:'balanceOf',sourceId:52,sourceSignature:''}]},'balanceOf'));
  assert.throws(()=>getterIdentity({...contract,functions:[contract.functions[0],{name:'dup',skip:false,sourceDecl:contract.functions[0].sourceDecl}]},'balanceOf'));
  assert.throws(()=>getterIdentity({...contract,report:[...contract.report,{name:'other',sourceId:42,sourceSignature:'other()'}]},'balanceOf'));
  assert.throws(()=>getterIdentity({...contract,report:[...contract.report,{name:'other',sourceId:51,sourceSignature:'balanceOf(address)'}]},'balanceOf'));
});
test('rejects wrong selected ID, malformed requests, and unsafe output',()=>{
  assert.throws(()=>getterWrapper(contract,'balanceOf',{mode:'native',sourceId:43}));
  assert.throws(()=>getterWrapper(contract,'balanceOf',{mode:'certified',index:1,output:'/tmp/x'}));
  assert.throws(()=>getterWrapper(contract,'balanceOf',{mode:'readings',ids:[43],output:'/tmp/x'}));
  assert.throws(()=>getterWrapper(contract,'balanceOf',{mode:'extended',ids:[42,42],output:'/tmp/x'}));
  assert.throws(()=>getterWrapper(contract,'balanceOf',{mode:'listing',output:'/tmp/x\n#check'}));
});
