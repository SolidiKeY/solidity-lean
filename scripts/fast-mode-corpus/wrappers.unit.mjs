import test from 'node:test';
import assert from 'node:assert/strict';
import {syntheticReport, wrapper} from './wrappers.mjs';
const sample={module:'Solidity.Examples.Benchmark.Counter',contract:'Solidity.Examples.Benchmark.Counter.Counter',hasReport:false,constructor:true,functions:[{name:'inc',skip:false},{name:'dec',skip:true}],report:[]};
test('synthesizes report once from original contract data and preserves skip and constructor',()=>{
  const s=syntheticReport(sample);
  assert.match(s,/\.funs\.zipIdx/); assert.match(s,/entry\.2\.spec\.skip then \.skip else \.specified/);
  assert.match(s,/__corpus_tail_sentinel/); assert.match(s,/\.ctor with/); assert.match(s,/sourceId := -1/);
  assert.equal(s,syntheticReport(sample));
});
test('retains imported report and emits selected wrapper commands',()=>{
  const imported={...sample,hasReport:true,report:[{name:'inc',sourceId:10}]};
  assert.equal(syntheticReport(imported),'');
  assert.match(wrapper(imported,{mode:'certified',index:2,output:'/tmp/test.json'}),/#solkey_test .* from 2 count 1 counterexamples to "\/tmp\/test.json"/);
  assert.match(wrapper(sample,{mode:'native',sourceId:1}),/#fast_export /);
  assert.match(wrapper(sample,{mode:'extended',sourceId:-1,ids:[-1],output:'/tmp/x'}),/#fast_meta .* ids "\[-1\]"/);
});
test('rejects unsafe names, duplicate functions/ids, and invalid arguments',()=>{
  assert.throws(()=>wrapper({...sample,module:'Solidity.Examples.Benchmark.X\n#eval 1'},{mode:'native'}));
  assert.throws(()=>wrapper({...sample,functions:[{name:'x',skip:false},{name:'x',skip:true}]},{mode:'native'}));
  assert.throws(()=>wrapper(sample,{mode:'extended',ids:[1,1],output:'/tmp/x'}));
  assert.throws(()=>wrapper(sample,{mode:'certified',index:-1,output:'/tmp/x'}));
  assert.throws(()=>wrapper(sample,{mode:'listing',output:'/tmp/x\n#check'}));
});

test('isolates handwritten functions after assigning stable source IDs',()=>{
  const report=syntheticReport(sample,2);
  assert.match(report,/sourceId == \(2 : Int\)/);
  assert.match(report,/index \+ 1/);
  assert.match(syntheticReport(sample,-1),/sourceId == \(-1 : Int\)/);
  assert.throws(()=>syntheticReport(sample,3),/unknown selected/);
  assert.throws(()=>wrapper(sample,{mode:'native'}),/requires a selected/);
  assert.throws(()=>wrapper(sample,{mode:'extended',sourceId:2,ids:[1],output:'/tmp/x'}),/own source ID/);
  assert.throws(()=>wrapper(sample,{mode:'certified',sourceId:2,index:1,output:'/tmp/x'}),/index zero/);
});

test('handwritten commands omit the classifier sentinel from selected output',()=>{
  assert.match(wrapper(sample,{mode:'listing',output:'/tmp/x'}),/#solkey_test .* from 1 listing/);
  assert.match(wrapper(sample,{mode:'certified',sourceId:2,index:0,output:'/tmp/x'}),/#solkey_test .* from 1 count 1/);
});

test('full handwritten native report shares one export without weakening selection',()=>{
  const a=wrapper(sample,{mode:'native',sourceId:1,fullReport:true});
  const b=wrapper(sample,{mode:'native',sourceId:2,fullReport:true});
  assert.equal(a,b);assert.doesNotMatch(a,/sourceId ==/);
  assert.throws(()=>wrapper(sample,{mode:'certified',sourceId:1,index:0,output:'/tmp/x',fullReport:true}),/only for handwritten native/);
});
