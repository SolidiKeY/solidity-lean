import test from 'node:test';
import assert from 'node:assert/strict';
import {syntheticReport, wrapper} from './wrappers.mjs';
const sample={module:'Solidity.Examples.Benchmark.Counter',contract:'Solidity.Examples.Benchmark.Counter.Counter',hasReport:false,constructor:true,functions:[{name:'inc',skip:false},{name:'dec',skip:true}],report:[]};
test('synthesizes report once from original contract data and preserves skip and constructor',()=>{
  const s=syntheticReport(sample);
  assert.match(s,/\.funs\.zipIdx/); assert.match(s,/entry\.2\.spec\.skip then \.skip else \.specified/);
  assert.match(s,/\.ctor with/); assert.match(s,/sourceId := -1/);
  assert.equal(s,syntheticReport(sample));
});
test('retains imported report and emits selected wrapper commands',()=>{
  const imported={...sample,hasReport:true,report:[{name:'inc',sourceId:10}]};
  assert.equal(syntheticReport(imported),'');
  assert.match(wrapper(imported,{mode:'certified',index:2,output:'/tmp/test.json'}),/#solkey_test .* from 2 count 1 counterexamples to "\/tmp\/test.json"/);
  assert.match(wrapper(sample,{mode:'native'}),/#fast_export /);
  assert.match(wrapper(sample,{mode:'extended',ids:[-1,5],output:'/tmp/x'}),/#fast_meta .* ids "\[-1,5\]"/);
});
test('rejects unsafe names, duplicate functions/ids, and invalid arguments',()=>{
  assert.throws(()=>wrapper({...sample,module:'Solidity.Examples.Benchmark.X\n#eval 1'},{mode:'native'}));
  assert.throws(()=>wrapper({...sample,functions:[{name:'x',skip:false},{name:'x',skip:true}]},{mode:'native'}));
  assert.throws(()=>wrapper(sample,{mode:'extended',ids:[1,1],output:'/tmp/x'}));
  assert.throws(()=>wrapper(sample,{mode:'certified',index:-1,output:'/tmp/x'}));
  assert.throws(()=>wrapper(sample,{mode:'listing',output:'/tmp/x\n#check'}));
});
