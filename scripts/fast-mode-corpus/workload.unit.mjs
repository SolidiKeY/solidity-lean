import test from 'node:test';
import assert from 'node:assert/strict';
import {planWorkload} from './workload.mjs';
const module='Solidity.Examples.Benchmark.C', name=module+'.C';
const getter={name:'solcGetter4',skip:false,sourceDecl:{getter:true,declaration:4,name:'owner',signature:'owner()'}};
const contract={module,contract:name,hasReport:true,constructor:true,functions:[getter],report:[
  {name:'constructor',sourceName:'constructor',sourceSignature:'constructor()',params:[],sourceId:5,status:'elaborated',tag:'specified',reason:''}]};
const listing=[{sourceId:5,function:'constructor',signature:'constructor()',tag:'specified',status:'ready',reading:'solc',invalidSpecification:false}];
const plan=(c=contract,rows=listing,modules=[module])=>planWorkload({modules,contracts:[c]},new Map([[name,rows]]));
test('retains report rows and adds every unreported getter',()=>{
  const jobs=plan();assert.deepEqual(jobs.map(j=>[j.kind,j.row.sourceId]),[['source-report',5],['synthetic-getter',4]]);
  assert.equal(jobs[1].row.signature,'owner()');
});
test('fails on omitted modules, non-getter omissions and duplicate identities',()=>{
  assert.throws(()=>plan(contract,listing,[module,module+'.Other']),/uncovered modules/);
  assert.throws(()=>plan({...contract,functions:[{name:'lost',skip:false,sourceDecl:null}]}),/uncovered modeled/);
  assert.throws(()=>plan({...contract,functions:[getter,{...getter}]}),/duplicate|ambiguous/);
  assert.throws(()=>plan({...contract,report:[]},[]),/uncovered constructor/);
  const other={...contract.report[0],sourceId:6};
  assert.throws(()=>plan({...contract,report:[contract.report[0],other]},[listing[0],{...listing[0],sourceId:6}]),/duplicate imported report name/);
});
