import test from 'node:test';
import assert from 'node:assert/strict';
import {planCorpus} from './plan.mjs';

const contract=(name)=>({module:`Solidity.Examples.Benchmark.${name}`,contract:`${name}.C`,hasReport:false,report:[],constructor:false,functions:[{name:'f',skip:false,sourceDecl:null}]});
const listing=[{sourceId:1,function:'f',signature:'f()',tag:'specified',status:'ready',reading:'solc',invalidSpecification:false}];
test('continues after a listing failure and reports missing modules',async()=>{
  const a=contract('A'),b=contract('B');
  const result=await planCorpus({modules:[a.module,b.module,'Solidity.Examples.Benchmark.Missing'],contracts:[a,b]},
    {list:c=>{if(c===a)throw Error('broken');return listing;},listGetter:()=>{throw Error('unexpected');}});
  assert.equal(result.jobs.length,1);assert.equal(result.jobs[0].contract,b);
  assert.match(result.findings.join('\n'),/A.C: listing failed: broken/);
  assert.match(result.findings.join('\n'),/Missing: no discovered contract/);
});
test('empty contracts are valid but an empty corpus cannot pass',async()=>{
  const c={...contract('Empty'),functions:[]};
  const result=await planCorpus({modules:[c.module],contracts:[c]},{list:()=>[],listGetter:()=>[]});
  assert.deepEqual(result.findings,['empty corpus workload']);
});

test('rejects duplicate contracts, modules and unexpected modules',async()=>{
  const c=contract('A'), opts={list:()=>listing,listGetter:()=>[]};
  await assert.rejects(planCorpus({modules:[c.module,c.module],contracts:[c]},opts),/duplicate corpus module/);
  await assert.rejects(planCorpus({modules:[c.module],contracts:[c,c]},opts),/duplicate corpus contract/);
  await assert.rejects(planCorpus({modules:['Other'],contracts:[c]},opts),/unexpected module/);
});
