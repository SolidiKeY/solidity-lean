import test from 'node:test';
import assert from 'node:assert/strict';
import {assertNativeIdentity,attestWithRebuild,runNativeFunction} from './native.mjs';
const contract={module:'Solidity.Examples.Benchmark.Counter',contract:'Solidity.Examples.Benchmark.Counter.Counter',
  hasReport:false,constructor:false,functions:[{name:'inc',skip:false},{name:'hidden',skip:true}],report:[]};
const request={sourceId:1,function:'inc',signature:'inc()',tag:'specified',reading:'solc'};
const run=(change={})=>runNativeFunction({root:process.cwd(),contract,request,...change});
test('native requests cannot select a sentinel, skipped, missing or different function',()=>{
  for(const bad of [{...request,sourceId:0}, {...request,sourceId:-1,function:'constructor'},
    {...request,sourceId:2,function:'hidden'}, {...request,function:'other'},
    {...request,reading:'clean'}, {...request,tag:'internal'}, {...request,signature:''}]) assert.throws(()=>run({request:bad}),/eligible/);
  assert.throws(()=>run({contract:{...contract,hasReport:true}}),/imported/);
});
test('native runner refuses unpinned runtime overrides before execution',()=>{
  const old=process.env.LD_PRELOAD;process.env.LD_PRELOAD='/untrusted';
  try {assert.throws(()=>run(),/unpinned native override/);}
  finally {if(old===undefined)delete process.env.LD_PRELOAD;else process.env.LD_PRELOAD=old;}
});

test('native verdict must retain the expected signature and tag',()=>{
  assert.doesNotThrow(()=>assertNativeIdentity({signature:'inc()',tag:'specified'},request));
  assert.throws(()=>assertNativeIdentity({signature:'inc(uint256)',tag:'specified'},request),/signature or tag/);
  assert.throws(()=>assertNativeIdentity({signature:'inc()',tag:'box'},request),/signature or tag/);
});

test('stale cache is rebuilt once and a second attestation is mandatory',()=>{
  let checks=0, builds=0;
  assert.equal(attestWithRebuild(()=>{if(++checks===1)throw new Error('stale');return 'ok';},()=>{builds++;}),'ok');
  assert.equal(checks,2);assert.equal(builds,1);
  assert.throws(()=>attestWithRebuild(()=>{throw new Error('still stale');},()=>{}),/still stale/);
  assert.throws(()=>attestWithRebuild(()=>{throw new Error('stale');},()=>{throw new Error('build failed');}),/build failed/);
});

test('getter request IDs and source identities must match the retained model',()=>{
  const getter={name:'solcGetter4',skip:false,sourceDecl:{declaration:4,name:'owner',signature:'owner()',getter:true}};
  const c={...contract,hasReport:true,functions:[getter],report:[]};
  const req={sourceId:4,function:'owner',signature:'owner()',tag:'specified',reading:'solc'};
  assert.throws(()=>run({contract:c,getter:'solcGetter4',request:{...req,sourceId:5}}),/identity mismatch/);
  assert.throws(()=>run({contract:c,getter:'solcGetter4',request:{...req,function:'other'}}),/eligible/);
});
