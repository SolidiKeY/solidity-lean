import test from 'node:test';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdtempSync,readFileSync,rmSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {tmpdir} from 'node:os';
import {createMetaRunner} from './meta.mjs';
const sha=p=>createHash('sha256').update(readFileSync(p)).digest('hex');
const contract={module:'Solidity.Examples.Benchmark.Counter',contract:'Solidity.Examples.Benchmark.Counter.Counter',hasReport:false,constructor:false,functions:[{name:'inc',skip:false}],report:[]};
const listing=[{sourceId:1,function:'inc',signature:'inc()',tag:'specified',status:'ready',reading:'solc',invalidSpecification:false}];
const requests=[{sourceId:1,function:'inc',reading:'solc'}],nonce='a'.repeat(32);
function fixture(fn) {
  const dir=mkdtempSync(join(tmpdir(),'meta-unit-'));
  try {
    const benchmark=join(dir,'bench.olean'),source=join(dir,'bench.lean'),pluginInput=join(dir,'plugin.olean'),plugin=join(dir,'plugin.so');
    for(const file of [benchmark,source,pluginInput,plugin]) writeFileSync(file,file);
    const before={identity:'b'.repeat(64),plugin,files:{[pluginInput]:sha(pluginInput)}};
    const options={scratchParent:dir,expectedImports:['Solidity.Tools.FastMode.Meta',contract.module],
      expectedImportArts:{'Solidity.Tools.FastMode.Meta':[pluginInput],[contract.module]:[benchmark]},
      expectedExtraFiles:{[benchmark]:sha(benchmark),[source]:sha(source)},build:()=>before,nonceFactory:()=>nonce,
      executor:{setup:()=>({importArts:{'Solidity.Tools.FastMode.Meta':[pluginInput],[contract.module]:[benchmark]}}),
        run:({output,mode,nonce:challenge})=>{
          if(mode==='readings') {writeFileSync(output,JSON.stringify([{sourceId:1,reading:'solc'}]));return '';}
          writeFileSync(output,JSON.stringify([{sourceId:1,function:'inc',signature:'inc()',tag:'specified',reading:'solc',verification:'native',status:'proved',nativeStrategy:'sol_prove'}]));
          return `FAST_META_C ${challenge} command\nFAST_META_C ${challenge} sol_prove\n`;
        }}};
    fn({dir,benchmark,source,pluginInput,plugin,before,options});
  } finally {rmSync(dir,{recursive:true,force:true});}
}
test('accepts independently pinned artifacts and existing decoders',()=>fixture(({options})=>{
  const runner=createMetaRunner(options);
  assert.deepEqual(runner.readings(contract,listing,requests),[{sourceId:1,reading:'solc'}]);
  assert.equal(runner.extended(contract,listing,requests)[0].status,'proved');
}));
test('rejects missing, duplicate, wrong-name or non-ready requests',()=>fixture(({options})=>{
  const r=createMetaRunner(options);
  assert.throws(()=>r.extended(contract,listing,[]));
  assert.throws(()=>r.extended(contract,listing,[...requests,...requests]));
  assert.throws(()=>r.extended(contract,listing,[{...requests[0],function:'bad'}]));
  assert.throws(()=>r.extended(contract,[{...listing[0],status:'skip'}],requests));
}));
test('rejects imports outside exact independent closure and unattested paths',()=>fixture(({options,benchmark})=>{
  options.executor.setup=()=>({importArts:{'Solidity.Tools.FastMode.Meta':[benchmark],[contract.module]:[benchmark], 'Solidity.Extra':[benchmark]}});
  assert.throws(()=>createMetaRunner(options).extended(contract,listing,requests),/closure mismatch/);
  options.executor.setup=()=>({importArts:{'Solidity.Tools.FastMode.Meta':[benchmark],[contract.module]:[benchmark]}});
  options.expectedExtraFiles={};assert.throws(()=>createMetaRunner(options),/missing benchmark snapshot/);
}));
test('rejects missing nonce probe and altered native strategy',()=>fixture(({options})=>{
  options.executor.run=({output})=>{writeFileSync(output,JSON.stringify([{sourceId:1,function:'inc',signature:'inc()',tag:'specified',reading:'solc',verification:'native',status:'proved',nativeStrategy:'sol_prove'}]));return '';};
  assert.throws(()=>createMetaRunner(options).extended(contract,listing,requests),/compiled extended command/);
}));
test('rejects artifact or plugin changes across the call',()=>fixture(({options,benchmark,before})=>{
  const run=options.executor.run;
  options.executor.run=args=>{const out=run(args);writeFileSync(benchmark,'changed');return out;};
  assert.throws(()=>createMetaRunner(options).extended(contract,listing,requests),/snapshot changed/);
  writeFileSync(benchmark,benchmark);let calls=0;
  options.executor.run=run;options.build=()=>({...before,identity:(++calls===1?'b':'c').repeat(64)});
  assert.throws(()=>createMetaRunner(options).extended(contract,listing,requests),/plugin changed/);
}));
test('propagates timeouts even when output exists',()=>fixture(({options})=>{
  options.executor.run=({output})=>{writeFileSync(output,'[]');throw new Error('timed out');};
  assert.throws(()=>createMetaRunner(options).extended(contract,listing,requests),/timed out/);
}));
test('rejects module-to-artifact substitution even for individually attested files',()=>fixture(({options,benchmark,pluginInput})=>{
  options.executor.setup=()=>({importArts:{'Solidity.Tools.FastMode.Meta':[benchmark],[contract.module]:[pluginInput]}});
  assert.throws(()=>createMetaRunner(options).extended(contract,listing,requests),/paired import artifacts mismatch/);
}));
test('preserves existing imported reports and selects exact imported IDs',()=>fixture(({options})=>{
  const imported={...contract,hasReport:true,functions:[],report:[{name:'mangled',sourceName:'f',sourceSignature:'f(uint256)',params:[['x','uint256']],sourceId:7,status:'elaborated',tag:'specified',reason:''}]};
  const listed=[{sourceId:7,function:'f',signature:'f(uint256)',tag:'specified',status:'ready',reading:'solc',invalidSpecification:false}];
  options.executor.run=({source,output,nonce:challenge})=>{
    const lean=readFileSync(source,'utf8');assert.doesNotMatch(lean,/\.report : List/);assert.match(lean,/ids "\[7\]"/);
    writeFileSync(output,JSON.stringify([{sourceId:7,function:'f',signature:'f(uint256)',tag:'specified',reading:'solc',verification:'native',status:'pending',nativeStrategy:'rec_auto'}]));
    return `FAST_META_C ${challenge} command\nFAST_META_C ${challenge} rec_auto\n`;
  };
  assert.equal(createMetaRunner(options).extended(imported,listed,[{sourceId:7,function:'f',reading:'solc'}])[0].status,'pending');
}));

test('extended native result must retain listing signature and tag',()=>fixture(({options})=>{
  options.executor.run=({output,nonce:challenge})=>{
    writeFileSync(output,JSON.stringify([{sourceId:1,function:'inc',signature:'wrong()',tag:'specified',reading:'solc',verification:'native',status:'proved',nativeStrategy:'sol_prove'}]));
    return `FAST_META_C ${challenge} command\nFAST_META_C ${challenge} sol_prove\n`;
  };
  assert.throws(()=>createMetaRunner(options).extended(contract,listing,requests),/signature or tag/);
}));

const importedGetter={module:'Solidity.Examples.Benchmark.Counter',contract:'Solidity.Examples.Benchmark.Counter.Counter',hasReport:true,constructor:false,
  functions:[{name:'balanceOf_model',skip:false,sourceDecl:{declaration:42,name:'balanceOf',signature:'balanceOf(address)',getter:true}}],
  report:[{name:'stake',sourceName:'stake',sourceSignature:'stake(uint256)',params:[['x','uint256']],sourceId:50,status:'elaborated',tag:'specified',reason:''}]};
const getterListing=[{sourceId:42,function:'balanceOf',signature:'balanceOf(address)',tag:'specified',status:'ready',reading:'solc',invalidSpecification:false,obligationKind:'synthetic-getter'}];
const getterRequests=[{sourceId:42,function:'balanceOf',signature:'balanceOf(address)',tag:'specified',reading:'solc'}];
function getterFixture(fn) {fixture(({options,...rest})=>{
  options.executor.run=({source,output,mode,nonce:challenge})=>{
    const lean=readFileSync(source,'utf8');assert.match(lean,/#guard match Solidity\.Semantics\.lookupBy "balanceOf_model"/);
    assert.match(lean,/ids "\[42\]"/);
    if(mode==='readings') {writeFileSync(output,JSON.stringify([{sourceId:42,reading:'solc'}]));return '';}
    writeFileSync(output,JSON.stringify([{sourceId:42,function:'balanceOf',signature:'balanceOf(address)',tag:'specified',reading:'solc',verification:'native',status:'pending',nativeStrategy:'sol_prove'}]));
    return `FAST_META_C ${challenge} command\nFAST_META_C ${challenge} sol_prove\n`;
  };
  fn({options,...rest});
});}
test('getter readings and extended modes preserve synthetic source identity',()=>getterFixture(({options})=>{
  const r=createMetaRunner(options);
  assert.deepEqual(r.readingsGetter(importedGetter,'balanceOf_model',getterListing,getterRequests),[{sourceId:42,reading:'solc',obligationKind:'synthetic-getter'}]);
  const actual=r.extendedGetter(importedGetter,'balanceOf_model',getterListing,getterRequests)[0];
  assert.equal(actual.status,'pending');assert.equal(actual.obligationKind,'synthetic-getter');assert.equal(actual.signature,'balanceOf(address)');
}));
test('getter requests reject forged listing, ID, signature, tag and nonce',()=>getterFixture(({options})=>{
  const r=createMetaRunner(options);
  for(const patch of [{sourceId:43},{function:'other'},{signature:'balanceOf(uint256)'},{tag:'box'},{obligationKind:'source'},{invalidSpecification:true}])
    assert.throws(()=>r.readingsGetter(importedGetter,'balanceOf_model',[{...getterListing[0],...patch}],getterRequests));
  for(const patch of [{sourceId:43},{function:'other'},{signature:'balanceOf(uint256)'},{tag:'box'},{reading:'clean'}])
    assert.throws(()=>r.extendedGetter(importedGetter,'balanceOf_model',getterListing,[{...getterRequests[0],...patch}]));
  assert.throws(()=>r.readingsGetter(importedGetter,'balanceOf_model',getterListing,[...getterRequests,...getterRequests]));
  assert.throws(()=>r.readingsGetter(importedGetter,'balanceOf_model',getterListing,[{...getterRequests[0],reading:'clean'}]));
  options.nonceFactory=()=>'invalid';assert.throws(()=>createMetaRunner(options).extendedGetter(importedGetter,'balanceOf_model',getterListing,getterRequests),/invalid native nonce/);
}));
test('getter results reject signature/tag drift and invalid readings',()=>getterFixture(({options})=>{
  options.executor.run=({output,mode,nonce:challenge})=>{
    if(mode==='readings') {writeFileSync(output,JSON.stringify([{sourceId:43,reading:'solc'}]));return '';}
    writeFileSync(output,JSON.stringify([{sourceId:42,function:'balanceOf',signature:'other()',tag:'specified',reading:'solc',verification:'native',status:'proved',nativeStrategy:'sol_prove'}]));
    return `FAST_META_C ${challenge} command\nFAST_META_C ${challenge} sol_prove\n`;
  };
  const r=createMetaRunner(options);
  assert.throws(()=>r.readingsGetter(importedGetter,'balanceOf_model',getterListing,getterRequests),/identity mismatch/);
  assert.throws(()=>r.extendedGetter(importedGetter,'balanceOf_model',getterListing,getterRequests),/signature or tag/);
}));

test('getter reading cannot silently change to clean',()=>getterFixture(({options})=>{
  options.executor.run=({output})=>{writeFileSync(output,JSON.stringify([{sourceId:42,reading:'clean'}]));return '';};
  assert.throws(()=>createMetaRunner(options).readingsGetter(importedGetter,'balanceOf_model',getterListing,getterRequests),/getter must retain the solc reading/);
}));
