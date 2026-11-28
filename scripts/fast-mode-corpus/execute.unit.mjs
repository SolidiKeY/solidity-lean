import test from 'node:test';import assert from 'node:assert/strict';import {executeWorkload} from './execute.mjs';
const assumptions=Object.fromEntries(['callback','overflow','tails','order','hash','zeroAddress'].map(k=>[k,'x']));
const job={contract:{module:'M',contract:'M.C'},kind:'synthetic-specification',row:{sourceId:1,function:'f',signature:'f()',reading:'solc',tag:'specified'}};
const identity={source:'M.lean',contract:'M.C',sourceSha256:'a'.repeat(64),requestSha256:'b'.repeat(64),compilationSha256:'c'.repeat(64),assumptions,reading:'solc'};
const output=(status,verification)=>({...job.row,status,verification});
const options={prepare:()=>identity,fast:()=>output('proved','native'),certified:()=>output('proved','certified')};
test('requires a pin and compares actual mode outputs',async()=>{
  await assert.rejects(executeWorkload([job],options),/pin is required/);
  const first=await executeWorkload([job],{...options,allowUnpinned:true});assert.equal(first.status,'agree');
  assert.equal((await executeWorkload([job],{...options,pinned:first.table})).status,'agree');
  const changed=await executeWorkload([job],{...options,pinned:first.table,fast:()=>output('pending','native')});
  assert.equal(changed.status,'bug');assert.match(changed.findings.join('\n'),/fast=pending, certified=proved/);
});
test('a mode failure is recorded and does not prevent the other mode from running',async()=>{
  let checked=0;const out=await executeWorkload([job],{...options,allowUnpinned:true,fast:()=>{throw Error('native failed');},certified:()=>{checked++;return output('proved','certified');}});
  assert.equal(checked,1);assert.equal(out.status,'bug');assert.match(out.findings.join('\n'),/fast failed: native failed/);
});
test('rejects an identity mismatch rather than repairing it',async()=>{
  const out=await executeWorkload([job],{...options,allowUnpinned:true,fast:()=>({...output('proved','native'),signature:'wrong()'})});
  assert.equal(out.status,'bug');assert.match(out.findings.join('\n'),/identity or marker mismatch/);
});

test('prepared metadata cannot replace a verdict or conflict with a mode result',async()=>{
  const bad=await executeWorkload([job],{...options,allowUnpinned:true,prepare:()=>({...identity,status:'proved'})});
  assert.equal(bad.status,'bug');assert.match(bad.findings.join('\n'),/invalid independently prepared/);
  const conflict=await executeWorkload([job],{...options,allowUnpinned:true,fast:()=>({...output('proved','native'),sourceSha256:'f'.repeat(64)})});
  assert.equal(conflict.status,'bug');assert.match(conflict.findings.join('\n'),/conflicts with independent sourceSha256/);
});
test('uses independent per-function reading instead of listing tail',async()=>{
  const listed={...job,row:{...job.row,reading:'clean'}};
  const result=await executeWorkload([listed],{...options,allowUnpinned:true});
  assert.equal(result.status,'agree');assert.equal(result.table[0].reading,'solc');
});

test('a preparation failure remains visible and independent modes are still attempted',async()=>{
  const called=[];const result=await executeWorkload([job],{...options,allowUnpinned:true,prepare:()=>{throw Error('identity unavailable');},
    fast:()=>{called.push('fast');return output('proved','native');},certified:()=>{called.push('certified');return output('proved','certified');}});
  assert.deepEqual(called,['fast','certified']);assert.equal(result.status,'bug');
  assert.match(result.findings.join('\n'),/preparation failed: identity unavailable/);
});

test('planning failures cannot be lost when remaining rows agree',async()=>{
  const {executePlan}=await import('./execute.mjs');
  const result=await executePlan({jobs:[job],findings:['missing contract listing']},{...options,allowUnpinned:true});
  assert.equal(result.status,'bug');assert.match(result.findings.join('\n'),/missing contract listing/);
});

test('a complete disagreement remains a failure but can be recorded in a fixture',async()=>{
  const {executePlan}=await import('./execute.mjs');
  const result=await executePlan({jobs:[job],findings:[]},{...options,allowUnpinned:true,fast:()=>output('pending','native')});
  assert.equal(result.coverageComplete,true);assert.equal(result.verdictsComplete,true);assert.equal(result.status,'bug');
  assert.equal(result.table[0].fast,'pending');assert.equal(result.table[0].certified,'proved');
  const again=await executePlan({jobs:[job],findings:[]},{...options,pinned:result.table,fast:()=>output('pending','native')});
  assert.equal(again.status,'bug');
});
test('mode errors leave null while missing plans prevent pinning, and errors are immediate',async()=>{
  const {executePlan}=await import('./execute.mjs');const events=[];
  const result=await executePlan({jobs:[job],findings:[]},{...options,allowUnpinned:true,
    fast:()=>{throw Error('native unavailable');},certified:()=>{assert.match(events[0].finding,/native unavailable/);return output('proved','certified');},progress:e=>events.push(e)});
  assert.equal(result.coverageComplete,true);assert.equal(result.verdictsComplete,false);assert.equal(result.table[0].fast,null);assert.equal(result.status,'bug');
  const missing=await executePlan({jobs:[job],findings:['missing contract']},{...options,allowUnpinned:true});
  assert.equal(missing.coverageComplete,false);
});

test('a matching null pin still fails, and preparation failure blocks fixture coverage',async()=>{
  const {executePlan}=await import('./execute.mjs');
  const failing={...options,fast:()=>{throw Error('no result');}};
  const first=await executePlan({jobs:[job],findings:[]},{...failing,allowUnpinned:true});
  const second=await executePlan({jobs:[job],findings:[]},{...failing,pinned:first.table});
  assert.equal(second.coverageComplete,true);assert.equal(second.verdictsComplete,false);assert.equal(second.status,'bug');
  const bad=await executePlan({jobs:[job],findings:[]},{...options,allowUnpinned:true,prepare:()=>{throw Error('missing identity');}});
  assert.equal(bad.coverageComplete,false);assert.equal(bad.status,'bug');
});

test('error statuses become failed attempts and never become verdicts',async()=>{
  const {executePlan}=await import('./execute.mjs');
  const result=await executePlan({jobs:[job],findings:[]},{...options,allowUnpinned:true,fast:()=>({...output('error','native'),reason:'budget exhausted'})});
  assert.equal(result.status,'bug');assert.equal(result.verdictsComplete,false);assert.equal(result.table[0].fast,null);
  assert.match(result.findings.join('\n'),/budget exhausted/);
});
