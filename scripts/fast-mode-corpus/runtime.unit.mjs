import test from 'node:test';
import assert from 'node:assert/strict';
import {runWithIsolation} from './runtime.mjs';

test('a failed shared export retries its selected sibling in isolation',()=>{
  const calls=[];
  const result=runWithIsolation(shared=>{calls.push(shared);if(shared)throw Object.assign(Error('bad sibling'),{code:'FM_NATIVE_BUILD_FAILED'});return 'proved';},true);
  assert.equal(result,'proved');assert.deepEqual(calls,[true,false]);
});
test('provenance and isolated build errors are never hidden',()=>{
  let calls=0;assert.throws(()=>runWithIsolation(()=>{calls++;throw Error('bad provenance');},true),/bad provenance/);assert.equal(calls,1);
  assert.throws(()=>runWithIsolation(()=>{throw Object.assign(Error('invalid selected function'),{code:'FM_NATIVE_BUILD_FAILED'});},false),/invalid selected function/);
});
