import test from 'node:test';
import assert from 'node:assert/strict';
import {generate,render,kinds} from './abi.mjs';
import {seeded} from '../generate.mjs';
import {compiler} from '../../evm-reference/generated.mjs';
import {referenceCompiler} from '../../test-compiler.mjs';

test('ABI family is deterministic, bounded, and covers its operation/shape matrix',()=>{
  const left=seeded(1204), right=seeded(1204), operations=new Set(), shapes=new Set();
  const seen=new Set(), returnedTypes=new Set(), tupleTypes=new Set();
  for(let i=0;i<8000;i++) {
    const a=generate(left,3), b=generate(right,3);
    assert.deepEqual(a,b); assert.deepEqual(render(a),a);
    assert.equal(a.family,'abi'); assert.equal(a.function,'run()'); assert.deepEqual(a.args,[]);
    assert.match(a.program,/returns \(uint256\)/);
    assert.doesNotMatch(a.program,/\b(assembly|gasleft|delegatecall|staticcall)\b|msg\.(data|sig)/);
    if(a.kind === 'event') {
      assert.match(a.program,/emit Observed\(keccak256\(abi\.encode\(v\)\), eventTag\([012]\)\);/);
      assert.match(a.program,/abi\.encode\(Seen\.selector, v, observedEventCount\)/);
      assert.match(a.program,/require\(tag != 0, "event argument"\)/);
      assert.match(a.program,/function run\(\) external returns/);
    }
    if(a.kind === 'self' && [0,9,10,12].includes(a.shape)) {
      const type=a.statements.at(-1).split(' v = ')[0];
      assert.ok(a.declarations.includes(`function echo(${type} x) external pure returns (${type}) { return x; }`));
      assert.equal(a.expression,'keccak256(abi.encode(this.echo(v)))');
      returnedTypes.add(type.replace(/\d+/g,''));
    }
    if(a.kind === 'self' && a.shape === 11) {
      const type='function(uint8) external pure returns (uint8)';
      assert.ok(a.declarations.includes(`function echo(${type} x) external pure returns (${type}) { return x; }`));
      assert.ok(a.statements.includes(`try this.echo(v) returns (${type} returned) { digest = keccak256(abi.encode(returned)); } catch { revert(); }`));
      assert.equal(a.expression,'digest');
      returnedTypes.add('function');
    }
    if(a.kind === 'tuple' && [0,9,10,11,12].includes(a.shape)) {
      const type=a.shape === 11 ? 'bytes24' : a.statements.find(s=>s.includes(' v = ')).split(' v = ')[0];
      assert.ok(a.statements.some(s=>s.includes('abi.decode(abi.encode(v, uint256(')));
      assert.ok(a.declarations.includes(`function echoTuple(${type} x, uint256 tag) external pure returns (${type}, uint256) { return (x, tag); }`));
      assert.ok(a.statements.includes(`try this.echoTuple(decoded, tag) returns (${type} returned, uint256 returnedTag) { tupleDigest = keccak256(abi.encode(returned, returnedTag)); } catch { revert(); }`));
      assert.equal(a.expression,'tupleDigest');
      tupleTypes.add(type.replace(/\d+/g,''));
    }
    operations.add(a.kind); shapes.add(a.shape); seen.add(a.program);
  }
  assert.deepEqual([...operations].sort(),[...kinds].sort());
  assert.deepEqual([...returnedTypes].sort(),['E','Generated','U','address','bool','bytes','function','int','uint']);
  assert.deepEqual([...tupleTypes].sort(),['E','Generated','U','address','bool','bytes','int','uint']);
  assert.equal(shapes.size,13); assert.ok(seen.size>1200);
  for(const size of [0,-1,33,1.5,NaN]) assert.throws(()=>generate(seeded(0),size),/size/);
});

test('ABI templates compile across operation/shape combinations and size bounds',()=>{
  const compile=compiler(referenceCompiler()), rng=seeded(4821), covered=new Set();
  for(let i=0;i<2400;i++) {
    const size=i%2 ? 1 : 32, record=generate(rng,size), key=record.kind+':'+record.shape+':'+size;
    if(covered.has(key)) continue;
    const output=compile({language:'Solidity',sources:{'test.sol':{content:record.program}},
      settings:{outputSelection:{'*':{'':['ast']}}}});
    assert.deepEqual((output.errors??[]).filter(e=>e.severity==='error'),[],record.program);
    covered.add(key);
  }
  assert.equal(covered.size,kinds.length*13*2);
});

test('ABI minimization preserves reproduced mismatches and records blocked reductions',async()=>{
  const {minimizeAbi}=await import('./abi.mjs');
  const spec=render({family:'abi',declarations:[],statements:['bytes memory v = hex"aabbff";'],expression:'keccak256(v)'});
  const evaluate=async r=>({status:/hex"[a-f0-9]*ff"/.test(r.program)?'mismatch':'invalid'});
  const reduced=await minimizeAbi(spec,evaluate);
  assert.equal(reduced.complete,true);
  assert.deepEqual(reduced.record.statements,['bytes memory v = hex"ff";']);
  const blocked=await minimizeAbi(reduced.record,async r=>({status:r.program===reduced.record.program?'mismatch':'blocked'}));
  assert.equal(blocked.complete,false); assert.ok(blocked.unresolved>0);
});


test('ABI return projection preserves payloads and refuses unsupported failures',async()=>{
  const {observeAbiReturn}=await import('./abi.mjs');
  const logs=[['opaque event log']], bytes=new Uint8Array(32); bytes[31]=7;
  const exec={returnValue:bytes,executionGasUsed:1n,logs};
  assert.deepEqual(await observeAbiReturn(exec,{}),
    {status:'observed',failed:false,returnData:'0x'+'00'.repeat(31)+'07'});
  assert.equal(exec.logs,logs);
  assert.deepEqual(await observeAbiReturn({...exec,returnValue:Uint8Array.of(0xab,0xcd),exceptionError:{error:'revert'}},{}),
    {status:'observed',failed:true,returnData:'0xabcd'});
  for(const error of ['out of gas','stack overflow','unknown failure'])
    await assert.rejects(observeAbiReturn({...exec,exceptionError:{error}},{}),/incomplete ABI|unadapted EVM/);
  await assert.rejects(observeAbiReturn({...exec,returnValue:new Uint8Array(0)},{}),/incomplete ABI/);
  await assert.rejects(observeAbiReturn({...exec,returnValue:Uint8Array.of(1)},{}),/non-word ABI/);
});
