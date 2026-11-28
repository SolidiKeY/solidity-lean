import {test} from 'node:test';
import assert from 'node:assert/strict';
import {generate} from './generate.mjs';
import {validate} from './validate.mjs';
import {compare,reference,lean,modelChecks} from './run.mjs';
const push=n=>({op:'PUSH',value:String(n)});
const record=instructions=>({schema:1,calldata:'1234',instructions});
const empty={status:'success',stack:[],memory:'00'.repeat(256),returnData:''};
test('all generated sequences admit',()=>{for(const r of generate(1128,1000))validate(r);});
test('admission rejects unsafe windows and stack underflow',()=>{for(const code of [[{op:'POP'}],[push(256),{op:'MLOAD'}],[push(10),push(0),{op:'EXP'}],[push(1),push(0),push(256),{op:'CALLDATACOPY'}]])assert.throws(()=>validate(record(code)));});
test('unknown branch checks both reachable paths',()=>{assert.throws(()=>validate(record([push(0),{op:'ISZERO'},{op:'JUMPI',target:'end'},push(1),{op:'JUMPDEST',label:'end'},{op:'POP'}])));});
test('backward jumps and malformed calldata reject',()=>{assert.throws(()=>validate(record([{op:'JUMPDEST',label:'a'},{op:'JUMP',target:'a'}])));assert.throws(()=>validate({...record([]),calldata:'0x12'}));});
test('each observation field participates',()=>{assert.deepEqual(compare(empty,{...empty}),[]);for(const [field,value] of Object.entries({status:'revert',stack:['1'],memory:'01'+'00'.repeat(255),returnData:'12'}))assert.deepEqual(compare(empty,{...empty,[field]:value}),[field]);assert.throws(()=>compare(empty,{...empty,memory:''}));});
test('reference preserves non-ABI revert bytes and terminal stack',async()=>{const ref=await reference();const actual=await ref.run(record([push(9),push(0x1234),push(0),{op:'MSTORE'},push(2),push(30),{op:'REVERT'}]));assert.equal(actual.status,'revert');assert.equal(actual.returnData,'1234');assert.deepEqual(actual.stack,['9']);});
test('Lean driver agrees on opcode boundaries and generated programs',{skip:process.env.EVM_LEAN_TEST!=='1'},async()=>{modelChecks();const cases=generate(731,100);cases.push(record([push(128),push(0),{op:'SIGNEXTEND'},push(0),{op:'BYTE'},push(31),{op:'MSTORE8'},push(1),push(31),{op:'RETURN'}]));const expected=lean(cases),ref=await reference();for(let i=0;i<cases.length;i++)assert.deepEqual(compare(expected[i],await ref.run(cases[i])),[]);});

test('branch decisions have distinct observable memory effects',async()=>{const ref=await reference(),r=generate(1128,1)[0],j=r.instructions.findIndex(i=>i.op==='JUMPI');const marker=BigInt(r.instructions[j+3].value);const noJump=structuredClone(r);noJump.instructions[j-1].value='0';const taken=structuredClone(r);taken.instructions[j-1].value='1';const ignoredJump=structuredClone(noJump);ignoredJump.instructions[ignoredJump.instructions.findIndex(i=>i.op==='JUMP')]={op:'JUMPDEST'};for(const [record,wanted] of [[taken,0n],[noJump,marker],[ignoredJump,marker+1n]]){const actual=await ref.run(record);assert.equal(BigInt('0x'+actual.memory.slice(224*2)),wanted);}});
