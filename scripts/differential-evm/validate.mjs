import {assemble,binary,unary} from './generate.mjs';
export const MEMORY_BYTES=256;
const W=1n<<256n;
/** Conservative path-sensitive admission. Unknown values cannot address memory.
 * All possible branch paths must be stack-valid and within the observed window. */
export function validate(record) {
  if(record.schema!==1||typeof record.calldata!=='string'||! /^(?:[0-9a-f]{2})*$/.test(record.calldata)||record.calldata.length>512)throw Error('invalid calldata/schema');
  const code=record.instructions;
  if(!Array.isArray(code)||code.length>512)throw Error('instruction bound');
  assemble(record);
  const labels=new Map(code.map((i,n)=>[i.label,n]).filter(([label])=>label!==undefined));
  for(const [n,i] of code.entries()) {
    if(i.label!==undefined&&(typeof i.label!=='string'||i.op!=='JUMPDEST'))throw Error('invalid label');
    if(['JUMP','JUMPI'].includes(i.op)&&labels.get(i.target)<=n)throw Error('backward jump');
    if(i.op==='PUSH'&&(typeof i.value!=='string'||! /^(0|[1-9][0-9]*)$/.test(i.value)||BigInt(i.value)>=W))throw Error('invalid word');
  }
  const work=[[0,[]]],seen=new Set();let states=0;
  while(work.length) {
    const [pc,stack]=work.pop();
    const key=pc+':'+stack.map(x=>x===null?'?':String(x)).join(',');
    if(seen.has(key))continue;seen.add(key);
    if(++states>10000)throw Error('validation path bound');
    if(pc===code.length)continue;
    const i=code[pc],pop=()=>{if(!stack.length)throw Error('stack underflow');return stack.pop();};
    const window=(o,n)=>{if(o===null||n===null||n<0n||n>BigInt(MEMORY_BYTES)||(n!==0n&&(o<0n||o+n>BigInt(MEMORY_BYTES))))throw Error('unbounded memory window');};
    let next=pc+1;
    if(i.op==='PUSH')stack.push(BigInt(i.value));
    else if(binary.includes(i.op)){pop();pop();stack.push(null);}
    else if(unary.includes(i.op)){pop();stack.push(null);}
    else switch(i.op) {
      case 'EXP':{pop();const n=pop();if(n===null||n>8n)throw Error('exponent bound');stack.push(null);break;}
      case 'POP':pop();break;
      case 'MLOAD':window(pop(),32n);stack.push(null);break;
      case 'MSTORE':window(pop(),32n);pop();break;
      case 'MSTORE8':window(pop(),1n);pop();break;
      case 'CALLDATALOAD':pop();stack.push(null);break;
      case 'CALLDATASIZE':stack.push(BigInt(record.calldata.length/2));break;
      case 'CALLDATACOPY':{const d=pop();pop();const n=pop();window(d,n);break;}
      case 'RETURN':case 'REVERT':{const o=pop(),n=pop();window(o,n);continue;}
      case 'STOP':continue;
      case 'JUMP':next=labels.get(i.target);break;
      case 'JUMPI':{const c=pop();if(c===null||c!==0n)work.push([labels.get(i.target),[...stack]]);if(c!==null&&c!==0n)continue;break;}
      case 'JUMPDEST':break;
      default:throw Error('unsupported opcode');
    }
    if(stack.length>1024)throw Error('stack overflow');
    work.push([next,stack]);
  }
  return record;
}
