#!/usr/bin/env node
import {usage} from './usage.mjs';
/** External observations, not a theorem or a closure of the tracking goal. */
import {execFileSync} from 'node:child_process';
import {readFileSync,writeFileSync,mkdirSync,existsSync,readdirSync,lstatSync,realpathSync} from 'node:fs';
import {resolve,dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createRequire} from 'node:module';
import {createHash} from 'node:crypto';
import {generate,assemble} from './generate.mjs';
import {validate,MEMORY_BYTES} from './validate.mjs';
import {shrink} from './shrink.mjs';
const ROOT=resolve(dirname(fileURLToPath(import.meta.url)),'../..');
const sha=x=>createHash('sha256').update(x).digest('hex');
/** Kernel-check the standalone boundary assertions once per campaign. */
export function modelChecks() {
  execFileSync('lake',['env','lean','--tstack=131072','-j1','scripts/differential-evm/ModelChecks.lean'],{cwd:ROOT,encoding:'utf8',timeout:300000});
}
export function lean(records) {
  for(const r of records)validate(r);
  const out=execFileSync('lake',['env','lean','--tstack=131072','-j1','--run','scripts/differential-evm/Driver.lean'],{cwd:ROOT,input:records.map(r=>JSON.stringify(r)).join('\n')+'\n',encoding:'utf8',timeout:300000,maxBuffer:64*1024*1024});
  const rows=out.trim().split('\n').map(JSON.parse);
  if(rows.length!==records.length||rows.some(r=>r.refusal))throw Error('Lean driver refusal/incomplete output: '+out.slice(0,500));
  return rows;
}
export async function reference() {
  // Reuse the exact loader/hardfork/gas and transaction setup used by differential/.
  const {machine}=await import('../evm-reference/replay.mjs');
  const require=createRequire(new URL('../evm-reference/package.json',import.meta.url));
  const {createAddressFromString}=require('@ethereumjs/util');
  const vm=await machine(10000),coverage={};
  vm.evm.events.on('step',s=>{coverage[s.opcode.name]=(coverage[s.opcode.name]??0)+1;});
  const to=createAddressFromString('0x'+'34'.repeat(20));
  return {coverage,async run(record){
    validate(record);
    const {result}=await vm.call({to,code:Buffer.from(assemble(record),'hex'),data:Buffer.from(record.calldata,'hex')});
    const e=result.execResult,exception=e.exceptionError?.error;
    if(exception&&exception!=='revert')throw Error('unexpected reference failure: '+exception);
    const state=e.runState;
    if(!state||state.memoryWordCount*32n>BigInt(MEMORY_BYTES))throw Error('missing/out-of-bounds reference state');
    return {status:exception==='revert'?'revert':'success',stack:state.stack.getStack().reverse().map(String),memory:Buffer.from(state.memory.read(0,MEMORY_BYTES)).toString('hex'),returnData:Buffer.from(e.returnValue).toString('hex')};
  }};
}
export function compare(expected,actual) {
  const fields=['status','stack','memory','returnData'];
  for(const r of [expected,actual]) {
    if(!['success','revert','fault'].includes(r?.status)||!Array.isArray(r.stack)||!r.stack.every(x=>typeof x==='string'&&/^(0|[1-9][0-9]*)$/.test(x)&&BigInt(x)<2n**256n)||typeof r.memory!=='string'||!new RegExp('^[0-9a-f]{'+MEMORY_BYTES*2+'}$').test(r.memory)||typeof r.returnData!=='string'||! /^(?:[0-9a-f]{2})*$/.test(r.returnData))throw Error('invalid observation');
  }
  return fields.filter(f=>JSON.stringify(expected[f])!==JSON.stringify(actual[f]));
}
function identity() {
  const paths=['Solidity/Evm/Machine.lean','Solidity/Evm/MachineV2.lean','Solidity/Evm/MachineV3.lean','scripts/differential-evm/Driver.lean','scripts/differential-evm/ModelChecks.lean','scripts/differential-evm/generate.mjs','scripts/differential-evm/run.mjs','scripts/differential-evm/usage.mjs','scripts/differential-evm/validate.mjs','scripts/differential-evm/shrink.mjs','scripts/evm-reference/replay.mjs','scripts/evm-reference/package-lock.json','lean-toolchain'];
  const lock=JSON.parse(readFileSync(resolve(ROOT,'scripts/evm-reference/package-lock.json')));
  const dependencies={};
  function walk(path) {
    const st=lstatSync(path);
    if(st.isDirectory()){for(const name of readdirSync(path).sort())walk(resolve(path,name));}
    else {const target=realpathSync(path);if(!target.startsWith(resolve(ROOT,'scripts/evm-reference/node_modules')+'/'))throw Error('external dependency symlink');dependencies[path.slice(ROOT.length+1)]=sha(readFileSync(target));}
  }
  walk(resolve(ROOT,'scripts/evm-reference/node_modules'));
  for(const [name,pkg] of Object.entries(lock.packages))if(name&&JSON.parse(readFileSync(resolve(ROOT,'scripts/evm-reference',name,'package.json'))).version!==pkg.version)throw Error('installed dependency differs from lock');
  const artifacts={},visited=new Set();
  function model(module) {
    if(visited.has(module)||!module.startsWith('Solidity.'))return;visited.add(module);
    const path=module.replaceAll('.','/');
    const source=readFileSync(resolve(ROOT,path+'.lean'),'utf8');
    artifacts[path+'.lean']=sha(source);
    artifacts[path+'.olean']=sha(readFileSync(resolve(ROOT,'.lake/build/lib/lean',path+'.olean')));
    for(const line of source.split('\n'))if(line.startsWith('import '))for(const dep of line.slice(7).trim().split(/\s+/))model(dep);
  }
  model('Solidity.Evm.MachineV3');
  return {dependencies,artifacts,head:execFileSync('git',['rev-parse','HEAD'],{cwd:ROOT,encoding:'utf8'}).trim(),files:Object.fromEntries(paths.map(p=>[p,sha(readFileSync(resolve(ROOT,p)))])),node:process.version,lean:execFileSync('lean',['--version'],{encoding:'utf8'}).trim(),lake:execFileSync('lake',['--version'],{encoding:'utf8'}).trim()};
}
export async function main(args) {
  if(args.length===1&&args[0]==='--help'){console.log(usage);return 0;}
  const opts={};
  if(args.length%2)throw Error('options require values');
  for(let i=0;i<args.length;i+=2){if(!['--seed','--count','--out','--findings'].includes(args[i])||args[i] in opts)throw Error('unknown/duplicate option');opts[args[i]]=args[i+1];}
  if(!opts['--out'])throw Error('--out required');
  const out=resolve(opts['--out']);if(out===ROOT||out.startsWith(ROOT+'/'))throw Error('run output must be outside checkout');
  const seed=Number(opts['--seed']??1128),count=Number(opts['--count']??20000);
  const records=generate(seed,count);records.forEach(validate);
  mkdirSync(out);execFileSync('lake',['build','Solidity.Evm.MachineV3'],{cwd:ROOT,encoding:'utf8',timeout:300000,env:{...process.env,LEAN_NUM_THREADS:'1'}});modelChecks();const before=identity();writeFileSync(resolve(out,'inputs.json'),JSON.stringify(before,null,2));
  const ref=await reference(),summary={requested:count,executed:0,agree:0,mismatch:0,blocked:0,findings:[]};
  const start=performance.now();
  for(let offset=0;offset<count;offset+=500) {
    const batch=records.slice(offset,offset+500),expected=lean(batch);
    for(let j=0;j<batch.length;j++) {
      const record=batch[j],actual=await ref.run(record),fields=compare(expected[j],actual);
      summary.executed++;
      if(!fields.length){summary.agree++;continue;}
      summary.mismatch++;
      const reduced=await shrink(record,async r=>{try{validate(r);}catch{return 'invalid';}const [e]=lean([r]),a=await ref.run(r);return compare(e,a).length?'mismatch':'agree';});
      const minimal=reduced.record,[e]=lean([minimal]),a=await ref.run(minimal);
      const finding={schema:1,record:minimal,expected:e,actual:a,fields:compare(e,a),triage:'untriaged',minimality:reduced.minimality};
      const hash=sha(JSON.stringify(minimal)),dir=opts['--findings']?resolve(opts['--findings']):resolve(out,'findings');mkdirSync(dir,{recursive:true});
      const path=resolve(dir,hash+'.json');if(!existsSync(path))writeFileSync(path,JSON.stringify(finding,null,2)+'\n');summary.findings.push(hash);
    }
    writeFileSync(resolve(out,'progress.json'),JSON.stringify(summary));
  }
  const after=identity();if(JSON.stringify(before)!==JSON.stringify(after))throw Error('execution inputs changed');
  const report={schema:1,seed,summary,coverage:ref.coverage,seconds:(performance.now()-start)/1000,inputs:before,boundary:'external testing; 256-byte zero-extended memory; no gas agreement or proof; V3 additive candidate needs owner review'};
  writeFileSync(resolve(out,'report.json'),JSON.stringify(report,null,2)+'\n');console.log(JSON.stringify(report));
  return summary.mismatch||summary.blocked?1:0;
}
if(process.argv[1]&&resolve(process.argv[1])===fileURLToPath(import.meta.url))main(process.argv.slice(2)).then(n=>{process.exitCode=n;}).catch(e=>{console.error(e);process.exitCode=2;});
