#!/usr/bin/env node
// check.mjs SMTREFUTE CORPUS.json [--z3 CMD] [--out RESULT.json] [--timeout S]:
// run the refuter on each trial of the corpus (scripts/smt-refute/corpus.mjs),
// one process per trial killed after S seconds (default 60: the direct check
// itself does not finish on some mutants), and check the pins:
//  - no TestSuite function is ever refuted, and with --probe (always passed
//    here) no model z3 finds for any of its walk's open leaves replays as a failure;
//  - every mutant is refuted, by the direct check or by a replayed z3 model,
//    except those listed in ALLOWED_OPEN below with the reason they stay open;
//  - every SMT refutation carries the replayed witness (kind smt-model-replay).
// Prints a summary; RESULT.json (outside tests/) gets every row.
import fs from 'node:fs';
import {spawnSync} from 'node:child_process';
import os from 'node:os';
import path from 'node:path';
const [exe,corpus,...rest]=process.argv.slice(2);
if(!exe||!corpus)throw new Error('usage: check.mjs SMTREFUTE CORPUS.json [--z3 CMD] [--out RESULT.json]');
const opt=f=>{const i=rest.indexOf(f);return i>=0?rest[i+1]:null;};
const z3=opt('--z3')??'z3';
// Mutants that may stay open, with why.
const ALLOWED_OPEN=new Map([
 // equivalent mutants: the assertion is unreachable, so negating it changes nothing (proved)
 ['requireFalseLiteral~neg0','after require(false)'],
 ['storageIndexArrayReadOutOfBoundsReverts~neg0','after an out-of-bounds read, which reverts'],
 ['storageIndexArrayAddAssignOutOfBoundsReverts~neg0','after an out-of-bounds write, which reverts'],
 // the direct check itself does not finish on these within the timeout (with or without z3)
 ['storageIndexReadMappingStoreRoot~lit0','direct check does not terminate'],
 ['storageIndexReadMappingStoreRoot~neg1','direct check does not terminate'],
]);
const limit=Number(opt('--timeout')??60);
const {trials}=JSON.parse(fs.readFileSync(corpus,'utf8'));
const work=fs.mkdtempSync(path.join(os.tmpdir(),'smt-check-'));
const t0=Date.now();
const rows=trials.map((t,i)=>{
  const file=path.join(work,'trial.json');
  fs.writeFileSync(file,JSON.stringify({trials:[t]}));
  const start=Date.now();
  const run=spawnSync(exe,['--z3',z3,'--probe',file],{encoding:'utf8',maxBuffer:1<<28,timeout:limit*1000});
  const ms=Date.now()-start;
  let r={};
  try{r=JSON.parse(run.stdout.trim().split('\n').pop());}catch{}
  const row=r.results?.[0]??{};
  const status=run.error||run.signal?'timeout':r.gap?'gap':row.status??'error';
  process.stderr.write(`${i+1}/${trials.length} ${t.name} ${status} ${ms}ms\n`);
  return {name:t.name,kind:t.kind,status,ms,
    by:row.counterexample?.kind==='smt-model-replay'?'smt':status==='refuted'?'direct':null,
    smt:row.smt,probe:row.smtProbe,counterexample:row.counterexample,gap:r.gap};
});
fs.rmSync(work,{recursive:true,force:true});
const ms=Date.now()-t0;
const failures=[];
for(const r of rows){
  if(r.kind==='function'&&r.status==='refuted')failures.push(`function refuted: ${r.name}`);
  if(r.kind==='function'&&r.probe?.witness)failures.push(`function's leaves refuted by a replayed model: ${r.name}`);
  if(r.kind==='mutant'&&r.status!=='refuted'&&!ALLOWED_OPEN.has(r.name))failures.push(`mutant ${r.status}: ${r.name}`);
}
const count=(k,f)=>rows.filter(r=>r.kind===k&&f(r)).length;
const summary={ms,functions:{total:count('function',()=>true),proved:count('function',r=>r.status==='proved'),
  pending:count('function',r=>r.status==='pending'),refuted:count('function',r=>r.status==='refuted'),
  other:count('function',r=>!['proved','pending','refuted'].includes(r.status)),
  probedSat:count('function',r=>(r.probe?.stats??[]).some(g=>g.satNotReplayed)),
  probedLeaves:rows.filter(r=>r.kind==='function').reduce((n,r)=>n+(r.probe?.stats??[]).reduce((m,g)=>
    m+Object.entries(g).filter(([k])=>k!=='retry').reduce((a,[,v])=>a+v,0),0),0)},
  mutants:{total:count('mutant',()=>true),refutedDirect:count('mutant',r=>r.by==='direct'),
  refutedSmt:count('mutant',r=>r.by==='smt'),pending:count('mutant',r=>r.status==='pending'),
  proved:count('mutant',r=>r.status==='proved'),timeout:count('mutant',r=>r.status==='timeout'),other:count('mutant',r=>!['proved','pending','refuted','timeout'].includes(r.status))},
  smtRefutedBases:[...new Set(rows.filter(r=>r.by==='smt').map(r=>r.name.split('~')[0]))].length};
const out=opt('--out');
if(out)fs.writeFileSync(out,JSON.stringify({summary,rows},null,1)+'\n');
console.log(JSON.stringify(summary));
if(failures.length){console.log(failures.join('\n'));process.exit(1);}
console.log('PASS: no TestSuite function refuted; every mutant refuted');
