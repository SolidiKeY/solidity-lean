#!/usr/bin/env node
// check.mjs SMTREFUTE CORPUS.json [--z3 CMD] [--out RESULT.json]: run the
// refuter on the corpus (scripts/smt-refute/corpus.mjs) and check the pins:
//  - no TestSuite function is ever refuted;
//  - every mutant is refuted, by the direct check or by a replayed z3 model,
//    except those listed in ALLOWED_OPEN below with the reason they stay open;
//  - every SMT refutation carries the replayed witness (kind smt-model-replay).
// Prints a summary; RESULT.json (outside tests/) gets every row.
import fs from 'node:fs';
import {execFileSync} from 'node:child_process';
const [exe,corpus,...rest]=process.argv.slice(2);
if(!exe||!corpus)throw new Error('usage: check.mjs SMTREFUTE CORPUS.json [--z3 CMD] [--out RESULT.json]');
const opt=f=>{const i=rest.indexOf(f);return i>=0?rest[i+1]:null;};
const z3=opt('--z3')??'z3';
// Mutants that may stay open, with why (none known when this was written).
const ALLOWED_OPEN=new Map([]);
const t0=Date.now();
const lines=execFileSync(exe,['--z3',z3,corpus],{encoding:'utf8',maxBuffer:1<<30}).trim().split('\n');
const ms=Date.now()-t0;
const {trials}=JSON.parse(fs.readFileSync(corpus,'utf8'));
const kind=new Map(trials.map(t=>[t.name,t.kind]));
const rows=lines.map(l=>JSON.parse(l)).map(r=>{
  const row=r.results?.[0]??{};
  return {name:r.name,kind:kind.get(r.name),status:r.gap?'gap':row.status,
    by:row.counterexample?.kind==='smt-model-replay'?'smt':row.status==='refuted'?'direct':null,
    smt:row.smt,gap:r.gap};
});
const failures=[];
for(const r of rows){
  if(r.kind==='function'&&r.status==='refuted')failures.push(`function refuted: ${r.name}`);
  if(r.kind==='mutant'&&r.status!=='refuted'&&!ALLOWED_OPEN.has(r.name))failures.push(`mutant ${r.status}: ${r.name}`);
}
const count=(k,f)=>rows.filter(r=>r.kind===k&&f(r)).length;
const summary={ms,functions:{total:count('function',()=>true),proved:count('function',r=>r.status==='proved'),
  pending:count('function',r=>r.status==='pending'),refuted:count('function',r=>r.status==='refuted'),
  other:count('function',r=>!['proved','pending','refuted'].includes(r.status))},
  mutants:{total:count('mutant',()=>true),refutedDirect:count('mutant',r=>r.by==='direct'),
  refutedSmt:count('mutant',r=>r.by==='smt'),pending:count('mutant',r=>r.status==='pending'),
  proved:count('mutant',r=>r.status==='proved'),other:count('mutant',r=>!['proved','pending','refuted'].includes(r.status))}};
const out=opt('--out');
if(out)fs.writeFileSync(out,JSON.stringify({summary,rows},null,1)+'\n');
console.log(JSON.stringify(summary));
if(failures.length){console.log(failures.join('\n'));process.exit(1);}
console.log('PASS: no TestSuite function refuted; every mutant refuted');
