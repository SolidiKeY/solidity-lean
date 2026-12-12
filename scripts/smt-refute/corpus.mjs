#!/usr/bin/env node
// corpus.mjs OUT.json [--solkey DIR]: the SMT refuter's pinned corpus.
// Every TestSuite function (Bridge/SolidityVelvet/TestSuite.lean, split as
// scripts/testsuite-performance.mjs splits it) and, for each of its asserts,
// two mutants: the last integer literal of the assertion that is not an index
// plus one, and the
// assertion negated. Sources are compiled by the pinned soljson
// (scripts/solc-ast.mjs); SOLKEY_ROOT or --solkey names a directory holding
// keyext.solidity.core/build.gradle and build/soljson/ (a solkey checkout, or
// one made by scripts/smt-refute/soljson.sh DIR). Writes {trials:[{name, kind,
// base, request}]}; kind is "function" or "mutant". Nothing is written under tests/.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {compileFixture} from '../solc-ast.mjs';
import {suiteSources} from '../testsuite-performance.mjs';
const args=process.argv.slice(2);
const out=args[0];
if(!out)throw new Error('usage: corpus.mjs OUT.json [--solkey DIR]');
const i=args.indexOf('--solkey');
if(i>=0)process.env.SOLKEY_ROOT=path.resolve(args[i+1]);
const work=fs.mkdtempSync(path.join(os.tmpdir(),'smt-refute-'));
const rows=suiteSources(fs.readFileSync('Bridge/SolidityVelvet/TestSuite.lean','utf8'));
export function mutants(source){
  const box=source.indexOf('/// @custom:key box');
  const found=[];
  const re=/assert\(([^;]*)\);/g;re.lastIndex=box;
  for(let m;(m=re.exec(source));){
    const cond=m[1],at=m.index,len=m[0].length;
    // the last literal that is not an index: a bumped index reads out of bounds,
    // which reverts and so leaves a box obligation true
    const lit=[...cond.matchAll(/\b\d+\b(?!\s*\])/g)].pop();
    if(lit){
      const bumped=cond.slice(0,lit.index)+String(BigInt(lit[0])+1n)+cond.slice(lit.index+lit[0].length);
      found.push(['lit',source.slice(0,at)+`assert(${bumped});`+source.slice(at+len)]);
    }
    found.push(['neg',source.slice(0,at)+`assert(!(${cond}));`+source.slice(at+len)]);
  }
  return found;
}
const trials=[];
const compile=(name,text)=>{
  const source=path.join(work,name+'.sol'),fixture=path.join(work,name+'.ast.json');
  fs.writeFileSync(source,text);
  const compiled=compileFixture({args:['--source',source,'--out',fixture,'--no-wrapper'],quiet:true});
  return compiled.fixture.ast.nodes.find(n=>n.nodeType==='ContractDefinition');
};
for(const row of rows){
  trials.push({name:row.name,kind:'function',base:row.name,request:{contract:compile(row.name,row.source),function:row.name}});
  mutants(row.source).forEach(([how,text],k)=>{
    const name=`${row.name}~${how}${k}`;
    let contract;
    try{contract=compile(name.replace('~','_'),text);}catch(e){return;} // a mutant solc rejects is no mutant
    trials.push({name,kind:'mutant',base:row.name,request:{contract,function:row.name}});
  });
}
fs.writeFileSync(out,JSON.stringify({trials})+'\n');
fs.rmSync(work,{recursive:true,force:true});
console.log(`${out}: ${trials.filter(t=>t.kind==='function').length} functions, ${trials.filter(t=>t.kind==='mutant').length} mutants`);
