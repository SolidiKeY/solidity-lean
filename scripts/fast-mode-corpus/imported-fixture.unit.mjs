import test from 'node:test';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync,mkdtempSync,readFileSync,rmSync,symlinkSync,unlinkSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {tmpdir} from 'node:os';
import {importedFixture,assertFixtureSnapshot} from './imported-fixture.mjs';
const sha=x=>createHash('sha256').update(x).digest('hex');
const fnv=bytes=>{let h=0xcbf29ce484222325n;for(const b of bytes)h=BigInt.asUintN(64,(h^BigInt(b))*0x100000001b3n);return h.toString(16);};
function fixture(run) {
  const root=mkdtempSync(join(tmpdir(),'fm-import-')), dir=join(root,'Solidity/Examples/Benchmark');mkdirSync(dir,{recursive:true});
  const source=join(dir,'C.sol'), ast=join(dir,'C.ast.json'), module=join(dir,'C.lean');
  const sourceText='contract C {}';writeFileSync(source,sourceText);
  const astText=JSON.stringify({header:{source:'Solidity/Examples/Benchmark/C.sol',sourceSha256:sha(sourceText)}});writeFileSync(ast,astText);
  writeFileSync(module,`solc_import "C.ast.json" hash 0x${fnv(Buffer.from(astText))} as Solidity.Examples.Benchmark.C.C testing\n`);
  try {run({root,source,ast,module,contract:{module:'Solidity.Examples.Benchmark.C',contract:'Solidity.Examples.Benchmark.C.C',hasReport:true}});}
  finally {rmSync(root,{recursive:true,force:true});}
}
test('checks AST pin, source digest, and later input changes',()=>fixture(x=>{
  const out=importedFixture(x.root,x.contract);assert.equal(out.fixture.toString(),readFileSync(x.ast,'utf8'));assertFixtureSnapshot(out.snapshot);
  writeFileSync(x.source,'changed');assert.throws(()=>assertFixtureSnapshot(out.snapshot),/changed/);
  assert.throws(()=>importedFixture(x.root,x.contract),/source SHA256/);
}));
test('rejects a changed AST, wrong contract, or source outside the corpus',()=>fixture(x=>{
  writeFileSync(x.ast,'{}');assert.throws(()=>importedFixture(x.root,x.contract),/FNV pin/);
  assert.throws(()=>importedFixture(x.root,{...x.contract,contract:'Other'}),/exactly one/);
  const outside=join(x.root,'outside.sol');writeFileSync(outside,'contract Outside {}');
  const text=JSON.stringify({header:{source:'outside.sol',sourceSha256:sha('contract Outside {}')}});writeFileSync(x.ast,text);
  writeFileSync(x.module,`solc_import "C.ast.json" hash 0x${fnv(Buffer.from(text))} as Solidity.Examples.Benchmark.C.C testing\n`);
  assert.throws(()=>importedFixture(x.root,x.contract),/outside benchmark/);
}));

test('ignores imports in nested comments or strings and rejects symlink retargets',()=>fixture(x=>{
  const original=readFileSync(x.module,'utf8');
  writeFileSync(x.module,`/- outer /- nested -/\n${original}-/\n`);
  assert.throws(()=>importedFixture(x.root,x.contract),/exactly one/);
  writeFileSync(x.module,`def text := "\n${original}\n"\n`);
  assert.throws(()=>importedFixture(x.root,x.contract),/exactly one/);
  writeFileSync(x.module,original);const snap=importedFixture(x.root,x.contract).snapshot;
  const other=join(x.root,'other.ast.json');writeFileSync(other,readFileSync(x.ast));
  unlinkSync(x.ast);symlinkSync(other,x.ast);
  assert.throws(()=>assertFixtureSnapshot(snap),/changed/);
  assert.throws(()=>importedFixture(x.root,x.contract),/escapes checkout/);
}));

test('rejects source symlink retargets even when bytes match',()=>fixture(x=>{
  const snap=importedFixture(x.root,x.contract).snapshot, other=join(x.root,'other.sol');
  writeFileSync(other,readFileSync(x.source));unlinkSync(x.source);symlinkSync(other,x.source);
  assert.throws(()=>assertFixtureSnapshot(snap),/changed/);
  assert.throws(()=>importedFixture(x.root,x.contract),/escapes checkout/);
}));

test('recognizes a quote character literal before the real import',()=>fixture(x=>{
  const original=readFileSync(x.module,'utf8');
  writeFileSync(x.module,`#eval '"'\n${original}`);
  assert.doesNotThrow(()=>importedFixture(x.root,x.contract));
}));
