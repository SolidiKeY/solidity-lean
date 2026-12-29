import test from 'node:test';
import assert from 'node:assert/strict';
import {parseVerify,main} from './verify.mjs';
import {decodeNative,nativeArchitectureMatches} from './verify-native.mjs';
const request={sourceId:7,function:'f'};
const row={sourceId:7,function:'f',reading:'solc',verification:'native',status:'proved'};
const protocol=r=>JSON.stringify({ready:true})+'\n'+JSON.stringify({results:[r]})+'\n';
test('mode parsing preserves signatures and the literal path separator',()=>{
  const parsed=parseVerify(['a.sol','--mode','fast','--function','f(uint256)']);
  assert.equal(parsed.mode,'fast');assert.equal(parsed.options.function,'f(uint256)');
  assert.deepEqual(parseVerify(['--','--help']).paths,['--help']);
  assert.equal(main(['-h']),0);assert.equal(main(['--help']),0);
  assert.throws(()=>parseVerify(['a.sol','--mode','fast','--mode','certified']),/duplicate/);
  assert.throws(()=>parseVerify(['a.sol','--mode','direct']),/fast or certified/);
});
test('only exact native protocol identity becomes a native verdict',()=>{
  assert.equal(decodeNative(protocol(row),[request])[0].verification,'native');
  for(const change of [{sourceId:8},{function:'other'},{reading:'clean'},{verification:'direct'},{status:'refused'}])
    assert.throws(()=>decodeNative(protocol({...row,...change}),[request]),/protocol/);
  assert.throws(()=>decodeNative(protocol({...row,status:'refuted'}),[request]),/witness/);
  assert.throws(()=>decodeNative(protocol({...row,status:'refuted',counterexample:{certified:true}}),[request]),/witness/);
  assert.throws(()=>decodeNative(protocol(row)+protocol(row),[request]),/responses/);
  assert.throws(()=>decodeNative(JSON.stringify({ready:true})+'\n',[request]),/responses/);
  assert.throws(()=>decodeNative(JSON.stringify({ready:true})+'\n'+JSON.stringify({gap:'unknown syntax'}),[request]),/unsupported/);
});

import {differential} from './verify-differential.mjs';
const listed={source:'case.sol',sourceHash:'a'.repeat(64),contract:'C',sourceId:7,function:'f',reading:'solc',status:'ready',compilationSha256:'c'.repeat(64)};
const result=status=>({results:[{...listed,status}],errors:[]});
const nativeResult=status=>({results:[{...listed,status,verification:'native'}],errors:[]});
test('differential catches shared omissions and never changes certified verdicts',()=>{
  const original=result('refuted');
  const before=JSON.stringify(original);
  const output=differential(['case.sol'],{}, {listing:()=>result('ready'),fast:()=>nativeResult('proved'),certified:()=>original});
  assert.equal(output.status,'bug');assert.equal(output.certified.results[0].status,'refuted');assert.equal(JSON.stringify(original),before);
  const missing=differential(['case.sol'],{}, {listing:()=>result('ready'),fast:()=>({results:[],errors:[]}),certified:()=>({results:[],errors:[]})});
  assert.equal(missing.status,'bug');
  const agree=differential(['case.sol'],{}, {listing:()=>result('ready'),fast:()=>nativeResult('proved'),certified:()=>result('proved')});
  assert.equal(agree.status,'agree');
  const stale=differential(['case.sol'],{}, {listing:()=>result('ready'),fast:()=>({results:[{...listed,sourceHash:'b'.repeat(64),status:'proved'}],errors:[]}),certified:()=>result('proved')});
  assert.equal(stale.status,'bug');
});

test('differential never upgrades a missing or wrong mode marker',()=>{
  for(const verification of [undefined,'direct','certified']) {
    const output=differential(['case.sol'],{}, {listing:()=>result('ready'),fast:()=>({results:[{...listed,status:'proved',verification}],errors:[]}),certified:()=>result('proved')});
    assert.equal(output.status,'bug');
  }
  const output=differential(['case.sol'],{}, {listing:()=>result('ready'),fast:()=>nativeResult('proved'),certified:()=>nativeResult('proved')});
  assert.equal(output.status,'bug');
});

import {policyOf,parseAtoms} from './solidity-lean-assumptions.mjs';
import {reportExitCode} from './solidity-lean.mjs';
test('comparison preserves engine agreement while enforcing caller policy',()=>{
  const policy=policyOf(parseAtoms('callback=withCallback'));
  const output=differential(['case.sol'],{policy}, {listing:()=>result('ready'),fast:()=>nativeResult('proved'),certified:()=>result('proved')});
  assert.equal(output.status,'agree');
  assert.equal(output.fast.results[0].status,'refused');assert.equal(output.certified.results[0].status,'refused');
  assert.equal(reportExitCode('verify',output.fast),1);assert.equal(reportExitCode('verify',output.certified),1);
});
test('synthesized constructor stays in the independent comparison',()=>{
  const constructor={...listed,sourceId:-1,function:'constructor'};
  const output=differential(['case.sol'],{}, {listing:()=>({results:[constructor],errors:[]}),
    fast:()=>({results:[{...constructor,status:'proved',verification:'native'}],errors:[]}),
    certified:()=>({results:[{...constructor,status:'proved'}],errors:[]})});
  assert.equal(output.status,'agree');assert.equal(output.obligations,1);
});

import {mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {freezeSources} from './verify-source.mjs';
import {sourceHash} from './source-locations.mjs';
test('full compilation identity rejects a changed dependency even with unchanged main source',()=>{
  const directory=mkdtempSync(join(tmpdir(),'verify-control-'));
  try {
    const main=join(directory,'Main.sol'),dependency=join(directory,'Dep.sol');
    writeFileSync(main,'import "./Dep.sol";');writeFileSync(dependency,'contract Dep {}');
    const hash=text=>sourceHash(Buffer.from(text));
    const compiled={header:{mainSource:'Main.sol'},sourceUnits:[
      {name:'Main.sol',sourceSha256:hash('import "./Dep.sol";')},{name:'Dep.sol',sourceSha256:hash('contract Dep {}')}]};
    const check=freezeSources(compiled,main);
    writeFileSync(dependency,'contract Changed {}');assert.throws(check,/source changed/);
    writeFileSync(dependency,'contract Dep {}');assert.doesNotThrow(check);
  } finally {rmSync(directory,{recursive:true,force:true});}
  const output=differential(['case.sol'],{}, {listing:()=>result('ready'),
    fast:()=>({results:[{...listed,status:'proved',verification:'native',compilationSha256:'d'.repeat(64)}],errors:[]}),certified:()=>result('proved')});
  assert.equal(output.status,'bug');
});

import {nativeBuild} from './verify-native.mjs';
import {readFileSync,mkdirSync} from 'node:fs';
import {resolve,dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
test('a valid executable hash cannot bind a cache to a different generated input',()=>{
  const root=resolve(dirname(fileURLToPath(import.meta.url)),'..');
  const directory=mkdtempSync(join(tmpdir(),'verify-cache-control-'));
  const key='0'.repeat(64),output=join(directory,key),other='1'.repeat(64);
  const hashFile=path=>sourceHash(readFileSync(path));
  try {
    mkdirSync(output);writeFileSync(join(output,'direct-check'),'control bytes, never executed');
    const buildInputs=Object.fromEntries(['scripts/verify-build.py','scripts/verify_artifacts.py','scripts/direct-runtime-closure.py',
      'web/browser/direct-bridge.c','lean-toolchain','lakefile.toml'].map(p=>[join(root,p),hashFile(join(root,p))]));
    const manifest={version:2,platform:process.platform,arch:process.arch.replace('x64','x86_64'),
      leanCommit:'797c613eb9b6d4ec95db23e3e00af9ac6657f24b',toolchain:readFileSync(join(root,'lean-toolchain'),'utf8').trim(),
      executable:hashFile(join(output,'direct-check')),sourceFiles:[{module:'Solidity.Tools.FastMode.Engine'}],
      bridgeSha256:hashFile(join(root,'web/browser/direct-bridge.c')),
      closureScriptSha256:hashFile(join(root,'scripts/direct-runtime-closure.py')),buildInputs,
      rootModule:'VerifyInput'+other};
    writeFileSync(join(output,'build.json'),JSON.stringify(manifest));
    assert.throws(()=>nativeBuild(output),/different input/);
    manifest.rootModule='VerifyInput'+key;
    manifest.generatedInput={path:join(root,'.lake/verify/inputs',other,'VerifyInput'+key+'.lean'),sha256:'a'.repeat(64)};
    manifest.generatedFixture={path:join(root,'.lake/verify/inputs',other,'source.ast.json'),sha256:'b'.repeat(64)};
    writeFileSync(join(output,'build.json'),JSON.stringify(manifest));
    assert.throws(()=>nativeBuild(output),/different cache/);
  } finally {rmSync(directory,{recursive:true,force:true});}
});

import {sourceCounterexample} from './verify-source.mjs';
test('inherited witness presentation follows exact source IDs across duplicate contract names',()=>{
  const owner=(id,name)=>({nodeType:'ContractDefinition',name:'Base',nodes:[{
    nodeType:'FunctionDefinition',id,parameters:{parameters:[{name,typeDescriptions:{typeString:'uint256'}}]}}]});
  const base=owner(7,'actualParameter'),other=owner(8,'wrongParameter');
  const ast={nodes:[other,base,{nodeType:'ContractDefinition',name:'Derived',nodes:[]}]};
  const row={sourceId:7,contract:'Derived',status:'refuted',counterexample:{certified:false,
    arguments:[{paramIndex:0,modelName:'bound0',value:'42'}]}};
  const before=JSON.stringify(row),witness=sourceCounterexample(ast,row);
  assert.deepEqual(witness,{certified:false,arguments:[{paramIndex:0,modelName:'bound0',value:'42',sourceName:'actualParameter',sourceType:'uint256'}]});
  assert.equal(JSON.stringify(row),before);
  for(const sourceId of [-1,0,99]) assert.equal(sourceCounterexample(ast,{...row,sourceId}),row.counterexample);
  assert.equal(sourceCounterexample({nodes:[base,owner(7,'ambiguous')]},row),row.counterexample);
});

import {decodeMeta,decodeReadings} from './verify-meta.mjs';
test('extended native responses require challenge-bound C command and tactic probes',()=>{
  const nonce='a'.repeat(32),request={sourceId:7,function:'f'};
  const row={...request,reading:'solc',verification:'native',status:'proved',nativeStrategy:'rec_auto'};
  const diagnostics=`FAST_META_C ${nonce} command\nFAST_META_C ${nonce} rec_auto\n`;
  assert.equal(decodeMeta(JSON.stringify([row]),diagnostics,[request],nonce)[0].status,'proved');
  for(const trace of ['',`FAST_META_C command\nFAST_META_C rec_auto\n`,`FAST_META_C ${nonce} command\n`])
    assert.throws(()=>decodeMeta(JSON.stringify([row]),trace,[request],nonce),/compiled/);
  assert.throws(()=>decodeMeta(JSON.stringify([row]),diagnostics,[request],'b'.repeat(32)),/compiled/);
  for(const change of [{sourceId:8},{reading:'clean'},{verification:'certified'}])
    assert.throws(()=>decodeMeta(JSON.stringify([{...row,...change}]),diagnostics,[request],nonce),/identity/);
});

test('discovery metadata cannot masquerade as a native verdict',()=>{
  const requests=[{sourceId:7,function:'f'}],rows=[{sourceId:7,reading:'solc'}];
  assert.deepEqual(decodeReadings(JSON.stringify(rows),requests),rows);
  for(const value of [[],[null],[{sourceId:8,reading:'solc'}],
      [{sourceId:7,reading:'certified'}],[{...rows[0],verification:'native',status:'proved'}]])
    assert.throws(()=>decodeReadings(JSON.stringify(value),requests),/discovery identity/);
  const nonce='a'.repeat(32),trace=`FAST_META_C ${nonce} command\nFAST_META_C ${nonce} rec_auto\n`;
  assert.throws(()=>decodeMeta(JSON.stringify(rows),trace,requests,nonce),/identity/);
});

test('native architecture identity accepts Python ARM64 aliases and rejects other targets',()=>{
  for(const [recorded,runtime] of [['aarch64','arm64'],['arm64','arm64'],['x86_64','x64'],['AMD64','x64'],['x64','x64']])
    assert.equal(nativeArchitectureMatches(recorded,runtime),true);
  for(const [recorded,runtime] of [['aarch64','x64'],['x86_64','arm64'],['arm','arm64'],[undefined,'arm64']])
    assert.equal(nativeArchitectureMatches(recorded,runtime),false);
});

// Source-level failure reports (verify-report.mjs). The fixture rows below are mirrored by
// Solidity/Goals/FailureReportsReadable.lean; the sync test regenerates that table.
const MAX_WORD='115792089237316195423570985008687907853269984665640564039457584007913129639935';
const SOURCE=`// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;
contract Reports {
  uint value;
  uint total;

  /// @custom:key ensures value == x + 1
  function set(uint x) public {
    value = x;
  }

  function square(uint a, uint b) public pure returns (uint r) {
    r = a * b;
    assert(r >= a);
  }

  function countUp(uint n) public pure returns (uint i) {
    i = 0;
    while (i < n) {
      i = i + 1;
    }
    assert(i == n);
  }

  function ping(address target) public {
    (bool ok, ) = target.call("");
    require(ok);
    total = total + 1;
  }

  function slow(uint k) public {
    total = total + k;
  }

  function hashed(bytes memory data) public pure returns (bytes32) {
    return keccak256(data);
  }

  function fact(uint n) public pure returns (uint) {
    if (n == 0) return 1;
    return n * fact(n - 1);
  }
}
`;
/** The declaration's 0-based range, as `sourceLocations` reports it. */
function rangeOf(name) {
  const lines=SOURCE.split('\n');
  const start=lines.findIndex(l=>l.includes(`function ${name}(`));
  let depth=0,end=start;
  for(let k=start;k<lines.length;k++) {
    for(const c of lines[k]) {if(c==='{') depth++; if(c==='}') depth--;}
    if(depth===0 && lines[k].includes('}')) {end=k;break;}
  }
  return {start:{line:start,character:2},end:{line:end,character:3}};
}
const range=(name,common)=>({contract:'Reports',function:name,source:'Reports.sol',range:rangeOf(name),...common});
const bounds=p=>`(0 <= ${p}) = true ∧ (${p} <= ${MAX_WORD}) = true`;
const ROWS=[
  range('set',{status:'refuted',reason:'a concrete call violates the postcondition',
    counterexample:{certified:false,arguments:[{paramIndex:0,modelName:'bound0',value:'0'}]},
    openBranches:[{id:'open/1',sequent:`∀ uint pos(0); ${bounds('pos(0)')} ∧ msg.value = 0 → ∀ uint pos(1); true = true → find(save(storage, value, pos(0)), value) = pos(0) + 1`}]}),
  range('square',{status:'pending',reason:'open proof goals',
    openBranches:[{id:'open/1',sequent:`∀ uint pos(0); ∀ uint pos(1); ${bounds('pos(0)')} ∧ ${bounds('pos(1)')} ∧ msg.value = 0 → (pos(0) * pos(1) <= ${MAX_WORD}) = true → (pos(0) * pos(1) >= pos(0)) = true`}]}),
  range('countUp',{status:'pending',reason:'open proof goals',
    openBranches:[{id:'open/1',sequent:'n i✝ : uint\nh✝ : 0 <= n\n⊢ dl{ [ while (i < n) { i = i + 1; } assert(i == n); ] true }'}]}),
  range('ping',{status:'pending',reason:'open proof goals',assumptions:{callback:'noCallback'},
    openBranches:[{id:'open/1',sequent:`∀ address pos(0); msg.value = 0 → ∀ bool pos(1); pos(1) = true → (find(storage, total) < ${MAX_WORD}) = true`},
      {id:'open/2',sequent:'∀ address pos(0); msg.value = 0 → true = true'}]}),
  range('slow',{status:'error',reason:'Lean subprocess timed out after 30s',tool:{timedOut:true}}),
  range('hashed',{status:'unsupported',reason:'unsupported expression: keccak256 over memory bytes'}),
  range('fact',{status:'pending',reason:"a recursive call its callee's contract does not prove",
    openBranches:[{id:'root',sequent:'⊢ spec!{ fact }'}]}),
  range('set',{status:'proved',reason:''}),
];
import {failureReport,formatReport,declaredNames,parseSequent,STUCK_CLASSES,LIMITS,MARKER} from './verify-report.mjs';
import {withReports} from './verify.mjs';
const stateName=name=>/^old\((.*)\)$/.test(name) ? `.old "${name.slice(4,-1)}"` : `.src "${name}"`;
const leanRow=row=>{
  const r=failureReport(row,SOURCE),first=row.range.start.line+1,last=row.range.end.line+1;
  const report=r ? `some ⟨${r.line}, [${r.state.map(e=>stateName(e.name)).join(', ')}], "${r.class}"⟩` : 'none';
  return `  ⟨"${row.function}", "${row.status}", ${first}, ${last}, ${report}⟩`;
};
test('the Lean goal table is the reports verify-report gives the committed fixture rows',()=>{
  const root=resolve(dirname(fileURLToPath(import.meta.url)),'..');
  const lean=readFileSync(join(root,'Solidity/Goals/FailureReportsReadable.lean'),'utf8');
  const table=/-- BEGIN generated[^\n]*\n([\s\S]*?)-- END generated/.exec(lean)?.[1];
  assert.equal(table,`def fixtureRows : List Row := [\n${ROWS.map(leanRow).join(',\n')}\n]\n`);
  const declared=/def declared : List String :=\s*\[([^\]]*)\]/.exec(lean)[1].split(',').map(s=>JSON.parse(s.trim()));
  assert.deepEqual(declared,[...declaredNames(SOURCE)]);
  const classes=/def classes : List String :=\s*\[([^\]]*)\]/.exec(lean)[1].split(',').map(s=>JSON.parse(s.trim()));
  assert.deepEqual(classes,STUCK_CLASSES);
});
test('every non-proved fixture row has a source-level report',()=>{
  const names=declaredNames(SOURCE);
  for(const row of ROWS) {
    const report=failureReport(row,SOURCE);
    if(row.status==='proved') {assert.equal(report,undefined);continue;}
    assert.ok(STUCK_CLASSES.includes(report.class),row.function);
    assert.ok(report.line>=report.function.startLine && report.line<=report.function.endLine,row.function);
    for(const {name} of report.state) assert.ok(names.has(name.replace(/^old\((.*)\)$/,'$1')),name);
    assert.ok(JSON.stringify(report).length<=LIMITS.report);
  }
  const [set,square,countUp,ping,slow,hashed,fact]=ROWS.map(row=>failureReport(row,SOURCE));
  assert.deepEqual([set.class,square.class,countUp.class,ping.class,slow.class,hashed.class,fact.class],
    ['likely-false','nonlinear','needs-invariant','callback','search-budget','unsupported-feature','needs-invariant']);
  assert.equal(set.residual,'dl{ x == x + 1 }');assert.deepEqual(set.state,[{name:'x',type:'uint'},{name:'value',value:'x'}]);
  assert.equal(square.residual,'dl{ a * b >= a }');assert.deepEqual(square.pathCondition,['msg.value == 0','a * b <= type(uint256).max']);
  assert.equal(countUp.lineKind,'statement');assert.match(countUp.residual,/i = i \+ 1/);
  assert.deepEqual(ping.state.map(e=>e.name),['target','old(total)']);assert.deepEqual(ping.unnamed,['pos(1)']);
  assert.equal(ping.openBranches,2);assert.equal(fact.lineKind,'call');
  assert.equal(slow.residual,null);assert.equal(hashed.lineKind,'declaration');
});
test('internal names never become state names',()=>{
  const sequent='a✝ b : uint\nh✝ : b = a✝\n⊢ dl{ b == a✝ + 1 }';
  assert.deepEqual(parseSequent(sequent).binders.map(b=>b.name),['a✝','b']);
  const report=failureReport({...ROWS[1],openBranches:[{id:'open/1',sequent}]},SOURCE);
  assert.deepEqual(report.state,[{name:'b',type:'uint'}]);assert.deepEqual(report.unnamed,['a✝']);
  // Positions are named after parameters only when every leading binder lines up.
  const shifted=failureReport({...ROWS[1],openBranches:[{id:'open/1',sequent:'∀ uint pos(0); pos(0) = pos(3)'}]},SOURCE);
  assert.deepEqual(shifted.state,[]);assert.deepEqual(shifted.unnamed,['pos(0)','pos(3)']);
});
test('reports stay bounded and mark what they cut',()=>{
  const premises=Array.from({length:40},(_,k)=>`(pos(0) + ${k} * pos(1) <= ${'9'.repeat(70)}) = true`).join(' → ');
  const report=failureReport({...ROWS[1],openBranches:[{id:'open/1',sequent:`∀ uint pos(0); ∀ uint pos(1); ${premises} → ${'pos(0) + '.repeat(200)}1 = 0`}]},SOURCE);
  assert.ok(report.truncated);assert.equal(report.pathCondition.at(-1),MARKER);assert.ok(report.residual.endsWith(MARKER));
  assert.ok(JSON.stringify(report).length<=LIMITS.report);
  assert.ok(formatReport(report).includes(`  ${MARKER}`));
});
test('verify attaches a report to every non-proved row and prints it instead of sequents',()=>{
  const rows=withReports(ROWS.map(row=>({...row,diagnosticSource:'Reports.sol'})),()=>SOURCE);
  assert.deepEqual(rows.map(row=>row.report===undefined),ROWS.map(row=>row.status==='proved'));
  assert.deepEqual(rows.map(row=>row.status),ROWS.map(row=>row.status));
  assert.deepEqual(rows[3].openBranches,ROWS[3].openBranches);
  const missing=withReports([ROWS[0]],()=>{throw new Error('gone');});
  assert.equal(missing[0].report.class,'likely-false');assert.equal(missing[0].report.line,null);
  const text=formatReport(rows[0].report).join('\n');
  assert.match(text,/stuck: likely-false at line 10 \(exit\)/);assert.match(text,/state: x : uint, value = x/);
  assert.doesNotMatch(text,/pos\(/);
});
test('reports resist comments, odd ranges and oversized input',()=>{
  const source=`contract D {\n  uint total;\n  function f(uint k) public {\n    /* while a * b */\n    IToken(owner).transfer(k);\n  }\n  function g(uint k) public { total = k; }\n}\n`;
  const at=(start,end)=>({status:'pending',function:'f',range:{start:{line:start},end:{line:end}}});
  const f=failureReport(at(2,5),source);
  assert.equal(f.class,'callback');assert.equal(f.line,5);
  const g=failureReport({...at(6,6),function:'g',openBranches:[{id:'open/1',sequent:'∀ uint pos(0); find(storage, total)[0] = pos(0)'}]},source);
  assert.equal(g.class,'search-budget');assert.equal(g.lineKind,'exit');assert.deepEqual(g.state.map(e=>e.name),['k','old(total)']);assert.equal(g.residual,'dl{ old(total)[0] == k }');
  for(const [start,end] of [[50,60],[-3,2],[6,3]]) assert.equal(failureReport(at(start,end),source).line,null);
  assert.equal(failureReport({...at(2,5),function:'f(uint',range:{start:{line:1},end:{line:1}}},source).function.name,null);
  assert.equal(failureReport(null,source),undefined);
  // Parameters are named only when position and type agree.
  assert.deepEqual(failureReport({...at(2,5),openBranches:[{id:'open/1',sequent:'∀ bool pos(0); pos(0) = true'}]},source).state,[]);
  const huge=failureReport({...at(2,5),openBranches:[{id:'open/1',sequent:`∀ ${'T'.repeat(5000)} pos(0); pos(${'9'.repeat(5000)}) = 0`}]},source);
  assert.ok(huge.truncated);assert.ok(JSON.stringify(huge).length<=LIMITS.report);
  const many=Array.from({length:20},(_,k)=>`uint s${k};`).join('\n');
  const wide=failureReport({...at(2,5),openBranches:[{id:'open/1',sequent:Array.from({length:20},(_,k)=>`find(storage, s${k}) = 0`).join(' → ')}]},
    source.replace('uint total;',many));
  assert.equal(wide.state.length,LIMITS.state);assert.ok(wide.truncated);
});
test('the walk\'s binder names and stop statement take precedence over source heuristics',()=>{
  const sequent='∀ uint pos(0); msg.value = 0 → ∀ uint pos(1); ∀ uint pos(2); pos(1) = pos(0) + pos(2)';
  const row={...ROWS[2],openBranches:[{id:'open/1',sequent,
    names:[{key:0,name:'n'},{key:1,name:'i'},{key:2,name:'se1'}],stop:{kind:'program',statement:'assert(i == n);'}}]};
  const report=failureReport(row,SOURCE);
  assert.equal(report.residual,'dl{ i == n + pos(2) }');assert.deepEqual(report.unnamed,['pos(2)']);
  assert.deepEqual(report.state.map(e=>e.name),['n','i']);
  assert.equal(report.line,22);assert.equal(report.lineKind,'statement');assert.equal(report.lineFrom,'walk');
  // Conflicting names for one key are not used; a stop statement not in the source falls back.
  const fallback=failureReport({...row,openBranches:[{...row.openBranches[0],names:[{key:1,name:'i'},{key:1,name:'n'}],
    stop:{kind:'program',statement:'nowhere();'}}]},SOURCE);
  assert.match(fallback.residual,/pos\(1\)/);assert.equal(fallback.lineFrom,'source');assert.equal(fallback.lineKind,'loop');
});
test('mutation kills: stuck class and state evidence',()=>{
  const src=`contract D {\n  uint total;\n  uint value;\n  function f(uint k) public {\n    assert(k > 0);\n    total = k;\n    assert(total == k);\n    total = k;\n  }\n  function m(uint k) public {\n    total = k * k;\n  }\n  function r(uint k) public {\n    r(k);\n  }\n  function c(uint k) public {\n    /* while (k > 0) */ total = k;\n  }\n}\n`;
  const at=(a,b,x={})=>failureReport({status:'pending',function:'f',range:{start:{line:a},end:{line:b}},...x},src);
  const seq=s=>({openBranches:[{id:'open/1',sequent:s}]});
  const cls=(x,a=3,b=8)=>at(a,b,x).class;
  assert.equal(cls({status:'refuted'}),'likely-false');
  assert.equal(cls({counterexample:{}}),'likely-false');
  for(const status of ['unsupported','excluded','skipped','internal','notRun']) assert.equal(cls({status}),'unsupported-feature');
  assert.equal(cls({reason:'unsupported expression'}),'unsupported-feature');
  assert.equal(cls({tool:{timedOut:true}},9,11),'search-budget');
  assert.equal(cls({reason:'timed out'},9,11),'search-budget');
  assert.equal(cls({reason:'callback'}),'callback');
  assert.equal(cls({assumptions:{callback:'withCallback'}}),'callback');
  assert.equal(cls({reason:'loop'}),'needs-invariant');
  assert.equal(cls({},12,14),'needs-invariant');
  assert.equal(cls({},15,17),'search-budget');
  assert.equal(cls(seq('⊢ dl{ [ while (b) { } ] true }')),'needs-invariant');
  assert.equal(cls({},9,11),'nonlinear');
  assert.equal(cls(seq('k = 0'),9,11),'search-budget');
  assert.equal(at(3,8).line,7);
  assert.deepEqual(at(3,8,seq('find(storage, zz) = 0')).state,[]);
  assert.deepEqual(at(3,8,seq('save(storage, zz, 1) = 0')).state,[]);
  assert.equal(at(3,8,seq('find(save(storage, value, 1), total) = 0')).residual,'dl{ old(total) == 0 }');
  assert.deepEqual(at(3,8,seq('∀ uint k; save(storage, k, 1) = 0')).state,[{name:'k',type:'uint'}]);
  assert.equal(at(3,99).function.endLine,20);
  const long='s'.repeat(LIMITS.name+1);
  assert.deepEqual(failureReport({status:'pending',...seq(`find(storage, ${long}) = 0`)},`uint ${long};`).state,[]);
});
