import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync,writeFileSync,mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {PassThrough} from 'node:stream';
import {join,dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {VerifyServer,serve,inspectFlagsOf,processRunner} from './verify-server.mjs';
import {parse,unitKeys,applyEdits,lineOf,sha256} from './verify-server/source.mjs';
import {zoomTrace,zoomLine} from './verify-server/zoom.mjs';
import {leanTable,readLeanTable,agrees,pairRows,GOAL,TRANSCRIPT,SESSION} from './verify-server/record.mjs';

const here=dirname(fileURLToPath(import.meta.url));
const fixtures=join(here,'verify-server/fixtures'),AGENT=join(fixtures,'Agent.sol');
const agent=readFileSync(AGENT,'utf8');

test('the committed transcript is the Lean goal table and satisfies agrees',()=>{
  const transcript=JSON.parse(readFileSync(TRANSCRIPT,'utf8'));
  assert.equal(readLeanTable(readFileSync(GOAL,'utf8')),leanTable(transcript.rows));
  assert.ok(agrees(transcript.rows));
  const session=JSON.parse(readFileSync(SESSION,'utf8'));
  assert.equal(transcript.calls.length,session.calls.length);
  // Every verify/batch candidate of the session is in the transcript.
  for(const [i,c] of session.calls.entries()) {
    const labels=c.method==='verify'?['main']:c.method==='batch'?c.params.candidates.map(x=>x.label):[];
    for(const label of labels) assert.ok(transcript.rows.some(r=>r.call===i+1 && r.candidate===label),`call ${i+1} ${label}`);
  }
});

test('agrees mirrors the Lean check and pairing marks missing rows',()=>{
  const row=(server,oneShot,cached)=>({call:1,candidate:'main',function:'f()',server,oneShot,cached});
  assert.ok(agrees([row('proved','proved',true),row('pending','pending',false)]));
  assert.ok(!agrees([row('proved','pending',true),row('proved','proved',false)]));
  assert.ok(!agrees([row('missing','missing',true),row('proved','proved',false)]));
  assert.ok(!agrees([row('proved','proved',true)]));
  assert.ok(!agrees([]));
  const paired=pairRows(1,'main',[{signature:'f()',status:'proved',cached:true}],[{signature:'g()',status:'proved'}]);
  assert.deepEqual(paired.map(r=>[r.function,r.server,r.oneShot]),[['f()','proved','missing'],['g()','missing','proved']]);
});

test('spec edits replace keyed clauses and keep other NatSpec',()=>{
  const set=applyEdits(agent,[{function:'set',clauses:['ensures value == x + 1']}]);
  assert.match(set,/\/\/\/ @custom:key ensures value == x \+ 1\n  function set/);
  assert.doesNotMatch(set,/ensures value == x\n/);
  const loop=applyEdits(agent,[{function:'countUp',loop:0,clauses:['invariant i <= 2','decreases 3 - i']}]);
  assert.match(loop,/\/\/\/ @custom:key box\n  function countUp/);
  assert.match(loop,/    \/\/\/ @custom:key invariant i <= 2\n    \/\/\/ @custom:key decreases 3 - i\n    while/);
  assert.doesNotMatch(loop,/invariant i <= 3/);
  const inv=applyEdits(agent,[{contract:true,clauses:['invariant total <= 1000']}]);
  assert.match(inv,/\/\/\/ @custom:key invariant total <= 1000\ncontract Agent/);
  const skip=applyEdits(agent,[{function:'countUp',clauses:['skip'],remove:['box']}]);
  assert.match(skip,/\/\/\/ @custom:key skip\n  function countUp/);assert.doesNotMatch(skip,/key box/);
  assert.equal(applyEdits(agent,[{line:3,text:'contract Agent { // x'}]).split('\n')[2],'contract Agent { // x');
  assert.equal(applyEdits(agent,[{line:1,insert:'// top'},{line:1,delete:true}]),agent);
  assert.throws(()=>applyEdits(agent,[{function:'set',clauses:['ensures a\nensures b']}]),/one line/);
  assert.throws(()=>applyEdits(agent,[{function:'set',clauses:['ensures */ x']}]),/one line/);
  assert.throws(()=>applyEdits(agent,[{function:'nope',clauses:[]}]),/no function/);
  assert.throws(()=>applyEdits(agent,[{function:'countUp',loop:1,clauses:[]}]),/no loop/);
  const dw='contract W {\n  function f() public {\n    uint i;\n    do { i++; } while (i < 3);\n    /// @custom:key invariant i <= 9\n    while (i < 9) { i++; }\n  }\n}\n';
  assert.equal(parse(dw).contracts[0].defs[0].loops.length,2);
  assert.match(applyEdits(dw,[{function:'f',loop:1,clauses:['invariant i <= 10']}],'W'),/invariant i <= 10\n    while \(i < 9\)/);
  assert.throws(()=>applyEdits('contract B {\n  /** @custom:key ensures true */\n  function f() public {}\n}\n',[{function:'f',clauses:['ensures false']}],'B'),/line edits/);
  const over='contract O {\n  function f(uint a) public {}\n  function f(bool b) public {}\n}\n';
  assert.throws(()=>applyEdits(over,[{function:'f',clauses:['ensures true']}]),/overloaded/);
  assert.match(applyEdits(over,[{function:'f',overload:1,clauses:['ensures true']}]),/ensures true\n  function f\(bool/);
});

const sk2=t=>Object.fromEntries([...unitKeys(parse(t),'M')].map(([n,u])=>[n,u.key]));
const CALLS=`contract C {
  uint s;
  /// @custom:key ensures s == 1
  function a() public { s = 1; }
  /// @custom:key ensures s == 2
  function b() public { helper(); }
  function helper() internal { s = 2; }
  /// @custom:key ensures true
  function c() public { s = 3; }
}
`;
test('unit keys change only for the edited function and its callers',()=>{
  const keys=t=>Object.fromEntries([...unitKeys(parse(t),'C')].map(([n,u])=>[n,u.key]));
  const base=keys(CALLS);
  const diff=t=>{const k=keys(t);return Object.keys(base).filter(n=>k[n]!==base[n]).sort();};
  assert.deepEqual(diff(applyEdits(CALLS,[{function:'a',clauses:['ensures s == 2']}],'C')),['a']);
  assert.deepEqual(diff(CALLS.replace('s = 2;','s = 4;')),['b','helper']);
  assert.deepEqual(diff(CALLS.replace('uint s;','uint s; uint t;')),['a','b','c','helper']);
  assert.deepEqual(diff(CALLS.replace('ensures true','ensures s == 3')),['c']);
  assert.deepEqual(diff(CALLS.replace('contract C','/// @custom:key invariant s <= 9\ncontract C')),['a','b','c','helper']);
  assert.deepEqual(diff(CALLS+'contract D { function a() public {} }\n'),['a','b','c','helper']);
  // A function moved down by an edit above it keeps its key.
  assert.deepEqual(diff(applyEdits(CALLS,[{function:'a',clauses:['ensures s == 1','ensures s >= 1']}],'C')),['a']);
  // A function named only in NatSpec, a modifier body or an invariant still counts.
  const spec=CALLS.replace('ensures true','ensures s == helper2()').replace('}\n}\n','}\n  function helper2() internal returns (uint) { return 3; }\n}\n');
  const sk=t=>Object.fromEntries([...unitKeys(parse(t),'C')].map(([n,u])=>[n,u.key]));
  const k0=sk(spec),k1=sk(spec.replace('return 3;','return 4;'));
  assert.deepEqual(Object.keys(k0).filter(n=>k0[n]!==k1[n]).sort(),['c','helper2']);
  const mod='contract M {\n  modifier m() { check(); _; }\n  function check() internal {}\n  function f() public m {}\n  function g() public {}\n}\n';
  const m0=sk2(mod),m1=sk2(mod.replace('function check() internal {}','function check() internal { require(false); }'));
  assert.deepEqual(Object.keys(m0).filter(n=>m0[n]!==m1[n]).sort(),['check','f','g']);
  const strings=parse('contract S { string x = "}"; /* { */ function f() public {} }');
  assert.deepEqual(strings.contracts[0].defs.map(d=>d.name),['f']);
});

/** A stand-in for one-shot verify: a function is refuted when its own text
 * or its callees' text contains WRONG, or when the contract invariant mentions
 * BAD; rows carry 0-based declaration ranges like the real ones. */
function fakeRunner(log) {
  const rowsOf=(text,contract,fn)=>{
    const model=parse(text),c=model.contracts.find(k=>k.name===contract);
    const inv=/BAD/.test(text.slice(c.start,c.keyword));
    const body=d=>{
      let t=text.slice(d.start,d.end);
      for(const m of t.matchAll(/\b(\w+)\(/g)) for(const e of c.defs) if(e.name===m[1] && e!==d) t+=text.slice(e.start,e.end);
      return t;
    };
    return c.defs.filter(d=>fn===undefined || d.name===fn).map(d=>({function:d.name,signature:d.name+'()',
      status:inv || /WRONG/.test(body(d))?'refuted':'proved',reason:'',
      range:{start:{line:lineOf(text,d.keyword)-1,character:2},end:{line:lineOf(text,d.end)-1,character:3}}}));
  };
  return {
    build:async()=>{log.push('build');},
    verify:async({file,contract,fn})=>{log.push(fn??'*');const text=readFileSync(file,'utf8');return {results:rowsOf(text,contract,fn),errors:[]};},
    inspect:async()=>{log.push('inspect');return {results:[{tree:JSON.parse(readFileSync(join(fixtures,'countUp-inv2.tree.json'),'utf8'))}],errors:[]};},
    rowsOf,
  };
}
const server=(log,extra={})=>new VerifyServer({runner:{...fakeRunner(log),...extra},jobs:2,fingerprint:()=>'fp'});
const status=r=>r.rows.map(x=>[x.function,x.status,x.cached]);

test('the server re-checks only changed functions and agrees with a fresh run',async()=>{
  const log=[],s=server(log),fresh=fakeRunner([]);
  const call=async edits=>{const reply=await s.handle({id:1,method:'verify',params:{source:AGENT,contract:'Agent',edits}});assert.ok(reply.ok,reply.error);return reply.result;};
  const cold=await call([]);
  assert.deepEqual(log,['build','*']);assert.equal(cold.mode,'contract');
  const warm=await call([]);
  assert.equal(warm.runs,0);assert.ok(warm.rows.every(r=>r.cached));assert.deepEqual(log,['build','*']);
  const edits=[{function:'set',clauses:['ensures WRONG','ensures value == x']}];
  const edited=await call(edits);
  assert.deepEqual(log.slice(2),['set']);assert.deepEqual(edited.rechecked,['set']);
  assert.deepEqual(status(edited).find(r=>r[0]==='set'),['set','refuted',false]);
  // Cached rows below the edit move with their function: same lines as a fresh run.
  const text=applyEdits(agent,edits,'Agent'),expected=fresh.rowsOf(text,'Agent');
  assert.deepEqual(edited.rows.map(r=>[r.function,r.status,r.line]),expected.map(r=>[r.function,r.status,r.range.start.line+1]));
  // A contract-level change dirties every function: one contract run.
  const inv=await call([{contract:true,clauses:['invariant BAD']}]);
  assert.equal(inv.mode,'contract');assert.ok(inv.rows.every(r=>r.status==='refuted' && !r.cached));
  // Random edit sequences: the cache never answers differently from a fresh run.
  const clauses=['ensures WRONG','ensures total >= 0','requires total < 100'];
  for(let i=0;i<12;i++) {
    const fn=['inc','set','pick','countUp'][i%4],edits=[{function:fn,clauses:[clauses[(i*7)%3]]}];
    if(i%5===0) edits.push({function:'inc',clauses:['ensures WRONG']});
    const reply=await call(edits);
    const want=fresh.rowsOf(applyEdits(agent,edits,'Agent'),'Agent');
    assert.deepEqual(reply.rows.map(r=>[r.signature,r.status,r.line]),want.map(r=>[r.signature,r.status,r.range.start.line+1]));
  }
});

test('batch shares runs, and odd or failing function runs are handled',async()=>{
  const log=[],s=server(log);
  await s.handle({method:'verify',params:{source:AGENT,contract:'Agent'}});
  const same=[{function:'pick',clauses:['ensures WRONG']}];
  const reply=await s.handle({method:'batch',params:{source:AGENT,contract:'Agent',candidates:[{label:'a',edits:same},{label:'b',edits:same},{label:'c',edits:[{function:'nope',clauses:[]}]}]}});
  assert.ok(reply.ok);
  const [a,b,c]=reply.result.candidates;
  assert.deepEqual(log.filter(x=>x==='pick'),['pick']);
  assert.deepEqual(status(a),status(b));assert.match(c.error,/no function/);
  // A function run that answers for another function falls back to the contract run.
  const odd=[],o=server(odd,{verify:async({file,contract,fn})=>{odd.push(fn??'*');
    const rows=fakeRunner([]).rowsOf(readFileSync(file,'utf8'),contract);return {results:fn?rows.slice(0,1).map(r=>({...r,function:'other'})):rows,errors:[]};}});
  await o.handle({method:'verify',params:{source:AGENT,contract:'Agent'}});
  const r=await o.handle({method:'verify',params:{source:AGENT,contract:'Agent',edits:[{function:'set',clauses:['ensures value >= x']}]}});
  assert.equal(r.result.mode,'contract');assert.deepEqual(odd,['build','*','set','*']);
  // A run with errors is answered but never cached.
  let n=0;const e=server([],{verify:async({file,contract})=>{n++;return {results:fakeRunner([]).rowsOf(readFileSync(file,'utf8'),contract),errors:[{reason:'timeout'}]};}});
  const first=await e.handle({method:'verify',params:{source:AGENT,contract:'Agent'}});
  assert.equal(first.result.rows.length,5);assert.equal(first.result.errors.length,1);
  await e.handle({method:'verify',params:{source:AGENT,contract:'Agent'}});assert.equal(n,2);
});

test('zoom: trace to the stuck point and the state at a source line',async()=>{
  const tree=JSON.parse(readFileSync(join(fixtures,'countUp-inv2.tree.json'),'utf8'));
  const text=applyEdits(agent,[{function:'countUp',loop:0,clauses:['invariant i <= 2']}],'Agent');
  const trace=zoomTrace(tree);
  assert.equal(trace.openGoals,1);assert.equal(trace.trace.at(-1).rule,'OPEN GOAL');
  assert.match(trace.sequent.text,/i <= 2 }$/);
  assert.equal(zoomTrace(tree,{step:5}).trace[5].rule,'whileInvariantBox');
  assert.throws(()=>zoomTrace(tree,{step:99}),/step/);
  const loopLine=text.split('\n').findIndex(l=>l.includes('while (i < 3)'))+1;
  const body=zoomLine(tree,text,loopLine+2);
  assert.ok(body.matched);assert.equal(body.code,'i = i + 1;');assert.match(body.sequent.text,/se1 = true/);
  assert.equal(zoomLine(tree,text,loopLine).trace.at(-1).rule,'whileInvariantBox');
  assert.equal(zoomLine(tree,text,1).matched,false);
  // Through the server: zoom runs inspect once per function and input key.
  const log=[],s=server(log);
  const v=await s.handle({method:'verify',params:{source:AGENT,contract:'Agent',edits:[{function:'countUp',loop:0,clauses:['invariant i <= 2']}]}});
  const id=v.result.rows.find(r=>r.function==='countUp').row;
  const z1=await s.handle({method:'zoom',params:{row:id}}),z2=await s.handle({method:'zoom',params:{row:id,line:loopLine+2}});
  assert.ok(z1.ok && z2.ok);assert.equal(z2.result.code,'i = i + 1;');
  assert.deepEqual(log.filter(x=>x==='inspect'),['inspect']);
  assert.equal((await s.handle({method:'zoom',params:{row:'nope'}})).ok,false);
  // Default verify replies carry no trees, sequents or counterexamples.
  assert.ok(v.result.rows.every(r=>!('counterexample' in r) && !('openBranches' in r) && !('tree' in r)));
});

test('an input with a non-relative import is never served from the cache',async()=>{
  const log=[],s=server(log);
  const edits=[{line:2,insert:'import "@lib/X.sol";'}];
  for(let i=0;i<2;i++) {
    const r=await s.handle({method:'verify',params:{source:AGENT,contract:'Agent',edits}});
    assert.ok(r.ok,r.error);assert.match(r.result.cache,/off/);assert.ok(r.result.rows.every(x=>!x.cached));
  }
  assert.deepEqual(log,['build','*','*']);
});

test('review: same-line imports, declaration placement, zoom freshness, imported locations',async()=>{
  // A clause never lands above code that shares the declaration's line.
  assert.throws(()=>applyEdits('contract C { function f() public {} }\n',[{function:'f',clauses:['ensures false']}],'C'),/own line/);
  const dir=mkdtempSync(join(tmpdir(),'verify-server-test-'));
  try {
    const main=join(dir,'Main.sol'),dep=join(dir,'Dep.sol');
    writeFileSync(main,'pragma solidity ^0.8.0; import "./Dep.sol";\ncontract M {\n  /// @custom:key ensures true\n  function f() public {}\n  function g() public {}\n}\n');
    writeFileSync(dep,'contract Dep {}\n');
    const log=[],s=server(log,{inspect:async()=>{log.push('inspect');return {results:[{tree:JSON.parse(readFileSync(join(fixtures,'countUp-inv2.tree.json'),'utf8'))}],errors:[]};}});
    const call=async edits=>(await s.handle({method:'verify',params:{source:main,contract:'M',edits}})).result;
    const first=await call([]);await call([]);
    assert.deepEqual(log,['build','*']);
    // A dependency named after other code on its line still keys the cache.
    writeFileSync(dep,'contract Dep { uint changed; }\n');
    await call([]);assert.deepEqual(log,['build','*','*']);
    // Zoom refuses a row whose dependencies changed after it was verified.
    writeFileSync(dep,'contract Dep { uint again; }\n');
    const z=await s.handle({method:'zoom',params:{row:first.rows[0].row}});
    assert.equal(z.ok,false);assert.match(z.error,/imported file changed/);
    // A row located in an imported unit keeps its file, range and report when served from cache.
    const away={start:{line:7,character:0},end:{line:9,character:1}};
    const t=server([],{verify:async({file,contract,fn})=>({errors:[],results:fakeRunner([]).rowsOf(readFileSync(file,"utf8"),contract,fn)
      .map(r=>({...r,source:file,diagnosticSource:dep,range:away,status:'pending',report:{line:8}}))})});
    await t.handle({method:'verify',params:{source:main,contract:'M'}});
    const moved=await t.handle({method:'verify',params:{source:main,contract:'M',edits:[{function:'f',clauses:['ensures true','ensures 1 == 1']}]}});
    const g=moved.result.rows.find(r=>r.function==='g'),row=t.rows.get(g.row).row;
    assert.ok(g.cached);
    assert.equal(row.diagnosticSource,dep);assert.deepEqual(row.range,away);assert.deepEqual(row.report,{line:8});
  } finally {rmSync(dir,{recursive:true,force:true});}
});

test('review 2: remapped dependencies key the cache, zoom re-checks after inspect, policy flags skip inspect',async()=>{
  assert.deepEqual(inspectFlagsOf(['--require','callback=noCallback','--solkey','K','--deny','tails=clean','--self-address','7']),
    ['--solkey','K','--self-address','7']);
  const dir=mkdtempSync(join(tmpdir(),'verify-server-remap-'));
  try {
    const main=join(dir,'Main.sol'),dep=join(dir,'Dep.sol'),alt=join(dir,'Alt.sol');
    writeFileSync(main,'import "./Dep.sol";\ncontract M {\n  /// @custom:key ensures true\n  function f() public {}\n}\n');
    writeFileSync(dep,'contract Dep {}\n');writeFileSync(alt,'contract Alt {}\n');
    writeFileSync(join(dir,'remappings.txt'),'Dep.sol=Alt.sol\n');
    const tree=JSON.parse(readFileSync(join(fixtures,'countUp-inv2.tree.json'),'utf8'));
    let during=()=>{};
    const log=[],s=server(log,{inspect:async()=>{log.push('inspect');during();return {results:[{tree}],errors:[]};}});
    const call=async()=>(await s.handle({method:'verify',params:{source:main,contract:'M'}})).result;
    const first=await call();await call();
    assert.deepEqual(log,['build','*']);
    // The compiler reads Alt.sol through the remapping: changing it re-checks.
    writeFileSync(alt,'contract Alt { uint changed; }\n');
    const second=await call();assert.deepEqual(log,['build','*','*']);
    // Dep.sol is not read at all, so changing it does not.
    writeFileSync(dep,'contract Dep { uint unused; }\n');
    await call();assert.deepEqual(log,['build','*','*']);
    // A dependency changed while inspect runs: the tree is refused and not kept.
    during=()=>writeFileSync(alt,'contract Alt { uint again; }\n');
    const z=await s.handle({method:'zoom',params:{row:second.rows[0].row}});
    assert.equal(z.ok,false);assert.match(z.error,/during zoom/);assert.equal(s.trees.size,0);
    assert.notEqual(first.rows[0].row,undefined);
  } finally {rmSync(dir,{recursive:true,force:true});}
});

test('stdio protocol: ready line, one reply per request, errors stay replies',async()=>{
  const input=new PassThrough(),output=new PassThrough();let text='';output.on('data',d=>{text+=d;});
  const done=serve(input,output,server([]));
  input.write('{"id":1,"method":"stats"}\nnot json\n{"id":2,"method":"nope"}\n');
  input.write(JSON.stringify({id:3,method:'verify',params:{source:AGENT,contract:'Agent'}})+'\n{"id":4,"method":"shutdown"}\n');
  assert.equal(await done,0);
  const lines=text.trim().split('\n').map(l=>JSON.parse(l));
  assert.deepEqual(lines[0],{ready:true,buildMs:lines[0].buildMs});
  assert.deepEqual(lines.slice(1).map(l=>[l.id,l.ok]),[[1,true],[null,false],[2,false],[3,true],[4,true]]);
  assert.equal(lines[4].result.input,sha256(agent));
});

test('mutation kills: agrees and pairRows',()=>{
  const row=(server,oneShot,cached)=>({call:1,candidate:'main',function:'f()',server,oneShot,cached});
  const ok=[row('proved','proved',true),row('proved','proved',false)];
  assert.ok(!agrees([...ok,row('proved','failed',false)]));        // length only; first row only
  assert.ok(!agrees([...ok,row('ambiguous','ambiguous',false)]));
  assert.ok(!agrees([row('proved','proved',false)]));              // no cached answer
  const f=(status,cached)=>({signature:'f()',status,cached});
  assert.deepEqual(pairRows(1,'main',[f('proved',true),f('refuted',true)],[f('proved')]).map(r=>[r.server,r.oneShot,r.cached]),[['ambiguous','proved',false]]);
  assert.equal(pairRows(1,'main',[f('proved',false)],[f('proved')])[0].cached,false);
});

test('mutation kills: unit keys follow call chains and other headers',()=>{
  const chain='contract M {\n  function a() public { b(); }\n  function b() internal { c(); }\n  function c() internal { d(); }\n  function d() internal { }\n  function e(uint x) public { }\n}\n';
  const k=sk2(chain),diff=t=>{const n=sk2(t);return Object.keys(k).filter(x=>n[x]!==k[x]).sort();};
  assert.deepEqual(diff(chain.replace('d() internal { }','d() internal { revert(); }')),['a','b','c','d']);
  assert.deepEqual(diff(chain.replace('e(uint x)','e(uint y)')),['a','b','c','d','e']);
});

test('mutation kills: rebuilds, failed runs, summaries and concurrent inputs',async()=>{
  const V=(s,edits)=>s.handle({method:'verify',params:{source:AGENT,contract:'Agent',edits}});
  const wrong=[{function:'set',clauses:['ensures WRONG']}],more=[{function:'set',clauses:['ensures value == x','ensures value >= x']}];
  // A changed build is rebuilt and empties the cache, also when it changes back.
  let fp='1';const log=[],b=new VerifyServer({runner:fakeRunner(log),jobs:2,fingerprint:()=>fp});
  for(fp of ['1','2','1']) await V(b,[]);
  assert.deepEqual(log,['build','*','build','*','build','*']);
  // One function run at a time goes wrong after a good contract run.
  const after=async(fnRun,edits=wrong)=>{const s=server([],{verify:async a=>a.fn===undefined?fakeRunner([]).verify(a):fnRun(a)});await V(s,[]);return V(s,edits);};
  const empty=await after(async()=>({results:[],errors:[]}));
  assert.equal(empty.result.mode,'contract');assert.equal(empty.result.rows.length,5);
  const thrown=await after(async()=>{throw new Error('runner broke');});
  assert.equal(thrown.ok,false);assert.equal(thrown.error,'runner broke');
  const failed=await after(async a=>({...await fakeRunner([]).verify(a),errors:[{reason:'timeout'}]}));
  assert.deepEqual(failed.result.errors,[{reason:'timeout'}]);
  const pend=await after(async a=>({errors:[],results:(await fakeRunner([]).verify(a)).results.map(r=>({...r,status:'pending',reason:'open goal'}))}));
  const set=pend.result.rows.find(r=>r.function==='set');
  assert.deepEqual([set.status,set.reason],['pending','open goal']);assert.deepEqual(pend.result.summary,{proved:4,pending:1});
  // A cached row names the input it was checked on.
  assert.equal(pend.result.rows.find(r=>r.function==='inc').checkedInput,sha256(agent).slice(0,12));
  assert.equal(set.checkedInput,undefined);
  // Concurrent calls on different inputs never share a run.
  const cold=server([]),[c1,c2]=await Promise.all([V(cold,[]),V(cold,wrong)]);
  const st=r=>r.result.rows.find(x=>x.function==='set').status;
  assert.deepEqual([st(c1),st(c2)],['proved','refuted']);
  const warm=server([]);await V(warm,[]);
  const [w1,w2]=await Promise.all([V(warm,more),V(warm,wrong)]);
  assert.deepEqual([st(w1),st(w2)],['proved','refuted']);
  // A cached failure report is rebuilt for the text it is served with.
  const rep=server([],{verify:async a=>({errors:[],results:(await fakeRunner([]).verify(a)).results.map(r=>({...r,status:'pending',report:{line:-1}}))})});
  await V(rep,[]);
  const moved=await V(rep,more);
  const rebuilt=moved.result.rows.find(r=>r.function==='countUp').report,edited=applyEdits(agent,more,'Agent').split('\n');
  assert.deepEqual([rebuilt.class,rebuilt.lineKind,rebuilt.function.name],['needs-invariant','loop','countUp']);
  assert.match(edited[rebuilt.line-1],/^\s*(while|for)\b/);assert.match(edited[rebuilt.function.startLine-1],/function countUp\b/);
  assert.notEqual(agent.split('\n')[rebuilt.line-1],edited[rebuilt.line-1]);
});

test('mutation kills: an import changed during verification is refused',async()=>{
  const dir=mkdtempSync(join(tmpdir(),'verify-server-race-'));
  try {
    const main=join(dir,'Main.sol'),dep=join(dir,'Dep.sol');
    writeFileSync(main,'import "./Dep.sol";\ncontract M {\n  function f() public {}\n}\n');writeFileSync(dep,'contract Dep {}\n');
    const s=server([],{verify:async a=>{writeFileSync(dep,'contract Dep { uint changed; }\n');return fakeRunner([]).verify(a);}});
    const r=await s.handle({method:'verify',params:{source:main,contract:'M'}});
    assert.equal(r.ok,false);assert.match(r.error,/during verification/);assert.equal(s.units.size,0);
  } finally {rmSync(dir,{recursive:true,force:true});}
});

test('mutation kills: fallback, uncacheable and rebuilt runs are not mixed',async()=>{
  const V=(s,edits)=>s.handle({method:'verify',params:{source:AGENT,contract:'Agent',edits}});
  const wrong=[{function:'set',clauses:['ensures WRONG']}];
  // A failing fallback contract run answers with its own rows, not with cached ones.
  let bad=false;const f=server([],{verify:async a=>{const r=await fakeRunner([]).verify(a);if(!bad) return r;
    return a.fn!==undefined?{results:[],errors:[]}:{results:r.results.map(x=>({...x,status:'pending'})),errors:[{reason:'timeout'}]};}});
  await V(f,[]);bad=true;
  assert.deepEqual((await V(f,wrong)).result.rows.map(r=>[r.function,r.status]),
    ['inc','set','pick','twice','countUp'].map(fn=>[fn,'pending']));
  // Concurrent uncacheable calls run separately.
  const log=[],u=server(log),edits=[{line:2,insert:'import "@lib/X.sol";'}];
  await Promise.all([V(u,edits),V(u,edits)]);assert.deepEqual(log.filter(x=>x==='*'),['*','*']);
  // A run started before a rebuild does not answer a call made after it.
  let fp='1',n=0,second;const b=new VerifyServer({jobs:2,fingerprint:()=>fp,runner:{...fakeRunner([]),verify:async a=>{
    if(++n===1) {fp='2';second=V(b,[]);await new Promise(r=>setTimeout(r,20));}return fakeRunner([]).verify(a);}}});
  await V(b,[]);await second;assert.equal(n,2);
});

test('mutation kills: a server flag cannot leave certified mode',async()=>{
  const answer=await processRunner(['--mode','fast']).verify({file:AGENT,contract:'Agent'}).catch(e=>e.message);
  assert.match(JSON.stringify(answer),/duplicate --mode/);
});
