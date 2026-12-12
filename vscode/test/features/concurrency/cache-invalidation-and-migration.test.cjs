// Rows: behavior:cache-invalidation-and-migration.
// Real fingerprints over real files; the service runs with an injected compiler
// and verifier (answers are stubbed, cache keys and invalidation are real).
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {fingerprint}=require('../../../src/worker-pool.cjs');
const {directFingerprint}=require('../../../src/direct-runtime.cjs');
const {service,settle,deferred,hash,provedRow,source}=require('./support.cjs');

// A minimal backend checkout: only the files the fingerprint reads.
function checkout(){
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'fingerprint-')),solkey=path.join(root,'solkey/keyext.solidity.core');
  const write=(file,text)=>{fs.mkdirSync(path.dirname(path.join(root,file)),{recursive:true});fs.writeFileSync(path.join(root,file),text);};
  write('lean-toolchain','leanprover/lean4:v4.0.0\n');write('lakefile.toml','name = "x"\n');write('lake-manifest.json','{}\n');
  write('Solidity/A.lean','def a := 1\n');write('Solidity/Deep/B.lean','def b := 2\n');write('scripts/tool.mjs','export const x=1;\n');write('vscode/src/x.cjs','module.exports=1;\n');
  write('solkey/keyext.solidity.core/build.gradle','// no pinned compiler file\n');
  const saved={SOLKEY_ROOT:process.env.SOLKEY_ROOT,SOLIDITY_LEAN_DIRECT_DIR:process.env.SOLIDITY_LEAN_DIRECT_DIR};
  process.env.SOLKEY_ROOT=path.join(root,'solkey');delete process.env.SOLIDITY_LEAN_DIRECT_DIR;
  return{root,write,solkey,dispose(){for(const [key,value] of Object.entries(saved))if(value===undefined)delete process.env[key];else process.env[key]=value;fs.rmSync(root,{recursive:true,force:true});}};
}

test('the backend fingerprint is stable for unchanged inputs and changes with every relevant input',()=>{
  const c=checkout();
  try{
    const base=fingerprint(c.root,{sourcesOnly:true});
    assert.match(base,/^[0-9a-f]{64}$/);assert.equal(fingerprint(c.root,{sourcesOnly:true}),base,'unchanged inputs');
    const seen=new Set([base]);
    const changed=(label,edit)=>{edit();const next=fingerprint(c.root,{sourcesOnly:true});assert.equal(seen.has(next),false,label+' changes the fingerprint');seen.add(next);};
    changed('a Lean source edit',()=>c.write('Solidity/A.lean','def a := 2\n'));
    changed('a nested Lean source edit',()=>c.write('Solidity/Deep/B.lean','def b := 3\n'));
    const withoutModule=fingerprint(c.root,{sourcesOnly:true});
    changed('a new Lean module',()=>c.write('Solidity/C.lean','def c := 0\n'));
    fs.rmSync(path.join(c.root,'Solidity/C.lean'));assert.equal(fingerprint(c.root,{sourcesOnly:true}),withoutModule,'removing the module restores the earlier identity');
    changed('a compiler script edit',()=>c.write('scripts/tool.mjs','export const x=2;\n'));
    changed('an editor source edit',()=>c.write('vscode/src/x.cjs','module.exports=2;\n'));
    changed('a toolchain change',()=>c.write('lean-toolchain','leanprover/lean4:v4.1.0\n'));
    changed('a manifest change',()=>c.write('lake-manifest.json','{"packages":[]}\n'));
    changed('a compiler pin change',()=>c.write('solkey/keyext.solidity.core/build.gradle','// other pin\n'));
    c.write('Solidity/notes.txt','ignored');c.write('Solidity/.lake/X.lean','ignored');c.write('node_modules/y/z.cjs','ignored');
    assert.equal(seen.has(fingerprint(c.root,{sourcesOnly:true})),true,'unrelated files and build directories are not inputs');
  }finally{c.dispose();}
});

test('an edit that keeps size and directory metadata still invalidates, and reverting restores the old fingerprint',()=>{
  const c=checkout(),file=path.join(c.root,'Solidity/A.lean');
  try{
    const before=fingerprint(c.root,{sourcesOnly:true}),stat=fs.statSync(file);
    fs.writeFileSync(file,'def a := 7\n');fs.utimesSync(file,stat.atime,stat.mtime);
    const edited=fingerprint(c.root,{sourcesOnly:true});assert.notEqual(edited,before,'same size and modification time, different bytes');
    fs.writeFileSync(file,'def a := 1\n');
    assert.equal(fingerprint(c.root,{sourcesOnly:true}),before,'content identity, not edit history, names the generation');
  }finally{c.dispose();}
});

test('build artifacts belong to the full fingerprint only',()=>{
  const c=checkout();
  try{
    const sources=fingerprint(c.root,{sourcesOnly:true}),inputs=fingerprint(c.root,{buildInputs:true}),full=fingerprint(c.root);
    c.write('.lake/build/lib/lean/Solidity/A.olean','artifact');
    assert.equal(fingerprint(c.root,{sourcesOnly:true}),sources);assert.equal(fingerprint(c.root,{buildInputs:true}),inputs,'build inputs ignore build outputs');
    assert.notEqual(fingerprint(c.root),full,'a new artifact starts a new generation');
  }finally{c.dispose();}
});

test('the compiled-verifier fingerprint follows its runtime files and the opt-out',()=>{
  const c=checkout(),saved=process.env.SOLIDITY_LEAN_DIRECT;
  try{
    delete process.env.SOLIDITY_LEAN_DIRECT;const none=directFingerprint(c.root);assert.equal(directFingerprint(c.root),none);
    c.write('.lake/direct-native/build.json',JSON.stringify({version:1,sourceFiles:[{module:'Solidity.A'}]}));const built=directFingerprint(c.root);assert.notEqual(built,none);
    c.write('.lake/direct-native/direct-check','binary');const replaced=directFingerprint(c.root);assert.notEqual(replaced,built,'a replaced executable');
    c.write('Solidity/A.lean','def a := 9\n');assert.notEqual(directFingerprint(c.root),replaced,'a source the runtime was built from');
    process.env.SOLIDITY_LEAN_DIRECT='0';assert.equal(directFingerprint(c.root),'disabled');
  }finally{if(saved===undefined)delete process.env.SOLIDITY_LEAN_DIRECT;else process.env.SOLIDITY_LEAN_DIRECT=saved;c.dispose();}
});

test('an unchanged document is answered from the cache; an edit misses and editing back hits again',async()=>{
  const e=service(),doc=e.open('A'),original=doc.text;
  try{
    const first=await e.service.verify(doc.uri);assert.equal(e.state.verifications,1);
    const again=await e.service.verify(doc.uri);assert.equal(again,first);assert.equal(e.state.verifications,1);
    assert.deepEqual(e.of('solidityLean/report').map(r=>r.cacheHit),[false,true]);assert.deepEqual([e.service.hits,e.service.misses],[1,1]);
    e.edit(doc,2,original+' // edit');await e.service.verify(doc.uri);assert.equal(e.state.verifications,2,'new text is verified, never answered from old results');
    e.edit(doc,3,original);const back=await e.service.verify(doc.uri);
    assert.equal(e.state.verifications,2,'the cache is keyed by content, not by version');assert.equal(back,first);assert.equal(e.of('solidityLean/report').at(-1).version,3);assert.equal(e.of('solidityLean/report').at(-1).cacheHit,true);
  }finally{await e.dispose();}
});

test('the cache separates verification options and documents',async()=>{
  const e=service(),a=e.open('A'),b=e.open('B');
  try{
    await e.service.verify(a.uri);await e.service.verify(a.uri,{function:'f()'});await e.service.verify(a.uri,{listing:true});await e.service.verify(a.uri,{certify:true});await e.service.verify(b.uri);
    assert.equal(e.state.verifications,5,'each selection, mode and document has its own entry');
    await e.service.verify(a.uri,{function:'f()'});await e.service.verify(b.uri);assert.equal(e.state.verifications,5);
  }finally{await e.dispose();}
});

test('a backend change invalidates every cached result, published report and diagnostic',async()=>{
  const e=service({verify:async task=>{e.state.verifications++;return{results:[{...provedRow(task),status:'pending',reason:'open'}],errors:[]};}}),doc=e.open('A');
  try{
    await e.service.verify(doc.uri);assert.equal(doc.verificationDiagnostics.length,1);assert.ok(doc.report);
    e.state.generation='rebuilt';
    await e.service.verify(doc.uri);
    assert.equal(e.state.verifications,2,'results of the old backend are not reused');assert.equal(e.service.generation,'rebuilt');
    const packets=e.of('textDocument/publishDiagnostics'),cleared=packets.findIndex((p,i)=>i>0&&p.diagnostics.length===0&&packets[i-1].diagnostics.length===1);
    assert.ok(cleared>0,'the old generation diagnostics were withdrawn before the new result');
    assert.equal(e.of('solidityLean/report').at(-1).cacheHit,false);
    e.state.generation='fixed';await e.service.verify(doc.uri);assert.equal(e.state.verifications,3,'returning to an earlier backend identity does not revive its results');
  }finally{await e.dispose();}
});

test('a backend change during verification discards the late result instead of caching it',async()=>{
  const gate=deferred(),started=deferred(),e=service({verify:async task=>{e.state.verifications++;started.resolve();await gate.promise;return{results:[provedRow(task)],errors:[]};}}),doc=e.open('A');
  try{
    const pending=settle(e.service.verify(doc.uri));await started.promise;e.state.generation='changed-while-running';gate.resolve();
    assert.equal((await pending).error.code,-32801);assert.equal(e.of('solidityLean/report').length,0);assert.equal(e.service.cache.size,0);
  }finally{gate.resolve();await e.dispose();}
});

test('the result cache is bounded and evicts the least recently used entry',async()=>{
  const e=service(),doc=e.open('A');
  try{
    let version=1;const check=async i=>{e.edit(doc,++version,source('A')+' //'+i);await e.service.verify(doc.uri);return e.state.verifications;};
    for(let i=0;i<32;i++)await check(i);
    assert.equal(e.service.cache.size,32);const calls=e.state.verifications;
    assert.equal(await check(0),calls,'a cached entry, now the most recently used');
    assert.equal(await check(32),calls+1);assert.equal(e.service.cache.size,32,'the cache does not grow past its bound');
    assert.equal(await check(0),calls+1,'the entry used again survived the eviction');
    assert.equal(await check(1),calls+2,'the least recently used entry was evicted');
  }finally{await e.dispose();}
});

test('an edit migrates verification diagnostics to the moved code as outdated warnings, never as results',async()=>{
  const text='contract A {\n  function f() external {}\n}\n';
  const e=service({verify:async task=>({results:[{...provedRow(task),status:'pending',reason:'open goal',range:{start:{line:1,character:11},end:{line:1,character:12}}}],errors:[]})}),doc=e.open('A',text);
  try{
    await e.service.verify(doc.uri);
    const before=e.of('textDocument/publishDiagnostics').at(-1);assert.equal(before.diagnostics.length,1);assert.equal(before.diagnostics[0].severity,2);assert.deepEqual(before.diagnostics[0].range.start,{line:1,character:11});
    e.service.change({textDocument:{uri:doc.uri,version:2},contentChanges:[{range:{start:{line:0,character:0},end:{line:0,character:0}},text:'// one\n// two\n'}]});clearTimeout(doc.timer);
    const moved=e.of('textDocument/publishDiagnostics').at(-1);
    assert.equal(moved.version,2);assert.equal(moved.sourceHash,hash('// one\n// two\n'+text));
    assert.deepEqual(moved.diagnostics[0].range,{start:{line:3,character:11},end:{line:3,character:12}},'the range follows the inserted lines');
    assert.match(moved.diagnostics[0].message,/^Outdated: /);assert.equal(doc.report,null,'the old report is not kept as a result for new text');
    e.service.change({textDocument:{uri:doc.uri,version:3},contentChanges:[{range:{start:{line:3,character:2},end:{line:3,character:26}},text:''}]});clearTimeout(doc.timer);
    assert.deepEqual(e.of('textDocument/publishDiagnostics').at(-1).diagnostics,[],'a diagnostic whose code was deleted is dropped');
    await e.service.verify(doc.uri);assert.equal(e.of('solidityLean/report').at(-1).cacheHit,false,'migrated diagnostics never satisfy a verification request');
  }finally{await e.dispose();}
});

test('editing an imported file invalidates the importer and its cached result',async()=>{
  const e=service(),dependency=path.join(e.root,'Dep.sol');fs.writeFileSync(dependency,'contract Dep {}');
  const doc=e.open('A','import "./Dep.sol"; '+source('A'));
  try{
    const project=()=>require('../../../src/project.cjs').snapshot(doc.path,doc.text,{projectRoot:e.root},e.service.projectDocuments());
    await e.service.analyze(doc);doc.compiled.project=project();
    await e.service.verify(doc.uri);assert.equal(e.state.verifications,1);
    fs.writeFileSync(dependency,'contract Dep { uint changed; }');
    e.service.invalidatePath(dependency);clearTimeout(doc.timer);
    assert.equal(e.of('solidityLean/invalidated').length,1);assert.equal(doc.report,null);assert.equal(doc.compiled,null);
    await e.service.analyze(doc);doc.compiled.project=project();
    await e.service.verify(doc.uri);assert.equal(e.state.verifications,2,'the importer is verified again against the new dependency');
  }finally{await e.dispose();}
});
