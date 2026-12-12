'use strict';
// handler:DafnyTextDocumentHandler with lifecycle:open, lifecycle:edit and
// lifecycle:save, driven through the real SolidityService and real project
// snapshots: open compiles the owned project, edits replace it atomically,
// saves are checked against the buffer and verify on save when asked.
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {tree,service,projects,hash}=require('./fixture.cjs');

test('open compiles the document within its discovered project and publishes versioned state',async()=>{
  const t=tree({'foundry.toml':'[profile.default]\nremappings = ["@l/=lib/"]\n','src/Main.sol':'','lib/L.sol':'contract L {}'});
  const s=service(t.root,{projectRoot:t.root});
  try{
    const uri=t.uri('src/Main.sol'),text='import "@l/L.sol"; contract Main {}';
    assert.throws(()=>s.service.open({uri:t.uri('notes.txt'),version:1,text:''}),/Only Solidity/);
    assert.throws(()=>s.service.open({uri,version:1.5,text}),/Invalid/);
    const doc=s.open(uri,text);assert.equal(doc.text,text);assert.equal(doc.version,1);
    const compiled=await s.service.analyze(doc);
    assert.deepEqual(Object.keys(compiled.project.sources),['src/Main.sol','lib/L.sol']);assert.equal(compiled.project.configuration.root,t.root);
    assert.equal(compiled.project.files['src/Main.sol'].version,1);
    const status=s.of('solidityLean/status',uri).map(e=>e.params.state);assert.deepEqual(status.slice(-2),['compiling','ready']);
    const published=s.of('textDocument/publishDiagnostics',uri).at(-1).params;assert.equal(published.version,1);assert.equal(published.sourceHash,hash(text));
    // Reopening replaces the document and its compiled state.
    const again=s.open(uri,text+' ',1);assert.notEqual(again,doc);assert.equal(again.compiled,undefined);
  }finally{await s.dispose();t.dispose();}
});

test('edits apply in order, require increasing versions and drop stale compilation',async()=>{
  const t=tree({'remappings.txt':'','Main.sol':''});
  const s=service(t.root,{projectRoot:t.root});
  try{
    const uri=t.uri('Main.sol'),doc=s.open(uri,'contract Main {}');await s.service.analyze(doc);
    assert.throws(()=>s.change(uri,1,'contract Main { }'),/version must increase/);
    s.service.change({textDocument:{uri,version:2},contentChanges:[{range:{start:{line:0,character:15},end:{line:0,character:15}},text:' uint x; '}]});s.quiet();
    assert.equal(doc.text,'contract Main { uint x; }');assert.equal(doc.compiled,null);
    const compiled=await s.service.analyze(doc);assert.equal(compiled.project.files['Main.sol'].text,doc.text);assert.equal(compiled.project.files['Main.sol'].version,2);
    assert.throws(()=>s.change(t.uri('Other.sol'),3,'x'),/not open/);
    // A project-file edit is picked up by the next analysis of an unchanged buffer.
    t.write('remappings.txt','x/=y/\n');assert.equal(projects.current(compiled.project,s.service.projectDocuments()),false);
    const recompiled=await s.service.analyze(doc);assert.notEqual(recompiled,compiled);assert.deepEqual(recompiled.project.remappings,['x/=y/']);
  }finally{await s.dispose();t.dispose();}
});

test('save checks the saved text and verifies on save only when configured',async()=>{
  const t=tree({'foundry.toml':'','C.sol':''});
  const never=service(t.root,{projectRoot:t.root}),onSave=service(t.root,{projectRoot:t.root,automaticVerification:'save'});
  try{
    const uri=t.uri('C.sol'),text='contract C { function f() public pure {} }';
    never.open(uri,text);never.service.save({textDocument:{uri},text});await new Promise(r=>setImmediate(r));assert.deepEqual(never.verifies,[]);
    assert.throws(()=>never.service.save({textDocument:{uri},text:text+'//'}),/Saved text differs/);
    assert.equal(never.service.save({textDocument:{uri:t.uri('Closed.sol')}}),undefined);
    onSave.open(uri,text);onSave.service.save({textDocument:{uri},text});
    for(let i=0;i<50&&!onSave.verifies.length;i++)await new Promise(r=>setTimeout(r,10));
    assert.deepEqual(onSave.verifies,[t.path('C.sol')]);
    assert.ok(onSave.compiles.some(c=>c.project.configuration?.root===t.root));
  }finally{await never.dispose();await onSave.dispose();t.dispose();}
});

test('close clears published diagnostics and forgets the document',async()=>{
  const t=tree({'remappings.txt':'','C.sol':''});
  const s=service(t.root,{projectRoot:t.root});
  try{
    const uri=t.uri('C.sol'),doc=s.open(uri,'contract C {}');await s.service.analyze(doc);
    s.service.close(uri);assert.equal(s.service.docs.has(uri),false);assert.deepEqual(s.of('textDocument/publishDiagnostics',uri).at(-1).params.diagnostics,[]);
    assert.equal(s.of('solidityLean/status',uri).at(-1).params.state,'cancelled');
  }finally{await s.dispose();t.dispose();}
});
