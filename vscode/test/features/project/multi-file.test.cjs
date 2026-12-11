'use strict';
// scenario:multi-file: several open documents in one discovered project. An
// edit, open or close of a dependency invalidates exactly its dependents, the
// next compilation sees the open buffer (or disk after close), and documents
// of another project are untouched.
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {tree,service,projects}=require('./fixture.cjs');

test('dependency edits, opens and closes invalidate only dependent documents',async()=>{
  const t=tree({'foundry.toml':'[profile.default]\nremappings = ["@lib/=lib/"]\n',
    'src/A.sol':'import "@lib/L.sol"; contract A {}','src/B.sol':'import "@lib/L.sol"; contract B {}','src/U.sol':'contract U {}','lib/L.sol':'contract L {}',
    'other/remappings.txt':'','other/L.sol':'contract L {}','other/O.sol':'import "L.sol"; contract O {}'});
  const s=service(t.root,{projectRoot:t.root});
  try{
    const read=name=>require('node:fs').readFileSync(t.path(name),'utf8');
    const [a,b,u,o]=['src/A.sol','src/B.sol','src/U.sol','other/O.sol'].map(name=>s.open(t.uri(name),read(name)));
    for(const doc of [a,b,u,o])await s.service.analyze(doc);
    assert.equal(o.compiled.project.configuration.root,t.path('other'));assert.equal(a.compiled.project.configuration.root,t.root);
    assert.equal(a.compiled.project.files['lib/L.sol'].version,undefined);
    const invalidated=()=>s.of('solidityLean/invalidated').map(e=>e.params.uri).sort();
    // Opening the dependency with different text invalidates A and B only.
    const l=s.open(t.uri('lib/L.sol'),'contract L { uint v; }');
    assert.deepEqual(invalidated(),[a.uri,b.uri].sort());assert.equal(a.compiled,null);assert.ok(u.compiled);assert.ok(o.compiled);
    let compiled=await s.service.analyze(a);assert.equal(compiled.project.files['lib/L.sol'].text,'contract L { uint v; }');assert.equal(compiled.project.files['lib/L.sol'].version,1);
    await s.service.analyze(b);s.events.length=0;
    // Editing it invalidates both again; the new buffer is compiled.
    s.change(l.uri,2,'contract L { uint w; }');assert.deepEqual(invalidated(),[a.uri,b.uri].sort());
    compiled=await s.service.analyze(b);assert.equal(compiled.project.files['lib/L.sol'].text,'contract L { uint w; }');assert.equal(compiled.project.files['lib/L.sol'].version,2);
    await s.service.analyze(a);s.events.length=0;
    // Closing the dirty dependency falls back to disk.
    s.service.close(l.uri);s.quiet();assert.deepEqual(invalidated(),[a.uri,b.uri].sort());
    compiled=await s.service.analyze(a);assert.equal(compiled.project.files['lib/L.sol'].text,'contract L {}');assert.equal(compiled.project.files['lib/L.sol'].version,undefined);
    assert.ok(o.compiled);assert.equal(o.compiled.project.files['L.sol'].path,t.path('other/L.sol'));
    // Opening a dependency whose buffer equals disk keeps dependents current.
    await s.service.analyze(b);s.events.length=0;s.open(t.uri('lib/L.sol'),'contract L {}');assert.deepEqual(invalidated(),[]);
  }finally{await s.dispose();t.dispose();}
});

test('a project-file change re-resolves every document the project owns',async()=>{
  const t=tree({'remappings.txt':'@x/=one/\n','A.sol':'import "@x/X.sol"; contract A {}','B.sol':'import "@x/X.sol"; contract B {}','one/X.sol':'contract One {}','two/X.sol':'contract Two {}'});
  const s=service(t.root,{projectRoot:t.root});
  try{
    const read=name=>require('node:fs').readFileSync(t.path(name),'utf8');
    const docs=['A.sol','B.sol'].map(name=>s.open(t.uri(name),read(name)));
    for(const doc of docs)assert.equal((await s.service.analyze(doc)).project.files['one/X.sol'].text,'contract One {}');
    t.write('remappings.txt','@x/=two/\n');
    for(const doc of docs){
      assert.equal(projects.depends(doc.compiled.project,t.path('remappings.txt')),true);assert.equal(projects.current(doc.compiled.project,s.service.projectDocuments()),false);
      const next=await s.service.analyze(doc);assert.equal(next.project.files['two/X.sol'].text,'contract Two {}');assert.equal(next.project.files['one/X.sol'],undefined);
    }
  }finally{await s.dispose();t.dispose();}
});

test('conflicting open buffers for one aliased file are refused instead of guessed',()=>{
  const t=tree({'remappings.txt':'','A.sol':'import "L.sol"; contract A {}','L.sol':'contract L {}'});
  try{
    const fs=require('node:fs');fs.symlinkSync(t.path('L.sol'),t.path('Alias.sol'));
    const documents=[{path:t.path('L.sol'),text:'contract L { uint a; }',version:2},{path:t.path('Alias.sol'),text:'contract L { uint b; }',version:3}];
    assert.throws(()=>projects.snapshot(t.path('A.sol'),'import "L.sol"; contract A {}',{projectRoot:t.root},documents),/Conflicting open buffers/);
  }finally{t.dispose();}
});
