'use strict';
// behavior:project-discovery-and-ownership: the nearest project file owns a
// source, the search never leaves the configured root, ownership changes
// with the project files, and discovery can be switched off.
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {tree,projects}=require('./fixture.cjs');

test('nearest project file owns a source and resolves its imports from that root',()=>{
  const t=tree({'foundry.toml':'[profile.default]\nsrc = "src"\n','src/Main.sol':'import "src/Lib.sol"; contract Main {}','src/Lib.sol':'contract Lib {}',
    'nested/remappings.txt':'','nested/src/Inner.sol':'import "src/Dep.sol"; contract Inner {}','nested/src/Dep.sol':'contract Dep {}'});
  try{
    const main=t.path('src/Main.sol'),found=projects.discover(main,{projectRoot:t.root});
    assert.equal(found.root,t.root);assert.deepEqual(found.files.map(f=>f.path),[t.path('foundry.toml')]);assert.deepEqual(found.sources,[t.path('src')]);
    const outer=projects.snapshot(main,'import "src/Lib.sol"; contract Main {}',{projectRoot:t.root});
    assert.deepEqual(Object.keys(outer.sources),['src/Main.sol','src/Lib.sol']);assert.equal(outer.configuration.root,t.root);
    // The nested project owns Inner even though the workspace root is outer.
    const inner=t.path('nested/src/Inner.sol'),owned=projects.snapshot(inner,'import "src/Dep.sol"; contract Inner {}',{projectRoot:t.root});
    assert.equal(owned.configuration.root,t.path('nested'));assert.deepEqual(Object.keys(owned.sources),['src/Inner.sol','src/Dep.sol']);
    assert.equal(projects.owns(owned,inner),true);assert.equal(projects.owns(owned,main),false);assert.equal(projects.owns(outer,inner),true);
    assert.equal(owned.files['src/Dep.sol'].path,t.path('nested/src/Dep.sol'));
  }finally{t.dispose();}
});

test('discovery stops at the configured root, is optional, and leaves unowned files unchanged',()=>{
  const t=tree({'foundry.toml':'','ws/A.sol':'contract A {}','ws/sub/B.sol':'import "A.sol"; contract B {}'});
  try{
    const b=t.path('ws/sub/B.sol');
    assert.equal(projects.discover(b,{projectRoot:t.path('ws')}),null);
    const plain=projects.snapshot(b,'import "A.sol"; contract B {}',{projectRoot:t.path('ws')});assert.equal(plain.configuration,undefined);assert.ok(plain.sources['A.sol']);
    assert.deepEqual(plain,projects.snapshot(b,'import "A.sol"; contract B {}',{projectRoot:t.path('ws'),projectDiscovery:false}));
    assert.equal(projects.discover(b,{projectRoot:t.root}).root,t.root);
    assert.equal(projects.discover(b,{projectRoot:t.root,projectDiscovery:false}),null);
    const off=projects.snapshot(t.path('ws/A.sol'),'contract A {}',{projectRoot:t.root,projectDiscovery:false});assert.equal(off.configuration,undefined);assert.deepEqual(Object.keys(off.sources),['ws/A.sol']);
    // A source outside the configured root still finds its own project upward.
    assert.equal(projects.discover(b,{projectRoot:t.path('elsewhere')}).root,t.root);
  }finally{t.dispose();}
});

test('creating, editing or deleting a project file makes the owning snapshot stale',()=>{
  const t=tree({'remappings.txt':'x/=lib/\n','sub/Main.sol':'contract Main {}'});
  try{
    const main=t.path('sub/Main.sol'),config={projectRoot:t.root},first=projects.snapshot(main,'contract Main {}',config);
    assert.equal(first.configuration.root,t.root);assert.equal(projects.current(first),true);
    assert.equal(projects.depends(first,t.path('remappings.txt')),true);assert.equal(projects.depends(first,t.path('sub/foundry.toml')),true);assert.equal(projects.depends(first,t.path('other.txt')),false);
    t.write('remappings.txt','x/=src/\n');assert.equal(projects.current(first),false);assert.equal(projects.configurationCurrent(first),false);
    const second=projects.snapshot(main,'contract Main {}',config);assert.notEqual(second.digest,first.digest);assert.equal(projects.current(second),true);
    // A nearer project file takes ownership.
    t.write('sub/foundry.toml','');assert.equal(projects.current(second),false);
    const third=projects.snapshot(main,'contract Main {}',config);assert.equal(third.configuration.root,t.path('sub'));assert.deepEqual(Object.keys(third.sources),['Main.sol']);
    require('node:fs').rmSync(t.path('sub/foundry.toml'));assert.equal(projects.current(third),false);
  }finally{t.dispose();}
});

test('malformed project files are reported with their path instead of being ignored',()=>{
  const t=tree({'foundry.toml':'[profile.default]\nsrc = "src\n','Main.sol':'contract Main {}'});
  try{
    assert.throws(()=>projects.snapshot(t.path('Main.sol'),'contract Main {}',{projectRoot:t.root}),e=>e.message.includes('Invalid project file '+t.path('foundry.toml')));
    t.write('foundry.toml','');t.write('remappings.txt','not a remapping\n');
    assert.throws(()=>projects.snapshot(t.path('Main.sol'),'contract Main {}',{projectRoot:t.root}),/Invalid project file .*remappings\.txt.*invalid remapping/);
  }finally{t.dispose();}
});

test('editor project-file helpers match the discovered project files',()=>{
  const doc=require('../../../src/editor-document.cjs');
  assert.deepEqual(doc.projectFiles,projects.markers);assert.equal(doc.projectWatchPattern,'**/{foundry.toml,remappings.txt}');
  assert.equal(doc.isProjectFile({scheme:'file',fsPath:'/w/foundry.toml'}),true);assert.equal(doc.isProjectFile({scheme:'file',fsPath:'/w/remappings.txt'}),true);
  assert.equal(doc.isProjectFile({scheme:'untitled',fsPath:'/w/foundry.toml'}),false);assert.equal(doc.isProjectFile({scheme:'file',fsPath:'/w/A.sol'}),false);assert.equal(doc.isProjectFile(undefined),false);
});
