// Manifest commands against production activation with an injected VS Code; not native palette evidence.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),manifest=require('../../../package.json'),{fixture}=require('../../controller-fixture.cjs');
const contributed=manifest.contributes.commands;

test('every contributed command is registered at activation and every registered solidityLean command is contributed',async()=>{
  const e=fixture(),registry=require('../../../src/features/index.cjs').create(e.context,{vscode:e.vscode,output:{appendLine(){}}});try{
    const names=contributed.map(c=>c.command);
    assert.equal(new Set(names).size,names.length,'duplicate command contribution');
    for(const name of names)assert.ok(e.commands.has(name),'contributed but not registered: '+name);
    for(const name of e.commands.keys())if(name.startsWith('solidityLean.'))assert.ok(names.includes(name),'registered but not contributed: '+name);
  }finally{await registry.dispose();await e.api.dispose();}
});

test('command titles carry the extension category and name what the command really produces',()=>{
  for(const c of contributed)assert.match(c.title,/^Solidity Lean: \S/);
  const title=name=>contributed.find(c=>c.command==='solidityLean.'+name).title;
  assert.match(title('build'),/Compiler Artifact/);
  assert.match(title('buildCustomArgs'),/Compiler Artifact/);
  assert.match(title('run'),/Concrete Typed-Model/);
  assert.match(title('test'),/Concrete Typed-Model/);
  assert.match(title('showVerificationTrace'),/producer required/);
  for(const name of ['restartServer','openStatusBarMenu','hideVerificationTrace','copyVerificationTrace'])assert.ok(title(name));
});
