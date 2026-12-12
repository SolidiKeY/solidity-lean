// Manifest keybindings against production activation with an injected VS Code; not native key dispatch.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),manifest=require('../../../package.json'),{fixture}=require('../../controller-fixture.cjs');
const bindings=manifest.contributes.keybindings;
const scope='editorTextFocus && editorLangId == solidity && resourceScheme == file && isWorkspaceTrusted';
const token=/^(?:(?:ctrl|shift|alt|cmd|meta|win)\+)*(?:[a-z0-9]|f(?:[1-9]|1[0-9])|tab|enter|escape|space)$/;

test('keybindings use the Dafny keys, valid key tokens and the trusted Solidity scope',async()=>{
  const e=fixture();try{
    const expected={build:'ctrl+shift+b',run:'f5',test:'shift+f5',buildCustomArgs:'f6',showVerificationTrace:'f7',hideVerificationTrace:'f8'};
    assert.deepEqual(bindings.map(b=>b.command).sort(),Object.keys(expected).map(n=>'solidityLean.'+n).sort());
    for(const b of bindings){
      assert.equal(b.key,expected[b.command.slice('solidityLean.'.length)]);
      assert.match(b.key,token);if(b.mac!==undefined)assert.match(b.mac,token,'mac binding must use key tokens, not glyphs');
      assert.equal(b.when,scope);
      assert.ok(e.commands.has(b.command),'binding without registered command: '+b.command);
      assert.ok(manifest.contributes.commands.some(c=>c.command===b.command));
    }
  }finally{await e.api.dispose();}
});

test('no two keybindings share a key on the same platform',()=>{
  for(const platform of ['key','mac']){
    const keys=bindings.map(b=>platform==='mac'?b.mac??b.key:b.key);
    assert.equal(new Set(keys).size,keys.length,platform);
  }
});
