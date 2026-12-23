// Manifest contributions for the verification-gutter symbol commands; not native palette evidence.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),manifest=require('../../../package.json');
const feature=require('../../../src/features/verification-gutter-symbols.cjs');
const scope='editorTextFocus && editorLangId == solidity && resourceScheme == file && isWorkspaceTrusted';
const userFacing=['solidityLean.verifySymbol','solidityLean.cancelVerifySymbol'];

test('the symbol verify/cancel commands the feature registers are contributed and scoped in the palette',()=>{
  const registered=[];
  const vscode={workspace:{textDocuments:[],isTrusted:true},window:{}};
  const handle=feature.activate({subscriptions:[]},{vscode,output:{appendLine(){}},registerCommand:name=>{registered.push(name);return{dispose(){}};},onNotification(){}});
  try{
    for(const name of userFacing){
      assert.ok(registered.includes(name),'feature no longer registers '+name);
      const contribution=manifest.contributes.commands.filter(c=>c.command===name);
      assert.equal(contribution.length,1,'contributed once: '+name);
      assert.match(contribution[0].title,/^Solidity Lean: .*at Cursor$/);
      const palette=manifest.contributes.menus.commandPalette.filter(m=>m.command===name);
      assert.deepEqual(palette,[{command:name,when:scope}]);
    }
    // symbolStatus is a read-only API for features and tests, not a user command.
    assert.ok(registered.includes('solidityLean.symbolStatus'));
    assert.ok(!manifest.contributes.commands.some(c=>c.command==='solidityLean.symbolStatus'));
  }finally{handle.dispose();}
});
