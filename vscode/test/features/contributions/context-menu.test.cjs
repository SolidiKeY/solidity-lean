// Manifest menus and the production trace context keys; not rendered menu evidence.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),manifest=require('../../../package.json');
const {submenus,menus,commands}=manifest.contributes;
const scope='editorTextFocus && editorLangId == solidity && resourceScheme == file && isWorkspaceTrusted';
const src=path.join(__dirname,'../../../src');

test('the editor context opens one Solidity submenu only in trusted file-backed Solidity editors',()=>{
  assert.deepEqual(submenus,[{id:'solidityLean.context',label:'Solidity Lean'}]);
  const entries=menus['editor/context'];
  assert.equal(entries.length,1);
  assert.equal(entries[0].submenu,'solidityLean.context');
  assert.equal(entries[0].when,scope);
  assert.match(entries[0].group,/^\d+_\w+@\d+$/);
});

test('every submenu item names a contributed command and keeps the trusted file scope',()=>{
  const items=menus['solidityLean.context'],names=items.map(i=>i.command);
  assert.equal(new Set(names).size,names.length);
  for(const item of items){
    assert.ok(commands.some(c=>c.command===item.command),'menu item without command contribution: '+item.command);
    assert.ok(item.when===scope||item.when.startsWith(scope+' && '),'menu item escapes trusted scope: '+item.command);
    assert.ok(item.group,'ungrouped menu item: '+item.command);
  }
  for(const name of ['build','buildCustomArgs','run','test','showVerificationTrace','hideVerificationTrace','copyVerificationTrace'])assert.ok(names.includes('solidityLean.'+name));
});

test('every extra menu condition is a context key that production code sets',()=>{
  const text=fs.readdirSync(src).filter(f=>f.endsWith('.cjs')).map(f=>fs.readFileSync(path.join(src,f),'utf8')).join('\n');
  for(const item of menus['solidityLean.context'].filter(i=>i.when!==scope)){
    const key=item.when.slice(scope.length+4).replace(/^!/,'');
    assert.match(key,/^solidityLean\.verificationTrace\.(CanShow|CanHide|CanCopy)$/);
    const prefix=key.slice(0,key.lastIndexOf('.')+1),leaf=key.slice(prefix.length);
    assert.ok(text.includes("'setContext','"+prefix+"'+key")&&text.includes("['"+leaf+"',"),'context key never set: '+key);
  }
});
