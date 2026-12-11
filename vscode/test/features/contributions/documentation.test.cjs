// README documents the shipped contributions; checks text, not rendered documentation.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),manifest=require('../../../package.json');
const readme=fs.readFileSync(path.join(__dirname,'../../../README.md'),'utf8');
const section=heading=>{const start=readme.indexOf('\n'+heading+'\n');assert.ok(start>=0,'missing '+heading);const rest=readme.slice(start+heading.length+2),next=rest.search(/\n#{1,3} /);return next<0?rest:rest.slice(0,next);};

test('README has the counterparts of Dafny manual sections 14.1 to 14.3',()=>{
  for(const heading of ['## Editor contributions','### Functionality within VS Code','### Gutter highlights','### The language server'])section(heading);
});

test('documented keybindings, settings and gutter states match the manifest and media',()=>{
  const functionality=section('### Functionality within VS Code');
  for(const b of manifest.contributes.keybindings){
    assert.ok(functionality.includes('`'+b.key+'`')||functionality.includes('/ `'+b.key+'`'),'undocumented key '+b.key);
    const title=manifest.contributes.commands.find(c=>c.command===b.command).title.replace(/^Solidity Lean: /,'').replace(/ \(.*\)$/,'');
    assert.ok(functionality.includes(title)||/Verification Trace/.test(title),'undocumented command '+title);
  }
  for(const [, name] of functionality.matchAll(/\| `\w+` \| `(\w+)` \|/g))assert.ok(manifest.contributes.configuration.properties['solidityLean.'+name],'documented setting not contributed: '+name);
  const gutter=section('### Gutter highlights');
  for(const icon of fs.readdirSync(path.join(__dirname,'../../../media')).filter(f=>f.endsWith('.svg')))assert.ok(gutter.includes(icon.replace('.svg','')),'gutter state '+icon);
  assert.ok(gutter.includes('solidityLean.displayGutterStatus'));
  assert.ok(section('### The language server').includes('Restart Language Server'));
});
