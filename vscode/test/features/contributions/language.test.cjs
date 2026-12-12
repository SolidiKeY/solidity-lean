// Language, grammar and editing configuration files; not native tokenization or typing evidence.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),manifest=require('../../../package.json');
const root=path.join(__dirname,'../../..');
const json=file=>JSON.parse(fs.readFileSync(path.join(root,file),'utf8'));

test('the Solidity language and grammar contributions point at existing consistent files',()=>{
  const [language]=manifest.contributes.languages,[grammar]=manifest.contributes.grammars;
  assert.equal(manifest.contributes.languages.length,1);assert.equal(manifest.contributes.grammars.length,1);
  assert.equal(language.id,'solidity');assert.deepEqual(language.extensions,['.sol']);assert.ok(language.aliases.includes('Solidity'));
  assert.equal(grammar.language,language.id);
  const g=json(grammar.path);
  assert.equal(g.scopeName,grammar.scopeName);
  assert.ok(Array.isArray(g.patterns)&&g.patterns.length);
  json(language.configuration);
  assert.ok(manifest.activationEvents.includes('onLanguage:'+language.id));
});

test('editing configuration covers comments, brackets, auto-closing and surrounding pairs consistently',()=>{
  const c=json(manifest.contributes.languages[0].configuration);
  assert.deepEqual(c.comments,{lineComment:'//',blockComment:['/*','*/']});
  const brackets=c.brackets.map(p=>p.join(''));
  assert.deepEqual(brackets.sort(),['()','[]','{}']);
  const closing=c.autoClosingPairs.map(p=>Array.isArray(p)?p.join(''):p.open+p.close);
  const surrounding=c.surroundingPairs.map(p=>p.join(''));
  for(const pair of [...brackets,'""',"''"]){assert.ok(closing.includes(pair),'auto-close '+pair);assert.ok(surrounding.includes(pair),'surround '+pair);}
  for(const p of c.autoClosingPairs.filter(p=>!Array.isArray(p)&&/["']/.test(p.open)))assert.deepEqual(p.notIn,['string','comment']);
});

test('the grammar scopes line and block comments with the configured delimiters',()=>{
  const g=JSON.stringify(json(manifest.contributes.grammars[0].path));
  assert.match(g,/comment\.line[^"]*/);assert.match(g,/comment\.block[^"]*/);
});
