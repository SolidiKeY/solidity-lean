// Signature help (handler:DafnySignatureHelpHandler).
// Tiers: language-services on recorded pinned compiler output; a
// SolidityService with that output; the production stdio server on the pinned
// compiler where it is installed. No rendered parameter-hint widget.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),path=require('node:path');
const support=require('./support.cjs'),{src}=support;
const language=require(path.join(src,'language-services.cjs'));
const members=support.fixture('members'),analysis=language.index(members.text,members.rawAst);
const after=needle=>support.point(members.text,needle);
const documentation={kind:'plaintext',value:'@notice Sum two values.\n@param a Left input.\n@param b Right input.\n@return total The sum.'};
const two={label:'add(uint256 a, uint256 b) returns (uint256 total)',documentation,parameters:[{label:'uint256 a'},{label:'uint256 b'}]};
const three={label:'add(uint256 a, uint256 b, uint256 c) returns (uint256)',parameters:[{label:'uint256 a'},{label:'uint256 b'},{label:'uint256 c'}]};

test('a resolved call shows the declaration it binds to, with returns and its documentation',()=>{
  assert.deepEqual(language.signatureHelp(members.text,after('this.add('),analysis),{signatures:[two],activeSignature:0,activeParameter:0});
  assert.deepEqual(language.signatureHelp(members.text,after('this.add(first, '),analysis),{signatures:[two],activeSignature:0,activeParameter:1});
  assert.deepEqual(language.signatureHelp(members.text,after('+ add(funds, seen, '),analysis),{signatures:[three],activeSignature:0,activeParameter:2});
  assert.deepEqual(language.signatureHelp(members.text,after('+ add(funds, seen, uint256('),analysis),null,'a type conversion is not a declared function');
});
test('every parameter label is its own text inside the signature label',()=>{
  for(const signature of [two,three]){let from=signature.label.indexOf('(');for(const parameter of signature.parameters){const at=signature.label.indexOf(parameter.label,from);assert.ok(at>from-1,parameter.label);from=at+parameter.label.length;}}
  const fn=(name,parameters)=>({nodeType:'FunctionDefinition',id:name.length,name,parameters:{parameters}});
  const loose={nodes:[],declarations:new Map([[1,fn('f',[{name:'t',typeDescriptions:{typeString:'uint256'}},{name:'',typeDescriptions:{typeString:'bool'}},{name:'bare'},{}])]])};
  const value=language.signatureHelp('f(',{line:0,character:2},loose);
  assert.deepEqual(value.signatures[0],{label:'f(uint256 t, bool ,  bare,  undefined)',parameters:[{label:'uint256 t'},{label:'bool'},{label:'bare'},{label:'argument'}]});
});
test('unresolved overloads keep every candidate and activate the first that accepts the argument',()=>{
  const draft=members.text.replace('return this.add(first, size)','return add(first, size, ');
  // language-services only: a caller that supplies an index for text the compiler
  // has not resolved. The server drops its index on every edit, so today it
  // answers null for such a draft (asserted in the service test below).
  const at=support.point(draft,'return add(first, size, '),value=language.signatureHelp(draft,at,{...analysis,nodes:[]});
  assert.deepEqual(value.signatures.map(signature=>signature.label),[two.label,three.label]);assert.equal(value.activeSignature,1);assert.equal(value.activeParameter,2);
  const first=language.signatureHelp(draft,support.point(draft,'return add('),{...analysis,nodes:[]});assert.equal(first.activeSignature,0);assert.equal(first.activeParameter,0);
  const beyond=draft.replace('return add(first, size, ','return add(first, size, 1, '),extra=language.signatureHelp(beyond,support.point(beyond,'return add(first, size, 1, '),{...analysis,nodes:[]});
  assert.equal(extra.activeSignature,0,'no overload accepts a fourth argument');assert.equal(extra.activeParameter,1);
});
test('declarations, unknown callees and missing analysis give no signature',()=>{
  assert.equal(language.signatureHelp(members.text,after('function add('),analysis),null);
  const unknown=members.text.replace('return this.add(first, size)','return missing(first, size)');
  assert.equal(language.signatureHelp(unknown,support.point(unknown,'return missing('),{...analysis,nodes:[]}),null);
  assert.equal(language.signatureHelp(members.text,after('this.add('),undefined),null);
});
test('the service answers signature help from the current document index',async()=>{
  const s=support.service();
  try{
    const doc=s.open('members'),value=await s.service.language('textDocument/signatureHelp',{textDocument:{uri:doc.uri,version:1},position:after('this.add(first, ')});
    assert.deepEqual(value,{signatures:[two],activeSignature:0,activeParameter:1});
    const draft=members.text.replace('return this.add(first, size)','return add(first, size, ');s.service.change({textDocument:{uri:doc.uri,version:2},contentChanges:[{text:draft}]});clearTimeout(doc.timer);
    assert.equal(await s.service.language('textDocument/signatureHelp',{textDocument:{uri:doc.uri,version:2},position:support.point(draft,'return add(first, size, ')}),null,'no index for text that does not compile, so no signature');
    await assert.rejects(s.service.language('textDocument/signatureHelp',{textDocument:{uri:doc.uri,version:3},position:after('this.add(')}),error=>error.code===-32801);
  }finally{s.dispose();}
});
test('the production stdio server answers signature help on the pinned compiler',{timeout:120000},async t=>{
  const server=await support.stdio(t);if(!server)return;
  assert.deepEqual(server.initialization.capabilities.signatureHelpProvider.triggerCharacters,['(',',']);
  const doc=server.open('members',members.text),ask=position=>server.request('textDocument/signatureHelp',{textDocument:{uri:doc.uri,version:doc.version},position});
  assert.deepEqual(await ask(after('this.add(first, ')),{signatures:[two],activeSignature:0,activeParameter:1});
  assert.deepEqual(await ask(after('+ add(funds, seen, ')),{signatures:[three],activeSignature:0,activeParameter:2});
  assert.equal(await ask(after('function add(')),null);
});
