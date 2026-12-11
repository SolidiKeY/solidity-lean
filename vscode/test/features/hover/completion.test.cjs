// Member and attribute completion (handler:DafnyCompletionHandler,
// behavior:member-and-attribute-completion).
// Tiers: language-services directly; a SolidityService with recorded pinned
// compiler output; the client trigger hook on a recording editor API; and the
// production stdio server on the pinned compiler where it is installed.
// No rendered suggestion widget.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const support=require('./support.cjs'),{src,root}=support;
const language=require(path.join(src,'language-services.cjs')),hook=require(path.join(src,'features/completion-attributes.cjs'));
const query=(marked,analysis)=>{const at=marked.indexOf('|'),text=marked.replace('|','');return language.completion(text,language.position(text,at),analysis);};
const labels=(marked,analysis)=>query(marked,analysis).items.map(item=>item.label);
const tags=['notice','dev','param','return','title','author','inheritdoc','custom:key'],directives=['requires','ensures','invariant','assignable','decreases','unwind','box','skip'],terms=['old','result','forall','exists'];

test('a documentation comment completes NatSpec tags after @',()=>{
  for(const source of ['/// @|','/**\n * @|\n */','/** @|','  ///   text\n  /// @|\n  function f() {}','/// @notice done @|'])assert.deepEqual(labels(source),tags,source);
  assert.deepEqual(labels('/// @no|'),['notice']);assert.deepEqual(labels('/// @par|am x'),['param']);assert.deepEqual(labels('/// @c|'),['custom:key']);assert.deepEqual(labels('/// @zz|'),[]);
  for(const item of query('/// @|').items){assert.equal(item.kind,14);assert.match(item.detail,/^@[a-z:]+ — \S/);}
});
test('the label is the word under the cursor, so inserting it never repeats typed text',()=>{
  assert.deepEqual(labels('/// @custom:|'),['key']);assert.deepEqual(labels('/// @custom:k|'),['key']);assert.deepEqual(labels('/// @custom:x|'),[]);
  assert.equal(query('/// @custom:|').items[0].detail,'@custom:key — Specification clause read by the verifier');
  for(const item of [...query('/// @|').items,...query('/// @custom:key |').items,...query('/// @custom:key ensures \\|').items])assert.doesNotMatch(item.label,/^[@\\]/);
});
test('@custom:key completes the clauses the frontend reads, then specification terms after a backslash',()=>{
  assert.deepEqual(labels('/// @custom:key |'),directives);assert.deepEqual(labels('/// @custom:key\t en|'),['ensures']);assert.deepEqual(labels('/** @custom:key in|'),['invariant']);
  assert.deepEqual(labels('/// @custom:key ensures x == \\|'),terms);assert.deepEqual(labels('/// @custom:key requires \\o|'),['old']);assert.deepEqual(labels('/// @custom:key invariant \\forall uint i; \\re|'),['result']);
  for(const clause of ['skip','box','unwind'])assert.deepEqual(labels('/// @custom:key '+clause+' \\|'),[],clause+' takes no expression');
  assert.deepEqual(labels('/// @custom:key ensures |'),[],'an expression position without a backslash has no attribute');
  assert.deepEqual(labels('/// @notice a \\|'),[],'prose is not a specification');
  assert.deepEqual(labels('/// @custom:other |'),[]);
});
test('completed clauses and terms are the ones the shipped grammar recognizes',()=>{
  const grammar=JSON.parse(fs.readFileSync(path.join(root,'vscode/syntaxes/solidity.tmLanguage.json'),'utf8')),spec=grammar.patterns[0].patterns[0];
  const clause=new RegExp(spec.begin.replace('\\G','^')),operator=new RegExp(spec.patterns[0].match);
  for(const directive of directives)assert.equal(clause.exec(` @custom:key ${directive} x`)?.[2],directive,directive);
  for(const term of terms)assert.equal(operator.exec('\\'+term)?.[1],term,term);
});
test('ordinary comments, strings, closed comments and addresses in prose get no attributes',()=>{
  for(const source of ['// @|','/* @| */','/*** @|','//// @|','"/// @|"','/// mail@|','/// a@custom:|','/**/ /* @|'])assert.deepEqual(labels(source),[],source);
  assert.deepEqual(labels('/// @notice x\ncon|'),['contract','constructor','continue','constant'],'code after a documentation line completes as code');
  assert.deepEqual(labels('/** @notice */ con|'),['contract','constructor','continue','constant']);
  for(const newline of ['\r','\n','\r\n'])assert.deepEqual(labels('/// @notice x'+newline+'/// @de|'),['dev'],JSON.stringify(newline));
});

test('global objects complete their members unless a declaration shadows the name',()=>{
  assert.deepEqual(labels('contract C { function f() public { msg.| } }'),['sender','value','data','sig']);
  assert.deepEqual(labels('function f() { block.t|'),['timestamp']);assert.deepEqual(labels('function f() { tx.|'),['origin','gasprice']);
  assert.deepEqual(labels('function f() { abi.encodeW|'),['encodeWithSelector','encodeWithSignature']);
  assert.deepEqual(query('function f() { abi.decode|').items,[{label:'decode',kind:3,detail:undefined}]);assert.deepEqual(query('function f() { msg.val|').items,[{label:'value',kind:6,detail:'uint256'}]);
  for(const earlier of ['return block.number; } function g() public view { uint t = ','if (true) return block.number; uint t = ','delete block; uint t = '])assert.deepEqual(labels('contract C { function f() public view returns (uint) { '+earlier+'block.|'),['number','timestamp','chainid','coinbase','basefee','blobbasefee','prevrandao','gaslimit'],earlier);
  assert.deepEqual(labels('uint[] items; function f() { return items; } function g() { items.|'),['length','push','pop'],'a statement on a name does not hide its declaration');
  assert.deepEqual(labels('x.msg.|'),[],'a member named msg is not the global');assert.deepEqual(labels('uint[] msg; msg.|'),['length','push','pop'],'a declaration shadows the global');
  assert.deepEqual(labels('struct msg { uint mine; } msg.|'),[],'a type named msg is not the global either');assert.deepEqual(labels('message.|'),[]);
});

const members=support.fixture('members'),analysis=language.index(members.text,members.rawAst);
const memberLabels=(statement,receiver)=>{const at=members.text.indexOf(statement)+statement.indexOf(receiver+'.')+receiver.length+1;return language.completion(members.text.slice(0,at)+members.text.slice(at).replace(/^[\w$]*/,''),language.position(members.text,at),analysis).items.map(item=>item.label);};
test('recorded pinned-compiler types decide struct, enum, array, address, contract and global members',()=>{
  assert.deepEqual(memberLabels('first = origin.x','origin'),['x','y']);
  assert.deepEqual(memberLabels('mode = Mode.On','Mode'),['Off','On']);
  assert.deepEqual(memberLabels('size = values.length','values'),['length','push','pop']);
  assert.deepEqual(memberLabels('funds = owner.balance','owner'),['balance','code','codehash','call','delegatecall','staticcall','transfer','send']);
  assert.deepEqual(memberLabels('seen = watcher.balance','watcher'),['balance','code','codehash','call','delegatecall','staticcall'],'transfer and send need a payable address');
  assert.deepEqual(memberLabels('who = msg.sender','msg'),['sender','value','data','sig']);
  assert.deepEqual(memberLabels('return this.add','this'),['Point','Mode','add','use']);
});
test('the service answers member and attribute completion, and attributes survive a compiler error',async()=>{
  const s=support.service();
  try{
    const doc=s.open('members'),at=support.point(members.text,'first = origin.');
    const value=await s.service.language('textDocument/completion',{textDocument:{uri:doc.uri,version:1},position:at});
    assert.equal(value.isIncomplete,true);assert.deepEqual(value.items.map(item=>[item.label,item.detail]),[['x','uint256'],['y','uint256']]);
    const broken=s.open('broken','contract Broken {\n  /// @custom:key \n  function f( public {}\n}\n'),attribute=await s.service.language('textDocument/completion',{textDocument:{uri:broken.uri,version:1},position:{line:1,character:18}});
    assert.equal(broken.index,undefined,'no compiler authority for the broken text');assert.deepEqual(attribute.items.map(item=>item.label),directives);
  }finally{s.dispose();}
});

function client(response){
  const e=support.editor('/// @'),requests=[];
  const handle=hook.activate({subscriptions:[]},{vscode:e.vscode,output:e.output,client:{request:(method,doc,params,options)=>{requests.push({method,params,options});return typeof response==='function'?response(options):Promise.resolve(response);}}});
  const entry=e.providers.completion[0];
  return {...e,requests,handle,entry,complete:(triggerCharacter,token)=>entry.provider.provideCompletionItems(e.doc,{line:0,character:5},token,{triggerKind:1,triggerCharacter})};
}
test('the client hook registers @ and backslash triggers and maps attribute items',async()=>{
  const c=client(query('/// @|')),list=await c.complete('@');
  assert.deepEqual(c.entry.triggers,['@','\\']);assert.deepEqual(c.requests.map(r=>[r.method,r.params]),[['textDocument/completion',{position:{line:0,character:5}}]]);
  assert.equal(list.isIncomplete,false);assert.deepEqual(list.items.map(item=>item.label),tags);
  for(const item of list.items){assert.equal(item.kind,c.vscode.CompletionItemKind.Keyword);assert.match(item.detail,/^@/);}
  assert.deepEqual((await client(query('/// @custom:key ensures \\|')).complete('\\')).items.map(item=>item.label),terms);
});
test('the hook leaves every other invocation to the base provider and never opens a code list',async()=>{
  const c=client(query('/// @|'));
  for(const trigger of [undefined,'.','('])assert.equal(await c.complete(trigger),null,String(trigger));
  assert.equal(await c.entry.provider.provideCompletionItems(c.doc,{line:0,character:5},undefined,undefined),null);assert.equal(c.requests.length,0);
  assert.equal(await client(query('uint x; @|')).complete('@'),null,'@ typed in code yields keywords from the server, which are not attributes');
  assert.deepEqual((await client(query('// @|')).complete('@')).items,[],'an ordinary comment has no attributes');
});
test('stale, cancelled, disposed and invalid answers never produce suggestions',async()=>{
  const value=query('/// @|');
  for(const change of [doc=>{doc.version++;},doc=>{doc.text+=' ';},doc=>{doc.isClosed=true;}]){let finish;const c=client(()=>new Promise(resolve=>{finish=()=>resolve(value);})),pending=c.complete('@');await Promise.resolve();change(c.doc);finish();assert.equal(await pending,null);}
  {let finish,signal;const c=client(options=>{signal=options.signal;return new Promise(resolve=>{finish=()=>resolve(value);});}),source=c.token(),pending=c.complete('@',source.token);await Promise.resolve();source.cancel();assert.equal(signal.aborted,true);finish();assert.equal(await pending,null);}
  {let finish,signal;const c=client(options=>{signal=options.signal;return new Promise(resolve=>{finish=()=>resolve(value);});}),pending=c.complete('@');await Promise.resolve();c.handle.dispose();assert.equal(signal.aborted,true);assert.equal(c.entry.disposed,true);finish();assert.equal(await pending,null);assert.equal(await c.complete('@'),null);assert.equal(c.requests.length,1);}
  {const c=client({items:'rows'});assert.equal(await c.complete('@'),null);assert.equal(await c.complete('@'),null);assert.deepEqual(c.logs,['Attribute completion unavailable: Invalid completion response']);}
  for(const code of [-32800,-32801,'CANCELLED']){const c=client(()=>Promise.reject(Object.assign(new Error('gone'),{code})));assert.equal(await c.complete('@'),null);assert.deepEqual(c.logs,[]);}
  assert.equal(await client(null).complete('@'),null);
  {const c=client(value);c.doc.languageId='plaintext';assert.equal(await c.complete('@'),null);assert.equal(c.requests.length,0);}
});

test('the production stdio server completes members and attributes on the pinned compiler',{timeout:120000},async t=>{
  const server=await support.stdio(t);if(!server)return;
  const fresh=(await support.compiler()).compile('members',members.text);
  assert.deepEqual(support.portable(fresh.rawAst,'members'),members.rawAst,'fixtures.json is the pinned compiler output');
  assert.deepEqual(server.initialization.capabilities.completionProvider.triggerCharacters.slice(0,1),['.']);
  const doc=server.open('members',members.text),complete=async(statement,receiver)=>{const at=members.text.indexOf(statement)+statement.indexOf(receiver+'.')+receiver.length+1;
    return (await server.request('textDocument/completion',{textDocument:{uri:doc.uri,version:doc.version},position:language.position(members.text,at)})).items.map(item=>item.label);};
  assert.deepEqual(await complete('first = origin.x','origin'),['x','y']);assert.deepEqual(await complete('size = values.length','values'),['length','push','pop']);
  assert.deepEqual(await complete('who = msg.sender','msg'),['sender','value','data','sig']);assert.deepEqual(await complete('funds = owner.balance','owner'),['balance','code','codehash','call','delegatecall','staticcall','transfer','send']);
  assert.deepEqual(await complete('mode = Mode.On','Mode'),['Off','On']);
  const edited=members.text.replace('uint256 funds = owner.balance;','uint256 funds = owner.balance; owner.');server.change(doc,edited);
  const incomplete=await server.request('textDocument/completion',{textDocument:{uri:doc.uri,version:doc.version},position:support.point(edited,'owner.balance; owner.')});
  assert.deepEqual(incomplete.items.map(item=>item.label),[],'text that does not compile has no compiler type; the textual fallback knows no address members');
  const attribute=members.text.replace('  /// @notice Sum two values.','  /// @custom:key \n  /// @notice Sum two values.');server.change(doc,attribute);
  const clauses=await server.request('textDocument/completion',{textDocument:{uri:doc.uri,version:doc.version},position:support.point(attribute,'/// @custom:key ')});
  assert.deepEqual(clauses.items.map(item=>item.label),directives);
});
