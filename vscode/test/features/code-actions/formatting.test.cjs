// Document formatting (handler:DafnyFormattingHandler): like Dafny, one edit
// replaces the whole document, an already formatted document gets no edit, and
// a stale request is refused. Solidity-specific: only whitespace changes, and a
// format that would move a specification comment is refused. Real
// SolidityService with an injected compiler; real client provider.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {pathToFileURL}=require('node:url'),{createHash}=require('node:crypto');
const {SolidityService}=require('../../../src/lsp-server.cjs'),{tokens,format}=require('../../../src/solidity-text.cjs');
const hash=s=>createHash('sha256').update(s).digest('hex');
const messy='contract C {\nfunction f(uint x)  public pure returns(uint){return x;}\n}\n';
const compiled=source=>({fixture:{header:{sourceSha256:hash(source)}},rawAst:{nodeType:'SourceUnit',id:0,src:`0:${Buffer.byteLength(source)}:0`,nodes:[]},diagnostics:[]});
function setup(t,text=messy){
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'formatting-feature-'));
  const service=new SolidityService({notify(){}},root,{automaticVerification:'never'},{fingerprint:()=> 'fixed',analyze:async doc=>compiled(doc.text)});
  const checked=[];service.analysisPool.run=async request=>{checked.push(request);return {primaryAst:{nodeType:'SourceUnit'}};};
  const uri=pathToFileURL(path.join(root,'C.sol')).href,doc=service.open({uri,version:1,text});clearTimeout(doc.timer);
  t.after(()=>{service.dispose();fs.rmSync(root,{recursive:true,force:true});});
  const request=(options={tabSize:4,insertSpaces:true},version=doc.version)=>service.language('textDocument/formatting',{textDocument:{uri,version},options});
  return {service,doc,uri,checked,request};
}

test('formatting returns one whole-document edit that keeps every token',async t=>{
  const s=setup(t),edits=await s.request();
  assert.equal(edits.length,1);
  assert.deepEqual(edits[0].range,{start:{line:0,character:0},end:{line:3,character:0}});
  assert.equal(edits[0].newText,format(messy,{tabSize:4,insertSpaces:true}));
  assert.deepEqual(tokens(edits[0].newText).map(t=>t.text),tokens(messy).map(t=>t.text));
  assert.equal(s.checked.length,1,'the formatted text is recompiled before it is offered');
  assert.equal(s.checked[0].text,edits[0].newText);
});

test('an already formatted document gets no edit and is not recompiled',async t=>{
  const formatted=format(messy,{tabSize:2,insertSpaces:true}),s=setup(t,formatted);
  assert.deepEqual(await s.request({tabSize:2,insertSpaces:true}),[]);assert.equal(s.checked.length,0);
});

test('stale requests and specification moves are refused',async t=>{
  const s=setup(t);
  await assert.rejects(s.request(undefined,0),{code:-32801});
  s.service.analysisPool.run=async()=>({primaryAst:{nodeType:'FunctionDefinition',documentation:{text:'@custom:key ensures true;'}}});
  await assert.rejects(s.request(),{code:-32602,message:/specification attachment/});
});

test('the client provider maps server edits and reports no edit on refusal',async t=>{
  const {install}=require('../../../src/editor-services.cjs');
  let provider;const errors=[],disposable={dispose(){}};
  class Range{constructor(a,b,c,d){this.args=[a,b,c,d];}}class TextEdit{constructor(range,text){this.range=range;this.newText=text;}}
  const uri={scheme:'file',fsPath:'/w/C.sol',toString:()=> 'file:///w/C.sol'},doc={uri,languageId:'solidity',version:1,isClosed:false,getText:()=>messy};
  const languages=new Proxy({},{get:(_,name)=>name==='registerDocumentFormattingEditProvider'?(_s,p)=>(provider=p,disposable):()=>disposable});
  const vscode={Range,TextEdit,languages,CodeActionKind:{QuickFix:'quickfix'},StatusBarAlignment:{},Uri:{file:p=>({fsPath:p})},
    workspace:{textDocuments:[doc],createFileSystemWatcher:()=>({onDidChange:()=>disposable,onDidCreate:()=>disposable,onDidDelete:()=>disposable,dispose(){}}),onDidChangeConfiguration:()=>disposable,onDidChangeTextDocument:()=>disposable,onDidCloseTextDocument:()=>disposable},
    window:{createTextEditorDecorationType:()=>disposable,createStatusBarItem:()=>({show(){},hide(){},dispose(){}}),onDidChangeVisibleTextEditors:()=>disposable,onDidChangeActiveTextEditor:()=>disposable,visibleTextEditors:[]},
    commands:{registerCommand:()=>disposable}};
  let reply=async()=>[{range:{start:{line:0,character:0},end:{line:3,character:0}},newText:'formatted'}];
  const servers={request:(...args)=>reply(...args),on(){},removeListener(){},clients:new Map()};
  const context={subscriptions:[]};install(vscode,context,servers,error=>errors.push(error));t.after(()=>context.subscriptions.forEach(s=>s.dispose?.()));
  const [edit]=await provider.provideDocumentFormattingEdits(doc,{tabSize:2,insertSpaces:true});
  assert.deepEqual(edit.range.args,[0,0,3,0]);assert.equal(edit.newText,'formatted');
  reply=async()=>{throw Object.assign(new Error('Formatting would change specification attachment'),{code:-32602});};
  assert.deepEqual(await provider.provideDocumentFormattingEdits(doc,{tabSize:2,insertSpaces:true}),[]);
  assert.match(errors[0].message,/specification attachment/);
  reply=async()=>{throw Object.assign(new Error('Document content changed'),{code:-32801});};
  assert.deepEqual(await provider.provideDocumentFormattingEdits(doc,{tabSize:2,insertSpaces:true}),[]);assert.equal(errors.length,1,'stale refusals are silent');
});
