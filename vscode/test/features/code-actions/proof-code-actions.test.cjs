// Proof code actions and lazy resolution (behavior:proof-code-actions-and-resolution,
// handler:DafnyCodeActionHandler) and plugin code-action providers
// (behavior:plugin-handlers-and-code-actions). Injected VS Code API; no proofs.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const feature=require('../../../src/features/code-action-proof.cjs');
const model=require('../../../src/model.cjs'),{evidence}=require('../../witness.cjs');

function fixture(t,{trusted=true,root}={}){
  let provider,metadata,selector;const logs=[];
  class CodeAction{constructor(title,kind){this.title=title;this.kind=kind;}}
  class Range{constructor(a,b,c,d){this.start={line:a,character:b};this.end={line:c,character:d};}}
  class TextEdit{constructor(range,newText){this.range=range;this.newText=newText;}}
  class WorkspaceEdit{constructor(){this.entries=[];}set(uri,edits){this.entries=this.entries.filter(([u])=>u!==uri);this.entries.push([uri,edits]);}}
  const QuickFix={value:'quickfix',contains:k=>k.value==='quickfix'||k.value.startsWith('quickfix.')};
  const uri={scheme:'file',fsPath:path.join(root||os.tmpdir(),'C.sol'),toString(){return 'file://'+this.fsPath;}};
  let text='contract C { function f() public {} }';
  const doc={uri,languageId:'solidity',version:1,isClosed:false,getText:()=>text};
  const vscode={CodeAction,Range,TextEdit,WorkspaceEdit,CodeActionKind:{QuickFix,Refactor:{value:'refactor',contains:k=>k.value==='refactor'}},
    Uri:{file:p=>({fsPath:p})},
    workspace:{isTrusted:trusted,getConfiguration:()=>({get:(k,d)=>k==='backendPath'?root||'':d}),getWorkspaceFolder:()=>undefined},
    languages:{registerCodeActionsProvider(s,p,m){selector=s;provider=p;metadata=m;return{dispose(){provider=null;}};}}};
  const context={subscriptions:[]},api=feature.activate(context,{vscode,output:{appendLine:m=>logs.push(m)}});
  t.after(()=>{api.dispose();for(const s of context.subscriptions)s.dispose();});
  return {vscode,doc,logs,edit(next){text=next;doc.version++;},get provider(){return provider;},get metadata(){return metadata;},get selector(){return selector;},QuickFix};
}
const range={start:{line:0,character:13},end:{line:0,character:34}};
const row=(status,extra={})=>({source:'C.sol',contract:'C',function:'f',signature:'f()',status,range,...extra});
// Diagnostics exactly as the server produces them (model.diagnostics + reportDiagnostics source).
const diagnostic=r=>({...model.diagnostics({results:[r],errors:[]})[0],source:'Solidity Lean'});
const listing=(f,diagnostics,only)=>f.provider.provideCodeActions(f.doc,range,{diagnostics,only},undefined);

test('failed verification diagnostics list lazy proof actions; proved and compiler ones do not',t=>{
  const f=fixture(t);
  assert.equal(f.metadata.providedCodeActionKinds[0],f.QuickFix);assert.equal(f.selector.language,'solidity');
  const actions=listing(f,[diagnostic(row('refuted',{counterexample:evidence()}))]);
  assert.deepEqual(actions.map(a=>a.title),['Open the counterexample view','Help with a proof: open docs/calculus.md']);
  for(const action of actions){assert.equal(action.edit,undefined);assert.equal(action.command,undefined);assert.equal(action.kind,f.QuickFix);}
  assert.deepEqual(listing(f,[diagnostic(row('pending'))]).map(a=>a.title),['Help with a proof: open docs/calculus.md']);
  assert.deepEqual(listing(f,[{source:'solc',code:'1878',message:'x',range}]),[]);
  assert.deepEqual(listing(f,[{source:'Solidity Lean',code:'proved',message:'C.f(): proved',range}]),[]);
  assert.deepEqual(listing(f,[diagnostic(row('pending'))],f.vscode.CodeActionKind.Refactor),[]);
  assert.equal(listing(f,[diagnostic(row('pending')),{...diagnostic(row('error')),code:{value:'error'}}]).length,1,'duplicate titles collapse');
});

test('resolution computes the command and refuses an edited document',async t=>{
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'proof-actions-'));t.after(()=>fs.rmSync(root,{recursive:true,force:true}));
  fs.mkdirSync(path.join(root,'docs'));fs.writeFileSync(path.join(root,'docs','README.md'),'index');fs.writeFileSync(path.join(root,'docs','calculus.md'),'guide');
  const f=fixture(t,{root});
  const [show,help]=listing(f,[diagnostic(row('refuted',{counterexample:evidence()}))]);
  assert.equal((await f.provider.resolveCodeAction(show)).command.command,'solidityLean.showCounterexample');
  const resolved=await f.provider.resolveCodeAction(help);
  assert.equal(resolved.command.command,'vscode.open');assert.equal(resolved.command.arguments[0].fsPath,fs.realpathSync(path.join(root,'docs','calculus.md')));
  const [stale]=listing(f,[diagnostic(row('pending'))]);f.edit('contract C {}');
  await assert.rejects(f.provider.resolveCodeAction(stale),{code:-32801});
  const [cancelled]=listing(f,[diagnostic(row('pending'))]);
  await assert.rejects(f.provider.resolveCodeAction(cancelled,{isCancellationRequested:true}),{code:-32800});
});

test('proof help resolution refuses untrusted workspaces and missing documentation',async t=>{
  const untrusted=fixture(t,{trusted:false});
  await assert.rejects(untrusted.provider.resolveCodeAction(listing(untrusted,[diagnostic(row('pending'))])[0]),/trusted workspace/);
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'proof-actions-empty-'));t.after(()=>fs.rmSync(root,{recursive:true,force:true}));
  const missing=fixture(t,{root});
  await assert.rejects(missing.provider.resolveCodeAction(listing(missing,[diagnostic(row('pending'))])[0]),/documentation is unavailable/);
});

test('plugin handlers add proof actions with owned edits and are isolated from each other',async t=>{
  const f=fixture(t);
  const plugin=feature.registerPluginHandler({id:'example.plugin',provideProofCodeActions:({document,label})=>[{title:`Mark ${label}`,resolve:()=>({edit:{documentChanges:[{textDocument:{uri:document.uri.toString(),version:document.version},edits:[{range,newText:'/// reviewed\n'}]},{textDocument:{uri:document.uri.toString(),version:document.version},edits:[{range:{start:{line:1,character:0},end:{line:1,character:0}},newText:'// second\n'}]}]}})},{title:'Malformed',resolve:()=>({edit:{documentChanges:[{textDocument:{uri:document.uri.toString(),version:document.version},edits:[{range:{start:{line:-1,character:0}},newText:'x'}]}]}})}]});
  const broken=feature.registerPluginHandler({id:'example.broken',provideProofCodeActions:()=>{throw new Error('boom');}});
  const foreign=feature.registerPluginHandler({id:'example.foreign',provideProofCodeActions:()=>[{title:'Foreign',resolve:()=>({edit:{documentChanges:[{textDocument:{uri:'file:///other.sol',version:1},edits:[]}]}})},{title:'',resolve(){}}]});
  t.after(()=>{plugin.dispose();broken.dispose();foreign.dispose();});
  assert.throws(()=>feature.registerPluginHandler({id:'example.plugin',provideProofCodeActions(){}}),/already registered/);
  assert.throws(()=>feature.registerPluginHandler({id:'x'}),/Invalid/);
  assert.throws(()=>feature.registerPluginHandler({id:'solidityLean.proofHelp',provideProofCodeActions(){}}),/reserved/);
  const actions=listing(f,[diagnostic(row('pending'))]);
  assert.deepEqual(actions.map(a=>a.title),['Help with a proof: open docs/calculus.md','Mark C.f()','Malformed','Foreign']);
  assert.match(f.logs.join('\n'),/example.broken failed: boom/);assert.match(f.logs.join('\n'),/example.foreign returned an invalid action/);
  const marked=await f.provider.resolveCodeAction(actions[1]);
  assert.equal(marked.edit.entries.length,1);assert.equal(marked.edit.entries[0][0],f.doc.uri);assert.deepEqual(marked.edit.entries[0][1].map(e=>e.newText),['/// reviewed\n','// second\n'],'every edit survives');
  await assert.rejects(f.provider.resolveCodeAction(actions[2]),/malformed/);
  await assert.rejects(f.provider.resolveCodeAction(actions[3]),/another document/);
  plugin.dispose();
  assert.ok(!listing(f,[diagnostic(row('pending'))]).some(a=>a.title==='Mark C.f()'),'disposed plugin stops contributing');
});
