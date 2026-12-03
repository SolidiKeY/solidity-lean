'use strict';
const {EventEmitter}=require('node:events');
const assert=require('node:assert/strict');
const {activate}=require('../../src/features/counterexample-view.cjs');
const language=require('../../src/language-services.cjs');
// Same minimal VS Code surface as counterexample-view.test.cjs.
function view(rpc,uri,text,point){
  const service=new EventEmitter(),subscriptions=[],handlers={};let provider,decorations=[],errors=[];
  const doc={uri:{toString:()=>uri},version:1,isClosed:false,getText:()=>text,
    offsetAt:p=>language.offset(text,p),positionAt:n=>language.position(text,n),
    lineAt:line=>({range:{start:{line,character:0},end:{line,character:text.split('\n')[line].length}}})};
  const editor={document:doc,selection:{active:point},setDecorations:(_,values)=>{decorations=values;}};
  const listeners={};
  const listen=()=>({dispose(){}});
  const onChange=fn=>{listeners.change=fn;return{dispose(){delete listeners.change;}};};
  const vscode={EventEmitter:class{event=listen;fire(){}dispose(){}},ThemeColor:class{},TreeItem:class{constructor(label){this.label=label;}},TreeItemCollapsibleState:{Collapsed:1,None:0},
    workspace:{textDocuments:[doc],onDidChangeTextDocument:onChange,onDidCloseTextDocument:listen},
    window:{activeTextEditor:editor,visibleTextEditors:[editor],createTextEditorDecorationType:()=>({dispose(){}}),createTreeView:(_,opts)=>{provider=opts.treeDataProvider;return{dispose(){}};},onDidChangeActiveTextEditor:listen,onDidChangeVisibleTextEditors:listen,showQuickPick:async rows=>rows[0]},
    commands:{registerCommand:(name,fn)=>{handlers[name]=fn;return{dispose(){}};},executeCommand:async()=>{}}};
  service.request=(method,document,params)=>rpc.request(method,{...params,textDocument:{uri:document.uri.toString(),version:document.version}});
  activate({subscriptions},{vscode,service,output:{appendLine:message=>errors.push(message)}});
  return {receive:params=>service.emit('report',params),update(value,version){text=value;doc.version=version;listeners.change?.({document:doc});},
    invalidate:()=>service.emit('invalidated',{uri}),
    snapshot:()=>({decorations,errors}),
    async show({populated=true}={}){decorations=[];errors=[];await handlers['solidityLean.showCounterexample']();
      if(errors.length)throw new Error(errors.join('\n'));
      const tree=await provider.getChildren();if(populated&&(!tree.length||!decorations.length))throw new Error('Counterexample view did not populate tree and decorations');
      const visit=async rows=>{for(const row of rows){provider.getTreeItem(row);await visit(await provider.getChildren(row));}};await visit(tree);
      if(!populated&&(tree.length||decorations.length))throw new Error('Stale or invalid counterexample populated the view');
      return {tree,decorations};
    },dispose(){subscriptions.slice().reverse().forEach(s=>s.dispose());}};
}
function assertViewEvidence(shown,expected,text){
  assert.deepEqual(shown.tree.map(n=>n.label),['Arguments','Transaction','Initial balance','Initial ledger','Initial storage']);
  assert.deepEqual(shown.tree[0].children,expected.arguments,'Tree arguments match source-backed evidence');
  assert.deepEqual(shown.tree[4],expected.storage,'Tree storage matches source-backed evidence');
  const lines=new Map();
  for(const a of expected.annotations){const values=lines.get(a.line)||[];values.push(a.text);lines.set(a.line,values);}
  const sourceLines=text.split('\n');
  const decorations=[...lines].map(([line,values])=>({
    range:{start:{line,character:0},end:{line,character:sourceLines[line].length}},
    renderOptions:{after:{contentText:values.join('; ')}}
  }));
  assert.ok(decorations.length,'Expected evidence must decorate a source declaration');
  assert.deepEqual(shown.decorations,decorations,'Decorations match source declaration lines and values');
}
// Workload arguments must remain genuine declaration decorations. The v1
// consumer refuses address arguments until a visible typed encoding is supported.
function assertWorkloadViewEvidence(shown,expected,text,binding){
  assert.ok(binding.arguments.length,'workload needs meaningful argument decorations');
  assert.ok(binding.arguments.every(a=>a.sourceType!=='address'&&a.sourceType!=='address payable'),'unsupported address UI');
  assert.deepEqual(expected.arguments.map(a=>[a.label,a.value]),binding.arguments.map(a=>[a.sourceName,String(a.value)]),'workload visible declaration binding');
  assertViewEvidence(shown,expected,text);
}
module.exports={view,assertViewEvidence,assertWorkloadViewEvidence};
