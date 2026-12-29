'use strict';
const {EventEmitter}=require('node:events');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {fileURLToPath,pathToFileURL}=require('node:url');
const {activate}=require('../../src/features/counterexample-view.cjs');
const language=require('../../src/language-services.cjs');
// Same minimal VS Code surface as counterexample-view.test.cjs.
// With `beside`, a document that the view opens for an imported declaration is
// also visible, as in a split editor, so its decorations are rendered too.
// With `treeOnly` nothing can be shown at a source line, so the tree must be
// populated and every decoration must stay absent.
function view(rpc,uri,text,point,{beside=false,treeOnly=false}={}){
  const service=new EventEmitter(),subscriptions=[],handlers={};let provider,decorations=[],errors=[];
  const records=new Map(),documents=[],listeners={};
  function document(key,value,owned=false){
    const doc={uri:{toString:()=>key},version:1,isClosed:false,getText:()=>value,
      offsetAt:p=>language.offset(value,p),positionAt:n=>language.position(value,n),
      lineAt:line=>({range:{start:{line,character:0},end:{line,character:value.split(/\r\n|\r|\n/)[line].length}}})};
    const record={doc,owned,update(next,version){assert.ok(!doc.isClosed&&Number.isSafeInteger(version)&&version>doc.version,'document version must increase');value=next;doc.version=version;}};
    records.set(key,record);documents.push(doc);return doc;
  }
  const doc=document(uri,text),editor={document:doc,selection:{active:point},setDecorations:(_,values)=>{decorations=values;}},visible=[editor],besideDecorations=new Map();
  const canonical=value=>pathToFileURL(fileURLToPath(String(value))).href;
  async function openDocument(value){
    const key=canonical(value),existing=records.get(key);if(existing)return existing.doc;
    // Imported declarations use actual file bytes and a real LSP open lifecycle,
    // never primary-buffer text or fabricated symbols for the imported URI.
    assert.equal(typeof rpc.notify,'function','imported documents require LSP notifications');
    const other=document(key,fs.readFileSync(fileURLToPath(key),'utf8'),true);
    if(beside)visible.push({document:other,setDecorations:(_,values)=>{besideDecorations.set(key,values);}});
    rpc.notify('textDocument/didOpen',{textDocument:{uri:key,languageId:'solidity',version:other.version,text:other.getText()}});
    return other;
  }
  function updateDependency(value,next,version){
    const key=canonical(value),record=records.get(key);assert.ok(record?.owned,'dependency must be opened by this view');
    record.update(next,version);rpc.notify('textDocument/didChange',{textDocument:{uri:key,version},contentChanges:[{text:next}]});listeners.change?.({document:record.doc});
  }
  function closeDependency(value){
    const key=canonical(value),record=records.get(key);assert.ok(record?.owned,'dependency must be opened by this view');
    record.doc.isClosed=true;listeners.close?.(record.doc);rpc.notify('textDocument/didClose',{textDocument:{uri:key}});
    records.delete(key);documents.splice(documents.indexOf(record.doc),1);
    const shown=visible.findIndex(e=>e.document===record.doc);if(shown>=0)visible.splice(shown,1);besideDecorations.delete(key);
  }
  const listen=()=>({dispose(){}});
  const on=kind=>fn=>{listeners[kind]=fn;return{dispose(){delete listeners[kind];}};};
  const vscode={Uri:{parse:value=>new URL(value)},EventEmitter:class{event=listen;fire(){}dispose(){}},ThemeColor:class{},TreeItem:class{constructor(label){this.label=label;}},TreeItemCollapsibleState:{Collapsed:1,None:0},
    workspace:{textDocuments:documents,openTextDocument:openDocument,onDidChangeTextDocument:on('change'),onDidCloseTextDocument:on('close')},
    window:{activeTextEditor:editor,visibleTextEditors:visible,createTextEditorDecorationType:()=>({dispose(){}}),createTreeView:(_,opts)=>{provider=opts.treeDataProvider;return{dispose(){}};},onDidChangeActiveTextEditor:listen,onDidChangeVisibleTextEditors:listen,showQuickPick:async rows=>rows[0]},
    commands:{registerCommand:(name,fn)=>{handlers[name]=fn;return{dispose(){}};},executeCommand:async()=>{}}};
  service.request=(method,document,params)=>rpc.request(method,{...params,textDocument:{uri:document.uri.toString(),version:document.version}});
  activate({subscriptions},{vscode,service,output:{appendLine:message=>errors.push(message)}});
  return {receive:params=>service.emit('report',params),update(value,version,active){records.get(uri).update(value,version);if(active)editor.selection.active=active;listeners.change?.({document:doc});},
    openDocument,updateDependency,closeDependency,
    invalidate:()=>service.emit('invalidated',{uri}),
    snapshot:()=>({decorations,errors}),
    async show({populated=true}={}){decorations=[];besideDecorations.clear();errors=[];await handlers['solidityLean.showCounterexample']();
      if(errors.length)throw new Error(errors.join('\n'));
      const tree=await provider.getChildren(),decorated=()=>decorations.length>0||[...besideDecorations.values()].some(d=>d.length);if(populated&&(!tree.length||decorated()===treeOnly))throw new Error('Counterexample view did not populate tree and '+(treeOnly?'nothing else':'decorations'));
      const visit=async rows=>{for(const row of rows){provider.getTreeItem(row);await visit(await provider.getChildren(row));}};await visit(tree);
      if(!populated&&(tree.length||decorated()))throw new Error('Stale or invalid counterexample populated the view');
      return {tree,decorations,...(beside?{beside:Object.fromEntries(besideDecorations)}:{})};
    },dispose(){subscriptions.slice().reverse().forEach(s=>s.dispose());for(const [key,record] of records)if(record.owned)closeDependency(key);}};
}
function assertViewEvidence(shown,expected,text){
  assert.deepEqual(shown.tree.map(n=>n.label),['Arguments','Transaction','Initial balance','Initial ledger','Initial storage']);
  assert.deepEqual(shown.tree[0].children,expected.arguments,'Tree arguments match source-backed evidence');
  assert.deepEqual(shown.tree[4],expected.storage,'Tree storage matches source-backed evidence');
  const lines=new Map();
  for(const a of expected.annotations){const values=lines.get(a.line)||[];values.push(a.text);lines.set(a.line,values);}
  const sourceLines=text.split(/\r\n|\r|\n/);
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
// Contract v2: the whole declared state is in the tree, and every declared storage
// variable is decorated at its own declaration, in the caller or the original.
function assertDeclaredStateViewEvidence(shown,binding,index){
  const node=({label,text,children})=>({label,value:text,children:children.map(node)}),leaf=(label,value)=>({label,value,children:[]});
  const {transaction,initialBalance,initialLedger}=binding.counterexample;
  assert.deepEqual(shown.tree,[{label:'Arguments',value:undefined,children:[]},
    {label:'Transaction',value:undefined,children:[...['msgSender','selfAddress','msgValue','timestamp'].map(k=>leaf(k,transaction[k])),leaf('ext','[]')]},
    leaf('Initial balance',initialBalance),
    {label:'Initial ledger',value:undefined,children:initialLedger.map(e=>leaf(e.address,e.amount))},
    // Without storage the backend prints an empty line.
    {label:'Initial storage',value:binding.storage.length?undefined:'',children:binding.storage.map(node)}],'Tree matches the declared starting state');
  const main=index.origins.get(binding.fn),lines=new Map();
  for(const s of binding.storage){
    const origin=index.origins.get(s.declaration),range=index.nameRange(s.declaration);assert.ok(origin?.uri&&range,'declared storage needs a source declaration');
    if(!lines.has(origin))lines.set(origin,new Map());
    const at=lines.get(origin),values=at.get(range.start.line)??[];values.push(s.label+' = '+s.text);at.set(range.start.line,values);
  }
  const expected=origin=>[...(lines.get(origin)??[])].map(([line,values])=>({
    range:{start:{line,character:0},end:{line,character:origin.text.split(/\r\n|\r|\n/)[line].length}},renderOptions:{after:{contentText:values.join('; ')}}}));
  assert.ok(binding.treeOnly===true?!lines.size:lines.size,'Declared state must decorate a source declaration, or the original has none');
  assert.deepEqual(shown.decorations,expected(main),'Decorations match the declarations of the caller');
  const others=[...lines.keys()].filter(o=>o!==main);
  assert.deepEqual(Object.fromEntries(Object.entries(shown.beside).filter(([,d])=>d.length)),Object.fromEntries(others.map(o=>[o.uri,expected(o)])),'Decorations match the declarations of the original');
}
module.exports={view,assertViewEvidence,assertWorkloadViewEvidence,assertDeclaredStateViewEvidence};
