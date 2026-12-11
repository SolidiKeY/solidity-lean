'use strict';
const {selector,isSolidityFile}=require('../editor-document.cjs');
const {proofDocuments}=require('../editor-services.cjs');

// Proof code actions on failed verification diagnostics, resolved lazily like
// Dafny's DafnyCodeActionHandler: listing returns titles only; the command or
// edit is computed in resolveCodeAction, after rechecking that the document is
// unchanged. Providers are plugin handlers (Dafny's plugin code-action
// providers): built-ins below, plus any registered with registerPluginHandler.
//
// A provider is {id, provideProofCodeActions({document,diagnostic,label,code})}
// returning [{title, resolve(token)}]; resolve returns {command} and/or
// {edit:{documentChanges:[{textDocument:{uri,version},edits:[{range,newText}]}]}}.
// An edit may change only the owning document at the listed version.
//
// Missing backend entry point: Dafny's failing-postcondition action
// (assert the failed postcondition at its return) needs the report to name the
// failed clause and its source span. Rows carry neither, so no such edit exists.
const SOURCE='Solidity Lean';
const FAILED=new Set(['refuted','pending','error','notRun']);
const pluginHandlers=new Set();
const changed=()=>Object.assign(new Error('Code action document changed'),{code:-32801});

function registerPluginHandler(provider){
  if(!provider||typeof provider.id!=='string'||!provider.id||typeof provider.provideProofCodeActions!=='function')throw new Error('Invalid proof code action provider');
  if(provider.id.startsWith('solidityLean.'))throw new Error(`Proof code action provider id is reserved: ${provider.id}`);
  for(const existing of pluginHandlers)if(existing.id===provider.id)throw new Error(`Proof code action provider already registered: ${provider.id}`);
  pluginHandlers.add(provider);
  return {dispose(){pluginHandlers.delete(provider);}};
}
// A refuted row's diagnostic carries its validated model in the message; see model.detail.
const hasModel=diagnostic=>/\n(?:certified model prestate|counterexample)\n/.test(diagnostic.message);
function builtins(vscode){
  return [
    {id:'solidityLean.counterexample',provideProofCodeActions:({diagnostic,label,code})=>code==='refuted'&&hasModel(diagnostic)?[{title:'Open the counterexample view',resolve:()=>({command:{command:'solidityLean.showCounterexample',title:'Show counterexample'}})}]:[]},
    {id:'solidityLean.proofHelp',provideProofCodeActions:({document})=>[{title:'Help with a proof: open docs/calculus.md',resolve:()=>{
      if(!vscode.workspace.isTrusted)throw new Error('Proof documentation opens only in a trusted workspace');
      return {command:{command:'vscode.open',title:'Open proof guide',arguments:[vscode.Uri.file(proofDocuments(vscode,document.uri).guide)]}};
    }}]}
  ];
}
function activate(context,{vscode,output}) {
  const records=new WeakMap(),own=builtins(vscode);let disposed=false;
  const log=message=>output?.appendLine(message);
  const current=(owner,token)=>{
    if(token?.isCancellationRequested)throw Object.assign(new Error('Request cancelled'),{code:-32800});
    const doc=owner.doc;
    if(disposed||doc.isClosed||!isSolidityFile(doc)||doc.version!==owner.version||doc.getText()!==owner.text)throw changed();
  };
  const position=p=>Number.isSafeInteger(p?.line)&&p.line>=0&&Number.isSafeInteger(p?.character)&&p.character>=0;
  const workspaceEdit=(edit,owner)=>{
    const result=new vscode.WorkspaceEdit(),edits=[];
    for(const change of edit?.documentChanges||[]){
      if(change.textDocument?.uri!==owner.doc.uri.toString()||change.textDocument.version!==owner.version)throw new Error('Proof code action edit targets another document or version');
      for(const e of change.edits||[]){
        if(!position(e?.range?.start)||!position(e.range.end)||typeof e.newText!=='string')throw new Error('Proof code action edit is malformed');
        edits.push(new vscode.TextEdit(new vscode.Range(e.range.start.line,e.range.start.character,e.range.end.line,e.range.end.character),e.newText));
      }
    }
    // WorkspaceEdit.set replaces a resource's edits, so set them all at once.
    if(edits.length)result.set(owner.doc.uri,edits);
    return result;
  };
  const provider={
    provideCodeActions(doc,_range,context,token){
      if(disposed||!isSolidityFile(doc)||token?.isCancellationRequested)return [];
      if(context.only&&!context.only.contains(vscode.CodeActionKind.QuickFix))return [];
      const owner={doc,version:doc.version,text:doc.getText()},actions=[],titles=new Set();
      for(const diagnostic of context.diagnostics||[]){
        const code=typeof diagnostic.code==='object'?diagnostic.code?.value:diagnostic.code;
        if(diagnostic.source!==SOURCE||!FAILED.has(code))continue;
        const label=String(diagnostic.message).split(':')[0];
        for(const handler of [...own,...pluginHandlers]){
          let offered;
          try{offered=handler.provideProofCodeActions({document:doc,diagnostic,label,code})||[];}
          catch(error){log(`Proof code action provider ${handler.id} failed: ${error?.message||error}`);continue;}
          for(const row of offered){
            if(typeof row?.title!=='string'||!row.title||typeof row.resolve!=='function'){log(`Proof code action provider ${handler.id} returned an invalid action`);continue;}
            if(titles.has(row.title))continue;titles.add(row.title);
            const action=new vscode.CodeAction(row.title,vscode.CodeActionKind.QuickFix);action.diagnostics=[diagnostic];
            records.set(action,{owner,resolve:row.resolve,id:handler.id});actions.push(action);
          }
        }
      }
      return actions;
    },
    async resolveCodeAction(action,token){
      const record=records.get(action);if(!record)return action;
      current(record.owner,token);
      const result=await record.resolve(token);
      current(record.owner,token);
      if(result?.edit)action.edit=workspaceEdit(result.edit,record.owner);
      if(result?.command)action.command=result.command;
      if(!action.edit&&!action.command)throw new Error(`Proof code action provider ${record.id} resolved nothing`);
      return action;
    }
  };
  context.subscriptions.push(vscode.languages.registerCodeActionsProvider(selector,provider,{providedCodeActionKinds:[vscode.CodeActionKind.QuickFix]}));
  return {dispose(){disposed=true;}};
}
module.exports={activate,registerPluginHandler,pluginHandlers,SOURCE};
