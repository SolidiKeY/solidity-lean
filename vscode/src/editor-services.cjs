'use strict';
const {join,resolve,sep}=require('node:path');
const {createHash}=require('node:crypto');
const {isDeepStrictEqual}=require('node:util');
const {summarize,issueURL}=require('./status-summary.cjs');
const model=require('./model.cjs');

// The two project proof-help destinations (H80): docs/calculus.md ('guide') and
// docs/README.md ('index') of the configured backend repository. Both must be
// regular files inside that repository after resolving symlinks.
function proofDocuments(vscode,uri){
  const cfg=vscode.workspace.getConfiguration('solidityLean',uri),folder=vscode.workspace.getWorkspaceFolder(uri)?.uri.fsPath,configured=cfg.get('backendPath','');
  try{
    if(!configured&&!folder)throw Error('Missing backend configuration');
    const fs=require('node:fs'),root=fs.realpathSync(resolve(folder||'.',configured||'.')),index=fs.realpathSync(join(root,'docs/README.md')),guide=fs.realpathSync(join(root,'docs/calculus.md'));
    if(![index,guide].every(file=>file.startsWith(root+sep)&&fs.statSync(file).isFile()))throw Error('Documentation escapes configured repository');
    return {guide,index};
  }catch(cause){throw new Error('Project proof documentation is unavailable. Set solidityLean.backendPath to a complete repository containing docs/README.md and docs/calculus.md.',{cause});}
}

function install(vscode,context,servers,reportError){
  const {selector,isSolidityFile}=require('./editor-document.cjs');
  const codeActions=new WeakMap(),documentEpochs=new WeakMap();
  const actionSnapshot=doc=>({doc,uri:doc.uri.toString(),version:doc.version,sourceHash:createHash('sha256').update(doc.getText()).digest('hex'),epoch:pickerEpochs.get(doc.uri.toString())||0,documentEpoch:documentEpochs.get(doc)||0});
  const actionFailure=(message,code=-32801)=>Object.assign(new Error(message),{code});
  const assertActionCurrent=(owner,token)=>{if(token?.isCancellationRequested)throw actionFailure('Request cancelled',-32800);if(disposed||(documentEpochs.get(owner.doc)||0)!==owner.documentEpoch||!isSolidityFile(owner.doc)||!vscode.workspace.textDocuments.includes(owner.doc)||owner.doc.uri.toString()!==owner.uri||owner.doc.version!==owner.version||createHash('sha256').update(owner.doc.getText()).digest('hex')!==owner.sourceHash||(pickerEpochs.get(owner.uri)||0)!==owner.epoch)throw actionFailure('Code action document or service changed');};
  const materializeAction=(row,owner,deferred)=>{const action=new vscode.CodeAction(row.title,vscode.CodeActionKind.QuickFix);if(!deferred&&row.edit)action.edit=workspaceEdit(row.edit);codeActions.set(action,{owner,wire:structuredClone(row)});return action;};

  const range=r=>new vscode.Range(r.start.line,r.start.character,r.end.line,r.end.character);
  const location=l=>new vscode.Location(vscode.Uri.parse(l.uri),range(l.range));
  const raw=async(method,doc,params,token)=>{
    const controller=new AbortController(),registration=token?.onCancellationRequested(()=>controller.abort());
    if(token?.isCancellationRequested)controller.abort();
    try{if(!isSolidityFile(doc))throw actionFailure('Unsupported editor document');const owner=actionSnapshot(doc);assertActionCurrent(owner,token);const result=await servers.request(method,doc,params,{signal:controller.signal});assertActionCurrent(owner,token);return result;}finally{registration?.dispose();}
  };
  const query=async(method,doc,params,token)=>{
    try{return await raw(method,doc,params,token);}
    catch(error){if(![-32800,-32801].includes(error.code)&&error.code!=='CANCELLED')reportError(error);return null;}
  };
  const workspaceEdit=result=>{const edit=new vscode.WorkspaceEdit();for(const change of result?.documentChanges||[]){
    const uri=vscode.Uri.parse(change.textDocument.uri),open=vscode.workspace.textDocuments.find(d=>d.uri.toString()===uri.toString());
    if(change.textDocument.version!==null&&open?.version!==change.textDocument.version)throw new Error('Refactoring target changed; retry the operation');
    edit.set(uri,change.edits.map(row=>new vscode.TextEdit(range(row.range),row.newText)));
  }return edit;};
  const providers=[
    vscode.languages.registerDocumentFormattingEditProvider(selector,{async provideDocumentFormattingEdits(doc,options,token){return (await query('textDocument/formatting',doc,{options},token)||[]).map(e=>new vscode.TextEdit(range(e.range),e.newText));}}),
    vscode.languages.registerCodeActionsProvider(selector,{async provideCodeActions(doc,selection,options,token){
      if(!isSolidityFile(doc))return[];const owner=actionSnapshot(doc),diagnostics=options.diagnostics.map(d=>({range:{start:d.range.start,end:d.range.end},message:d.message,source:d.source,code:typeof d.code==='object'?d.code.value:d.code,severity:d.severity+1}));
      const actions=await query('textDocument/codeAction',doc,{range:{start:selection.start,end:selection.end},context:{diagnostics,only:options.only?[options.only.value]:undefined}},token)||[];
      if(!actions.length)return[];assertActionCurrent(owner,token);
      return actions.map(row=>{const ref=row.data?.solidityLeanCodeActionV1;if(ref&&ref.uri!==owner.uri)throw actionFailure('Foreign compiler code action');return materializeAction(row,owner,!!ref);});
    },async resolveCodeAction(action,token){
      const record=codeActions.get(action);if(!record)throw actionFailure('Unknown editor code action',-32602);const {owner,wire}=record;assertActionCurrent(owner,token);
      const ref=wire.data?.solidityLeanCodeActionV1,resolved=ref?await raw('codeAction/resolve',owner.doc,structuredClone(wire),token):wire;assertActionCurrent(owner,token);
      if(ref){if(!isDeepStrictEqual(resolved?.data,wire.data)||resolved.edit?.documentChanges?.length!==1||resolved.edit.documentChanges.some(c=>c.textDocument.uri!==owner.uri||c.textDocument.version!==owner.version))throw actionFailure('Foreign or incomplete resolved compiler edit');}
      return materializeAction(resolved,owner,false);
    }},{providedCodeActionKinds:[vscode.CodeActionKind.QuickFix]}),
    vscode.languages.registerWorkspaceSymbolProvider({async provideWorkspaceSymbols(queryText,token){
      const abort=new AbortController(),registration=token?.onCancellationRequested(()=>abort.abort());if(token?.isCancellationRequested)abort.abort();
      const current=()=>{if(abort.signal.aborted)throw actionFailure('Request cancelled',-32800);if(disposed)throw actionFailure('Editor services disposed');};
      try{
        current();
        if(!servers.clients.size){
          const files=await vscode.workspace.findFiles('**/*.sol','**/{node_modules,.lake,.git,.cache}/**',1,token);current();
          if(files.length){const doc=await vscode.workspace.openTextDocument(files[0]);current();await servers.open(doc);current();}
        }
        const result=await servers.workspaceSymbols(queryText,{signal:abort.signal});current();
        return result.map(s=>new vscode.SymbolInformation(s.name,s.kind-1,'',location(s.location)));
      }
      catch(error){if(![-32800,-32801].includes(error.code)&&error.code!=='CANCELLED')reportError(error);return [];}
      finally{registration?.dispose();}
    }}),
    vscode.languages.registerCompletionItemProvider(selector,{async provideCompletionItems(doc,position,token){
      const result=await query('textDocument/completion',doc,{position},token);
      return result?new vscode.CompletionList(result.items.map(row=>{const item=new vscode.CompletionItem(row.label,row.kind===14?vscode.CompletionItemKind.Keyword:row.kind===3?vscode.CompletionItemKind.Function:vscode.CompletionItemKind.Variable);item.detail=row.detail;return item;}),result.isIncomplete):null;
    }},'.'),
    vscode.languages.registerDefinitionProvider(selector,{async provideDefinition(doc,position,token){const result=await query('textDocument/definition',doc,{position},token);return Array.isArray(result)?result.map(location):result?location(result):null;}}),
    vscode.languages.registerReferenceProvider(selector,{async provideReferences(doc,position,options,token){return (await query('textDocument/references',doc,{position,context:options},token)||[]).map(location);}}),
    vscode.languages.registerDocumentSymbolProvider(selector,{async provideDocumentSymbols(doc,token){
      const symbol=row=>{const item=new vscode.DocumentSymbol(row.name,row.detail||'',row.kind-1,range(row.range),range(row.selectionRange));item.children=(row.children||[]).map(symbol);return item;};
      return (await query('textDocument/documentSymbol',doc,{},token)||[]).map(symbol);
    }}),
    vscode.languages.registerSignatureHelpProvider(selector,{async provideSignatureHelp(doc,position,token){
      const result=await query('textDocument/signatureHelp',doc,{position},token);if(!result)return null;
      const help=new vscode.SignatureHelp();help.activeParameter=result.activeParameter;help.activeSignature=result.activeSignature;
      help.signatures=result.signatures.map(row=>{const signature=new vscode.SignatureInformation(row.label);signature.parameters=row.parameters.map(p=>new vscode.ParameterInformation(p.label));return signature;});return help;
    }},'(',','),
    vscode.languages.registerDocumentHighlightProvider(selector,{async provideDocumentHighlights(doc,position,token){return (await query('textDocument/documentHighlight',doc,{position},token)||[]).map(r=>new vscode.DocumentHighlight(range(r.range),vscode.DocumentHighlightKind.Text));}}),
    vscode.languages.registerRenameProvider(selector,{async prepareRename(doc,position,token){const result=await raw('textDocument/prepareRename',doc,{position},token);if(!result)throw new Error('No renameable compiler declaration');return {range:range(result.range),placeholder:result.placeholder};},
      async provideRenameEdits(doc,position,newName,token){return workspaceEdit(await raw('textDocument/rename',doc,{position,newName},token));}})
  ];
  const watcher=vscode.workspace.createFileSystemWatcher('**/*.sol');
  providers.push(watcher,watcher.onDidChange(uri=>servers.changed(uri)),watcher.onDidCreate(uri=>servers.changed(uri)),watcher.onDidDelete(uri=>servers.changed(uri)));
  const icons=new Map();
  for(const state of ['proved','pending','running','error'])icons.set(state,vscode.window.createTextEditorDecorationType({
    gutterIconPath:vscode.Uri.file(join(__dirname,'../media',state+'.svg')),gutterIconSize:'contain'}));
  const states=new Map(),pickerEpochs=new Map();let activeRevision=0,lifecycleRevision=0;
  const touch=uri=>{const key=uri.toString();pickerEpochs.set(key,(pickerEpochs.get(key)||0)+1);lifecycleRevision++;};
  let disposed=false;
  const document=uri=>vscode.workspace.textDocuments.find(doc=>!doc.isClosed&&doc.uri.toString()===uri);
  const current=doc=>{const value=states.get(doc.uri.toString());return isSolidityFile(doc)&&value?.document===doc&&value.params.version===doc.version&&value.text===doc.getText()?value.params:null;};
  const draw=editor=>{
    const state=current(editor.document);
    const enabled=vscode.workspace.getConfiguration('solidityLean',editor.document.uri).get('displayGutterStatus',true);
    for(const [kind,type]of icons){
      const ranges=!enabled||!state?[]:(state.functions||[]).filter(f=>{
        const status=f.status==='refuted'?'error':['ready','pending','unsupported','notRun','queued','stale','cancelled','skip','skipped','internal','excluded','unknown'].includes(f.status)?'pending':f.status;
        return status===kind;
      }).map(f=>({range:range(f.range),hoverMessage:model.status(f)}));
      editor.setDecorations(type,ranges);
    }
  };
  const identities=new Map(),versionBar=vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Right,10);
  const statusBar=vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left,10);
  statusBar.command='solidityLean.openStatusBarMenu';
  const render=()=>{
    if(disposed)return;
    const active=vscode.window.activeTextEditor,state=active&&current(active.document),identity=active&&identities.get(active.document.uri.toString());
    if(identity&&isSolidityFile(active.document)){
      versionBar.text=identity.serverInfo.version;versionBar.tooltip=`${identity.serverInfo.name}: ${identity.serverInfo.version}\nNode.js: ${identity.runtimeInfo?.version||'unknown'}\nExtension: ${require('../package.json').version}`;versionBar.show();
    }else versionBar.hide();
    if(state){
      const summary=summarize(state,active.document);statusBar.text=summary.text;statusBar.tooltip=summary.tooltip+'\nClick for actions';statusBar.show();
    }else statusBar.hide();
    vscode.window.visibleTextEditors.forEach(draw);
  };
  const status=params=>{
    const doc=document(params.uri);
    // Closed, foreign and obsolete notifications must never replace current state.
    if(disposed||!doc||doc.version!==params.version||!Number.isInteger(params.version))return;
    if(params.sourceHash!==undefined&&params.sourceHash!==createHash('sha256').update(doc.getText()).digest('hex'))return;
    if(params.functions!==undefined&&(!Array.isArray(params.functions)||params.functions.some(row=>!row||!model.validRange(row.range)||typeof row.status!=='string')))return;
    states.set(params.uri,{params:structuredClone(params),document:doc,text:doc.getText()});render();
  };
  const clear=uri=>{touch(uri);states.delete(uri.toString());render();};
  const clearIdentity=uri=>{touch(uri);identities.delete(uri.toString());render();};
  const identity=params=>{if(disposed)return;for(const uri of params.uris||[])if(document(uri))identities.set(uri,params);render();};
  const failed=error=>{if(disposed||[-32800,-32801].includes(error.code)||error.code==='CANCELLED')return;for(const uri of error.uris||identities.keys())identities.delete(uri);render();};
  servers.on('status',status);servers.on('identity',identity);servers.on('serverError',failed);
  providers.push(statusBar,versionBar,...icons.values(),
    vscode.commands.registerCommand('solidityLean.openStatusBarMenu',async()=>{
      const owner=vscode.window.activeTextEditor?.document,version=owner?.version,text=owner?.getText(),epoch=owner?pickerEpochs.get(owner.uri.toString()):lifecycleRevision,active=activeRevision,documentEpoch=owner?(documentEpochs.get(owner)||0):0,identitySnapshot=owner&&identities.get(owner.uri.toString());
      const actions=[{label:'Restart Solidity Lean',description:'Restart the language servers',command:'solidityLean.restartServer'},
        {label:'Show verification output',description:'Open the Solidity Lean output channel',command:'solidityLean.showOutput'}];
      if(owner&&current(owner)&&summarize(current(owner),owner).help)actions.unshift({label:'Help with a proof',description:'Open project proof guide: docs/calculus.md',proofHelp:'guide'},{label:'Proof documentation index',description:'Open project documentation: docs/README.md',proofHelp:'index'});
      const link=issueURL(identitySnapshot,owner&&current(owner));if(link)actions.push({label:'Report verification issue',description:'Open an issue draft with server and extension versions; no source attached',uri:link,reportIssue:true});
      const selected=await vscode.window.showQuickPick(actions,{matchOnDescription:true,placeHolder:'Pick an action'});
      if(disposed||!actions.includes(selected)||!vscode.workspace.isTrusted)return;
      if(vscode.window.activeTextEditor?.document!==owner||activeRevision!==active)return;
      if(owner?((documentEpochs.get(owner)||0)!==documentEpoch||owner.isClosed||owner.version!==version||owner.getText()!==text||pickerEpochs.get(owner.uri.toString())!==epoch):lifecycleRevision!==epoch)return;
      if(selected.proofHelp){
        const state=owner&&current(owner);if(!state||!summarize(state,owner).help)return;
        let destination;try{destination=proofDocuments(vscode,owner.uri)[selected.proofHelp];}catch(error){reportError(error);return;}
        await vscode.commands.executeCommand('vscode.open',vscode.Uri.file(destination));return;
      }
      const destination=selected.reportIssue?issueURL(owner&&identities.get(owner.uri.toString()),owner&&current(owner)):selected.uri;
      if(destination)await vscode.env.openExternal(vscode.Uri.parse(destination));else await vscode.commands.executeCommand(selected.command);
    }),
    vscode.window.onDidChangeVisibleTextEditors(render),vscode.window.onDidChangeActiveTextEditor(()=>{activeRevision++;render();}),
    vscode.workspace.onDidChangeConfiguration(event=>{if(event.affectsConfiguration('solidityLean.displayGutterStatus'))render();}),
    vscode.workspace.onDidChangeTextDocument(event=>{if(event.contentChanges.length)clear(event.document.uri);}),
    vscode.workspace.onDidCloseTextDocument(doc=>{documentEpochs.set(doc,(documentEpochs.get(doc)||0)+1);clear(doc.uri);clearIdentity(doc.uri);pickerEpochs.delete(doc.uri.toString());}),
    {dispose(){disposed=true;servers.removeListener('status',status);servers.removeListener('identity',identity);servers.removeListener('serverError',failed);states.clear();identities.clear();pickerEpochs.clear();}});
  context.subscriptions.push(...providers);
  return {clear,clearIdentity};
}
module.exports={install,proofDocuments};
