'use strict';
const {selector,isSolidityFile}=require('../editor-document.cjs');
// Documentation attributes complete as `@` and `\` are typed: the base provider
// is triggered by `.` only, and editors do not suggest inside comments while
// typing. Any other invocation belongs to the base provider, so an item is
// never offered twice.
const TRIGGERS=['@','\\'];
function activate(context,{vscode,client,output}){
  const pending=new Set();let disposed=false,reported=false;
  const provider=vscode.languages.registerCompletionItemProvider(selector,{async provideCompletionItems(doc,position,token,completion){
    if(disposed||!isSolidityFile(doc)||token?.isCancellationRequested||!TRIGGERS.includes(completion?.triggerCharacter))return null;
    const version=doc.version,text=doc.getText(),abort=new AbortController();pending.add(abort);
    const subscription=token?.onCancellationRequested(()=>abort.abort());if(token?.isCancellationRequested)abort.abort();
    try{
      const result=await client.request('textDocument/completion',doc,{position},{signal:abort.signal});
      if(!result||disposed||abort.signal.aborted||doc.isClosed||doc.version!==version||doc.getText()!==text)return null;
      if(!Array.isArray(result.items))throw new Error('Invalid completion response');
      // Outside a documentation attribute the server answers with code
      // completions; a typed `@` or `\` in code must not open that list.
      const items=result.items.filter(row=>row?.kind===14&&typeof row.label==='string'&&typeof row.detail==='string'&&/^[@\\]/.test(row.detail));
      if(items.length!==result.items.length)return null;
      return new vscode.CompletionList(items.map(row=>{const item=new vscode.CompletionItem(row.label,vscode.CompletionItemKind.Keyword);item.detail=row.detail;return item;}),false);
    }catch(error){
      if(![-32800,-32801].includes(error?.code)&&error?.code!=='CANCELLED'&&!reported&&!disposed){reported=true;output?.appendLine(`Attribute completion unavailable: ${error?.message||error}`);}
      return null;
    }finally{pending.delete(abort);subscription?.dispose();}
  }},...TRIGGERS);
  return {dispose(){disposed=true;for(const abort of pending)abort.abort();provider.dispose();}};
}
module.exports={activate,TRIGGERS};
