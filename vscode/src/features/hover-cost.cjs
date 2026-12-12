'use strict';
const {selector,isSolidityFile}=require('../editor-document.cjs');
const {validRange}=require('../model.cjs');
const METHOD='solidityLean/hoverCost';
const time=ms=>ms>=1000?`${(ms/1000).toFixed(ms>=10000?0:1)} s`:`${Math.round(ms)} ms`;
const valid=value=>{
  const cost=value?.verificationCost,number=n=>Number.isFinite(n)&&n>=0;
  return validRange(value?.range)&&cost&&typeof cost.label==='string'&&typeof cost.status==='string'&&(cost.elapsedMs===null||number(cost.elapsedMs))&&(cost.rank===null||Number.isSafeInteger(cost.rank))&&
    Number.isSafeInteger(cost.measured)&&Number.isSafeInteger(cost.obligations)&&number(cost.totalMs)&&Array.isArray(cost.costliest)&&cost.costliest.every(row=>typeof row?.label==='string'&&number(row.elapsedMs)&&Number.isSafeInteger(row.line)&&row.line>=0);
};
// Source-derived names are appended as text, never as Markdown or links.
function render(vscode,cost){
  const markdown=new vscode.MarkdownString();
  markdown.appendMarkdown('**Verification cost** — ');markdown.appendText(cost.label);
  markdown.appendMarkdown(': ');markdown.appendText(cost.elapsedMs===null?`time unavailable (${cost.status})`:`${time(cost.elapsedMs)} (${cost.status})`);
  if(cost.elapsedMs!==null&&cost.measured>1){markdown.appendMarkdown('\n\n');markdown.appendText(`Rank ${cost.rank} of ${cost.measured} timed obligations; ${time(cost.totalMs)} in total for ${cost.obligations} obligations in this file.`);}
  if(cost.costliest.length>1){
    markdown.appendMarkdown('\n\nMost costly obligations:');
    cost.costliest.forEach((row,index)=>{markdown.appendMarkdown(`\n${index+1}. `);markdown.appendText(`${row.label} — ${time(row.elapsedMs)} (line ${row.line+1})`);});
  }
  return markdown;
}
function activate(context,{vscode,client,output}){
  const pending=new Set();let disposed=false,reported=false;
  const provider=vscode.languages.registerHoverProvider(selector,{async provideHover(doc,position,token){
    if(disposed||!isSolidityFile(doc)||token?.isCancellationRequested)return null;
    const version=doc.version,text=doc.getText(),abort=new AbortController();pending.add(abort);
    const subscription=token?.onCancellationRequested(()=>abort.abort());if(token?.isCancellationRequested)abort.abort();
    try{
      const result=await client.request(METHOD,doc,{position},{signal:abort.signal});
      // A late answer for an edited, closed or cancelled document is dropped.
      if(!result||disposed||abort.signal.aborted||doc.isClosed||doc.version!==version||doc.getText()!==text)return null;
      if(!valid(result))throw new Error('Invalid verification cost response');
      const {range}=result;
      return new vscode.Hover(render(vscode,result.verificationCost),new vscode.Range(range.start.line,range.start.character,range.end.line,range.end.character));
    }catch(error){
      if(![-32800,-32801].includes(error?.code)&&error?.code!=='CANCELLED'&&!reported&&!disposed){reported=true;output?.appendLine(`Verification cost hover unavailable: ${error?.message||error}`);}
      return null;
    }finally{pending.delete(abort);subscription?.dispose();}
  }});
  return {dispose(){disposed=true;for(const abort of pending)abort.abort();provider.dispose();}};
}
module.exports={activate,render,METHOD};
