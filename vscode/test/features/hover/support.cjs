// Shared fixtures for the hover, completion and signature-help feature tests.
// Not a test file. `node support.cjs --write` regenerates fixtures.json with the
// pinned compiler; the tests compare that file with a fresh compile when the
// compiler is installed and otherwise use it as recorded compiler output.
'use strict';
const fs=require('node:fs'),os=require('node:os'),path=require('node:path'),{createHash}=require('node:crypto'),{spawn}=require('node:child_process'),{pathToFileURL}=require('node:url');
const root=path.resolve(__dirname,'../../../..'),src=path.join(root,'vscode/src'),fixturesFile=path.join(__dirname,'fixtures.json');
const hash=text=>createHash('sha256').update(text).digest('hex');
const sources={
  'hover-cases':()=>fs.readFileSync(path.join(root,'tests/editor-parity/hover.sol'),'utf8'),
  // The proof-broken phase: the same contract with a changed helper body.
  'hover-broken':()=>sources['hover-cases']().replace('{ return a; }','{ return a + 1; }'),
  'hover-header':()=>'// SPDX-License-Identifier: MIT\npragma solidity ^0.8.34;\ncontract Header { struct S { uint256 x; } modifier check(S memory s) { _; } function tricky() public check(S({x: 1})) returns (uint256) { return 1; } }',
  'members':()=>['// SPDX-License-Identifier: MIT','pragma solidity ^0.8.34;','contract Members {','  struct Point { uint256 x; uint256 y; }','  enum Mode { Off, On }','  Point origin;','  uint256[] values;','  address payable owner;','  address watcher;',
    '  /// @notice Sum two values.','  /// @param a Left input.','  /// @param b Right input.','  /// @return total The sum.','  function add(uint256 a, uint256 b) public pure returns (uint256 total) { return a + b; }',
    '  function add(uint256 a, uint256 b, uint256 c) public pure returns (uint256) { return a + b + c; }','  function use() public view returns (uint256) {','    Mode mode = Mode.On;','    uint256 first = origin.x;','    uint256 size = values.length;',
    '    uint256 funds = owner.balance;','    uint256 seen = watcher.balance;','    address who = msg.sender;','    return this.add(first, size) + add(funds, seen, uint256(mode)) + uint256(uint160(who));','  }','}',''].join('\n')
};
const text=name=>sources[name]();
function recorded(){return JSON.parse(fs.readFileSync(fixturesFile,'utf8'));}
/** Recorded compiler output for a named source; the text must still be the recorded one. */
function fixture(name){
  const row=recorded().cases[name],source=text(name);
  if(!row||row.sourceSha256!==hash(source))throw new Error(`fixtures.json is stale for ${name}: run node vscode/test/features/hover/support.cjs --write`);
  return {text:source,...row};
}
/** The pinned compiler, or {unavailable:reason} where it is not installed. */
async function compiler(){
  try{
    const {compileFixture}=await import(pathToFileURL(path.join(root,'scripts/solc-ast.mjs')).href);
    const compile=(name,source)=>{
      const dir=fs.mkdtempSync(path.join(os.tmpdir(),'hover-feature-')),file=path.join(dir,name+'.sol');fs.writeFileSync(file,source);
      try{return compileFixture({args:['--source',file,'--out',path.join(dir,'out.json'),'--no-wrapper'],sourceBytes:Buffer.from(source),analysisOnly:true,quiet:true});}
      finally{fs.rmSync(dir,{recursive:true,force:true});}
    };
    compile('Probe','// SPDX-License-Identifier: MIT\npragma solidity ^0.8.34;\ncontract Probe {}\n');
    return {compile};
  }catch(error){return {unavailable:'pinned Solidity compiler unavailable: '+String(error?.message||error).split('\n')[0]};}
}
// The temporary directory of a compile is not part of the recorded output.
const portable=(ast,name)=>JSON.parse(JSON.stringify(ast),(key,value)=>key==='absolutePath'?name+'.sol':value);
/** In-process analysis boundary: recorded compiler output by exact text, a compiler error otherwise. */
function analyzer(names=Object.keys(sources)){
  const byHash=new Map(names.map(name=>{const row=fixture(name);return [row.sourceSha256,row];}));
  return async doc=>{
    const row=byHash.get(hash(doc.text));
    if(!row)throw Object.assign(new Error('ParserError: no recorded compiler output for this text'),{diagnostics:[{severity:'error',message:'ParserError: no recorded compiler output for this text'}]});
    return {sourceHash:row.sourceSha256,rawAst:structuredClone(row.rawAst),diagnostics:[]};
  };
}
/** A SolidityService on a temporary root with injected analysis and verification. */
function service(overrides={}){
  const {SolidityService}=require(path.join(src,'lsp-server.cjs'));
  const dir=fs.mkdtempSync(path.join(os.tmpdir(),'hover-feature-service-')),events=[];
  const value=new SolidityService({notify:(method,params)=>events.push({method,params:structuredClone(params)})},dir,{automaticVerification:'never'},
    {fingerprint:()=>'fixed-generation',analyze:analyzer(),verify:async()=>({results:[],errors:[]}),...overrides});
  const open=(name,source=text(name),version=1)=>{const uri=pathToFileURL(path.join(dir,name+'.sol')).href,doc=value.open({uri,version,text:source});clearTimeout(doc.timer);return doc;};
  return {service:value,events,dir,open,dispose(){value.dispose();fs.rmSync(dir,{recursive:true,force:true});}};
}
/** The production stdio server on the pinned compiler. Null where it is not installed. */
async function stdio(t){
  const available=await compiler();if(available.unavailable){t.skip(available.unavailable);return null;}
  const {RpcPeer}=require(path.join(src,'rpc.cjs')),{terminateTree}=require(path.join(src,'backend.cjs'));
  const workspace=fs.mkdtempSync(path.join(os.tmpdir(),'hover-feature-stdio-'));
  const child=spawn(process.execPath,[path.join(src,'lsp-server.cjs')],{cwd:root,detached:true,stdio:['pipe','pipe','pipe']});
  let stderr='';child.stderr.on('data',chunk=>{stderr=(stderr+chunk).slice(-4000);});
  const peer=new RpcPeer(child.stdout,child.stdin);child.on('exit',code=>peer.close(new Error(`Server exited ${code}: ${stderr}`)));
  for(const method of ['textDocument/publishDiagnostics','solidityLean/status','solidityLean/report','solidityLean/version','solidityLean/invalidated','window/logMessage'])peer.onNotification(method,()=>{});
  const request=(method,params)=>peer.request(method,params,{timeoutMs:60000});
  const open=(name,source)=>{const file=path.join(workspace,name+'.sol');fs.writeFileSync(file,source);const doc={uri:pathToFileURL(file).href,version:1,text:source};peer.notify('textDocument/didOpen',{textDocument:{uri:doc.uri,version:1,text:source,languageId:'solidity'}});return doc;};
  const change=(doc,source)=>{doc.text=source;doc.version++;peer.notify('textDocument/didChange',{textDocument:{uri:doc.uri,version:doc.version},contentChanges:[{text:source}]});};
  t.after(async()=>{try{await peer.request('shutdown',null,{timeoutMs:5000});peer.notify('exit');}catch{}terminateTree(child);fs.rmSync(workspace,{recursive:true,force:true});});
  const initialization=await request('initialize',{processId:process.pid,rootUri:pathToFileURL(root).href,capabilities:{},initializationOptions:{backendPath:root,settings:{automaticVerification:'never',workers:1}}});
  peer.notify('initialized',{});
  return {peer,request,open,change,workspace,initialization};
}
/** A recording editor API: enough of VS Code for a feature hook's providers. */
function editor(source='contract C {}'){
  const file=path.join(os.tmpdir(),'hover-feature-editor','C.sol'),providers={hover:[],completion:[]},logs=[];
  const doc={uri:{scheme:'file',fsPath:file,toString(){return pathToFileURL(file).href;}},languageId:'solidity',version:1,isClosed:false,text:source,getText(){return this.text;}};
  class MarkdownString{constructor(){this.value='';this.calls=[];this.isTrusted=false;this.supportHtml=false;}appendText(value){this.calls.push(['text',value]);this.value+=value;return this;}appendMarkdown(value){this.calls.push(['markdown',value]);this.value+=value;return this;}}
  class Range{constructor(sl,sc,el,ec){this.start={line:sl,character:sc};this.end={line:el,character:ec};}}
  const register=list=>(selector,provider,...triggers)=>{const entry={selector,provider,triggers,disposed:false};list.push(entry);return {dispose(){entry.disposed=true;}};};
  const token=()=>{const listeners=new Set();let cancelled=false;return {token:{get isCancellationRequested(){return cancelled;},onCancellationRequested(fn){listeners.add(fn);return {dispose(){listeners.delete(fn);}};}},cancel(){cancelled=true;for(const fn of [...listeners])fn();}};};
  const vscode={MarkdownString,Range,Hover:class{constructor(contents,range){Object.assign(this,{contents,range});}},CompletionItemKind:{Keyword:13,Function:2,Variable:5},
    CompletionItem:class{constructor(label,kind){Object.assign(this,{label,kind});}},CompletionList:class{constructor(items,isIncomplete){Object.assign(this,{items,isIncomplete});}},
    languages:{registerHoverProvider:register(providers.hover),registerCompletionItemProvider:register(providers.completion)}};
  return {vscode,doc,providers,logs,token,output:{appendLine:line=>logs.push(line)}};
}
/** Position of the first character after `needle` (or at it with `at`) in `source`. */
function point(source,needle,{at=false,from=0}={}){
  const {position}=require(path.join(src,'language-services.cjs')),index=source.indexOf(needle,from);
  if(index<0)throw new Error('Missing source anchor '+needle);
  return position(source,index+(at?0:needle.length));
}
module.exports={root,src,hash,text,sources,fixture,compiler,portable,analyzer,service,stdio,editor,point,fixturesFile};
if(require.main===module)(async()=>{
  if(process.argv[2]!=='--write')throw new Error('Use --write');
  const available=await compiler();if(available.unavailable)throw new Error(available.unavailable);
  const cases={};let version;
  for(const name of Object.keys(sources)){const source=text(name),compiled=available.compile(name,source);version=compiled.compiler;cases[name]={sourceSha256:compiled.sourceHash,rawAst:portable(compiled.rawAst,name)};}
  fs.writeFileSync(fixturesFile,JSON.stringify({compiler:version,cases})+'\n');
})().catch(error=>{console.error(error.stack);process.exitCode=1;});
