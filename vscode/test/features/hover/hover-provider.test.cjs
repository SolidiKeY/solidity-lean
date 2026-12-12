// Hover at the editor provider boundary and through the five visual phases
// (scenarios hover-provider-markup, hover-provider-plaintext-escaping;
// visual:open:hover, visual:first-feedback:hover, visual:verified:hover,
// visual:proof-broken:hover, visual:proof-fixed:hover).
// The production extension provider and the cost hook run on a recording editor
// API; their answers come from a SolidityService on recorded pinned compiler
// output with injected verification results. What is asserted is the content
// handed to the editor and how it is marked up. No pixels are rendered and no
// kernel proof runs.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),path=require('node:path'),{EventEmitter}=require('node:events');
const support=require('./support.cjs'),{src,root,hash}=support;
const {mock}=require(path.join(root,'vscode/test/mock.cjs')),{createExtension}=require(path.join(src,'extension.cjs'));
const costServer=require(path.join(src,'server-features/hover-cost.cjs')),costClient=require(path.join(src,'features/hover-cost.cjs'));
const {hoverWorkload}=require(path.join(root,'vscode/parity/workloads.cjs'));
const workload=hoverWorkload('local'),text=workload.text,use=workload.cases.find(row=>row.id==='helper-use'),declaration=workload.cases.find(row=>row.id==='helper-declaration');
const helperRange={start:support.point(text,'function helper',{at:true}),end:support.point(text,'{ return a; }')};

/** The production extension with a language service whose requests reach `answer`. */
function extension(answer){
  const env=mock(),disposable=()=>({dispose(){}}),service=new EventEmitter(),requests=[];
  Object.assign(service,{open:async()=>{},cancel(){},close(){},dispose:async()=>{},request:(method,doc,params,options)=>{requests.push({method,params,options});return answer(method,doc,params,options);}});
  for(const name of ['registerCompletionItemProvider','registerDefinitionProvider','registerReferenceProvider','registerDocumentSymbolProvider','registerSignatureHelpProvider','registerDocumentHighlightProvider','registerRenameProvider','registerDocumentFormattingEditProvider','registerCodeActionsProvider','registerWorkspaceSymbolProvider'])env.vscode.languages[name]=disposable;
  Object.assign(env.vscode,{StatusBarAlignment:{Left:1},CodeActionKind:{QuickFix:{}},Uri:{file:fsPath=>({fsPath})},
    MarkdownString:class{constructor(){this.value='';this.calls=[];this.isTrusted=false;this.supportHtml=false;}appendText(value){this.calls.push(['text',value]);this.value+=value;}appendMarkdown(value){this.calls.push(['markdown',value]);this.value+=value;}}});
  Object.assign(env.vscode.window,{visibleTextEditors:[],createTextEditorDecorationType:disposable,createStatusBarItem:()=>({show(){},hide(){},dispose(){}}),onDidChangeVisibleTextEditors:disposable,onDidChangeActiveTextEditor:disposable});
  Object.assign(env.vscode.workspace,{textDocuments:[env.doc],onDidOpenTextDocument:disposable,onDidChangeConfiguration:disposable,createFileSystemWatcher:()=>({dispose(){},onDidChange:disposable,onDidCreate:disposable,onDidDelete:disposable})});
  env.api=createExtension(env.vscode,env.context,async()=>({results:[],errors:[]}),service);
  return {env,service,requests,hover:(position,token)=>env.events.hover.provideHover(env.doc,position,token)};
}
const range=(a,b,c,d)=>({start:{line:a,character:b},end:{line:c,character:d}});

test('a Markdown declaration answer is appended as Markdown, untrusted and without HTML',async()=>{
  const value='@notice Add values.\n```solidity\nfunction helper(uint256 a) public pure returns (uint256)\n```',e=extension(async()=>({contents:{kind:'markdown',value},range:range(0,1,0,7)}));
  try{
    const hover=await e.hover({line:0,character:2});
    assert.deepEqual(hover.contents.calls,[['markdown',value]]);assert.equal(hover.contents.isTrusted,false);assert.equal(hover.contents.supportHtml,false);
    assert.deepEqual([hover.range.start,hover.range.end],[{line:0,character:1},{line:0,character:7}]);
    assert.deepEqual(e.requests.map(r=>[r.method,r.params]),[['textDocument/hover',{position:{line:0,character:2}}]]);
  }finally{await e.env.api.dispose();}
});
test('plaintext answers (proof status, Outdated declarations) are appended as escaped text only',async()=>{
  for(const value of ['Outdated: [command](command:bad)','C.f(): refuted — <b>x</b> `code` **bold**','*a* _b_ # heading\n```solidity\nnot code\n```']){
    const e=extension(async()=>({contents:{kind:'plaintext',value},range:range(0,0,0,1)}));
    try{const hover=await e.hover({line:0,character:0});assert.deepEqual(hover.contents.calls,[['text',value]],value);assert.equal(hover.contents.isTrusted,false);}finally{await e.env.api.dispose();}
  }
});
test('null, cancelled, edited and restarted requests produce no hover widget',async()=>{
  {const e=extension(async()=>null);try{assert.equal(await e.hover({line:0,character:0}),null);}finally{await e.env.api.dispose();}}
  const answer={contents:{kind:'markdown',value:'obsolete'},range:range(0,0,0,1)};
  for(const change of ['cancel','edit','text','restart']){
    let finish,signal;const e=extension((method,doc,params,options)=>{signal=options.signal;return new Promise(resolve=>{finish=()=>resolve(answer);});});
    try{
      const source=new e.env.vscode.CancellationTokenSource(),pending=e.hover({line:0,character:0},source.token);await Promise.resolve();
      if(change==='cancel'){source.cancel();assert.equal(signal.aborted,true,'the cancellation reaches the request');}
      else if(change==='edit')e.env.doc.version++;
      else if(change==='text')e.env.doc.text+=' ';
      else await e.env.commands.get('solidityLean.restartServer')?.();
      finish();assert.equal(await pending,null,change);
    }finally{await e.env.api.dispose();}
  }
  {const e=extension(async()=>{throw Object.assign(new Error('Document content changed'),{code:-32801});});try{assert.equal(await e.hover({line:0,character:0}),null);assert.deepEqual(e.env.notices,[],'a retired request is not an error');}finally{await e.env.api.dispose();}}
  {const source=new (mock().vscode.CancellationTokenSource)();source.cancel();const e=extension(async()=>answer);try{assert.equal(await e.hover({line:0,character:0},source.token),null);assert.equal(e.requests.length,0,'an already cancelled hover sends nothing');}finally{await e.env.api.dispose();}}
});

test('hover content through the visual phases: open, first feedback, verified, proof broken, proof fixed',async()=>{
  const rows=(task,status,extra={})=>({results:[{source:task.source,sourceHash:hash(task.text),contract:'HoverCases',function:'helper',signature:'helper(uint256)',status,range:helperRange,sourceId:1,...extra},
    {source:task.source,sourceHash:hash(task.text),contract:'HoverCases',function:'run',signature:'run()',status:'proved',range:{start:support.point(task.text,'function run',{at:true}),end:support.point(task.text,'function run() public view returns (uint256)')},sourceId:2,elapsedMs:30}],errors:[]});
  let outcome,gate;const s=support.service({analyze:support.analyzer(['hover-cases','hover-broken']),verify:async task=>{if(gate)await gate.promise;return outcome(task);}});
  const e=extension((method,doc,params,options)=>s.service.language(method,{textDocument:{uri:server.uri,version:server.version},...params},options?.signal));
  const editor=support.editor(text),cost=costClient.activate({subscriptions:[]},{vscode:editor.vscode,output:editor.output,client:{request:async(method,doc,params)=>costServer.forDocument(s.service,{textDocument:{uri:server.uri,version:server.version},...params})}});
  let server;
  const shown=async position=>{const hover=await e.hover(position);return hover&&{calls:hover.contents.calls,range:{start:hover.range.start,end:hover.range.end}};};
  const costShown=async position=>{const hover=await editor.providers.hover[0].provider.provideHover(editor.doc,position);return hover&&hover.contents.calls.filter(([kind])=>kind==='text').map(([,value])=>value);};
  const edit=next=>{s.service.change({textDocument:{uri:server.uri,version:server.version+1},contentChanges:[{text:next}]});clearTimeout(server.timer);e.env.doc.text=next;e.env.doc.version++;editor.doc.text=next;editor.doc.version++;};
  try{
    server=s.open('hover-cases');e.env.doc.text=text;
    // open: no verification has run; a declaration is Markdown and there is no cost.
    assert.deepEqual(await shown(declaration.position),{calls:[['markdown',declaration.expected.text]],range:declaration.expected.range});
    assert.deepEqual(await shown(use.position),{calls:[['markdown',use.expected.text]],range:use.expected.range});assert.equal(await costShown(declaration.position),null);
    // first feedback: verification is running; hover answers without waiting
    // for it, and there is still no status or cost to show.
    gate=(()=>{let resolve;const promise=new Promise(r=>{resolve=r;});return {promise,resolve};})();outcome=task=>rows(task,'proved',{elapsedMs:12});
    const running=s.service.verify(server.uri);
    assert.deepEqual(await shown(declaration.position),{calls:[['markdown',declaration.expected.text]],range:declaration.expected.range},'hover does not wait for the verifier');
    assert.equal(await costShown(declaration.position),null);
    // verified: the report replaces the declaration with escaped status text
    // on the obligation, and the cost hook shows its measured time.
    gate.resolve();await running;gate=null;
    assert.deepEqual(await shown(declaration.position),{calls:[['text','HoverCases.helper(uint256): proved']],range:helperRange});
    assert.deepEqual(await costShown(declaration.position),['HoverCases.helper(uint256)','12 ms (proved)','Rank 2 of 2 timed obligations; 42 ms in total for 2 obligations in this file.','HoverCases.run() — 30 ms (line 8)','HoverCases.helper(uint256) — 12 ms (line 7)']);
    const field=workload.cases.find(row=>row.id==='field-declaration');
    assert.deepEqual(await shown(field.position),{calls:[['markdown',field.expected.text]],range:field.expected.range},'a position outside every obligation keeps its declaration');assert.equal(await costShown(field.position),null);
    // proof broken: the edit retires the old status and cost at once; the new
    // result is shown as text with its reason.
    const broken=support.text('hover-broken');edit(broken);
    assert.equal(server.report,null);assert.equal(await costShown(declaration.position),null,'the proved cost is not shown for edited text');
    assert.deepEqual(await shown(declaration.position),{calls:[['markdown',declaration.expected.text]],range:declaration.expected.range},'before the new result the edited declaration is shown, never the old status');
    // (A row without a certified counterexample is `pending`, a failed proof.)
    outcome=task=>rows(task,'pending',{reason:'postcondition not proved',elapsedMs:20});await s.service.verify(server.uri);
    assert.deepEqual(await shown(declaration.position),{calls:[['text','HoverCases.helper(uint256): pending — postcondition not proved']],range:helperRange});
    assert.deepEqual((await costShown(declaration.position)).slice(0,2),['HoverCases.helper(uint256)','20 ms (pending)']);
    assert.ok(s.events.some(event=>event.method==='textDocument/publishDiagnostics'&&event.params.version===server.version&&event.params.diagnostics.some(d=>/postcondition not proved/.test(d.message))),'the broken proof is also a diagnostic');
    // proof fixed: the original text is proved again.
    edit(text);assert.equal(server.report,null);assert.equal(await costShown(declaration.position),null);
    outcome=task=>rows(task,'proved',{elapsedMs:12});await s.service.verify(server.uri);
    assert.deepEqual(await shown(declaration.position),{calls:[['text','HoverCases.helper(uint256): proved']],range:helperRange});
    assert.deepEqual((await costShown(declaration.position)).slice(0,2),['HoverCases.helper(uint256)','12 ms (proved)']);
  }finally{gate?.resolve();cost.dispose();await e.env.api.dispose();s.dispose();}
});
