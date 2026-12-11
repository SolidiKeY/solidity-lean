// scenario:testing-automatic-* rows of behavior:verification-tests, one test per inventory row.
// Reports and status notifications are injected at the language-service boundary; outcomes are
// fixtures, not proof evidence, and nothing here observes the rendered Testing view.
'use strict';
const {test}=require('node:test');
const {assert,fixture,row,tick,range,names,of,leaves,fileItem,packet,progress,listed,display,edit,wellFormed,allEnded,mock,pinnedAvailable}=require('./support.cjs');
const fn=(doc,name,extra={})=>({...row(doc),function:name,signature:name+'()',...extra});
// Counts verifier calls: automatic projection must never start one.
function setup(backend){let proofs=0;const e=fixture(async args=>{proofs++;return backend?backend(args,e):{results:[row(args.document)],errors:[]};});e.proofs=()=>proofs;return e;}
const status=(e,doc,functions,overrides={})=>e.service.emit('status',{uri:doc.uri.toString(),version:doc.version,sourceHash:row(doc).sourceHash,state:'running',progressScope:'functions',functions,...overrides});

test('scenario:testing-automatic-terminal',async()=>{
 const e=setup();try{
  const p=packet(e.doc,[fn(e.doc,'f',{elapsedMs:11}),fn(e.doc,'g',{status:'pending',reason:'g is open',range:range(2,3)})]);
  e.service.emit('report',p);
  assert.equal(e.runs.length,1,'one run, without any user action');assert.equal(e.proofs(),0);
  const [f,g]=leaves(fileItem(e));
  assert.deepEqual(names(e.runs[0]),['passed','failed','end']);
  assert.deepEqual(of(e.runs[0],'passed')[0].slice(1),[f,11]);
  assert.equal(of(e.runs[0],'failed')[0][1],g);assert.match(of(e.runs[0],'failed')[0][2].message,/C\.g\(\): pending — g is open/);
  // The same report again, as the same or an equal object, is not a second run.
  e.service.emit('report',p);e.service.emit('report',structuredClone(p));assert.equal(e.runs.length,1);
  // A changed outcome for one function reports only that function.
  e.service.emit('report',packet(e.doc,[fn(e.doc,'f',{elapsedMs:11}),fn(e.doc,'g',{range:range(2,3)})]));
  assert.equal(e.runs.length,2);assert.deepEqual(e.runs[1].calls.map(call=>[call[0],call[1]?.id]),[['passed',g.id],['end',undefined]]);
  assert.equal(e.proofs(),0);wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-queued-running',async()=>{
 const e=setup(async(args,e)=>({results:[fn(e.doc,'f',{status:'ready'}),fn(e.doc,'g',{status:'ready',range:range(2,3)})],errors:[]}));try{
  await listed(e);const [f,g]=leaves(fileItem(e)),F={name:'C.f()',range:range(0,1)},G={name:'C.g()',range:range(2,3)};
  status(e,e.doc,[{...F,status:'queued'},{...G,status:'queued'}],{state:'queued'});
  status(e,e.doc,[{...F,status:'queued'},{...G,status:'queued'}],{state:'queued'});
  assert.equal(e.runs.length,1);assert.deepEqual(e.runs[0].calls,[['enqueued',f],['enqueued',g]]);
  status(e,e.doc,[{...F,status:'running'},{...G,status:'queued'}]);status(e,e.doc,[{...F,status:'running'},{...G,status:'queued'}]);
  assert.deepEqual(names(e.runs[0]),['enqueued','enqueued','started']);
  // f finishes while g is still waiting: the run stays open.
  e.service.emit('report',packet(e.doc,[fn(e.doc,'f'),fn(e.doc,'g',{status:'ready',range:range(2,3)})]));
  assert.deepEqual(names(e.runs[0]),['enqueued','enqueued','started','passed']);
  status(e,e.doc,[{...F,status:'proved'},{...G,status:'running'}]);
  e.service.emit('report',packet(e.doc,[fn(e.doc,'f'),fn(e.doc,'g',{status:'pending',range:range(2,3)})]));
  e.service.emit('report',packet(e.doc,[fn(e.doc,'f'),fn(e.doc,'g',{status:'pending',range:range(2,3)})]));
  assert.equal(e.runs.length,1,'queued, running and terminal states share one run');
  assert.deepEqual(e.runs[0].calls.map(call=>[call[0],call[1]?.id]),[['enqueued',f.id],['enqueued',g.id],['started',f.id],['passed',f.id],['started',g.id],['failed',g.id],['end',undefined]]);
  // Progress is matched by label and range: a same-named function elsewhere is not this item.
  status(e,e.doc,[{name:'C.f()',range:range(5,6),status:'running'},{name:'D.f()',range:range(0,1),status:'running'}]);
  assert.equal(e.runs.length,1);assert.equal(e.proofs(),1,'only the explicit listing called the backend');wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-document-job-boundary',async()=>{
 const e=setup();try{
  await listed(e);const F={name:'C.f()',range:row(e.doc).range};
  // Document-wide phases carry function rows, but say nothing about one function starting.
  for(const overrides of [{progressScope:'document'},{progressScope:undefined},{state:'compiling',progressScope:'document'},{state:'verifying',progressScope:'document'},{state:'ready',progressScope:'document'},{state:'complete',progressScope:'document'}])
   status(e,e.doc,[{...F,status:'running'}],overrides);
  assert.equal(e.runs.length,0);
  // A declaration listing, an empty report and a "ready" row are not outcomes.
  e.service.emit('report',packet(e.doc,[{...row(e.doc),status:'ready'}]));e.service.emit('report',packet(e.doc,[]));
  assert.equal(e.runs.length,0);
  // After a genuine per-function queue, document-wide "running" still does not start the item.
  await listed(e);progress(e,e.doc,'queued');status(e,e.doc,[{...F,status:'running'}],{progressScope:'document'});
  assert.deepEqual(names(e.runs[0]),['enqueued']);
  e.service.emit('report',packet(e.doc));assert.deepEqual(names(e.runs[0]),['enqueued','passed','end']);
  assert.equal(of(e.runs[0],'passed')[0][2],undefined,'no start was observed, so no duration is invented');
  wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-classification',async()=>{
 const cases=[
  ['proved',{},'passed'],['directCorrect',{verification:'direct'},'passed'],
  ['open',{status:'pending'},'failed'],
  ['directUnknown',{status:'pending',verification:'direct'},'skipped'],['directUnsupported',{status:'unsupported',verification:'direct'},'skipped'],
  ['skip',{status:'skip'},'skipped'],['skipped',{status:'skipped'},'skipped'],['internal',{status:'internal'},'skipped'],
  ['unsupported',{status:'unsupported'},'errored'],['failedTool',{status:'error',reason:'tool failed'},'errored'],['notRun',{status:'notRun'},'errored'],['novel',{status:'someFutureStatus'},'errored'],
  ['listed',{status:'ready'},null]];
 const e=setup();try{
  e.service.emit('report',packet(e.doc,cases.map(([name,extra],index)=>fn(e.doc,name,{range:range(index,index+1),...extra}))));
  assert.equal(e.runs.length,1);
  const items=new Map(leaves(fileItem(e)).map(item=>[item.label,item]));
  assert.deepEqual(e.runs[0].calls.slice(0,-1).map(call=>[call[1].label,call[0]]),cases.filter(c=>c[2]).map(([name,,kind])=>['C.'+name+'()',kind]));
  assert.deepEqual(names(e.runs[0]).at(-1),'end');
  // Failures and errors carry the model's own detail text; passes and skips carry none.
  for(const call of e.runs[0].calls.slice(0,-1))if(['failed','errored'].includes(call[0]))assert.match(call[2].message,new RegExp('^'+call[1].label.replace(/[().]/g,'\\$&')+': '));else assert.ok(!(call[2]&&call[2].message));
  assert.match(of(e.runs[0],'errored').find(call=>call[1]===items.get('C.failedTool()'))[2].message,/tool failed/);
  // The tree description uses the same classification vocabulary.
  assert.equal(items.get('C.directCorrect()').description,'correct');assert.equal(items.get('C.directUnknown()').description,'unknown');assert.equal(items.get('C.proved()').description,'proved');
  assert.equal(e.proofs(),0);wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-entry-audit',async()=>{
 const cases=[
  ['possible',{preconditions:'possible'},'passed',null],
  ['impossible',{preconditions:'impossible'},'errored',/Entry condition: impossible \(kernel-checked\)/],
  ['unknown',{preconditions:'unknown',preconditionReason:'search bound reached'},'errored',/Entry audit: unknown — search bound reached/],
  ['notRun',{preconditions:'notRun'},'errored',/Entry audit: not completed/],
  ['directVacuous',{preconditions:'impossible',verification:'direct'},'passed',null],
  ['openUnknown',{status:'pending',preconditions:'unknown'},'failed',/Entry audit: unknown/]];
 const e=setup();try{
  e.service.emit('report',packet(e.doc,cases.map(([name,extra],index)=>fn(e.doc,name,{range:range(index,index+1),...extra}))));
  assert.equal(e.runs.length,1);
  assert.deepEqual(e.runs[0].calls.slice(0,-1).map(call=>[call[1].label,call[0]]),cases.map(([name,,kind])=>['C.'+name+'()',kind]));
  for(const [index,[, , ,message]]of cases.entries())if(message)assert.match(e.runs[0].calls[index][2].message,message);
  // A proved row whose entry audit is incomplete is never shown as a plain pass in the tree either.
  const items=new Map(leaves(fileItem(e)).map(item=>[item.label,item.description]));
  assert.equal(items.get('C.impossible()'),'proved; vacuous specification');assert.equal(items.get('C.unknown()'),'proved; entry audit unknown');assert.equal(items.get('C.notRun()'),'proved; entry audit incomplete');
  // The audit result changing from unknown to possible is a new outcome for that function only.
  e.service.emit('report',packet(e.doc,cases.map(([name,extra],index)=>fn(e.doc,name,{range:range(index,index+1),...extra,...(name==='unknown'?{preconditions:'possible',preconditionReason:undefined}:{})}))));
  assert.equal(e.runs.length,2);assert.deepEqual(e.runs[1].calls.map(call=>[call[0],call[1]?.label]),[['passed','C.unknown()'],['end',undefined]]);
  wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-companion-idempotence',async()=>{
 for(const terminal of ['proved','pending','error','skip','skipped','internal']){
  // Report first, then the companion "complete" status naming the same terminal state.
  let e=setup();try{
   const p=packet(e.doc,[{...row(e.doc),status:terminal}]);
   e.service.emit('report',p);progress(e,e.doc,terminal,{state:'complete'});progress(e,e.doc,terminal,{state:'complete',progressScope:'document'});e.service.emit('report',structuredClone(p));
   assert.equal(e.runs.length,1,terminal);assert.equal(e.runs[0].calls.length,2,terminal);assert.equal(names(e.runs[0])[1],'end');wellFormed(e);
  }finally{await e.api.dispose();}
  // Status first, while the function is running, then the report.
  e=setup();try{
   await listed(e);progress(e,e.doc);progress(e,e.doc,terminal,{state:'complete'});
   const p=packet(e.doc,[{...row(e.doc),status:terminal}]);e.service.emit('report',p);progress(e,e.doc,terminal,{state:'complete'});e.service.emit('report',p);
   assert.equal(e.runs.length,1,terminal);assert.equal(of(e.runs[0],'end').length,1,terminal);
   assert.equal(e.runs[0].calls.filter(call=>['passed','failed','errored','skipped'].includes(call[0])).length,1,terminal);wellFormed(e);
  }finally{await e.api.dispose();}
 }
});

test('scenario:testing-automatic-companion-idempotence: a status-side stop followed by a skip report is one outcome',async()=>{
 for(const stop of ['stale','cancelled','skip','skipped','internal']){
  const e=setup();try{
   await listed(e);progress(e,e.doc);progress(e,e.doc,stop);
   assert.deepEqual(names(e.runs[0]),['started','skipped','end'],stop);
   e.service.emit('report',packet(e.doc,[{...row(e.doc),status:'skip'}]));
   assert.equal(e.runs.length,1,stop);assert.equal(leaves(fileItem(e))[0].description,'skip');
   // A different kind of outcome afterwards is still reported.
   e.service.emit('report',packet(e.doc));assert.deepEqual(names(e.runs[1]),['passed','end'],stop);
  }finally{await e.api.dispose();}
 }
});

test('scenario:testing-automatic-manual-overlap',async()=>{
 let release;
 const e=fixture(args=>args.listing?{results:[{...row(args.document),status:'ready'}],errors:[]}:new Promise(resolve=>{release=()=>resolve({results:[row(args.document)],errors:[]});}));try{
  await listed(e);const leaf=leaves(fileItem(e))[0];
  // An automatic run is in flight when the user starts the same function by hand.
  progress(e,e.doc);assert.deepEqual(names(e.runs[0]),['started']);
  const manualRun=e.controller.run({include:[leaf]},null);await tick();
  assert.deepEqual(names(e.runs[0]),['started','skipped','end'],'the automatic run yields and ends once');
  assert.deepEqual(names(e.runs[1]),['enqueued','started']);
  // While the manual run owns the file, service progress and reports create no automatic run.
  progress(e,e.doc,'queued');progress(e,e.doc);e.service.emit('report',packet(e.doc));
  assert.equal(e.runs.length,2);
  release();await manualRun;
  assert.deepEqual(names(e.runs[1]),['enqueued','started','passed','end']);
  // The outcome the manual run already showed is not replayed automatically afterwards.
  e.service.emit('report',packet(e.doc));assert.equal(e.runs.length,2);
  // A later, genuinely new automatic attempt is projected again.
  progress(e,e.doc,'queued');e.service.emit('report',packet(e.doc,[{...row(e.doc),status:'pending'}]));
  assert.equal(e.runs.length,3);assert.deepEqual(names(e.runs[2]),['enqueued','failed','end']);wellFormed(e);
 }finally{release?.();await e.api.dispose();}
});

test('scenario:testing-automatic-multi-file',async()=>{
 const e=setup();try{
  const [a,b]=e.documents;await listed(e,a);await listed(e,b);
  progress(e,a);progress(e,b,'queued');
  assert.equal(e.runs.length,2,'one automatic run per file');
  const fa=leaves(fileItem(e,a))[0],fb=leaves(fileItem(e,b))[0];assert.notEqual(fa.id,fb.id);
  assert.deepEqual(e.runs[0].calls,[['started',fa]]);assert.deepEqual(e.runs[1].calls,[['enqueued',fb]]);
  // A report for one file settles only that file's run.
  e.service.emit('report',packet(b));
  assert.deepEqual(names(e.runs[0]),['started']);assert.deepEqual(e.runs[1].calls.map(call=>[call[0],call[1]?.id]),[['enqueued',fb.id],['passed',fb.id],['end',undefined]]);
  // Closing the other file ends only its own run, and its dead run cannot cancel anything.
  progress(e,b,'queued');progress(e,b);assert.equal(e.runs.length,3);
  a.isClosed=true;e.events.close(a);
  assert.deepEqual(names(e.runs[0]),['started','skipped','end']);assert.deepEqual(names(e.runs[2]),['enqueued','started']);
  const cancels=e.calls.cancels;e.runs[0].cancel();e.runs[1].cancel();assert.equal(e.calls.cancels,cancels);
  e.service.emit('report',packet(b,[{...row(b),elapsedMs:4}]));
  assert.deepEqual(names(e.runs[2]),['enqueued','started','passed','end']);
  // A report addressed to the closed file is ignored.
  e.service.emit('report',packet(a));assert.equal(e.runs.length,3);assert.equal(fileItem(e,a),undefined);wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-source-guard',async()=>{
 const e=setup();try{
  await listed(e);const good=packet(e.doc);
  // Wrong hash, older or newer version, unknown file: neither progress nor terminal delivery.
  for(const overrides of [{sourceHash:'0'.repeat(64)},{version:e.doc.version-1},{version:e.doc.version+1},{uri:'file:///tmp/unknown.sol'}]){
   progress(e,e.doc,'running',overrides);e.service.emit('report',{...good,...overrides});
  }
  assert.equal(e.runs.length,0);
  // A packet addressed correctly whose rows were computed for other bytes or another file is refused loudly.
  e.service.emit('report',packet(e.doc,[{...row(e.doc),sourceHash:'1'.repeat(64)}]));
  assert.match(e.notices.at(-1),/source hash does not match/);
  e.service.emit('report',packet(e.doc,[{...row(e.doc),source:'/tmp/elsewhere.sol'}]));
  assert.match(e.notices.at(-1),/different source file/);
  assert.equal(e.runs.length,0);
  // The buffer changes without a change event: packets for the old bytes no longer match.
  progress(e,e.doc);assert.deepEqual(names(e.runs[0]),['started']);
  e.doc.text+=' ';e.service.emit('report',good);progress(e,e.doc,'running',{sourceHash:good.sourceHash});
  assert.equal(of(e.runs[0],'passed').length,0);
  // The first current notification retires the run that belonged to the old bytes.
  progress(e,e.doc,'queued');
  assert.deepEqual(names(e.runs[0]),['started','skipped','end']);
  assert.equal(e.proofs(),1);wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-session-reopen',async()=>{
 const e=setup();try{
  await listed(e);progress(e,e.doc);const old=e.doc,stale=packet(old);
  // Close and reopen: same URI, version and text, but a new document object and a new session.
  old.isClosed=true;e.events.close(old);
  assert.deepEqual(names(e.runs[0]),['started','skipped','end']);assert.equal(e.controller.items.size,0);
  const reopened={...old,isClosed:false};e.doc=reopened;e.events.open(reopened);await tick();
  assert.equal(e.calls.opens.at(-1),reopened);assert.equal(e.runs.length,1,'reopening alone reports nothing');
  // The previous session's run cannot be revived or cancel the new session's work.
  const cancels=e.calls.cancels;e.runs[0].cancel();assert.equal(e.calls.cancels,cancels);
  assert.deepEqual(names(e.runs[0]),['started','skipped','end']);
  // The new session reports on new items, in a new run.
  e.service.emit('report',stale);
  assert.equal(e.runs.length,2);assert.deepEqual(names(e.runs[1]),['passed','end']);
  assert.equal(of(e.runs[1],'passed')[0][1],leaves(fileItem(e,reopened))[0]);
  // Which of two byte-identical sessions a packet belongs to is decided by the language client's
  // synchronization id; see "same URI/version/text reopen rejects delayed report from the previous
  // synchronization" in vscode/test/automatic-testing.test.cjs.
  wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-edit-invalidation',async()=>{
 for(const cause of ['edit','invalidated']){
  const e=setup();try{
   await listed(e);progress(e,e.doc,'queued');progress(e,e.doc);const old=packet(e.doc),oldVersion=e.doc.version,oldHash=old.sourceHash;
   if(cause==='edit')edit(e);else e.service.emit('invalidated',{uri:e.doc.uri.toString(),version:e.doc.version});
   assert.deepEqual(names(e.runs[0]),['enqueued','started','skipped','end'],cause);assert.equal(e.controller.items.size,0,cause);
   // Late success and late progress for the retired text.
   if(cause==='edit'){e.service.emit('report',old);progress(e,e.doc,'running',{version:oldVersion,sourceHash:oldHash});assert.equal(e.runs.length,1);}
   // The current text gets its own run.
   e.service.emit('report',packet(e.doc,[{...row(e.doc),status:'pending'}]));
   assert.equal(e.runs.length,2,cause);assert.deepEqual(names(e.runs[1]),['failed','end']);
   assert.deepEqual(names(e.runs[0]),['enqueued','started','skipped','end']);wellFormed(e);
  }finally{await e.api.dispose();}
 }
 // An invalidation for another version of the document is not this document's.
 const e=setup();try{await listed(e);progress(e,e.doc);e.service.emit('invalidated',{uri:e.doc.uri.toString(),version:e.doc.version+1});assert.deepEqual(names(e.runs[0]),['started']);}finally{await e.api.dispose();}
});

test('scenario:testing-automatic-cancel-retry',async()=>{
 const e=setup();try{
  await listed(e);progress(e,e.doc,'queued');progress(e,e.doc);
  // The user cancels the automatic run in the Testing view.
  const before=e.calls.cancels;e.runs[0].cancel();
  assert.equal(e.calls.cancels,before+1,'the service is told once');
  assert.deepEqual(names(e.runs[0]),['enqueued','started','skipped','end']);
  e.runs[0].cancel();assert.equal(e.calls.cancels,before+1);
  // Work that was already under way answers late: blocked, also as progress.
  e.service.emit('report',packet(e.doc));progress(e,e.doc);
  assert.equal(e.runs.length,1);
  // A new queued attempt is legitimate and is projected again.
  progress(e,e.doc,'queued');e.service.emit('report',packet(e.doc));
  assert.equal(e.runs.length,2);assert.deepEqual(names(e.runs[1]),['enqueued','passed','end']);
  // Service-side cancellation while queued, then retry.
  progress(e,e.doc,'queued');progress(e,e.doc,'queued',{state:'cancelled'});
  assert.deepEqual(names(e.runs[2]),['enqueued','skipped','end']);
  e.service.emit('report',packet(e.doc,[{...row(e.doc),elapsedMs:1}]));assert.equal(e.runs.length,3,'a cancelled attempt reports nothing');
  progress(e,e.doc,'queued');e.service.emit('report',packet(e.doc,[{...row(e.doc),elapsedMs:2}]));
  assert.deepEqual(names(e.runs[3]),['enqueued','passed','end']);
  // The cancel command stops automatic projection for every file.
  progress(e,e.doc,'queued');e.commands.get('solidityLean.cancel')();
  assert.deepEqual(names(e.runs[4]),['enqueued','skipped','end']);
  e.service.emit('report',packet(e.doc,[{...row(e.doc),elapsedMs:3}]));assert.equal(e.runs.length,5);
  assert.equal(e.proofs(),1);wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-config-restart',async()=>{
 for(const cause of ['setting','command']){
  const e=setup();try{
   const [a,b]=e.documents;await listed(e,a);await listed(e,b);progress(e,a);progress(e,b);
   if(cause==='setting'){
    // A server setting scoped to one file restarts only that file's session.
    e.changeConfig('solidityLean.workers',a.uri);await tick();
    assert.equal(e.calls.restarts,1);
    assert.deepEqual(names(e.runs[0]),['started','skipped','end']);assert.deepEqual(names(e.runs[1]),['started'],'the other file keeps its run');
    assert.equal(fileItem(e,a),undefined);assert.ok(fileItem(e,b));
   }else{
    await e.commands.get('solidityLean.restartServer')();
    assert.equal(e.calls.restarts,1);
    for(const run of e.runs)assert.deepEqual(names(run),['started','skipped','end']);
    assert.equal(e.controller.items.size,0);
   }
   assert.equal(e.calls.opens.at(-1)===a||e.calls.opens.at(-1)===b,true,'documents are reopened in the new session');
   // The new session's own result is a new run; the retired run stays ended once.
   e.service.emit('report',packet(a));
   assert.deepEqual(names(e.runs.at(-1)),['passed','end']);assert.deepEqual(names(e.runs[0]),['started','skipped','end']);
   // A display-only setting is not a restart.
   const restarts=e.calls.restarts;e.changeConfig('solidityLean.displayVerificationAsTests');await tick();assert.equal(e.calls.restarts,restarts);
   wellFormed(e);
  }finally{await e.api.dispose();}
 }
});

test('scenario:testing-automatic-crash',async()=>{
 const e=setup();try{
  const [a,b]=e.documents;await listed(e,a);await listed(e,b);progress(e,a,'queued');progress(e,a);progress(e,b);
  // The session serving one file dies.
  e.service.emit('serverError',Object.assign(Error('language server exited'),{uris:[a.uri.toString()]}));
  assert.deepEqual(names(e.runs[0]),['enqueued','started','skipped','end']);assert.deepEqual(names(e.runs[1]),['started']);
  assert.equal(fileItem(e,a),undefined);assert.ok(fileItem(e,b));
  assert.match(e.notices.at(-1),/language server exited/);
  // A crash without a file list retires every file.
  e.service.emit('serverError',Error('all sessions lost'));
  assert.deepEqual(names(e.runs[1]),['started','skipped','end']);assert.equal(e.controller.items.size,0);
  assert.ok(allEnded(e));assert.equal(e.runs.flatMap(run=>of(run,'passed')).length,0);
  // Cancellation-coded errors are not crashes.
  await e.api.verify(b,{listing:true});progress(e,b);const count=e.runs.length;
  for(const code of [-32800,-32801,'CANCELLED'])e.service.emit('serverError',Object.assign(Error('cancelled'),{code}));
  assert.deepEqual(names(e.runs[count-1]),['started']);
  // After recovery the file reports normally.
  e.service.emit('report',packet(b));assert.deepEqual(names(e.runs[count-1]),['started','passed','end']);wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-visibility-stop',async()=>{
 const e=setup();try{
  await listed(e);progress(e,e.doc,'queued');progress(e,e.doc);
  display(e,false);
  assert.deepEqual(names(e.runs[0]),['enqueued','started','skipped','end']);assert.equal(e.controller.items.size,0);
  // Hidden: progress and reports are not projected, and hiding does not stop or restart verification.
  progress(e,e.doc);e.service.emit('report',packet(e.doc));progress(e,e.doc,'queued');
  assert.equal(e.runs.length,1);assert.equal(e.controller.items.size,0);assert.equal(e.calls.restarts,0);assert.equal(e.calls.cancels,1,'only the listing request itself cancelled earlier work');
  // Shown again: the accepted result is visible in the tree, but is not replayed as a run.
  display(e,true);await tick();
  assert.equal(leaves(fileItem(e))[0].description,'proved');
  assert.equal(e.runs.length,1,'showing alone reports nothing');
  assert.equal(e.proofs(),1,'toggling visibility never verifies');
  // A new attempt after showing is projected.
  const failing=packet(e.doc,[{...row(e.doc),status:'pending'}]);
  progress(e,e.doc,'queued');e.service.emit('report',failing);
  assert.deepEqual(names(e.runs[1]),['enqueued','failed','end']);
  // An outcome that already had its run is not replayed by hiding and showing.
  display(e,false);display(e,true);await tick();e.service.emit('report',structuredClone(failing));
  assert.equal(e.runs.length,2);assert.equal(leaves(fileItem(e))[0].description,'pending');
  // Cancel, hide, show: the stop still holds until a new attempt is queued.
  progress(e,e.doc,'queued');e.runs[2].cancel();display(e,false);display(e,true);await tick();
  e.service.emit('report',packet(e.doc));assert.equal(e.runs.length,3);wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-disposal-end-once',async()=>{
 // Full disposal.
 let e=setup();try{
  const [a,b]=e.documents;await listed(e,a);await listed(e,b);progress(e,a,'queued');progress(e,b);const late=[packet(a),packet(b)];
  await e.api.dispose();
  assert.deepEqual(names(e.runs[0]),['enqueued','skipped','end']);assert.deepEqual(names(e.runs[1]),['started','skipped','end']);
  assert.equal(e.controller.items.size,0);
  for(const p of late)e.service.emit('report',p);progress(e,a);await e.api.dispose();for(const run of e.runs)run.cancel();
  assert.equal(e.runs.length,2);assert.ok(e.runs.every(run=>of(run,'end').length===1));wellFormed(e);
 }finally{await e.api.dispose();}
 // The editor disposes the context subscriptions without calling deactivate.
 e=setup();try{
  await listed(e);progress(e,e.doc);const late=packet(e.doc);
  for(const disposable of e.context.subscriptions)disposable.dispose();
  assert.deepEqual(names(e.runs[0]),['started','skipped','end']);
  for(const name of ['report','status','invalidated','serverError'])assert.equal(e.service.listenerCount(name),0,name);
  e.service.emit('report',late);assert.equal(e.runs.length,1);
  await e.api.dispose();assert.deepEqual(names(e.runs[0]),['started','skipped','end']);
 }finally{await e.api.dispose();}
 // The projection itself: every entry point is inert after dispose.
 const m=mock(),cancelled=[],item={id:m.doc.uri.toString()+'#C:f()',label:'C.f()',range:row(m.doc).range};
 const automatic=require('../../../src/automatic-testing.cjs').install({vscode:m.vscode,controller:m.controller,itemsFor:()=>[item],cancel:uri=>cancelled.push(uri),current:()=>true});
 automatic.status(m.doc,{state:'running',progressScope:'functions',functions:[{name:'C.f()',range:item.range,status:'running'}]});
 automatic.dispose();automatic.dispose();
 assert.deepEqual(names(m.runs[0]),['started','skipped','end']);
 automatic.report(m.doc,[row(m.doc)]);automatic.status(m.doc,{state:'queued',progressScope:'functions',functions:[{name:'C.f()',range:item.range,status:'queued'}]});
 automatic.begin(m.doc);automatic.visible(m.doc,true);automatic.stop();automatic.clear(m.doc.uri.toString());automatic.claim([m.doc.uri])();
 m.runs[0].cancel();
 assert.equal(m.runs.length,1);assert.deepEqual(cancelled,[]);
});

test('scenario:testing-automatic-compiler-recovery',async()=>{
 const e=setup();try{
  await listed(e);progress(e,e.doc,'queued');progress(e,e.doc);
  // The compiler rejects the source while a function is shown as running.
  progress(e,e.doc,'running',{state:'error',phase:'compilation',message:'ParserError: expected ;'});
  assert.deepEqual(names(e.runs[0]),['enqueued','started','errored','end']);
  assert.equal(of(e.runs[0],'errored')[0][2].message,'ParserError: expected ;');
  // A stale success from before the failure is not a pass.
  e.service.emit('report',packet(e.doc));assert.equal(e.runs.length,1);
  // Without a message the error still says what happened.
  progress(e,e.doc,'queued');progress(e,e.doc,'queued',{state:'error'});
  assert.deepEqual(names(e.runs[1]),['enqueued','errored','end']);assert.equal(of(e.runs[1],'errored')[0][2].message,'Document operation failed');
  // The user fixes the source: new text, new attempt, normal outcome.
  edit(e,e.doc,' // fixed');await e.api.verify(e.doc,{listing:true});
  progress(e,e.doc,'queued');progress(e,e.doc);e.service.emit('report',packet(e.doc));
  assert.deepEqual(names(e.runs[2]),['enqueued','started','passed','end']);
  // Same text, service retries after an error: a queued attempt lifts the block.
  progress(e,e.doc,'queued',{state:'error',message:'transient'});e.service.emit('report',packet(e.doc,[{...row(e.doc),elapsedMs:9}]));assert.equal(e.runs.length,3);
  progress(e,e.doc,'queued');e.service.emit('report',packet(e.doc,[{...row(e.doc),elapsedMs:9}]));
  assert.deepEqual(names(e.runs[3]),['enqueued','passed','end']);wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-report-errors',async()=>{
 const e=setup();try{
  const errors=[{source:e.doc.uri.fsPath,reason:'solc: stack too deep'},{source:e.doc.uri.fsPath,reason:'translation refused'}];
  e.service.emit('report',packet(e.doc,[fn(e.doc,'f'),fn(e.doc,'g',{status:'skip',range:range(2,3)}),fn(e.doc,'h',{status:'ready',range:range(4,5)})],errors));
  // No row of a report with errors passes or is silently skipped; a listed row stays without outcome.
  assert.deepEqual(e.runs[0].calls.map(call=>[call[0],call[1]?.label]),[['errored','C.f()'],['errored','C.g()'],['end',undefined]]);
  for(const call of of(e.runs[0],'errored'))assert.equal(call[2].message,'solc: stack too deep\ntranslation refused');
  // The same rows without errors are a different outcome and are reported.
  e.service.emit('report',packet(e.doc,[fn(e.doc,'f'),fn(e.doc,'g',{status:'skip',range:range(2,3)}),fn(e.doc,'h',{status:'ready',range:range(4,5)})]));
  assert.deepEqual(names(e.runs[1]),['passed','skipped','end']);
  // And the errors returning is reported again, not swallowed as a duplicate of the first run.
  e.service.emit('report',packet(e.doc,[fn(e.doc,'f')],errors.slice(0,1)));
  assert.deepEqual(names(e.runs[2]),['errored','end']);assert.equal(of(e.runs[2],'errored')[0][2].message,'solc: stack too deep');wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-malformed-status',async()=>{
 const e=setup();try{
  await listed(e);const r=row(e.doc).range,good={name:'C.f()',range:r,status:'running'};
  const malformed=[null,undefined,{},'running',[null],[undefined],[{}],[{...good,range:{}}],[{...good,range:{start:{line:-1,character:0},end:{line:0,character:1}}}],[{...good,range:{start:{line:0,character:5},end:{line:0,character:1}}}],[{...good,status:7}],[{...good,status:undefined}],[{...good,name:7}],[good,null],[good,{...good,range:null}]];
  for(const functions of malformed)assert.doesNotThrow(()=>progress(e,e.doc,'running',{functions}));
  assert.equal(e.runs.length,0,'a notification with any malformed row changes nothing');
  // Well-formed rows that match no item, or carry an unknown status, change nothing either.
  progress(e,e.doc,'running',{functions:[{...good,name:'C.nope()'},{...good,status:'exploded'},{range:r,status:'running'}]});
  assert.equal(e.runs.length,0);
  // Mid-run: malformed notifications neither end the run nor add outcomes.
  progress(e,e.doc);for(const functions of malformed)progress(e,e.doc,'running',{functions});
  for(const functions of malformed)progress(e,e.doc,'running',{state:'complete',functions});
  assert.deepEqual(names(e.runs[0]),['started']);
  e.service.emit('report',packet(e.doc));assert.deepEqual(names(e.runs[0]),['started','passed','end']);
  // A terminal status for an item that was never pending cannot open a run.
  for(const terminal of ['stale','cancelled','skip','skipped','internal'])progress(e,e.doc,terminal);
  assert.equal(e.runs.length,1);wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-duration',async()=>{
 const e=setup();try{
  await listed(e);
  // A reported time wins over the observed one.
  progress(e,e.doc);e.service.emit('report',packet(e.doc,[{...row(e.doc),elapsedMs:123}]));
  assert.equal(of(e.runs[0],'passed')[0][2],123);
  // No reported time: the span since the explicit per-function "running" notification.
  progress(e,e.doc,'queued');const before=performance.now();progress(e,e.doc);await new Promise(resolve=>setTimeout(resolve,5));
  e.service.emit('report',packet(e.doc));
  const observed=of(e.runs[1],'passed')[0][2],bound=performance.now()-before;assert.equal(typeof observed,'number');assert.ok(observed>=4&&observed<=bound,observed+' is a span within '+bound);
  // Neither: no duration at all, rather than queue time or zero.
  progress(e,e.doc,'queued');e.service.emit('report',packet(e.doc,[{...row(e.doc),status:'pending'}]));
  assert.deepEqual(names(e.runs[2]),['enqueued','failed','end']);assert.equal(of(e.runs[2],'failed')[0][3],undefined);
  // Zero is a genuine reported time.
  e.service.emit('report',packet(e.doc,[{...row(e.doc),elapsedMs:0}]));assert.equal(of(e.runs[3],'passed')[0][2],0);
  // Values that are not a time are never handed to the Testing API.
  for(const [index,bad]of [-5,Number.NaN,Number.POSITIVE_INFINITY,'12',null,{},true].entries()){
   e.service.emit('report',{...packet(e.doc,[{...row(e.doc),status:'error',reason:'r'+index}]),report:{results:[{...row(e.doc),status:'error',reason:'r'+index,elapsedMs:bad}],errors:[]}});
   assert.equal(e.runs.length,5+index,'each distinct outcome opens its own run');
   const call=of(e.runs.at(-1),'errored')[0];assert.equal(call[3],undefined,'not a duration: '+String(bad));
  }
  // An invalid reported time falls back to the observed running span.
  progress(e,e.doc,'queued');const start=performance.now();progress(e,e.doc);
  e.service.emit('report',{...packet(e.doc),report:{results:[{...row(e.doc),elapsedMs:-1}],errors:[]}});
  const fallback=of(e.runs.at(-1),'passed')[0][2];assert.equal(typeof fallback,'number');assert.ok(fallback>=0&&fallback<=performance.now()-start);
  wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-automatic-pinned-source-comparison',async t=>{
 // Local half: the status sequence the pinned comparison feeds to the upstream view
 // (vscode/parity/testing-reference.cjs): queued, duplicate, running, terminal, duplicate, stale, empty.
 const e=setup(async(args,e)=>({results:[fn(e.doc,'f',{status:'ready'}),fn(e.doc,'g',{status:'ready',range:range(1,2)})],errors:[]}));
 const local=[];
 try{
  await listed(e);const F={name:'C.f()',range:range(0,1)},G={name:'C.g()',range:range(1,2)};
  const observe=phase=>local.push({phase,runs:e.runs.map(run=>run.calls.map(call=>call[0]+(call[1]?':'+call[1].label:'')))});
  status(e,e.doc,[{...F,status:'queued'},{...G,status:'queued'}],{state:'queued'});observe('queued');
  status(e,e.doc,[{...F,status:'queued'},{...G,status:'queued'}],{state:'queued'});observe('duplicate-queued');
  status(e,e.doc,[{...F,status:'running'},{...G,status:'queued'}]);observe('running');
  const terminal=packet(e.doc,[fn(e.doc,'f'),fn(e.doc,'g',{status:'pending',range:range(1,2)})]);
  e.service.emit('report',terminal);observe('terminal');
  e.service.emit('report',structuredClone(terminal));observe('duplicate-terminal');
  status(e,e.doc,[{...F,status:'stale'},{...G,status:'stale'}]);observe('stale');
  e.service.emit('report',packet(e.doc,[]));observe('empty');
  const queued=['enqueued:C.f()','enqueued:C.g()'],done=[...queued,'started:C.f()','passed:C.f()','failed:C.g()','end'];
  assert.deepEqual(local,[{phase:'queued',runs:[queued]},{phase:'duplicate-queued',runs:[queued]},{phase:'running',runs:[[...queued,'started:C.f()']]},
   {phase:'terminal',runs:[done]},{phase:'duplicate-terminal',runs:[done]},{phase:'stale',runs:[done]},{phase:'empty',runs:[done]}]);
  wellFormed(e);
 }finally{await e.api.dispose();}
 // Pinned half: only where the upstream checkout is provisioned (.cache/dafny-extension, outside git).
 await t.test('pinned upstream verificationSymbolStatusView.ts agrees on the outcome kinds',{skip:pinnedAvailable()?false:'pinned Dafny extension checkout is not provisioned here; correspondence is not observed'},()=>{
  const comparison=require('../../../parity/testing-reference.cjs').compare();
  assert.match(comparison.sources['src/ui/verificationSymbolStatusView.ts'],/^[0-9a-f]{64}$/);
  const methods=phase=>new Set(comparison.observations.find(o=>o.phase===phase).runs.flat().map(call=>call.method));
  assert.ok(methods('queued').has('enqueued'));assert.ok(methods('running').has('started'));
  assert.ok(methods('terminal').has('passed'));assert.ok(methods('terminal').has('failed'));
  // Both sides report one pass and one failure for the terminal phase.
  const pinnedTerminal=comparison.observations.find(o=>o.phase==='duplicate-terminal').runs.flat().filter(call=>['passed','failed'].includes(call.method)).map(call=>call.method).sort();
  assert.deepEqual([...new Set(pinnedTerminal)],['failed','passed']);
 });
});
