// Rows of behavior:testing-exclusions-and-state-transitions, one test per inventory row.
// Manual Verify-profile runs against an injected Testing API and verifier: these check local
// selection, exclusion, cancellation and identity rules, not rendered UI or proof results.
'use strict';
const {test}=require('node:test');
const {assert,tick,names,of,children,leaves,fileItem,idle,wellFormed,manual,gated}=require('./support.cjs');
const two={'/tmp/contract.sol':{C:['f','g'],D:['h']}};
const groups=e=>children(fileItem(e));

test('behavior:testing-exclusions-and-state-transitions',async()=>{
 const e=manual(two);try{
  await e.discover();assert.equal(e.runs.length,0,'discovery reports no outcome');
  const [c,d]=groups(e),[f,g]=leaves(c),[h]=leaves(d);
  e.backend=async(args,doc)=>({results:[e.rowFor(doc,args.contract,args.function.split('(')[0],args.function==='g()'?{status:'pending',reason:'g is wrong'}:args.function==='h()'?{status:'error',reason:'h broke'}:{elapsedMs:7})],errors:[]});
  await e.controller.run({include:[fileItem(e)],exclude:[]},idle);
  const run=e.runs[0];
  // Every selected leaf is queued before any starts, then each goes started -> one terminal state.
  assert.deepEqual(names(run),['enqueued','enqueued','enqueued','started','passed','started','failed','started','errored','end']);
  assert.deepEqual(run.calls.slice(0,3).map(call=>call[1]),[f,g,h]);
  assert.deepEqual(of(run,'passed')[0].slice(1),[f,7]);
  assert.equal(of(run,'failed')[0][1],g);assert.match(of(run,'failed')[0][2].message,/g is wrong/);
  assert.equal(of(run,'errored')[0][1],h);assert.match(of(run,'errored')[0][2].message,/h broke/);
  // An excluded leaf is neither queued nor sent to the verifier; its siblings still run.
  e.calls=[];e.backend=async(args,doc)=>({results:[e.rowFor(doc,args.contract,args.function.split('(')[0])],errors:[]});
  await e.controller.run({include:[fileItem(e)],exclude:[g]},idle);
  assert.deepEqual(e.ran(),['contract.sol:C.f()','contract.sol:D.h()']);
  assert.deepEqual(e.runs[1].calls.map(call=>call[1]?.id),[f.id,h.id,f.id,f.id,h.id,h.id,undefined]);
  // No include list means every current root.
  e.calls=[];await e.controller.run({},idle);assert.equal(e.calls.length,3);
  wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-overlapping-includes',async()=>{
 const e=manual(two);try{
  await e.discover();const [c,d]=groups(e),[f,g]=leaves(c),[h]=leaves(d);
  // The same leaf reached through the file, its contract parent and directly, several times.
  await e.controller.run({include:[f,c,fileItem(e),f,d,h,c,g]},idle);
  assert.deepEqual(e.ran(),['contract.sol:C.f()','contract.sol:C.g()','contract.sol:D.h()']);
  assert.deepEqual(names(e.runs[0]),['enqueued','enqueued','enqueued','started','passed','started','passed','started','passed','end']);
  assert.deepEqual(of(e.runs[0],'enqueued').map(call=>call[1]),[f,g,h],'first inclusion fixes the order');
  // A parent listed after its child still does not run the child twice.
  e.calls=[];await e.controller.run({include:[h,d]},idle);assert.deepEqual(e.ran(),['contract.sol:D.h()']);
  wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-parent-exclusions',async()=>{
 const e=manual(two);try{
  await e.discover();const [c,d]=groups(e),[f,g]=leaves(c),[h]=leaves(d);
  // Excluding a contract parent blocks its leaves, also when they are included directly.
  await e.controller.run({include:[fileItem(e),f,g],exclude:[c]},idle);
  assert.deepEqual(e.ran(),['contract.sol:D.h()']);assert.deepEqual(of(e.runs[0],'enqueued').map(call=>call[1]),[h]);
  // Excluding the file blocks everything below it.
  e.calls=[];await e.controller.run({include:[f,c,d,h],exclude:[fileItem(e)]},idle);
  assert.equal(e.calls.length,0);assert.deepEqual(names(e.runs[1]),['end']);
  // Excluding a parent and one leaf of the other parent leaves nothing of either.
  e.calls=[];await e.controller.run({exclude:[c,h]},idle);assert.equal(e.calls.length,0);assert.deepEqual(names(e.runs[2]),['end']);
  // An exclusion of one parent never hides a sibling parent's leaves.
  e.calls=[];await e.controller.run({include:[c,d],exclude:[d]},idle);assert.deepEqual(e.ran(),['contract.sol:C.f()','contract.sol:C.g()']);
  wellFormed(e);
 }finally{await e.api.dispose();}
});

// The three cancellation sources share one rule: abort the running verifier call, skip what
// is queued, never report a late verifier success, end once.
function cancellationRow(id,cancel){
 test(id,async()=>{
  const e=manual(two),profile=new e.vscode.CancellationTokenSource();try{
   await e.discover();const jobs=gated(e),[c,d]=groups(e),[f,g]=leaves(c),[h]=leaves(d);
   const pending=e.controller.run({include:[fileItem(e)]},profile.token);await tick();
   assert.equal(jobs.length,1);assert.deepEqual(names(e.runs[0]),['enqueued','enqueued','enqueued','started']);
   cancel(e,profile);
   assert.equal(jobs[0].signal.aborted,true,'the running verifier call is aborted');
   // The backend ignores the abort and answers "proved" afterwards.
   jobs[0].finish();await pending;
   assert.equal(jobs.length,1,'no queued sibling reaches the verifier');
   assert.deepEqual(names(e.runs[0]),['enqueued','enqueued','enqueued','started','skipped','skipped','skipped','end']);
   assert.deepEqual(of(e.runs[0],'skipped').map(call=>call[1]),[f,g,h]);
   assert.equal(of(e.runs[0],'passed').length,0);
   // Cancelling again, by any route, after the run ended changes nothing.
   cancel(e,profile);e.runs[0].cancel();assert.deepEqual(names(e.runs[0]).at(-1),'end');wellFormed(e);
   // A later run is a new attempt and is not poisoned by the old cancellation.
   e.backend=async(args,doc)=>({results:[e.rowFor(doc,args.contract,args.function.split('(')[0])],errors:[]});
   await e.controller.run({include:[f]},idle);assert.deepEqual(names(e.runs[1]),['enqueued','started','passed','end']);
  }finally{profile.dispose();await e.api.dispose();}
 });
}
cancellationRow('scenario:testing-native-run-cancellation',e=>e.runs[0].cancel());
cancellationRow('scenario:testing-profile-cancellation',(e,profile)=>profile.cancel());
cancellationRow('scenario:testing-command-cancellation',e=>e.commands.get('solidityLean.cancel')());

test('scenario:testing-profile-cancellation: a token cancelled before the handler runs starts nothing',async()=>{
 const e=manual(two),profile=new e.vscode.CancellationTokenSource();try{
  await e.discover();profile.cancel();await e.controller.run({include:[fileItem(e)]},profile.token);
  assert.equal(e.calls.length,0);assert.deepEqual(names(e.runs[0]),['enqueued','enqueued','enqueued','skipped','skipped','skipped','end']);
 }finally{profile.dispose();await e.api.dispose();}
});

test('scenario:testing-command-cancellation: the command cancels every concurrent run',async()=>{
 const e=manual({'/tmp/contract.sol':{C:['f']},'/tmp/other.sol':{C:['f']}});try{
  await e.discover();const jobs=gated(e),[a,b]=e.documents.map(doc=>fileItem(e,doc));
  const first=e.controller.run({include:[a]},idle),second=e.controller.run({include:[b]},idle);await tick();
  assert.equal(jobs.length,2);e.commands.get('solidityLean.cancel')();
  assert.deepEqual(jobs.map(job=>job.signal.aborted),[true,true]);jobs.forEach(job=>job.finish());await Promise.all([first,second]);
  for(const run of e.runs)assert.deepEqual(names(run),['enqueued','started','skipped','end']);
 }finally{await e.api.dispose();}
});

test('scenario:testing-disposal',async()=>{
 const e=manual(two);try{
  await e.discover();const jobs=gated(e),root=fileItem(e),all=leaves(root);
  const pending=e.controller.run({include:[root]},idle);await tick();
  const disposing=e.api.dispose();
  assert.equal(jobs[0].signal.aborted,true);
  assert.equal(e.controller.items.size,0,'the tree is removed synchronously with disposal');
  jobs[0].finish();await pending;await disposing;
  assert.deepEqual(names(e.runs[0]),['enqueued','enqueued','enqueued','started','skipped','skipped','skipped','end']);
  assert.equal(jobs.length,1);assert.equal(e.api.disposed,true);
  // Items kept by a caller are dead: running them after disposal reaches no verifier.
  await e.controller.run({include:[root,...all]},idle);
  assert.equal(jobs.length,1);assert.deepEqual(names(e.runs[1]),['end']);
  await assert.rejects(e.api.verify(e.doc),{code:'CANCELLED'});
  assert.equal(await e.api.dispose(),await disposing,'disposal is idempotent');
  wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-multi-file-identity',async()=>{
 // Two files with identical text, contract and function names.
 const e=manual({'/tmp/contract.sol':{C:['f']},'/tmp/other.sol':{C:['f']}});try{
  await e.discover();const [a,b]=e.documents,[fa]=leaves(fileItem(e,a)),[fb]=leaves(fileItem(e,b));
  assert.notEqual(fa.id,fb.id);assert.equal(fa.label,fb.label);
  // Excluding one file keeps the other, and the verifier is asked for the right source.
  await e.controller.run({exclude:[fileItem(e,a)]},idle);
  assert.deepEqual(e.ran(),['other.sol:C.f()']);assert.deepEqual(of(e.runs[0],'passed').map(call=>call[1]),[fb]);
  // An outcome for one file never lands on the other file's item.
  e.calls=[];await e.controller.run({include:[fa]},idle);
  assert.deepEqual(e.ran(),['contract.sol:C.f()']);assert.deepEqual(e.runs[1].calls.map(call=>call[1]).filter(Boolean),[fa,fa,fa]);
  // The editor hands back the wrong document with identical contents: refused, not verified.
  e.calls=[];e.vscode.workspace.openTextDocument=async()=>b;
  await e.controller.run({include:[fa]},idle);
  assert.equal(e.calls.length,0);assert.deepEqual(names(e.runs[2]),['enqueued','skipped','end']);
  // The verifier answers for the other file: an error, never a pass.
  e.vscode.workspace.openTextDocument=async uri=>e.docs.get(uri.toString());
  e.backend=async()=>({results:[e.rowFor(b,'C','f')],errors:[]});
  await e.controller.run({include:[fa]},idle);
  assert.deepEqual(names(e.runs[3]),['enqueued','started','errored','end']);assert.match(of(e.runs[3],'errored')[0][2].message,/different source file/);
  // Closing one file removes only its items.
  a.isClosed=true;e.events.close(a);
  assert.equal(fileItem(e,a),undefined);assert.equal(leaves(fileItem(e,b))[0],fb);
  wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-stale-selection',async()=>{
 const e=manual(two);try{
  await e.discover();const root=fileItem(e),[c,d]=groups(e),[f,g]=leaves(c),[h]=leaves(d);
  // The function behind a selected leaf disappears from the next accepted listing.
  e.backend=async(args,doc)=>args.listing?{results:[e.rowFor(doc,'C','f',{status:'ready'})],errors:[]}:{results:[e.rowFor(doc,args.contract,args.function.split('(')[0])],errors:[]};
  await e.api.verify(e.doc,{listing:true});e.calls=[];
  await e.controller.run({include:[g,h,d]},idle);
  assert.equal(e.calls.length,0,'removed leaves and their removed parent select nothing');assert.deepEqual(names(e.runs[0]),['end']);
  await e.controller.run({include:[g,f]},idle);assert.deepEqual(e.ran(),['contract.sol:C.f()']);
  // An edit retires the whole tree; every item object kept from before is dead.
  e.calls=[];e.doc.version++;e.doc.text+=' // newer';e.events.change({document:e.doc,contentChanges:[{}]});
  assert.equal(e.controller.items.size,0);
  await e.controller.run({include:[root,c,f]},idle);assert.equal(e.calls.length,0);assert.deepEqual(names(e.runs[2]),['end']);
  // The text changes without an event between selection and start: the stale source hash is refused.
  await e.api.verify(e.doc,{listing:true});e.calls=[];const fresh=leaves(fileItem(e))[0];
  e.doc.text+=' // unannounced';
  await e.controller.run({include:[fresh]},idle);
  assert.equal(e.calls.length,0);assert.deepEqual(names(e.runs[3]),['enqueued','skipped','end']);
  // The source changes while the verifier runs: the late "proved" is not reported.
  await e.api.verify(e.doc,{listing:true});e.calls=[];const jobs=gated(e),current=leaves(fileItem(e))[0];
  const pending=e.controller.run({include:[current]},idle);await tick();
  e.doc.version++;e.doc.text+=' // during';e.events.change({document:e.doc,contentChanges:[{}]});
  jobs[0].finish();await pending;
  assert.deepEqual(names(e.runs[4]),['enqueued','started','skipped','end']);
  wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-overlapping-runs',async()=>{
 const e=manual(two);try{
  await e.discover();const jobs=gated(e),[c]=groups(e),[f,g]=leaves(c);
  // Two runs of the same function overlap; the second supersedes the first verifier call.
  const first=e.controller.run({include:[f]},idle);await tick();
  const second=e.controller.run({include:[f]},idle);await tick();
  assert.equal(jobs.length,2);assert.equal(jobs[0].signal.aborted,true);assert.equal(jobs[1].signal.aborted,false);
  // The superseded call answers "proved" first: it must not become a pass in either run.
  jobs[0].finish();await first;
  assert.deepEqual(names(e.runs[0]),['enqueued','started','skipped','end']);assert.deepEqual(names(e.runs[1]),['enqueued','started']);
  jobs[1].finish({elapsedMs:3});await second;
  assert.deepEqual(names(e.runs[1]),['enqueued','started','passed','end']);
  // Cancelling an ended run does not disturb a later overlapping one.
  const third=e.controller.run({include:[g]},idle);await tick();e.runs[0].cancel();e.runs[1].cancel();
  assert.equal(jobs[2].signal.aborted,false);jobs[2].finish();await third;
  assert.deepEqual(names(e.runs[2]),['enqueued','started','passed','end']);
  // Overlapping runs of different functions in one file: the newer call owns the file,
  // the older one is skipped rather than reported from a superseded verifier call.
  const fourth=e.controller.run({include:[f]},idle);await tick();const fifth=e.controller.run({include:[g]},idle);await tick();
  jobs[4].finish();jobs[3].finish();await Promise.all([fourth,fifth]);
  assert.deepEqual(names(e.runs[3]),['enqueued','started','skipped','end']);assert.deepEqual(names(e.runs[4]),['enqueued','started','passed','end']);
  wellFormed(e);
 }finally{await e.api.dispose();}
});

test('scenario:testing-visibility-toggle',async()=>{
 const e=manual(two);try{
  await e.discover();const jobs=gated(e),root=fileItem(e),before=leaves(root).map(item=>item.id);
  const pending=e.controller.run({include:[root]},idle);await tick();
  // Hiding verification-as-tests removes the tree; the queued identities die with it.
  e.config.displayVerificationAsTests=false;e.changeConfig('solidityLean.displayVerificationAsTests');
  assert.equal(e.controller.items.size,0);
  jobs[0].finish();await pending;
  assert.equal(jobs.length,1,'queued siblings never reach the verifier');
  assert.equal(of(e.runs[0],'passed').length,0);assert.deepEqual(names(e.runs[0]),['enqueued','enqueued','enqueued','started','skipped','skipped','skipped','end']);
  // Old items stay dead while hidden.
  await e.controller.run({include:[root]},idle);assert.equal(jobs.length,1);assert.deepEqual(names(e.runs[1]),['end']);
  // Showing again restores the accepted listing without verifying and without any outcome.
  e.config.displayVerificationAsTests=true;e.changeConfig('solidityLean.displayVerificationAsTests');
  // (The call that was already running was accepted into the report, so its row is listed last.)
  assert.deepEqual(leaves(fileItem(e)).map(item=>item.id).sort(),before.sort());assert.equal(jobs.length,1);assert.equal(e.runs.length,2);
  // Restored items are new attempts and run normally.
  e.backend=async(args,doc)=>({results:[e.rowFor(doc,args.contract,args.function.split('(')[0])],errors:[]});e.calls=[];
  await e.controller.run({include:[leaves(fileItem(e))[0]]},idle);assert.deepEqual(names(e.runs[2]),['enqueued','started','passed','end']);
  wellFormed(e);
 }finally{await e.api.dispose();}
});
