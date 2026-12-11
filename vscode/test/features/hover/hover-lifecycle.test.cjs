// Hover request lifecycle (behavior:hover-before-verification-completes and the
// scenarios shared-analysis-cancellation, before-verification-completes,
// close-reopen, config-retirement, native-reopen-session,
// native-config-restart-isolation, native-cancel-late-delivery,
// native-owned-disposal).
// Tiers: a SolidityService on recorded pinned compiler output with gated
// analysis and verification (always), and the parity lifecycle run on
// production language servers with the pinned compiler where it is installed.
// No kernel proof runs and no hover widget is rendered.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const support=require('./support.cjs'),{root}=support;
const {hoverWorkload,assertHoverObservation}=require(path.join(root,'vscode/parity/workloads.cjs'));
const workload=hoverWorkload('local'),use=workload.cases.find(row=>row.id==='helper-use');
const deferred=()=>{let resolve;const promise=new Promise(r=>{resolve=r;});return {promise,resolve};};
const retired=error=>[-32800,-32801].includes(error.code);
const params=(doc,version=doc.version)=>({textDocument:{uri:doc.uri,version},position:use.position});
const within=(promise,ms,message)=>{let timer;return Promise.race([promise,new Promise((_,reject)=>{timer=setTimeout(()=>reject(new Error(message)),ms);})]).finally(()=>clearTimeout(timer));};
/** Analysis that records each start and waits for `gate` while one is set. */
function gated(){
  const analyze=support.analyzer(),state={count:0,gate:null,started:deferred()};
  state.analyze=async doc=>{state.count++;const gate=state.gate;state.started.resolve();if(gate)await gate.promise;return analyze(doc);};
  state.hold=()=>{state.gate=deferred();state.started=deferred();return state.gate;};
  return state;
}

test('hover answers with the declaration while verification is still running',async()=>{
  const gate=deferred(),started=deferred();let done=false;
  const s=support.service({verify:async()=>{started.resolve();await gate.promise;return {results:[],errors:[]};}});
  try{
    const doc=s.open('hover-cases'),proof=s.service.verify(doc.uri).then(value=>{done=true;return value;});await started.promise;
    const value=await within(s.service.language('textDocument/hover',params(doc)),2000,'hover waited for the verifier');
    assertHoverObservation(value,use.expected);assert.equal(done,false,'verification is still pending');assert.equal(doc.report,undefined,'no report was needed');
    gate.resolve();await proof;assertHoverObservation(await s.service.language('textDocument/hover',params(doc)),use.expected);
  }finally{gate.resolve();s.dispose();}
});
test('a cancelled hover leaves the shared analysis running for its sibling',async()=>{
  const analysis=gated(),gate=analysis.hold(),s=support.service({analyze:analysis.analyze}),abort=new AbortController();
  try{
    const doc=s.open('hover-cases'),first=s.service.language('textDocument/hover',params(doc),abort.signal),rejected=assert.rejects(first,error=>error.code===-32800);await analysis.started.promise;
    const sibling=s.service.language('textDocument/hover',params(doc));abort.abort();await rejected;
    assert.equal(doc.analysisAbort.signal.aborted,false,'one caller cannot cancel analysis another still needs');
    gate.resolve();assertHoverObservation(await sibling,use.expected);assert.equal(analysis.count,1,'both requests shared one analysis');
    await assert.rejects(s.service.language('textDocument/hover',params(doc),abort.signal),error=>error.code===-32800,'an already cancelled request never starts');
  }finally{gate.resolve();s.dispose();}
});
test('closing and reopening the same version cannot deliver the old pending hover',async()=>{
  const analysis=gated(),gate=analysis.hold(),s=support.service({analyze:analysis.analyze});
  try{
    const old=s.open('hover-cases'),pending=s.service.language('textDocument/hover',params(old)),rejected=assert.rejects(pending,retired);await analysis.started.promise;
    s.service.close(old.uri);const next=s.open('hover-cases');assert.equal(next.version,old.version);assert.notEqual(next,old);
    gate.resolve();await rejected;assert.equal(next.index,undefined,'the old analysis did not populate the new session');
    analysis.gate=null;assertHoverObservation(await s.service.language('textDocument/hover',params(next)),use.expected);assert.equal(analysis.count,2,'the reopened document was analysed again');
    s.service.close(next.uri);await assert.rejects(s.service.language('textDocument/hover',params(next)),error=>typeof error.code==='number','a closed document has no hover');
  }finally{gate.resolve();s.dispose();}
});
test('an edit retires the pending hover of the previous version',async()=>{
  const analysis=gated(),gate=analysis.hold(),s=support.service({analyze:analysis.analyze});
  try{
    const doc=s.open('hover-cases'),pending=s.service.language('textDocument/hover',params(doc,1)),rejected=assert.rejects(pending,retired);await analysis.started.promise;
    s.service.change({textDocument:{uri:doc.uri,version:2},contentChanges:[{text:workload.text}]});clearTimeout(doc.timer);gate.resolve();await rejected;
    await assert.rejects(s.service.language('textDocument/hover',params(doc,1)),error=>error.code===-32801,'the old version is refused');
    analysis.gate=null;assertHoverObservation(await s.service.language('textDocument/hover',params(doc,2)),use.expected);
  }finally{gate.resolve();s.dispose();}
});
test('a configuration reset retires pending hover, the report and the index, then answers afresh',async()=>{
  const analysis=gated(),s=support.service({analyze:analysis.analyze,verify:async task=>({results:[{source:task.source,sourceHash:support.hash(task.text),contract:'HoverCases',function:'helper',signature:'helper(uint256)',status:'proved',range:{start:{line:6,character:2},end:{line:6,character:60}},elapsedMs:3}],errors:[]})});
  try{
    const doc=s.open('hover-cases');await s.service.verify(doc.uri);assert.ok(doc.report&&doc.index);
    const gate=analysis.hold();doc.compiled=null;doc.index=null;
    const pending=s.service.language('textDocument/hover',params(doc)),rejected=assert.rejects(pending,retired);await analysis.started.promise;
    const retirement=s.service.reset({automaticVerification:'never',workers:1});gate.resolve();await rejected;await retirement;
    assert.equal(doc.report,null);assert.equal(doc.index,null);assert.equal(doc.lookup,null,'no historical answer survives a configuration change');
    analysis.gate=null;const before=analysis.count;assertHoverObservation(await s.service.language('textDocument/hover',params(doc)),use.expected);assert.equal(analysis.count,before+1);
  }finally{analysis.gate?.resolve();s.dispose();}
});
test('a backend generation change retires the hover that started before it',async()=>{
  let generation='generation-1';const analysis=gated(),gate=analysis.hold(),s=support.service({analyze:analysis.analyze,fingerprint:()=>generation});
  try{
    const doc=s.open('hover-cases'),pending=s.service.language('textDocument/hover',params(doc)),rejected=assert.rejects(pending,retired);await analysis.started.promise;
    generation='generation-2';analysis.gate=null;
    const next=s.service.language('textDocument/hover',params(doc));gate.resolve();await rejected;
    assertHoverObservation(await next,use.expected);assert.equal(s.service.generation,'generation-2');assert.equal(analysis.count,2);
  }finally{gate.resolve();s.dispose();}
});
test('disposing the service retires a pending hover and refuses later ones',async()=>{
  const analysis=gated(),gate=analysis.hold(),s=support.service({analyze:analysis.analyze});let disposed=false;
  try{
    const doc=s.open('hover-cases'),pending=s.service.language('textDocument/hover',params(doc)),rejected=assert.rejects(pending,retired);await analysis.started.promise;
    s.service.dispose();disposed=true;gate.resolve();await rejected;
    await assert.rejects(s.service.language('textDocument/hover',params(doc)),error=>typeof error.code==='number');
  }finally{gate.resolve();if(!disposed)s.service.dispose();fs.rmSync(s.dir,{recursive:true,force:true});}
});

test('production language servers keep hover ownership across edit, reopen, reset, restart and cancel',{timeout:300000},async t=>{
  const available=await support.compiler();if(available.unavailable){t.skip(available.unavailable);return;}
  let memory;try{memory=Number(/^MemAvailable:\s+(\d+)/m.exec(fs.readFileSync('/proc/meminfo','utf8'))[1])*1024;}catch{}
  if(!(memory>=13*1024**3)){t.skip('the parity lifecycle run requires 12 GiB of available memory on Linux');return;}
  const parent=fs.mkdtempSync(path.join(os.tmpdir(),'hover-feature-lifecycle-')),output=path.join(parent,'run');
  try{
    assert.equal(await require(path.join(root,'vscode/parity/hover-lifecycle.cjs')).run(output),'passed-with-gaps');
    const report=JSON.parse(fs.readFileSync(path.join(output,'report.json'),'utf8')),events=report.observations.map(row=>row.phase+':'+row.event);
    assert.equal(report.status,'passed-with-gaps');assert.deepEqual(report.cleanupErrors,[]);
    for(const event of ['edit-late-delivery:edited-request-rejected','same-uri-version-text-reopen:reopened-request-rejected','scoped-restart-late-delivery:retired-request-rejected','cancel-after-frame:caller-cancelled','quiescence:stats'])assert.ok(events.includes(event),event);
    for(const row of report.observations.filter(row=>/-rejected$/.test(row.event)))assert.ok(row.result.error&&!row.result.value,'no hover was delivered for a retired request: '+row.event);
    const current=report.observations.filter(row=>row.event==='current-hover');
    assert.ok(current.length>=8,'a current hover followed every transition');for(const row of current){assert.equal(row.value.contents.kind,'markdown');assert.equal(row.value.contents.value,use.expected.text,'each was asserted against its own text by the run');}
    assert.equal(new Set(current.filter(row=>row.phase==='two-folder-current').map(row=>row.pid)).size,2,'two folders own two servers');
    const restart=current.filter(row=>row.phase==='scoped-restart-late-delivery');assert.equal(new Set(restart.map(row=>row.pid)).size,2,'the restarted folder has a new server and the other folder kept its own');
    for(const row of report.observations.filter(row=>row.event==='stats')){assert.equal(row.pending,0);assert.equal(row.stats.queued,0);assert.deepEqual(row.stats.workers,[]);}
    const traffic=fs.readFileSync(path.join(output,'traffic.jsonl'),'utf8').trim().split('\n').map(line=>JSON.parse(line));
    assert.ok(traffic.some(row=>row.direction==='client'&&row.message.method==='$/cancelRequest'),'the cancellation reached the wire');
  }finally{fs.rmSync(parent,{recursive:true,force:true});}
});
