// Rows: behavior:concurrent-interactions-and-large-projects (interaction part),
// scenario:rapid-edits, scenario:cancellation, scenario:concurrency-*.
// "injected": real SolidityService, compiler and verifier answers stubbed.
// "native": real language server process, real solc worker and the managed
// client; compiler-only (no Lean, no proofs, no editor renderer).
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {service,nativeSession,exited,alive,deferred,settle,tick,sleep,hash,source,compiled,provedRow}=require('./support.cjs');
const projects=require('../../../src/project.cjs');
const contract=name=>'contract '+name+' { function f() external pure returns(uint) { return 1; } }';

// ---------- scenario:rapid-edits ----------
test('rapid-edits (injected): fifty edits during one compile publish nothing for superseded text and verify only the final text',async()=>{
  const gate=deferred(),started=deferred();let first=true;
  const e=service({analyze:async doc=>{e.state.analyses++;const text=doc.text;if(first){first=false;started.resolve();await gate.promise;}return compiled(text);}}),doc=e.open('A');
  try{
    const old=settle(e.service.verify(doc.uri));await started.promise;
    for(let i=0;i<50;i++)e.edit(doc,2+i*3,source('A')+' // edit '+i);
    gate.resolve();assert.equal((await old).error.code,-32801,'the request for the first text is rejected, not answered with new results');
    const report=await e.service.verify(doc.uri);
    assert.equal(report.results[0].sourceHash,hash(doc.text));assert.equal(e.state.verifications,1,'one verification, for the final text');
    assert.deepEqual(e.of('solidityLean/report').map(r=>[r.version,r.sourceHash]),[[149,hash(doc.text)]]);
    const packets=e.of('textDocument/publishDiagnostics');
    assert.equal(packets.every((p,i)=>i===0||p.version>=packets[i-1].version),true,'diagnostic versions never go backwards');
    assert.equal(packets.at(-1).version,149);assert.equal(packets.at(-1).sourceHash,hash(doc.text));
  }finally{gate.resolve();await e.dispose();}
});
test('rapid-edits (injected): automatic verification on change runs once after the burst, not once per keystroke',async()=>{
  const e=service({},{automaticVerification:'change'}),doc=e.open('A');
  try{
    for(let i=0;i<20;i++){e.service.change({textDocument:{uri:doc.uri,version:2+i},contentChanges:[{text:source('A')+' // key '+i}]});await sleep(5);}
    await sleep(400);
    assert.equal(e.state.verifications,1);assert.deepEqual(e.of('solidityLean/report').map(r=>r.version),[21]);
  }finally{await e.dispose();}
});
test('rapid-edits (injected): a verification running when an edit arrives is aborted and its late answer is discarded',async()=>{
  const gate=deferred(),started=deferred();let signalSeen;
  const e=service({verify:async(task,signal)=>{e.state.verifications++;if(e.state.verifications===1){signalSeen=signal;started.resolve();await gate.promise;}return{results:[provedRow(task)],errors:[]};}}),doc=e.open('A');
  try{
    const old=settle(e.service.verify(doc.uri));await started.promise;
    e.edit(doc,2,source('A')+' // new');assert.equal(signalSeen.aborted,true,'the running verifier is told to stop at the edit');
    gate.resolve();assert.ok([-32800,-32801].includes((await old).error.code));
    assert.equal(e.of('solidityLean/report').length,0);
    assert.equal((await e.service.verify(doc.uri)).results[0].sourceHash,hash(doc.text));assert.equal(e.of('solidityLean/report').length,1);
  }finally{gate.resolve();await e.dispose();}
});

// ---------- scenario:cancellation ----------
test('cancellation (injected): cancelling a running verification stops it, reports cancelled and leaves the document verifiable',async()=>{
  const gate=deferred(),started=deferred();let signalSeen;
  const e=service({verify:async(task,signal)=>{e.state.verifications++;if(e.state.verifications===1){signalSeen=signal;started.resolve();await gate.promise;}return{results:[provedRow(task)],errors:[]};}}),doc=e.open('A');
  try{
    const pending=settle(e.service.verify(doc.uri));await started.promise;
    e.service.cancel(doc);assert.equal(signalSeen.aborted,true);gate.resolve();
    assert.ok([-32800,-32801].includes((await pending).error.code));
    assert.equal(e.of('solidityLean/report').length,0,'a cancelled run publishes no report');assert.equal(e.of('solidityLean/status').some(s=>s.state==='cancelled'&&s.functions.length===0),true);
    assert.equal(e.service.cache.size,0,'a cancelled run caches nothing');
    assert.equal((await e.service.verify(doc.uri)).results.length,1);assert.equal(e.of('solidityLean/status').at(-1).state,'complete');
  }finally{gate.resolve();await e.dispose();}
});
test('cancellation (injected): a request cancelled before it starts never reaches the compiler or the verifier',async()=>{
  const e=service(),doc=e.open('A'),abort=new AbortController();abort.abort();
  try{
    assert.equal((await settle(e.service.verify(doc.uri,{},abort.signal))).error.code,-32800);
    assert.equal(e.state.verifications,0);assert.equal(e.of('solidityLean/report').length,0);
  }finally{await e.dispose();}
});
test('cancellation (injected): cancelling one document leaves another document verification running to its result',async()=>{
  const gate=deferred(),both=deferred();let running=0;
  const e=service({verify:async task=>{if(++running===2)both.resolve();await gate.promise;return{results:[provedRow(task)],errors:[]};}}),a=e.open('A'),b=e.open('B');
  try{
    const first=settle(e.service.verify(a.uri)),second=settle(e.service.verify(b.uri));await both.promise;
    e.service.cancel(a);gate.resolve();
    assert.ok((await first).error);assert.equal((await second).value.results[0].contract,'B');
    assert.deepEqual(e.of('solidityLean/report').map(r=>r.uri),[b.uri]);
  }finally{gate.resolve();await e.dispose();}
});
test('cancellation (injected): closing a document cancels its work and withdraws its diagnostics',async()=>{
  const gate=deferred(),started=deferred(),e=service({verify:async task=>{started.resolve();await gate.promise;return{results:[{...provedRow(task),status:'pending'}],errors:[]};}}),doc=e.open('A');
  try{
    const pending=settle(e.service.verify(doc.uri));await started.promise;e.service.close(doc.uri);gate.resolve();
    assert.ok((await pending).error);assert.equal(e.of('solidityLean/report').length,0);assert.deepEqual(e.of('textDocument/publishDiagnostics').at(-1).diagnostics,[]);
  }finally{gate.resolve();await e.dispose();}
});

// ---------- scenario:concurrency-* (injected) ----------
test('concurrency-cached-analysis-preflight: a cached compile of old text cannot start verification of edited text',async()=>{
  const e=service(),doc=e.open('A');
  try{
    await e.service.analyze(doc);const pending=settle(e.service.verify(doc.uri,{version:1}));
    e.edit(doc,3,doc.text+' //new');
    assert.equal((await pending).error.code,-32801);assert.equal(e.state.verifications,0);assert.equal(e.of('solidityLean/report').length,0);
    assert.equal((await settle(e.service.verify(doc.uri,{version:1}))).error.code,-32801,'a request naming the old version stays rejected');
    assert.equal((await e.service.verify(doc.uri,{version:3})).results[0].sourceHash,hash(doc.text));
  }finally{await e.dispose();}
});
test('concurrency-dependency-preflight: a cached compile cannot start verification after an imported file changed on disk',async()=>{
  const e=service(),doc=e.open('A'),dependency=path.join(e.root,'Dep.sol');
  try{
    fs.writeFileSync(dependency,'contract Dep {}');doc.text='import "./Dep.sol"; '+doc.text;
    await e.service.analyze(doc);doc.compiled.project=projects.snapshot(doc.path,doc.text,{projectRoot:e.root},e.service.projectDocuments());
    const pending=settle(e.service.verify(doc.uri));fs.writeFileSync(dependency,'contract Dep { uint changed; }');
    assert.equal((await pending).error.code,-32801);assert.equal(e.state.verifications,0);
  }finally{await e.dispose();}
});
test('concurrency-shared-analysis-caller-cancel: a cancelled caller leaves at once; the shared compile continues for the others',async()=>{
  const gate=deferred(),started=deferred(),e=service({analyze:async doc=>{e.state.analyses++;const result=compiled(doc.text);started.resolve();await gate.promise;return result;}}),doc=e.open('A'),abort=new AbortController();
  try{
    const cancelled=settle(e.service.verify(doc.uri,{},abort.signal)),other=settle(e.service.verify(doc.uri));await started.promise;
    abort.abort();await tick();
    assert.equal((await cancelled).error.code,-32800);assert.equal(doc.analysisAbort.signal.aborted,false,'the compiler run is not aborted for the remaining caller');
    gate.resolve();assert.equal((await other).value.results.length,1);assert.equal(e.state.analyses,1,'one shared compile');
  }finally{gate.resolve();await e.dispose();}
});
test('concurrency-shared-verification-callers: joined callers share one run; it stops only when the last caller cancels',async()=>{
  const gate=deferred(),started=deferred();let signalSeen;
  const e=service({verify:async(task,signal)=>{e.state.verifications++;signalSeen=signal;started.resolve();await gate.promise;return{results:[provedRow(task)],errors:[]};}}),doc=e.open('A'),one=new AbortController(),two=new AbortController();
  try{
    const first=settle(e.service.verify(doc.uri,{},one.signal));await started.promise;
    const second=settle(e.service.verify(doc.uri,{},two.signal)),third=settle(e.service.verify(doc.uri));await tick();
    one.abort();assert.equal((await first).error.code,-32800);assert.equal(signalSeen.aborted,false,'the initiating caller leaving does not stop the joined callers');
    gate.resolve();assert.equal((await second).value,(await third).value);assert.equal(e.state.verifications,1);assert.equal(e.of('solidityLean/report').length,1);
  }finally{gate.resolve();await e.dispose();}
  const gate2=deferred(),started2=deferred();let signal2;
  const f=service({verify:async(task,signal)=>{signal2=signal;started2.resolve();await gate2.promise;return{results:[provedRow(task)],errors:[]};}}),doc2=f.open('A'),a=new AbortController(),b=new AbortController();
  try{
    const first=settle(f.service.verify(doc2.uri,{},a.signal));await started2.promise;const second=settle(f.service.verify(doc2.uri,{},b.signal));await tick();
    a.abort();await tick();assert.equal(signal2.aborted,false);b.abort();await tick();assert.equal(signal2.aborted,true,'no caller left: the run is stopped');
    gate2.resolve();assert.equal((await first).error.code,-32800);assert.equal((await second).error.code,-32800);assert.equal(f.of('solidityLean/report').length,0);
  }finally{gate2.resolve();await f.dispose();}
});
test('concurrency-workspace-multiroot-snapshot: a workspace answer never mixes a root read before an edit with roots read after it',async()=>{
  const gate=deferred(),started=deferred(),e=service({analyze:async doc=>{const result=compiled(doc.text);if(doc.text.includes('contract B')){started.resolve();await gate.promise;}return result;}}),a=e.open('A');e.open('B');
  try{
    const pending=settle(e.service.workspaceSymbols(''));await started.promise;
    e.edit(a,7,source('Renamed'));gate.resolve();assert.equal((await pending).error.code,-32801);
    const names=(await e.service.workspaceSymbols('')).map(s=>s.name);assert.equal(names.includes('Renamed'),true);assert.equal(names.includes('A'),false,'the retried answer is one consistent snapshot');
  }finally{gate.resolve();await e.dispose();}
});
test('concurrency-workspace-caller-cancel: a cancelled workspace query leaves at once without aborting the shared compile',async()=>{
  const gate=deferred(),started=deferred(),e=service({analyze:async doc=>{const result=compiled(doc.text);started.resolve();await gate.promise;return result;}}),doc=e.open('A'),abort=new AbortController();
  try{
    const pending=settle(e.service.workspaceSymbols('',abort.signal));await started.promise;abort.abort();await tick();
    assert.equal((await pending).error.code,-32800);assert.equal(doc.analysisAbort.signal.aborted,false);
    gate.resolve();assert.deepEqual((await e.service.workspaceSymbols('')).map(s=>s.name).sort(),['A','f']);
  }finally{gate.resolve();await e.dispose();}
});
test('concurrency-workspace-outer-reopen: a document reopened while the workspace query finishes invalidates that answer',async()=>{
  const e=service(),doc=e.open('A'),original=e.service.workspaceIndices.bind(e.service);
  try{
    e.service.workspaceIndices=async(...args)=>{const indices=await original(...args);queueMicrotask(()=>{e.service.close(doc.uri);clearTimeout(e.service.open({uri:doc.uri,text:doc.text,version:doc.version,synchronizationId:'new-session'}).timer);});return indices;};
    assert.equal((await settle(e.service.workspaceSymbols(''))).error.code,-32801);
    e.service.workspaceIndices=original;assert.equal((await e.service.workspaceSymbols('')).length,2,'the new synchronization answers normally');
  }finally{await e.dispose();}
});
test('concurrency-workspace-outer-dependency: an imported file changed while the workspace query finishes invalidates that answer',async()=>{
  const e=service(),doc=e.open('A'),original=e.service.workspaceIndices.bind(e.service),dependency=path.join(e.root,'Dep.sol');
  try{
    fs.writeFileSync(dependency,'contract Dep {}');doc.text='import "./Dep.sol"; '+doc.text;await e.service.analyze(doc);
    doc.compiled.project=projects.snapshot(doc.path,doc.text,{projectRoot:e.root},e.service.projectDocuments());
    e.service.workspaceIndices=async(...args)=>{const indices=await original(...args);queueMicrotask(()=>fs.writeFileSync(dependency,'contract Dep { uint changed; }'));return indices;};
    assert.equal((await settle(e.service.workspaceSymbols('A'))).error.code,-32801);
  }finally{await e.dispose();}
});
test('concurrency-diagnostic-session-provenance: every diagnostic, status and report names the synchronization and exact text it belongs to',async()=>{
  const e=service(),doc=e.open('A');
  try{
    await e.service.verify(doc.uri);e.edit(doc,4,source('A')+' //x');await e.service.verify(doc.uri);
    const texts=new Map([[1,hash(source('A'))],[4,hash(doc.text)]]);
    for(const method of ['textDocument/publishDiagnostics','solidityLean/status','solidityLean/report'])for(const packet of e.of(method)){
      assert.equal(packet.synchronizationId,'A-session',method);assert.equal(packet.sourceHash,texts.get(packet.version),method+' version '+packet.version);
    }
    e.service.close(doc.uri);const reopened=e.open('A',doc.text,'second-session');await e.service.verify(reopened.uri);
    const afterClose=e.events.slice(e.events.findLastIndex(event=>event.params.synchronizationId==='A-session')+1).filter(event=>event.params.uri===doc.uri);
    assert.ok(afterClose.length>0);assert.equal(afterClose.every(event=>event.params.synchronizationId==='second-session'),true,'nothing of the closed synchronization is published after the reopen');
  }finally{await e.dispose();}
});
test('concurrency-late-compiler-save-storm: a late failure of a superseded compile cannot replace the current error or the later recovery',async()=>{
  const gate=deferred(),started=deferred();let first=true;
  const e=service({analyze:async doc=>{const text=doc.text;if(first){first=false;started.resolve();await gate.promise;throw new Error('obsolete compiler error');}if(text.includes('BROKEN'))throw new Error('current compiler error');return compiled(text);}}),doc=e.open('A');
  try{
    const old=settle(e.service.analyze(doc));await started.promise;
    for(const version of [3,7,12]){e.edit(doc,version,source('A')+' //BROKEN '+version);e.service.save({textDocument:{uri:doc.uri},text:doc.text});}
    await assert.rejects(e.service.analyze(doc),/current compiler error/);gate.resolve();await old;await tick();
    const packets=e.of('textDocument/publishDiagnostics');
    assert.equal(packets.at(-1).version,12);assert.equal(packets.at(-1).diagnostics.some(d=>d.message.includes('current compiler error')),true);
    assert.equal(packets.some(p=>p.diagnostics.some(d=>d.message.includes('obsolete'))),false,'the obsolete failure is never published');
    e.edit(doc,20,source('A'));await e.service.analyze(doc);
    assert.deepEqual(e.of('textDocument/publishDiagnostics').at(-1).diagnostics,[]);assert.equal(e.of('solidityLean/status').at(-1).state,'ready');
    assert.throws(()=>e.service.save({textDocument:{uri:doc.uri},text:'not the current text'}),error=>error.code===-32801,'a save of text the server does not hold is refused');
  }finally{gate.resolve();await e.dispose();}
});
test('concurrency-upstream-skipped-resolution: an edit during resolution cancels it; only the new text is resolved and published',async()=>{
  const gate=deferred(),started=deferred();let first=true,firstSignal;
  const e=service({analyze:async(doc,signal)=>{e.state.analyses++;const text=doc.text;if(first){first=false;firstSignal=signal;started.resolve();await gate.promise;}return compiled(text);}}),doc=e.open('A');
  try{
    const old=settle(e.service.language('textDocument/documentSymbol',{textDocument:{uri:doc.uri}}));await started.promise;
    e.edit(doc,2,source('Second'));assert.equal(firstSignal.aborted,true,'the resolution of the old text is cancelled');
    const current=e.service.language('textDocument/documentSymbol',{textDocument:{uri:doc.uri}});gate.resolve();
    assert.equal((await old).error.code,-32801,'the old query is not answered with symbols of either text');
    assert.deepEqual((await current).map(s=>s.name),['Second']);
    assert.equal(e.of('solidityLean/status').filter(s=>s.state==='ready').every(s=>s.version===2),true,'the old text never becomes ready');
    assert.equal(doc.index.nodes.some(n=>n.name==='A'),false);
  }finally{gate.resolve();await e.dispose();}
});

// ---------- scenario:concurrency-native-* ----------
test('native concurrent interactions (real server, real compiler)',async t=>{
  const n=nativeSession(),docs=['A','B','C'].map(name=>n.document(name,contract(name)));let cold,serverPid,workerPids,children;
  const errorsOf=packet=>packet.diagnostics.filter(d=>d.severity===1);
  try{
    await t.test('concurrency-native-three-document-open: three documents opened at once each get their own compiler answer',async()=>{
      const start=performance.now(),results=await Promise.all(docs.map(doc=>n.symbols(doc)));cold=performance.now()-start;
      assert.deepEqual(results.map(r=>r.map(s=>s.name)),[['A'],['B'],['C']]);assert.deepEqual(results.map(r=>r[0].children.map(c=>c.name)),[['f'],['f'],['f']]);
      assert.equal(new Set(docs.map(doc=>n.client(doc))).size,1,'one language server serves the three documents');
      for(const doc of docs){
        const packets=n.packets(doc);assert.ok(packets.length>0);
        for(const packet of packets){assert.equal(packet.synchronizationId,n.synchronization(doc));assert.equal(packet.sourceHash,hash(doc.text));assert.equal(packet.version,1);assert.deepEqual(errorsOf(packet),[]);}
      }
      const stats=await n.stats(docs[0]);serverPid=stats.pid;workerPids=stats.analysisWorkers;
      assert.equal(stats.documents,3);assert.equal(stats.analysisWorkers.length,1,'the compiler front end ran on one worker');assert.deepEqual(stats.workers,[],'no proof worker for compiler-only queries');
    });
    await t.test('concurrency-native-final-current-error: after a save storm the last diagnostics are the current compiler error, then the fix',async()=>{
      const doc=docs[0],client=n.client(doc);
      for(let i=0;i<12;i++){await n.edit(doc,'// storm '+i+'\n'+doc.text,2);client.peer.notify('textDocument/didSave',{textDocument:{uri:doc.uri.href},text:doc.text});}
      await n.edit(doc,'contract A { function broken( }',3);
      assert.deepEqual(await client.peer.request('textDocument/documentSymbol',{textDocument:{uri:doc.uri.href,version:doc.version}}),[],'no invented symbols for text that does not compile');
      const last=n.packets(doc).at(-1);
      assert.equal(last.version,doc.version);assert.equal(last.version,28);assert.equal(last.sourceHash,hash(doc.text));assert.equal(last.synchronizationId,n.synchronization(doc));
      assert.ok(errorsOf(last).length>0,'the current compiler error is the final diagnostic');assert.equal(errorsOf(last).every(d=>d.source==='solc'),true);
      const versions=n.packets(doc).map(p=>p.version);assert.equal(versions.every((v,i)=>i===0||v>=versions[i-1]),true,'no diagnostics for an older version arrive after a newer one');
      await n.edit(doc,'contract A { function f() external {} }',7);
      assert.deepEqual((await n.symbols(doc)).map(s=>s.name),['A']);
      const fixed=n.packets(doc).at(-1);assert.equal(fixed.version,35);assert.equal(fixed.sourceHash,hash(doc.text));assert.deepEqual(errorsOf(fixed),[],'the fix withdraws the compiler error');
      assert.deepEqual((await n.stats(doc)).workers,[],'saving started no verification (automatic verification is off)');
    });
    await t.test('concurrency-native-cold-warm-boundaries: warm queries reuse the server and compiler worker and are answered from the current compile',async()=>{
      const doc=docs[0],warm=[];
      for(let i=0;i<5;i++){const start=performance.now();assert.deepEqual((await n.symbols(doc)).map(s=>s.name),['A']);warm.push(performance.now()-start);}
      const stats=await n.stats(doc);assert.equal(stats.pid,serverPid,'same server process');assert.equal(stats.analysisWorkers.length,1);assert.equal(stats.queued,0);
      assert.ok(Math.max(...warm)<cold,'every warm query ('+warm.map(Math.round)+' ms) is faster than the cold three-document open ('+Math.round(cold)+' ms)');
      const before=n.packets(doc).length;await n.symbols(doc);assert.equal(n.packets(doc).length,before,'a warm query does not recompile or republish');
      assert.ok(workerPids.length===1&&alive(stats.analysisWorkers[0]));
    });
    await t.test('concurrency-native-query-edit: a workspace query spanning an edit is refused or is one consistent snapshot',async()=>{
      const doc=docs[0],client=n.client(doc);
      const request=settle(client.peer.request('workspace/symbol',{query:''}));
      await n.edit(doc,'contract Renamed { function f() external {} }',2);
      const outcome=await request;
      if(outcome.error)assert.equal(outcome.error.code,-32801,'an answer overtaken by the edit is refused as changed content');
      else{const names=outcome.value.map(s=>s.name);assert.equal(names.includes('A')&&names.includes('Renamed'),false,'never both the old and the new name');}
      assert.deepEqual((await n.symbols(doc)).map(s=>s.name),['Renamed']);
      const names=(await client.peer.request('workspace/symbol',{query:''})).map(s=>s.name);
      assert.equal(names.includes('Renamed'),true);assert.equal(names.includes('A'),false);assert.equal(names.includes('B')&&names.includes('C'),true);
    });
    await t.test('concurrency-diagnostic-session-provenance (native): a same-text reopen gets a new synchronization and no packet of the old one',async()=>{
      const doc=docs[0],old=n.synchronization(doc),barrier=n.traffic.length;
      n.servers.close(doc.uri);assert.deepEqual((await n.symbols(doc)).map(s=>s.name),['Renamed']);
      const current=n.synchronization(doc);assert.notEqual(current,old);
      const late=n.traffic.slice(barrier).filter(row=>row.direction==='server'&&row.message.method==='textDocument/publishDiagnostics'&&row.message.params.uri===doc.uri.href).map(row=>row.message.params);
      assert.equal(late.filter(p=>errorsOf(p).length>0).length,0);assert.equal(late.filter(p=>p.synchronizationId===current).every(p=>p.sourceHash===hash(doc.text)),true);
      assert.equal(late.at(-1).synchronizationId,current,'the last diagnostics belong to the new synchronization');
    });
    await t.test('quiescence and disposal: no queued work, no pending request, every process exits',async()=>{
      const stats=await n.stats(docs[0]);assert.equal(stats.queued,0);assert.deepEqual(stats.workers,[]);assert.deepEqual(stats.retiringWorkers,[]);
      const client=n.client(docs[0]);assert.equal(client.peer.pending.size,0);
      children=await n.dispose();assert.equal(children.length,1);assert.equal(children.every(exited),true);
      await sleep(100);assert.equal(alive(stats.analysisWorkers[0]),false,'the compiler worker does not outlive its server');
    });
  }finally{if(!children)await n.dispose();}
});
