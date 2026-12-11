// Rows: behavior:concurrent-interactions-and-large-projects (large-project part),
// scenario:large-file-*.
// Native: real language server process, real solc worker, managed client, one
// 1000-function file. Compiler-only: no Lean, no proofs, no editor renderer.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict');
const {largeFileWorkload,assertLargeFileSymbols}=require('../../../parity/workloads.cjs');
const {nativeSession,exited,alive,settle,sleep,hash}=require('./support.cjs');
const errorsOf=packet=>packet.diagnostics.filter(d=>d.severity===1);

test('large file (real server, real compiler, 1000 declarations)',async t=>{
  const n=nativeSession(),original=largeFileWorkload(),doc=n.document('LargeFile',original);
  let opened,updated,session,openMs,changeMs,serverPid,workerPid,children,valid;const versions=new Map([[1,hash(original)]]);
  try{
    await t.test('large-file-native-1000-declarations: every declaration is a compiler symbol with its exact range',async()=>{
      // A small document first, so the server answers a cheap request while the large compile runs.
      const small=n.document('Small','contract Small {}');await n.symbols(small);
      let finished=false;const start=performance.now(),written=n.written('textDocument/documentSymbol'),pending=n.symbols(doc).then(value=>{finished=true;return value;});
      await written;const during=await n.stats(small),answeredWhileCompiling=!finished;
      opened=await pending;openMs=performance.now()-start;
      assertLargeFileSymbols(opened,original);assert.equal(opened[0].children.length,1000);assert.equal(original.split('\n').length,1005);
      assert.equal(answeredWhileCompiling,true,'the server answered another request before the large compile finished');assert.equal(during.documents,2);
      session=n.synchronization(doc);const stats=await n.stats(doc);serverPid=stats.pid;workerPid=stats.analysisWorkers[0];
      assert.equal(stats.analysisWorkers.length,1);assert.deepEqual(stats.workers,[]);
      const packet=n.packets(doc).at(-1);assert.equal(packet.version,1);assert.equal(packet.sourceHash,hash(original));assert.deepEqual(packet.diagnostics,[],'the workload compiles without errors or warnings');
      n.servers.close(small.uri);
    });
    let stale,completedBeforeEdits;
    await t.test('large-file-native-100-accepted-prepends: the server accepts one hundred edits and answers for the last one',async()=>{
      let settled=false;const written=n.written('textDocument/documentSymbol');
      stale=settle(n.symbols(doc)).then(outcome=>{settled=true;return outcome;});await written;completedBeforeEdits=settled;
      const start=performance.now();
      for(let i=0;i<100;i++){await n.edit(doc,'// added this comment\n'+doc.text);versions.set(doc.version,hash(doc.text));}
      updated=await n.symbols(doc);changeMs=performance.now()-start;
      assert.equal(doc.version,101);assert.equal(doc.text.split('// added this comment\n').length-1,100);assert.equal(doc.text.endsWith(original),true);
      const packets=n.packets(doc).filter(p=>p.synchronizationId===session);
      for(let version=2;version<=101;version++)assert.ok(packets.some(p=>p.version===version),'the server accepted edit '+version);
      for(const packet of packets){assert.equal(packet.sourceHash,versions.get(packet.version),'exact text of accepted version '+packet.version);assert.deepEqual(errorsOf(packet),[]);}
      assert.equal(packets.every((p,i)=>i===0||p.version>=packets[i-1].version),true,'diagnostic versions never go backwards');
      assert.equal(packets.at(-1).version,101);
    });
    await t.test('large-file-native-symbol-range-shift: every declaration moved down exactly one hundred lines',()=>{
      assertLargeFileSymbols(updated,doc.text);
      for(let i=0;i<1000;i++){
        const before=opened[0].children[i],after=updated[0].children[i];
        assert.equal(after.name,before.name);assert.equal(after.selectionRange.start.line,before.selectionRange.start.line+100);assert.equal(after.range.end.line,before.range.end.line+100);
        assert.equal(after.selectionRange.start.character,before.selectionRange.start.character);
      }
      assert.throws(()=>assertLargeFileSymbols(opened,doc.text),'the answer for the old text is not valid for the edited text');
    });
    await t.test('large-file-native-stale-query-ownership: a query overtaken by the edits never becomes an answer for the new text',async()=>{
      const outcome=await stale;
      if(outcome.value)assertLargeFileSymbols(outcome.value,original);
      if(!completedBeforeEdits)assert.equal(outcome.error?.code,-32801,'the overtaken query is refused as changed content');
      // The same guard at the wire: a request that names an old version is refused by the server itself.
      const direct=await settle(n.client(doc).peer.request('textDocument/documentSymbol',{textDocument:{uri:doc.uri.href,version:50}}));
      assert.equal(direct.error?.code,-32801);
    });
    await t.test('large-file-native-current-error-fix: the newest compiler error is current, then the fix and a rename are',async inner=>{
      valid=doc.text;await n.edit(doc,valid+'\n@');
      const retained=await n.symbols(doc),broken=n.packets(doc).at(-1);
      assert.equal(broken.version,102);assert.equal(broken.sourceHash,hash(doc.text));assert.equal(broken.synchronizationId,session);assert.ok(errorsOf(broken).length>0,'the newest compiler error is published for the newest text');
      await inner.test('large-file-invalid-attempt-retention: text that does not compile keeps the last compiled symbols, marked outdated',()=>{
        assertLargeFileSymbols(retained,valid,{historical:true});
        assert.throws(()=>assertLargeFileSymbols(retained,valid),'retained symbols are not presented as current compiler output');
        assert.equal(retained[0].children.length,1000);
      });
      await n.edit(doc,valid.replace('function f999()','function finalCurrent()'));
      const fixedSymbols=await n.symbols(doc);assertLargeFileSymbols(fixedSymbols,doc.text);assert.equal(fixedSymbols[0].children[999].name,'finalCurrent');
      const fixed=n.packets(doc).at(-1);assert.equal(fixed.version,103);assert.equal(fixed.sourceHash,hash(doc.text));assert.deepEqual(fixed.diagnostics,[]);
    });
    await t.test('large-file-evidence-mutant-rejection: altered answers of the real compiler are rejected by the same check',async()=>{
      const current=await n.symbols(doc),text=doc.text;assertLargeFileSymbols(current,text);
      const mutants={
        missing:s=>{s[0].children.splice(500,1);},duplicated:s=>{s[0].children[999]=s[0].children[0];},extra:s=>{s[0].children.push(structuredClone(s[0].children[0]));},
        renamed:s=>{s[0].children[7].name='g7';},reordered:s=>{[s[0].children[1],s[0].children[2]]=[s[0].children[2],s[0].children[1]];},
        shiftedRange:s=>{s[0].children[3].range.start.line--;},shiftedName:s=>{s[0].children[3].selectionRange.end.character++;},
        wrongKind:s=>{s[0].children[4].kind=5;},outdated:s=>{s[0].children[5].detail='Outdated: '+s[0].children[5].detail;},
        parentRange:s=>{s[0].range.end.line++;},secondContract:s=>{s.push(structuredClone(s[0]));},
      };
      for(const [name,mutate] of Object.entries(mutants)){const copy=structuredClone(current);mutate(copy);assert.throws(()=>assertLargeFileSymbols(copy,text),undefined,'mutant '+name+' must be rejected');}
      assert.throws(()=>assertLargeFileSymbols(current,'// added this comment\n'+text),'current symbols do not certify other text');
      assert.throws(()=>assertLargeFileSymbols(current,text,{historical:true}),'current symbols are not historical ones');
    });
    await t.test('large-file-native-cancel-quiescence: a cancelled query ends with the cancellation code and nothing arrives late',async()=>{
      const abort=new AbortController(),written=n.written('textDocument/documentSymbol');
      const cancelled=settle(n.symbols(doc,{signal:abort.signal}));await written;abort.abort();
      assert.equal((await cancelled).error?.code,-32800);
      const barrier=n.traffic.at(-1).sequence;await sleep(200);assertLargeFileSymbols(await n.symbols(doc),doc.text);
      const late=n.packets(doc).filter(p=>p.sequence>barrier);
      assert.equal(late.every(p=>p.synchronizationId===session&&p.version===doc.version&&p.sourceHash===hash(doc.text)&&p.diagnostics.length===0),true,'no late packet for old text or with an old error');
      const stats=await n.stats(doc);assert.deepEqual(stats.workers,[]);assert.equal(stats.queued,0);assert.deepEqual(stats.retiringWorkers,[]);assert.equal(n.client(doc).peer.pending.size,0);
    });
    await t.test('large-file-cold-warm-scheduling-boundaries: a warm reopen reuses the server and stays within the upstream change/open bound',async()=>{
      const client=n.client(doc);n.servers.close(doc.uri);await client.peer.request('solidityLean/stats',{});assert.equal(client.documents.has(doc.uri.href),false);
      doc.version=1;doc.text=original;require('node:fs').writeFileSync(doc.uri,original);
      const start=performance.now(),reopened=await n.symbols(doc),warmMs=performance.now()-start;assertLargeFileSymbols(reopened,original);
      assert.notEqual(n.synchronization(doc),session,'the reopen is a new synchronization');
      const stats=await n.stats(doc);assert.equal(stats.pid,serverPid,'the warm sample reuses the server process');assert.equal(stats.analysisWorkers.length,1);assert.equal(stats.documents,1);
      // Both opens compile the whole file, so their times are not compared; the reopen must stay within the same bound as the edits.
      assert.ok(warmMs/openMs<15,'reopen/open ratio '+(warmMs/openMs).toFixed(2));
      // Upstream LargeFilesTest bound: one hundred edits cost less than fifteen opens.
      assert.ok(changeMs/openMs<15,'change/open ratio '+(changeMs/openMs).toFixed(2));
      assert.equal(alive(workerPid)||stats.analysisWorkers[0]!==workerPid,true);
    });
    await t.test('large-file-native-disposal: disposal leaves no server, no compiler worker and no pending request',async()=>{
      const client=n.client(doc),stats=await n.stats(doc);
      children=await n.dispose();
      assert.equal(children.length,1);assert.equal(children.every(exited),true);assert.equal(client.peer.pending.size,0);
      await sleep(100);assert.equal(alive(stats.pid),false);assert.equal(stats.analysisWorkers.some(alive),false,'the compiler worker does not outlive its server');
      await assert.rejects(n.symbols(doc),/disposed/);
    });
  }finally{if(!children)await n.dispose();}
});
