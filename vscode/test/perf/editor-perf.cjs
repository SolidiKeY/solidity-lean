#!/usr/bin/env node
'use strict';
// Run: bash scripts/ci/editor-perf.sh (uses existing SOLKEY_ROOT compiler setup).
// Suggested shared CI step, intentionally not wired here:
//   - run: bash scripts/ci/editor-perf.sh
// Corpus is every recursive .sol file, never Lean modules or AST fixtures.
// Real compiler/fingerprints/LSP framing; VS Code APIs mocked, no renderer timing.
// Fixture counterexamples below are injected transport data, not Lean proofs.
// One full unrecorded feature trial, then 20 samples per file; cold analysis
// reported separately. Nearest-rank percentiles and strict per-file budgets.

const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const {PassThrough}=require('node:stream');
const {pathToFileURL}=require('node:url');
const {performance}=require('node:perf_hooks');
const {createHash}=require('node:crypto');
const {startServer}=require('../../src/lsp-server.cjs');
const {RpcPeer}=require('../../src/rpc.cjs');
const language=require('../../src/language-services.cjs');
const {evidence}=require('../witness.cjs');
const {view}=require('./view.cjs');
const {notificationTiming}=require('./notification-timing.cjs');
const root=path.resolve(__dirname,'../../..'),corpus=path.join(root,'Solidity/Examples/Benchmark');
const featureBudgets=Object.freeze({hover:300,completion:300,signatureHelp:300,definition:300,codeLens:300,diagnosticsAfterEdit:300,counterexampleView:300,verifyFunction:1000});
const trialsPerFile=20;
const hash=text=>createHash('sha256').update(text).digest('hex');
function sources(directory){return fs.readdirSync(directory,{withFileTypes:true}).sort((a,b)=>a.name.localeCompare(b.name)).flatMap(e=>e.isDirectory()?sources(path.join(directory,e.name)):e.isFile()&&e.name.endsWith('.sol')?[path.join(directory,e.name)]:[]);}
function percentile(values,p){const sorted=[...values].sort((a,b)=>a-b);return sorted[Math.ceil(sorted.length*p)-1];}
function summarize(samples){return Object.fromEntries(Object.entries(samples).map(([name,rows])=>[name,{samples:rows.length,p50Ms:percentile(rows,.5),p95Ms:percentile(rows,.95),budgetMs:name==='verifyFunction'?1000:300}]));}
function assertBudgets(perFile,elapsedMs){
  assert.ok(perFile.length,'No benchmark Solidity sources');
  for(const file of perFile){
    assert.deepEqual(Object.keys(file.features).sort(),Object.keys(featureBudgets).sort(),'Every source must measure all eight editor features');
    for(const [name,r] of Object.entries(file.features)){
      assert.equal(r.samples,trialsPerFile,'Every feature needs 20 recorded samples');
      assert.equal(r.budgetMs,featureBudgets[name],'Feature budget cannot be overridden');
      assert.ok(Number.isFinite(r.p50Ms)&&r.p50Ms>=0&&r.p95Ms>=r.p50Ms,'Invalid latency distribution');
    }
  }
  const failed=perFile.flatMap(file=>Object.entries(file.features).filter(([,r])=>!Number.isFinite(r.p95Ms)||r.p95Ms>=r.budgetMs).map(([name,r])=>({file:file.file,name,...r})));
  assert.ok(Number.isFinite(elapsedMs)&&elapsedMs>=0&&elapsedMs<120000,'Whole perf run must be under two minutes');
  assert.deepEqual(failed,[],'p95 latency budget exceeded; diagnostics: vscode/src/lsp-server.cjs SolidityService.schedule/analyze and vscode/src/lsp-worker.cjs execute -> scripts/solc-ast.mjs compileFixture');
}
function assertAccounting(perFile,expectedFiles,samples){
  assert.deepEqual(perFile.map(row=>row.file),expectedFiles,'Measured files must exactly match discovered corpus, including multiplicity');
  assert.equal(new Set(expectedFiles).size,expectedFiles.length,'Duplicate expected corpus input');
  assert.deepEqual(Object.keys(samples).sort(),Object.keys(featureBudgets).sort(),'Raw samples must cover all features');
  for(const [name,rows] of Object.entries(samples)){
    assert.ok(Array.isArray(rows),'Raw samples must be arrays');
    assert.equal(rows.length,expectedFiles.length*trialsPerFile,'Complete raw sample denominator');
    for(const value of rows)assert.ok(Number.isFinite(value)&&value>=0,'Invalid raw latency sample');
    for(let i=0;i<perFile.length;i++){
      const summary=summarize({[name]:rows.slice(i*trialsPerFile,(i+1)*trialsPerFile)})[name];
      assert.deepEqual(perFile[i].features[name],summary,'Per-file summary must match raw samples');
    }
  }
}
async function run(){
  const began=performance.now(),files=sources(corpus);assert.ok(files.length,'No benchmark Solidity sources');
  const incoming=new PassThrough(),outgoing=new PassThrough(),server=startServer(incoming,outgoing),rpc=new RpcPeer(outgoing,incoming);
  const samples=Object.fromEntries(Object.keys(featureBudgets).map(name=>[name,[]]));
  const perFile=[],waiters=new Set(),diagnosticPhases=[],compiling=new Map();let activeView,backendCalls=0,latestReport,editWork;
  rpc.onNotification('solidityLean/report',params=>{latestReport=params;activeView?.receive(params);});
  rpc.onNotification('solidityLean/status',params=>{if(params.state==='compiling')compiling.set(params.uri+':'+params.version,performance.now());});
  rpc.onNotification('textDocument/publishDiagnostics',params=>{for(const waiter of waiters)waiter(params);});
  const request=(method,params)=>rpc.request(method,params,{timeoutMs:5000});
  let startupMs;
  let recording=false;
  const measure=async(name,action)=>{const start=performance.now();const result=await action();if(recording)samples[name].push(performance.now()-start);return result;};
  try{
    await request('initialize',{rootUri:pathToFileURL(root).href,capabilities:{},initializationOptions:{settings:{automaticVerification:'never',workers:1}}});
    rpc.notify('initialized',{});
    startupMs=performance.now()-began;
    // Attribute edit overhead without replacing any work or changing its endpoint.
    for(const [method,field,cpuField] of [['change','changeMs','changeCpuMs'],['fingerprint','fingerprintMs','fingerprintCpuMs']]){
      const original=server.service[method];
      server.service[method]=function(...args){
        const work=editWork,start=performance.now(),cpu=work?process.cpuUsage():null;
        try{return original.apply(this,args);}finally{if(work){
          work[field]+=performance.now()-start;
          // Process CPU includes V8 helper threads, but excludes compiler children.
          // Keep wall time authoritative: off-CPU stalls are still editor latency.
          const used=process.cpuUsage(cpu);work[cpuField]+=(used.user+used.system)/1000;
        }}
      };
    }
    // Only Lean work is replaced. Real solc, indexing, project snapshots,
    // fingerprinting, validation, publication and JSON-RPC stay on the path.
    server.service.testing.verify=async task=>{
      backendCalls++;const doc=server.service.docs.get(pathToFileURL(task.source).href);
      const fn=doc.index.nodes.find(n=>n.nodeType==='FunctionDefinition'&&n.name===task.options.function.split('(')[0]);
      assert.ok(fn,'selected function reached injected backend');
      return {results:[{source:task.source,sourceHash:hash(task.text),contract:task.options.contract,function:fn.name,signature:task.options.function,
        status:'refuted',range:doc.index.nodeRange(fn),counterexample:evidence({arguments:[],initialStorage:doc.index.nodes.filter(n=>n.nodeType==='VariableDeclaration'&&n.stateVariable&&/^uint/.test(n.typeDescriptions?.typeString)).map(n=>n.name+' = 9').join('; ') || 'default'})}],errors:[]};
    };
    for(const file of files){
      let text=fs.readFileSync(file,'utf8'),version=1;const uri=pathToFileURL(file).href;
      const cold=performance.now();
      rpc.notify('textDocument/didOpen',{textDocument:{uri,languageId:'solidity',version,text}});
      const ref=()=>({uri,version});
      const symbols=await request('textDocument/documentSymbol',{textDocument:ref()});assert.ok(symbols.length,'real compiler symbols');
      const coldAnalysisMs=performance.now()-cold;
      const doc=server.service.docs.get(uri),index=doc.index;
      const call=index.nodes.find(n=>n.nodeType==='FunctionCall'&&index.declarations.get(n.expression?.referencedDeclaration)?.nodeType==='FunctionDefinition');
      assert.ok(call,'benchmark must contain a resolved function call');
      const fn=index.declarations.get(call.expression.referencedDeclaration),parent=index.parents.get(fn);
      const callRange=index.nodeRange(call.expression),point=callRange.start;
      const signaturePoint=language.position(text,language.offset(text,callRange.end)+1);
      const signature=fn.name+'('+fn.parameters.parameters.map(p=>p.typeDescriptions.typeString).join(',')+')';
      const options={contract:parent.name,function:signature,counterexamples:true};
      activeView=view(rpc,uri,text,index.nodeRange(fn).start);
      const verify=()=>request('solidityLean/verify',{textDocument:ref(),options});
      const firstVerifyStart=performance.now();
      const first=await verify();assert.equal(first.results[0].status,'refuted');assert.ok(latestReport);
      const firstVerifyMs=performance.now()-firstVerifyStart;
      const before=Object.fromEntries(Object.entries(samples).map(([k,v])=>[k,v.length]));
      const firstViewStart=performance.now();
      await activeView.show();
      const firstViewMs=performance.now()-firstViewStart;
      for(let trial=-1;trial<trialsPerFile;trial++){
        recording=trial>=0;
        const hover=await measure('hover',()=>request('textDocument/hover',{textDocument:ref(),position:point}));
        assert.ok(hover,'nonempty hover');
        assert.ok(hover.contents.value.includes(fn.name),'hover identifies the selected function');
        assert.ok(language.contains(hover.range,point),'hover range contains the queried occurrence');
        const completion=await measure('completion',()=>request('textDocument/completion',{textDocument:ref(),position:point}));assert.ok(completion.items.some(i=>i.label===fn.name));
        const help=await measure('signatureHelp',()=>request('textDocument/signatureHelp',{textDocument:ref(),position:signaturePoint}));assert.ok(help?.signatures.some(s=>s.label.startsWith(fn.name+'(')));
        const definition=await measure('definition',()=>request('textDocument/definition',{textDocument:ref(),position:point}));assert.equal(definition.uri,uri);assert.deepEqual(definition.range,index.nameRange(fn));
        const lenses=await measure('codeLens',()=>request('textDocument/codeLens',{textDocument:ref()}));assert.ok(lenses.some(l=>l.command.command==='solidityLean.codeLens.verify'));
        const selectedLens=lenses.find(l=>l.command.command==='solidityLean.codeLens.verify'&&l.command.arguments?.[0]?.function===signature);
        assert.ok(selectedLens,'selected function has a verify lens');
        assert.deepEqual(selectedLens.command.arguments,[{uri,version,contract:parent.name,function:signature}]);
        assert.deepEqual(selectedLens.range,index.nodeRange(fn));
        // Force misses so this cannot accidentally measure only cached proofs.
        server.service.cache.clear();const count=backendCalls;
        const verified=await measure('verifyFunction',verify);assert.equal(backendCalls,count+1);
        assert.equal(verified.results.length,1);assert.deepEqual(verified.errors,[]);
        const result=verified.results[0];
        assert.equal(result.source,file);assert.equal(result.sourceHash,hash(text));
        assert.equal(result.contract,parent.name);assert.equal(result.function,fn.name);
        assert.equal(result.signature,signature);assert.equal(result.status,'refuted');
        assert.deepEqual(result.range,index.nodeRange(fn));assert.ok(result.counterexample);
        assert.equal(latestReport.uri,uri);assert.equal(latestReport.version,version);
        assert.equal(latestReport.sourceHash,hash(text));
        assert.deepEqual(latestReport.report.results,verified.results);
        // Fresh report resets view selection; includes symbol/definition queries.
        await measure('counterexampleView',()=>activeView.show());
        const next=text+'\n// editor latency trial '+trial+'\n',nextVersion=version+1;
        editWork={changeMs:0,changeCpuMs:0,fingerprintMs:0,fingerprintCpuMs:0};
        const receipt=await notificationTiming({waiters,
          // didChange immediately migrates diagnostics; await actual compilation.
          accept:params=>params.uri===uri&&params.version===nextVersion&&!!doc.compiled,
          send:()=>rpc.notify('textDocument/didChange',{textDocument:{uri,version:nextVersion},contentChanges:[{range:{start:language.position(text,text.length),end:language.position(text,text.length)},text:next.slice(text.length)}]})
        });
        const work=editWork;editWork=null;
        if(recording){
          samples.diagnosticsAfterEdit.push(receipt.elapsedMs);
          const resumedAt=performance.now();
          diagnosticPhases.push({file:path.relative(root,file),trial,...work,
            debounceAndDispatchMs:compiling.get(uri+':'+nextVersion)-receipt.startedAt-work.changeMs-work.fingerprintMs,
            scheduleAndRefreshMs:compiling.get(uri+':'+nextVersion)-receipt.startedAt,
            compileMs:doc.compileMs,
            indexAndPublicationMs:receipt.receivedAt-compiling.get(uri+':'+nextVersion)-doc.compileMs,
            totalMs:receipt.elapsedMs,
            // Preserve the previous endpoint for comparison; it also counted
            // server work after delivery on the shared in-process event loop.
            awaitCompletionMs:resumedAt-receipt.startedAt,
            afterDeliveryMs:resumedAt-receipt.receivedAt});
        }
        assert.equal(receipt.params.sourceHash,hash(next),'diagnostics identify the edited source');
        assert.ok(Array.isArray(receipt.params.diagnostics),'diagnostics include their payload');
        assert.ok(!receipt.params.diagnostics.some(d=>d.severity===1),'valid edited source has no compiler errors');
        text=next;version=nextVersion;activeView.update(text,version);
        assert.equal(doc.compiled.sourceHash??doc.compiled.fixture.header.sourceSha256,hash(text));
        await verify(); // restore current report outside language-service measurements
      }
      perFile.push({file:path.relative(root,file),coldAnalysisMs,firstVerifyMs,firstViewMs,features:summarize(Object.fromEntries(Object.entries(samples).map(([k,v])=>[k,v.slice(before[k])])) )});
      activeView.dispose();activeView=null;rpc.notify('textDocument/didClose',{textDocument:{uri}});
    }
  }finally{
    activeView?.dispose();await request('shutdown',{});rpc.close();server.peer.close();incoming.destroy();outgoing.destroy();
  }
  const results=summarize(samples),elapsedMs=performance.now()-began;
  assertAccounting(perFile,files.map(file=>path.relative(root,file)),samples);
  console.log(JSON.stringify({schemaVersion:3,startupMs,node:process.version,scope:'All recursive .sol files in Benchmark; real compiler and LSP byte framing; injected zero-work Lean proof; VS Code API mock, no renderer timing',diagnosticsEndpoint:'client receipt of post-analysis diagnostics; awaitCompletionMs retains the former endpoint',warmups:1,trialsPerFile,files:perFile,backendCalls,elapsedMs,samples,diagnosticPhases,results},null,2));
  for(const [name,r] of Object.entries(results))console.error(name+': p50='+r.p50Ms.toFixed(2)+'ms p95='+r.p95Ms.toFixed(2)+'ms budget<'+r.budgetMs+'ms');
  assertBudgets(perFile,elapsedMs);
}
if(require.main===module)run().catch(error=>{console.error(error);process.exitCode=1;});
module.exports={sources,percentile,summarize,assertBudgets,assertAccounting};
