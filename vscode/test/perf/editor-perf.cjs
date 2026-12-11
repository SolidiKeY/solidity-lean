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
const {tokens}=require('../../src/solidity-text.cjs');
const {loadManifest,validate}=require('./corpus.cjs');
const {discoverWorkloads,selectWorkloads,bindWorkload}=require('./workloads.cjs');
const {validateCounterexample}=require('../../src/counterexample.cjs');
const {view,assertViewEvidence,assertWorkloadViewEvidence}=require('./view.cjs');
const {notificationTiming}=require('./notification-timing.cjs');
const root=path.resolve(__dirname,'../../..'),corpus=path.join(root,'Solidity/Examples/Benchmark');
const featureBudgets=Object.freeze({hover:300,completion:300,signatureHelp:300,definition:300,codeLens:300,diagnosticsAfterEdit:300,counterexampleView:300,verifyFunction:1000});
const trialsPerFile=20;
const hash=text=>createHash('sha256').update(text).digest('hex');
function sources(directory,suffix='.sol'){return fs.readdirSync(directory,{withFileTypes:true}).sort((a,b)=>a.name.localeCompare(b.name)).flatMap(e=>e.isDirectory()?sources(path.join(directory,e.name),suffix):e.isFile()&&e.name.endsWith(suffix)?[path.join(directory,e.name)]:[]);}
// Stdout must say how much of the original corpus a passing run measured: a
// one-file or --input pass is a budget check for those inputs, not acceptance.
// originals/measured are original .lean input paths; default mode measures the
// original whose adjacent same-named .sol was opened.
function originalCoverage(originals,measured,{subset=false,equivalenceComplete=false}={}){
  const all=new Set(originals),seen=new Set(measured);
  assert.equal(all.size,originals.length,'Duplicate original corpus input');
  assert.equal(seen.size,measured.length,'Duplicate measured original input');
  for(const input of seen)assert.ok(all.has(input),'Measured input is not an original corpus input: '+input);
  const unmeasured=originals.filter(input=>!seen.has(input));
  const complete=!subset&&originals.length>0&&unmeasured.length===0&&equivalenceComplete===true;
  return {originalInputs:originals.length,measuredInputs:seen.size,unmeasuredInputs:unmeasured.length,unmeasured,subset:!!subset,
    originalEquivalenceComplete:equivalenceComplete===true,originalCorpusAcceptance:complete,
    statement:complete?'Every original input was measured with verified source identity':
      'Budget check of the measured inputs only; not original-corpus acceptance'};
}
// Each trial inserts one line above the source, so every later answer must use
// coordinates moved down by the lines inserted so far. Expectations come from
// the first index plus this shift, never from the server's current index: an
// answer computed from a stale index keeps the old lines and fails.
function moved(range,lines){
  assert.ok(Number.isSafeInteger(lines)&&lines>=0,'line shift must be a non-negative integer');
  const at=p=>({line:p.line+lines,character:p.character});
  return range?.start?{start:at(range.start),end:at(range.end)}:at(range);
}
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
// Prepared mode authenticates the complete mapping before selecting physical work.
// A subset smoke run is never original-corpus acceptance.
function discoverPrepared(repository=root,fixtureRoot=__dirname){
  const manifest=loadManifest(fixtureRoot),provenance=validate(manifest,repository,fixtureRoot);
  assert.equal(manifest.inputs.length,153,'Prepared corpus must preserve all 153 original inputs');
  return {manifest,provenance,entries:manifest.inputs.map(entry=>({input:entry.input,
    file:entry.fixture===null?null:path.join(fixtureRoot,entry.fixture),provenance:entry}))};
}
function selectPrepared(discovery,only){
  const entries=only?discovery.entries.filter(e=>e.input===only):discovery.entries;
  assert.ok(entries.length&&(!only||entries.length===1),'--input must identify one prepared mapping');
  const missing=entries.filter(e=>!e.file).map(e=>({input:e.input,reason:'no prepared physical fixture'}));
  if(missing.length)throw Object.assign(new Error('Unmet prepared-fixture prerequisites: '+JSON.stringify(missing)),{code:'UNMET_PREPARED_PREREQUISITES',missing});
  return entries;
}
function scalar(node){
  const type=node.typeDescriptions?.typeString;
  if(type==='bool')return {type:'bool',value:false};
  const match=/^(u?int)([0-9]*)$/.exec(type??'');
  if(!match)return null;
  const bits=Number(match[2]||256);
  return bits>=8&&bits<=256&&bits%8===0?{type:match[1]==='uint'?'uint':'int',value:'0',bits}:null;
}
function literalValue(index,node,expression){
  const target=scalar(node);
  if(!target||!expression||!index.nodeRange(expression))return null;
  if(target.type==='bool')return expression.nodeType==='Literal'&&expression.kind==='bool'&&['true','false'].includes(expression.value)?{type:'bool',value:expression.value==='true'}:null;
  let sign=1n,literal=expression;
  if(expression.nodeType==='UnaryOperation'&&expression.operator==='-'&&target.type==='int'){sign=-1n;literal=expression.subExpression;}
  if(literal?.nodeType!=='Literal'||literal.kind!=='number'||literal.subdenomination||!/^(0|[1-9][0-9]*)$/.test(literal.value??''))return null;
  const value=sign*BigInt(literal.value),limit=1n<<BigInt(target.bits-(target.type==='int'?1:0));
  if(value< (target.type==='int'?-limit:0n)||value>=limit)return null;
  return {type:target.type,value:value.toString()};
}
function sourceState(index,fn,call){
  const owner=index.parents.get(fn),params=fn.parameters.parameters;
  const positional=call&&!call.names?.length&&call.arguments?.length===params.length;
  const arguments_=positional?params.map((p,paramIndex)=>{
    const value=literalValue(index,p,call.arguments[paramIndex]);
    return value&&index.nodeRange(p)?{...value,modelName:'p'+paramIndex,sourceName:p.name,sourceType:p.typeDescriptions.typeString,paramIndex}:null;
  }).filter(Boolean):[];
  // Initial storage is source-derived only when no constructor, base contract,
  // or nonliteral initializer can change it. Never guess inherited layout or
  // the result of initialization code. Function-entry execution is not claimed.
  const variables=(owner.nodes||[]).filter(n=>n.nodeType==='VariableDeclaration'&&n.stateVariable);
  const initialStateKnown=!owner.baseContracts?.length&&!(owner.nodes||[]).some(n=>n.nodeType==='FunctionDefinition'&&n.kind==='constructor')&&
    variables.every(n=>!n.value||literalValue(index,n,n.value));
  const fields=initialStateKnown?variables.filter(n=>index.nodes.includes(n)&&!n.constant&&n.mutability!=='immutable'&&n.name&&scalar(n)&&index.nameRange(n)):[];
  return {arguments:arguments_,initialStorage:fields.map(n=>{
    const value=n.value?literalValue(index,n,n.value):scalar(n);
    return n.name+' = '+value.value;
  }).join('; ')||'Unavailable: no eligible source-backed storage annotations',storageAnnotationCount:fields.length};
}
const hasSourceState=state=>state.arguments.length>0||state.storageAnnotationCount>0;
function adaptFunctional(index,text,binding){
  const reasons=[],missing=[];
  for(const call of index.nodes.filter(n=>n.nodeType==='FunctionCall'&&(!binding||n===binding.call))){
    const fn=index.declarations.get(call.expression?.referencedDeclaration),parent=index.parents.get(fn);
    if(fn?.nodeType!=='FunctionDefinition'||!index.nodes.includes(fn)||parent?.nodeType!=='ContractDefinition'||!fn.name||!fn.body)continue;
    const range=index.nodeRange(fn),callRange=index.nodeRange(call.expression),callNameRange=index.nameRange(call.expression);
    if(!range||!callRange||!callNameRange||!index.nameRange(fn))continue;
    const state=sourceState(index,fn,call);
    if(!hasSourceState(state)){
      reasons.push('resolved function '+parent.name+'.'+fn.name+' has no eligible source-backed decoration state');
      const variables=(parent.nodes||[]).filter(n=>n.nodeType==='VariableDeclaration'&&n.stateVariable);
      const prerequisites=[];
      if(!fn.parameters.parameters.length)prerequisites.push('function has no parameters');
      for(const [paramIndex,p] of fn.parameters.parameters.entries()){
        const argument=call.arguments?.[paramIndex];
        prerequisites.push(!scalar(p)?'parameter '+paramIndex+' has unsupported type '+p.typeDescriptions?.typeString:
          call.names?.length?'parameter '+paramIndex+' uses unsupported named-call binding':
          'parameter '+paramIndex+' needs an in-range scalar literal at this call; found '+(argument?.nodeType||'no argument'));
      }
      if(parent.baseContracts?.length)prerequisites.push('inherited initial storage is unsupported');
      if((parent.nodes||[]).some(n=>n.nodeType==='FunctionDefinition'&&n.kind==='constructor'))prerequisites.push('constructor effects on initial storage are unsupported');
      if(variables.some(n=>n.value&&!literalValue(index,n,n.value)))prerequisites.push('nonliteral or unsupported storage initializer');
      if(!variables.some(n=>!n.constant&&n.mutability!=='immutable'&&n.name&&scalar(n)))prerequisites.push('no eligible scalar storage declaration');
      missing.push({sourceHash:hash(text),contract:parent.name,
        signature:fn.name+'('+fn.parameters.parameters.map(p=>p.typeDescriptions.typeString).join(',')+')',
        functionRange:range,callRange:index.nodeRange(call),prerequisites});
      continue;
    }
    const end=language.offset(text,callRange.end),whole=index.nodeRange(call);
    if(!whole)continue;
    const opening=tokens(text.slice(end,language.offset(text,whole.end))).find(t=>t.kind!=='comment');
    if(opening?.text!=='(')continue;
    const signature=fn.name+'('+fn.parameters.parameters.map(p=>p.typeDescriptions.typeString).join(',')+')';
    return {fn,parent,signature,point:callNameRange.start,signaturePoint:language.position(text,end+opening.end)};
  }
  throw Object.assign(new Error('Unmet positive-call prerequisites: '+(reasons.join('; ')||'no resolved same-source implemented contract function call')),{code:'UNMET_FUNCTIONAL_PREREQUISITES',missing});
}
function sourceLinkedResult(index,text,file,options,workload){
  const binding=workload?bindWorkload(workload,index):null;
  // Resolve by full contract/signature, never by the first matching bare name.
  const matches=index.nodes.filter(n=>n.nodeType==='FunctionDefinition'&&index.parents.get(n)?.name===options.contract&&
    n.name+'('+n.parameters.parameters.map(p=>p.typeDescriptions.typeString).join(',')+')'===options.function);
  assert.equal(matches.length,1,'Injected backend needs an exact source function identity');
  const fn=matches[0],origin=index.origins.get(fn);
  const call=index.nodes.find(n=>{
    if(n.nodeType!=='FunctionCall'||n.expression?.referencedDeclaration!==fn.id||(binding&&n!==binding.call))return false;
    const state=sourceState(index,fn,n);return hasSourceState(state);
  });
  assert.ok(call,'Injected backend needs a resolved positive call with eligible source-backed state');
  const state=binding?{arguments:binding.arguments,initialStorage:'Unavailable: workload initial state is not authenticated',storageAnnotationCount:0}:sourceState(index,fn,call);
  assert.equal(origin?.text,text,'Counterexample source text must match parsed index');
  if(origin.uri)assert.equal(origin.uri,pathToFileURL(file).href,'Counterexample source path must match parsed index');
  assert.ok(hasSourceState(state),'No eligible source-backed counterexample state');
  // Use the supported uncertified transport envelope, without inventing a
  // certificate, axioms, or execution outcome. No direct verifier ran either.
  const counterexample={kind:'model-state',certified:false,goalKind:'fmlValid',arguments:state.arguments,initialStorage:state.initialStorage,
    transaction:{msgSender:'0',selfAddress:'0',msgValue:'0',timestamp:'0',ext:[]},
    initialLedger:[],initialBalance:'0',
    lines:['INJECTED backend transport test; argument/storage literals and declaration defaults only, not a verifier result',
      'Transaction, ledger and balance are synthetic transport scaffolding; no function-entry state or execution is claimed']};
  const row={source:file,sourceHash:hash(text),contract:options.contract,function:fn.name,signature:options.function,
    status:'refuted',verification:'direct',range:index.nodeRange(fn),counterexample};
  assert.ok(row.range,'Source function needs an exact range');validateCounterexample(row);return row;
}
function assertSourceLinkedResult(row,index,text,file,options,workload){
  validateCounterexample(row);
  assert.deepEqual(row,sourceLinkedResult(index,text,file,options,workload),'Counterexample evidence must match indexed source and eligible test state');
}
// Expected annotations use compiler declaration ranges, independently of the
// view's token-based declaration lookup. Keep these assertions outside timing.
function viewEvidence(index,fn,row){
  const arguments_=row.counterexample.arguments.map(a=>({label:a.sourceName||a.modelName,value:String(a.value),children:[]}));
  const storage=row.counterexample.initialStorage;
  const fields=storage.startsWith('Unavailable:')?[]:storage.split('; ').map(entry=>{
    const [label,value]=entry.split(' = ');return {label,value,children:[]};
  });
  const annotations=row.counterexample.arguments.map(a=>{
    const param=fn.parameters.parameters[a.paramIndex];
    const range=param.name?index.nameRange(param):index.nodeRange(param);
    assert.ok(range,'Argument annotation needs a source declaration range');
    return {line:range.start.line,text:(a.sourceName||a.modelName)+' = '+a.value};
  });
  for(const field of fields){
    const declarations=index.parents.get(fn).nodes.filter(n=>n.nodeType==='VariableDeclaration'&&n.stateVariable&&n.name===field.label);
    assert.equal(declarations.length,1,'Storage annotation needs an exact declaration');
    const range=index.nameRange(declarations[0]);assert.ok(range);
    annotations.push({line:range.start.line,text:field.label+' = '+field.value});
  }
  return {arguments:arguments_,storage:{label:'Initial storage',value:fields.length?undefined:storage,children:fields},annotations};
}
async function run({prepared=false,workloads=false,only,repositoryRoot=root,perfRoot=path.join(repositoryRoot,'vscode/test/perf'),backendRoot=repositoryRoot}={}){
  const root=repositoryRoot,corpus=path.join(root,'Solidity/Examples/Benchmark');

  assert.ok(!(prepared&&workloads),'--workloads and --prepared are separate modes');
  const began=performance.now(),workloadDiscovery=workloads?discoverWorkloads(root,perfRoot):null,discovery=workloadDiscovery?{manifest:workloadDiscovery.baseline,provenance:workloadDiscovery.provenance}:prepared?discoverPrepared(root,perfRoot):null;
  if(discovery)console.error(JSON.stringify({kind:'prepared-discovery',mapping:discovery.manifest.inputs,provenance:discovery.provenance,acceptance:'Preparatory only; injected backend transport evidence is not native verification or original-corpus equivalence'}));
  assert.ok(!only||prepared||workloads,'--input requires --prepared or --workloads');
  const selected=workloadDiscovery?selectWorkloads(workloadDiscovery,only).map(w=>({file:w.sourceFile,workload:w})):discovery?selectPrepared(discovery,only):null;
  const workloadByFile=new Map((selected||[]).filter(e=>e.workload).map(e=>[e.file,e.workload]));
  const files=selected?selected.map(e=>e.file):sources(corpus);assert.ok(files.length,'No benchmark Solidity sources');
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
    await request('initialize',{rootUri:pathToFileURL(root).href,capabilities:{},initializationOptions:{backendPath:backendRoot,settings:{...(workloads?{projectRoot:root}:{}),automaticVerification:'never',workers:1}}});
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
    // Backend verification work is replaced. Real solc, indexing, project snapshots,
    // fingerprinting, validation, publication and JSON-RPC stay on the path.
    server.service.testing.verify=async task=>{
      backendCalls++;const doc=server.service.docs.get(pathToFileURL(task.source).href);
      assert.equal(doc.text,task.text,'Injected backend source must match current parsed document');
      return {results:[sourceLinkedResult(doc.index,task.text,task.source,task.options,workloadByFile.get(task.source))],errors:[]};
    };
    for(const file of files){
      let text=fs.readFileSync(file,'utf8'),version=1;const originalText=text,workload=workloadByFile.get(file),uri=pathToFileURL(file).href;
      const cold=performance.now();
      rpc.notify('textDocument/didOpen',{textDocument:{uri,languageId:'solidity',version,text}});
      const ref=()=>({uri,version});
      const symbols=await request('textDocument/documentSymbol',{textDocument:ref()});assert.ok(symbols.length,'real compiler symbols');
      const coldAnalysisMs=performance.now()-cold;
      const doc=server.service.docs.get(uri),index=doc.index;
      let adapted;
      try{adapted=adaptFunctional(index,text,workload?bindWorkload(workload,index):null);}catch(error){error.message=file+': '+error.message;throw error;}
      const {fn,parent,signature,point,signaturePoint}=adapted;
      const options={contract:parent.name,function:signature,counterexamples:true};
      activeView=view(rpc,uri,text,index.nodeRange(fn).start);
      const verify=()=>request('solidityLean/verify',{textDocument:ref(),options});
      const firstVerifyStart=performance.now();
      const first=await verify();assert.equal(first.results[0].status,'refuted');assert.ok(latestReport);
      const firstVerifyMs=performance.now()-firstVerifyStart;
      const before=Object.fromEntries(Object.entries(samples).map(([k,v])=>[k,v.length]));
      const firstViewStart=performance.now();
      const firstShown=await activeView.show();
      const firstViewMs=performance.now()-firstViewStart;
      if(workload)assertWorkloadViewEvidence(firstShown,viewEvidence(index,fn,first.results[0]),text,bindWorkload(workload,index));
      else assertViewEvidence(firstShown,viewEvidence(index,fn,first.results[0]),text);
      let shift=0;const selection=index.nodeRange(fn).start;
      for(let trial=-1;trial<trialsPerFile;trial++){
        recording=trial>=0;
        const at=moved(point,shift),helpAt=moved(signaturePoint,shift);
        const hover=await measure('hover',()=>request('textDocument/hover',{textDocument:ref(),position:at}));
        assert.ok(hover,'nonempty hover');
        assert.ok(hover.contents.value.includes(fn.name),'hover identifies the selected function');
        assert.ok(language.contains(hover.range,at),'hover range contains the queried occurrence');
        const completion=await measure('completion',()=>request('textDocument/completion',{textDocument:ref(),position:at}));assert.ok(completion.items.some(i=>i.label===fn.name));
        const help=await measure('signatureHelp',()=>request('textDocument/signatureHelp',{textDocument:ref(),position:helpAt}));assert.ok(help?.signatures.some(s=>s.label.startsWith(fn.name+'(')));
        const definition=await measure('definition',()=>request('textDocument/definition',{textDocument:ref(),position:at}));assert.equal(definition.uri,uri);assert.deepEqual(definition.range,moved(index.nameRange(fn),shift),'definition follows edited source lines');
        const lenses=await measure('codeLens',()=>request('textDocument/codeLens',{textDocument:ref()}));assert.ok(lenses.some(l=>l.command.command==='solidityLean.codeLens.verify'));
        const selectedLens=lenses.find(l=>l.command.command==='solidityLean.codeLens.verify'&&l.command.arguments?.[0]?.function===signature);
        assert.ok(selectedLens,'selected function has a verify lens');
        assert.deepEqual(selectedLens.command.arguments,[{uri,version,contract:parent.name,function:signature}]);
        assert.deepEqual(selectedLens.range,moved(index.nodeRange(fn),shift),'code lens follows edited source lines');
        // Force misses so this cannot accidentally measure only cached proofs.
        server.service.cache.clear();const count=backendCalls;
        const verified=await measure('verifyFunction',verify);assert.equal(backendCalls,count+1);
        assert.equal(verified.results.length,1);assert.deepEqual(verified.errors,[]);
        const result=verified.results[0];
        assert.equal(result.source,file);assert.equal(result.sourceHash,hash(text));
        assert.equal(result.contract,parent.name);assert.equal(result.function,fn.name);
        assert.equal(result.signature,signature);assert.equal(result.status,'refuted');
        assert.deepEqual(result.range,moved(index.nodeRange(fn),shift),'verified range follows edited source lines');assert.ok(result.counterexample);
        assertSourceLinkedResult(result,doc.index,text,file,options,workload);
        assert.equal(latestReport.uri,uri);assert.equal(latestReport.version,version);
        assert.equal(latestReport.sourceHash,hash(text));
        assert.deepEqual(latestReport.report.results,verified.results);
        // Fresh report resets view selection; includes symbol/definition queries.
        const shown=await measure('counterexampleView',()=>activeView.show());
        if(workload)assertWorkloadViewEvidence(shown,viewEvidence(doc.index,doc.index.declarations.get(fn.id),result),text,bindWorkload(workload,doc.index));
        else{
          const expected=viewEvidence(index,fn,result);
          assertViewEvidence(shown,{...expected,annotations:expected.annotations.map(a=>({...a,line:a.line+shift}))},text);
        }
        const inserted='// editor latency trial '+trial+'\n',next=inserted+text,nextVersion=version+1;
        editWork={changeMs:0,changeCpuMs:0,fingerprintMs:0,fingerprintCpuMs:0};
        const receipt=await notificationTiming({waiters,
          // didChange immediately migrates diagnostics; await actual compilation.
          accept:params=>params.uri===uri&&params.version===nextVersion&&!!doc.compiled,
          send:()=>rpc.notify('textDocument/didChange',{textDocument:{uri,version:nextVersion},contentChanges:[{range:{start:{line:0,character:0},end:{line:0,character:0}},text:inserted}]})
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
        text=next;version=nextVersion;shift++;activeView.update(text,version,moved(selection,shift));
        assert.equal(doc.compiled.sourceHash??doc.compiled.fixture.header.sourceSha256,hash(text));
        if(workload){
          // Catalog snapshots cannot authenticate edited bytes. Demonstrate the
          // strict refusal, then restore exact bytes at a fresh editor version.
          assert.throws(()=>bindWorkload(workload,doc.index),/snapshot mismatch|hash mismatch/);
          const restored=version+1;
          await notificationTiming({waiters,accept:p=>p.uri===uri&&p.version===restored&&!!doc.compiled,
            send:()=>rpc.notify('textDocument/didChange',{textDocument:{uri,version:restored},contentChanges:[{text:originalText}]})});
          text=originalText;version=restored;shift=0;activeView.update(text,version,selection);
          bindWorkload(workload,doc.index);
        }
        await verify(); // restore current report outside language-service measurements
      }
      // Unrecorded control after the last sample: the valid-edit trials only ever
      // expect an empty error list, so prove the same endpoint reports a real
      // compiler error for the exact broken bytes, on the inserted line.
      recording=false;
      const broken='}\n'+text,brokenVersion=version+1;
      const refusal=await notificationTiming({waiters,
        accept:params=>params.uri===uri&&params.version===brokenVersion&&params.sourceHash===hash(broken)&&params.diagnostics?.some(d=>d.severity===1),
        send:()=>rpc.notify('textDocument/didChange',{textDocument:{uri,version:brokenVersion},contentChanges:[{range:{start:{line:0,character:0},end:{line:0,character:0}},text:'}\n'}]})});
      // A located solc error carries its numeric errorCode; the analysis-failure
      // fallback (crash, timeout, hash mismatch) and imported-file errors also
      // land on line 0 but have no code or an 'import:' code, so they cannot pass.
      assert.ok(refusal.params.diagnostics.some(d=>d.severity===1&&d.source==='solc'&&/^[0-9]+$/.test(d.code??'')&&d.range?.start.line===0),file+': broken edit must report a compiler error on the inserted line');
      const brokenControlMs=refusal.elapsedMs;
      perFile.push({file:path.relative(root,file),coldAnalysisMs,brokenControlMs,firstVerifyMs,firstViewMs,features:summarize(Object.fromEntries(Object.entries(samples).map(([k,v])=>[k,v.slice(before[k])])) )});
      activeView.dispose();activeView=null;rpc.notify('textDocument/didClose',{textDocument:{uri}});
    }
  }finally{
    activeView?.dispose();await request('shutdown',{});rpc.close();server.peer.close();incoming.destroy();outgoing.destroy();
  }
  const results=summarize(samples),elapsedMs=performance.now()-began;
  assertAccounting(perFile,files.map(file=>path.relative(root,file)),samples);
  const rel=file=>path.relative(root,file).split(path.sep).join('/');
  const coverage=originalCoverage(sources(corpus,'.lean').map(rel),
    selected?selected.map(e=>e.input??e.workload.input):files.map(rel).map(file=>file.replace(/\.sol$/,'.lean')).filter(input=>fs.existsSync(path.join(root,input))),
    {subset:!!only,equivalenceComplete:discovery?discovery.provenance.originalCoverageComplete===true:true});
  console.error('coverage: measured '+coverage.measuredInputs+' of '+coverage.originalInputs+' original inputs; '+coverage.statement);
  console.log(JSON.stringify({schemaVersion:3,coverage,prepared:!!discovery,workloadMode:workloads,workloadSelections:workloads?selected.map(e=>e.workload):undefined,subset:!!only,preparedMapping:discovery?.manifest.inputs,provenance:discovery?.provenance,startupMs,node:process.version,scope:'Selected physical inputs (prepared mode preserves full mapping separately);  real compiler and LSP byte framing; injected backend transport evidence, no verifier execution; VS Code API mock, no renderer timing',diagnosticsEndpoint:'client receipt of post-analysis diagnostics; awaitCompletionMs retains the former endpoint',warmups:1,trialsPerFile,files:perFile,backendCalls,elapsedMs,samples,diagnosticPhases,results},null,2));
  for(const [name,r] of Object.entries(results))console.error(name+': p50='+r.p50Ms.toFixed(2)+'ms p95='+r.p95Ms.toFixed(2)+'ms budget<'+r.budgetMs+'ms');
  assertBudgets(perFile,elapsedMs);
}
function cliOptions(args){
  const at=args.indexOf('--input');
  assert.ok(at<0||typeof args[at+1]==='string'&&!args[at+1].startsWith('--'),'--input needs an original input path');
  assert.ok(!(args.includes('--prepared')&&args.includes('--workloads')),'--workloads and --prepared are separate modes');
  return {prepared:args.includes('--prepared'),...(args.includes('--workloads')?{workloads:true}:{}),only:at<0?undefined:args[at+1]};
}
if(require.main===module)Promise.resolve().then(()=>run(cliOptions(process.argv.slice(2)))).catch(error=>{
  // Error inspection abbreviates nested ranges/arrays; retain a complete record
  // for consumers auditing unsupported fixture prerequisites.
  if(error.missing)console.error(JSON.stringify({kind:'unmet-prerequisites',code:error.code,message:error.message,missing:error.missing}));
  console.error(error);process.exitCode=1;
});
module.exports={sources,originalCoverage,moved,percentile,summarize,assertBudgets,assertAccounting,cliOptions,discoverPrepared,selectPrepared,adaptFunctional,sourceLinkedResult,assertSourceLinkedResult,viewEvidence,run};
