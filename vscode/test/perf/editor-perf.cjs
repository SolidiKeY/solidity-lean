#!/usr/bin/env node
'use strict';
// Run: bash scripts/ci/editor-perf.sh (uses existing SOLKEY_ROOT compiler setup).
// Suggested shared CI step, intentionally not wired here:
//   - run: bash scripts/ci/editor-perf.sh
// Without a mode option the corpus is every recursive .sol file beside the Lean
// modules, never a module or an AST fixture; the CI script runs --corpus --batches.
// Real compiler/fingerprints/LSP framing; VS Code APIs mocked, no renderer timing.
// Fixture counterexamples below are injected transport data, not Lean proofs.
// One full unrecorded feature trial, then 20 samples per file; cold analysis
// reported separately. Nearest-rank percentiles and strict per-file budgets.
// Load mode: the default measures one input at a time in this process (serial).
// --concurrent[=N] (opt-in) measures inputs in N pool workers at once; those
// latencies are measured under that load and every row says so. Budgets, sample
// counts and acceptance rules are the same in both modes. N is at most the number
// of inputs; with --batches at most the 30 inputs of the smallest batch.
// Whole corpus (H15079): --corpus --batches measures every original input once in
// five fixed batches, one after the other, and the limit of two minutes holds for
// each batch on its own. The number of batches and their inputs are no option.

const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {execFileSync,spawn}=require('node:child_process');
const {PassThrough}=require('node:stream');
const {pathToFileURL}=require('node:url');
const {performance}=require('node:perf_hooks');
const {createHash}=require('node:crypto');
const {startServer}=require('../../src/lsp-server.cjs');
const {RpcPeer}=require('../../src/rpc.cjs');
const {WorkerPool,fingerprint}=require('../../src/worker-pool.cjs');
const language=require('../../src/language-services.cjs');
const {tokens}=require('../../src/solidity-text.cjs');
const {lists,loadManifest,validate,validateExclusions,unlistedModules}=require('./corpus.cjs');
const {discoverWorkloads,selectWorkloads,bindWorkload,sourceFile}=require('./workloads.cjs');
const {discoverWorkloadsV2,selectWorkloadsV2,bindWorkloadV2}=require('./declared-state-workloads.cjs');
const {validateCounterexample}=require('../../src/counterexample.cjs');
const {view,assertViewEvidence,assertWorkloadViewEvidence,assertDeclaredStateViewEvidence}=require('./view.cjs');
const {notificationTiming}=require('./notification-timing.cjs');
const root=path.resolve(__dirname,'../../..'),ownRoot=root,corpus=path.join(root,'Solidity/Examples/Benchmark');
const featureBudgets=Object.freeze({hover:300,completion:300,signatureHelp:300,definition:300,codeLens:300,diagnosticsAfterEdit:300,counterexampleView:300,verifyFunction:1000});
const trialsPerFile=20;
const batchCount=5,batchLimitMs=120000;
// Workload contract v1 or v2, as the authenticated selection says.
const bindSelection=(workload,index)=>(workload.contractVersion===2?bindWorkloadV2:bindWorkload)(workload,index);
const hash=text=>createHash('sha256').update(text).digest('hex');
function sources(directory,suffix='.sol'){return fs.readdirSync(directory,{withFileTypes:true}).sort((a,b)=>a.name.localeCompare(b.name)).flatMap(e=>e.isDirectory()?sources(path.join(directory,e.name),suffix):e.isFile()&&e.name.endsWith(suffix)?[path.join(directory,e.name)]:[]);}
// The original inputs that owe a measurement: every corpus module except those
// on the exclusion list, which corpus.cjs checks here in every mode, and those
// on no list, which it admits only without a contract of their own. A tree
// without a corpus manifest has no list, so all of its modules are owed.
function owedOriginals(repository,fixtureRoot){
  const manifest=fs.existsSync(path.join(fixtureRoot,lists.accepted.manifest))?loadManifest(fixtureRoot):null;
  const excluded=new Set(manifest?[...validateExclusions(manifest,repository),...(manifest.contractDigests?unlistedModules(manifest,repository):[])]:[]);
  return sources(path.join(repository,'Solidity/Examples/Benchmark'),'.lean').map(file=>path.relative(repository,file).split(path.sep).join('/')).filter(input=>!excluded.has(input));
}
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
function assertBudgets(perFile,elapsedMs,load){
  assert.ok(perFile.length,'No benchmark Solidity sources');
  for(const file of perFile){
    assert.deepEqual(Object.keys(file.features).sort(),Object.keys(featureBudgets).sort(),'Every source must measure all eight editor features');
    for(const [name,r] of Object.entries(file.features)){
      assert.equal(r.samples,trialsPerFile,'Every feature needs 20 recorded samples');
      assert.equal(r.budgetMs,featureBudgets[name],'Feature budget cannot be overridden');
      assert.ok(Number.isFinite(r.p50Ms)&&r.p50Ms>=0&&r.p95Ms>=r.p50Ms,'Invalid latency distribution');
    }
  }
  const failed=perFile.flatMap(file=>Object.entries(file.features).filter(([,r])=>!Number.isFinite(r.p95Ms)||r.p95Ms>=r.budgetMs).map(([name,r])=>({file:file.file,name,...(file.load?{load:file.load}:{}),...r})));
  assert.ok(Number.isFinite(elapsedMs)&&elapsedMs>=0&&elapsedMs<batchLimitMs,'Whole perf run, or each batch of it, must be under two minutes');
  assert.deepEqual(failed,[],'p95 latency budget exceeded'+(load?' ('+loadText(load)+')':'')+'; diagnostics: vscode/src/lsp-server.cjs SolidityService.schedule/analyze and vscode/src/lsp-worker.cjs execute -> scripts/solc-ast.mjs compileFixture');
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
// ---- Load mode and tested head -------------------------------------------
// A row is `serial` only when its input was measured alone; `concurrent` rows
// were measured while other inputs ran in sibling workers. Nothing converts
// one into the other.
const processesPerWorker=2; // harness process (client + in-process server) and its compiler child
function loadText(load){return load.mode==='concurrent'?'measured under concurrent load of '+load.workers+' workers; not serial latencies':'serial, one input at a time';}
function loadLabel({workers,requestedWorkers,peak,loadavgStart,loadavgEnd=os.loadavg()}){
  assert.ok(Number.isSafeInteger(workers)&&workers>=1,'worker count');
  const concurrent=workers>1;
  // A concurrent label must describe load that really existed.
  if(concurrent)assert.ok(Number.isSafeInteger(peak)&&peak>=2,'Concurrent label needs at least two inputs measured at the same time');
  else assert.equal(peak,1,'Serial label needs one input at a time');
  const load={mode:concurrent?'concurrent':'serial',workers,...(requestedWorkers===undefined?{}:{requestedWorkers}),
    cores:os.availableParallelism(),processesPerWorker,observedPeakConcurrency:peak,loadavgStart,loadavgEnd};
  load.statement=concurrent?'Latencies '+loadText(load)+' (at most '+peak+' inputs were measured at once; each row records its own least and most). Each worker measures one input at a time on its own event loop, client and in-process server together as in the serial run; '+
    'workers, their compiler children and GC threads compete for '+load.cores+' cores, and the 100 ms debounce timer and synchronous fingerprint drift with that load.':
    'Latencies measured '+loadText(load)+', in one process with one compiler child.';
  return load;
}
// The commit alone does not identify a dirty tree, so the source fingerprint
// (same inputs the server's generation uses) is recorded with it.
function headLabel(root,sourceFingerprint){
  try{
    const git=args=>execFileSync('git',args,{cwd:root,encoding:'utf8',stdio:['ignore','pipe','ignore']});
    if(fs.realpathSync(git(['rev-parse','--show-toplevel']).trim())!==fs.realpathSync(root))return {commit:null,dirty:null,reason:'repository root is not a git work tree',sourceFingerprint};
    // Porcelain status lists untracked files too.
    return {commit:git(['rev-parse','HEAD']).trim(),dirty:git(['status','--porcelain']).trim()!=='',sourceFingerprint};
  }catch{return {commit:null,dirty:null,reason:'git head unavailable',sourceFingerprint};}
}
function headText(head){return 'head '+(head.commit?head.commit.slice(0,12)+(head.dirty?'+dirty':''):'unknown');}
// How many inputs were being measured at once, per input: the least and the
// most over its own measuring interval. Intervals are wall-clock [start,end).
function overlap(intervals){
  for(const i of intervals)assert.ok(Number.isFinite(i.startedAt)&&Number.isFinite(i.finishedAt)&&i.finishedAt>=i.startedAt,'Invalid measuring interval');
  const inFlight=t=>intervals.filter(j=>j.startedAt<=t&&(t<j.finishedAt||j.startedAt===j.finishedAt&&t===j.startedAt)).length;
  const rows=intervals.map(i=>{
    const counts=[i.startedAt,...intervals.flatMap(j=>[j.startedAt,j.finishedAt]).filter(t=>t>i.startedAt&&t<i.finishedAt)].map(inFlight);
    return {min:Math.min(...counts),max:Math.max(...counts)};
  });
  return {rows,peak:Math.max(0,...rows.map(r=>r.max))};
}
// Outcomes arrive in dispatch order, one per expected file. A worker that
// answers for another file, or with a wrong number of samples, is refused
// before anything is summarized.
function mergeMeasurements(expectedFiles,outcomes){
  assert.equal(outcomes.length,expectedFiles.length,'One measurement per dispatched input');
  const samples=Object.fromEntries(Object.keys(featureBudgets).map(name=>[name,[]])),perFile=[],diagnosticPhases=[];let backendCalls=0;
  outcomes.forEach((outcome,i)=>{
    assert.equal(outcome?.row?.file,expectedFiles[i],'Measurement returned for a different input than dispatched');
    assert.deepEqual(Object.keys(outcome.samples).sort(),Object.keys(featureBudgets).sort(),'Raw samples must cover all features');
    for(const [name,rows] of Object.entries(outcome.samples)){
      assert.ok(Array.isArray(rows)&&rows.length===trialsPerFile,'Every feature needs 20 recorded samples');samples[name].push(...rows);
    }
    assert.ok(Array.isArray(outcome.diagnosticPhases)&&outcome.diagnosticPhases.every(p=>p.file===expectedFiles[i]),'Diagnostic phases belong to the dispatched input');
    assert.ok(Number.isSafeInteger(outcome.backendCalls)&&outcome.backendCalls>=0,'backend call count');
    perFile.push(outcome.row);diagnosticPhases.push(...outcome.diagnosticPhases);backendCalls+=outcome.backendCalls;
  });
  return {samples,perFile,diagnosticPhases,backendCalls};
}
// Every row carries the mode it was measured in and the tested head.
function labelRows(perFile,diagnosticPhases,outcomes,load,head,beganWall){
  const lap=overlap(outcomes.map(o=>o.measuring));
  assert.equal(lap.peak,load.observedPeakConcurrency,'Load label must match the measured overlap');
  perFile.forEach((row,i)=>{
    row.load={mode:load.mode,workers:load.workers};row.head={commit:head.commit,dirty:head.dirty};
    row.concurrency={worker:outcomes[i].worker,pid:outcomes[i].pid,startedMs:outcomes[i].measuring.startedAt-beganWall,finishedMs:outcomes[i].measuring.finishedAt-beganWall,
      minInFlight:lap.rows[i].min,maxInFlight:lap.rows[i].max};
  });
  for(const phase of diagnosticPhases)phase.load={mode:load.mode,workers:load.workers};
}
function assertLabels(perFile,load,head){
  assert.ok(['serial','concurrent'].includes(load.mode)&&(load.mode==='serial')===(load.workers===1),'Load mode must agree with the worker count');
  for(const row of perFile){
    assert.deepEqual(row.load,{mode:load.mode,workers:load.workers},'Every row is labelled with the load mode');
    assert.deepEqual(row.head,{commit:head.commit,dirty:head.dirty},'Every row is labelled with the tested head');
    assert.ok(row.concurrency.maxInFlight<=load.workers&&(load.mode==='concurrent'||row.concurrency.maxInFlight===1),'A serial row cannot have been measured under concurrent load');
  }
}
// Prepared mode authenticates the complete mapping before selecting physical work.
// A subset smoke run is never original-corpus acceptance.
function discoverPrepared(repository=root,fixtureRoot=__dirname){
  const manifest=loadManifest(fixtureRoot),provenance=validate(manifest,repository,fixtureRoot);
  assert.equal(manifest.inputs.length,152,'Prepared corpus must preserve all 152 original inputs');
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
// Every original input once, by the one route its catalogs name: a v2 row if it
// has one, a v1 row if the v2 catalog lists the input under `workloadV1`, and its
// prepared fixture otherwise; that list names only inputs whose fixture the
// harness refuses. No route is tried after another one refused.
function discoverCorpus(repository=root,fixtureRoot=__dirname){
  const v1=discoverWorkloads(repository,fixtureRoot),v2=discoverWorkloadsV2(repository,fixtureRoot,v1);
  return {manifest:v1.baseline,provenance:v1.provenance,v1,v2,rows:v1.baseline.inputs.map(entry=>{
    const route=v2.rows.some(r=>r.input===entry.input)?'v2':v2.catalog.workloadV1.includes(entry.input)?'v1':'prepared';
    return {input:entry.input,route,fixture:entry.fixture===null?null:path.join(fixtureRoot,entry.fixture)};
  })};
}
function selectCorpus(discovery,only){
  const rows=only?discovery.rows.filter(r=>r.input===only):discovery.rows;assert.ok(rows.length,'unknown original selection');
  const missing=rows.filter(r=>r.route==='prepared'&&!r.fixture).map(r=>({input:r.input,reason:'no prepared physical fixture'}));
  if(missing.length)throw Object.assign(new Error('Unmet prepared-fixture prerequisites: '+JSON.stringify(missing)),{code:'UNMET_PREPARED_PREREQUISITES',missing});
  return rows.map(r=>{
    if(r.route==='prepared')return {input:r.input,file:r.fixture,route:r.route};
    const workload=(r.route==='v2'?selectWorkloadsV2(discovery.v2,r.input):selectWorkloads(discovery.v1,r.input))[0];
    return {input:r.input,file:workload.sourceFile,workload,route:r.route};
  });
}
// The SHA256 that the catalogs give the file a selected entry measures.
function selectedDigest(entry,{repository=root,fixtureRoot=__dirname,manifest}={}){
  // Contract v1 names a source by its root and path, v2 by its path alone.
  const at=s=>s.source?[sourceFile(repository,s.source)]:[path.resolve(repository,s.path),path.resolve(fixtureRoot,s.path)];
  const listed=entry.workload?entry.workload.sourcesAndHashes.filter(s=>at(s).includes(entry.file)).map(s=>s.sha256):
    manifest.inputs.filter(e=>e.input===entry.input).map(e=>e.fixtureSha256);
  assert.ok(listed.length===1&&/^[0-9a-f]{64}$/.test(listed[0]??''),'Measured source needs one catalog digest: '+entry.file);return listed[0];
}
// Batch `number` of the corpus: consecutive inputs in corpus order, so that the
// batches together are the corpus and no input can be moved to a faster batch.
function batchRows(rows,number){
  assert.ok(Number.isSafeInteger(number)&&number>=1&&number<=batchCount,'--batch takes a number from 1 to '+batchCount);
  const at=k=>Math.floor(k*rows.length/batchCount),batch=rows.slice(at(number-1),at(number));
  assert.ok(batch.length,'empty batch');return batch;
}
// The reports of all batches as one result. Nothing in a report is trusted: its
// selection, raw samples, summaries and time are checked again here.
function mergeBatches(selected,reports,relative=file=>path.relative(root,file)){
  assert.equal(reports.length,batchCount,'Every batch must have run');
  const [first]=reports,files=[],samples=Object.fromEntries(Object.keys(featureBudgets).map(name=>[name,[]]));
  reports.forEach((report,i)=>{
    const rows=batchRows(selected,i+1),expected=rows.map(r=>relative(r.file));
    assert.deepEqual([report?.batch?.number,report?.batch?.of],[i+1,batchCount],'Reports must be the batches in order');
    assert.equal(report.corpusMode,true,'A batch measures the corpus');
    assert.deepEqual(report.corpusSelections,JSON.parse(JSON.stringify(rows.map(({input,route,workload})=>({input,route,workload})))),'A batch must measure exactly its own inputs');
    assert.deepEqual(report.head,first.head,'Every batch must measure the same sources');
    assert.ok(first.batch.harness&&report.batch.harness===first.batch.harness,'Every batch must run the same harness');
    assert.deepEqual([report.load.mode,report.load.workers],[first.load.mode,first.load.workers],'Every batch must run under the same load mode');
    assertAccounting(report.files,expected,report.samples);assertLabels(report.files,report.load,report.head);
    assert.deepEqual(report.files.map(f=>f.sourceSha256),rows.map(r=>r.sha256),'A batch must measure the catalogued source bytes');
    assertBudgets(report.files,report.elapsedMs,report.load);
    files.push(...report.files);for(const name of Object.keys(samples))samples[name].push(...report.samples[name]);
  });
  assertAccounting(files,selected.map(r=>relative(r.file)),samples);
  return {files,samples,elapsedMs:reports.map(r=>r.elapsedMs)};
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
    // A v2 scenario takes its state from the declaration that its row binds.
    if(binding?.version!==2&&!hasSourceState(state)){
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
  const binding=workload?bindSelection(workload,index):null;
  // Resolve by full contract/signature, never by the first matching bare name.
  const matches=index.nodes.filter(n=>n.nodeType==='FunctionDefinition'&&index.parents.get(n)?.name===options.contract&&
    n.name+'('+n.parameters.parameters.map(p=>p.typeDescriptions.typeString).join(',')+')'===options.function);
  assert.equal(matches.length,1,'Injected backend needs an exact source function identity');
  const fn=matches[0],origin=index.origins.get(fn);
  const call=index.nodes.find(n=>{
    if(n.nodeType!=='FunctionCall'||n.expression?.referencedDeclaration!==fn.id||(binding&&n!==binding.call))return false;
    if(binding?.version===2)return true;
    const state=sourceState(index,fn,n);return hasSourceState(state);
  });
  assert.ok(call,'Injected backend needs a resolved positive call with eligible source-backed state');
  const state=binding?{arguments:binding.arguments,initialStorage:'Unavailable: workload initial state is not authenticated',storageAnnotationCount:0}:sourceState(index,fn,call);
  const declared=binding?.version===2;
  assert.equal(origin?.text,text,'Counterexample source text must match parsed index');
  if(origin.uri)assert.equal(origin.uri,pathToFileURL(file).href,'Counterexample source path must match parsed index');
  assert.ok(declared||hasSourceState(state),'No eligible source-backed counterexample state');
  // Use the supported uncertified transport envelope, without inventing a
  // certificate, axioms, or execution outcome. No direct verifier ran either.
  const counterexample=declared?{kind:'model-state',certified:false,goalKind:'fmlValid',...binding.counterexample,
    lines:['INJECTED backend transport test; starting state declared by the workload catalog (contract v2), not a verifier result',
      'No reachability of this state, execution or outcome is claimed']}:
  {kind:'model-state',certified:false,goalKind:'fmlValid',arguments:state.arguments,initialStorage:state.initialStorage,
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
// One in-process LSP server with its client, reused for every input it is
// given. The serial run owns one session; each concurrent worker owns one.
async function openSession({root,backendRoot,workloads,workloadByFile,began=performance.now()}){
  const incoming=new PassThrough(),outgoing=new PassThrough(),server=startServer(incoming,outgoing),rpc=new RpcPeer(outgoing,incoming);
  const samples=Object.fromEntries(Object.keys(featureBudgets).map(name=>[name,[]]));
  const waiters=new Set(),diagnosticPhases=[],compiling=new Map();let activeView,backendCalls=0,latestReport,editWork;
  rpc.onNotification('solidityLean/report',params=>{latestReport=params;activeView?.receive(params);});
  rpc.onNotification('solidityLean/status',params=>{if(params.state==='compiling')compiling.set(params.uri+':'+params.version,performance.now());});
  rpc.onNotification('textDocument/publishDiagnostics',params=>{for(const waiter of waiters)waiter(params);});
  const request=(method,params)=>rpc.request(method,params,{timeoutMs:5000});
  let startupMs;
  let recording=false;
  const measure=async(name,action)=>{const start=performance.now();const result=await action();if(recording)samples[name].push(performance.now()-start);return result;};
  const close=async()=>{
    try{activeView?.dispose();await request('shutdown',{});}finally{rpc.close();server.peer.close();incoming.destroy();outgoing.destroy();}
  };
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
  }catch(error){try{await close();}catch{}throw error;}
  const measureFile=async(file,expectedSha256)=>{
    const measuringStartedAt=wallNow(),phasesBefore=diagnosticPhases.length,callsBefore=backendCalls;
    const before=Object.fromEntries(Object.entries(samples).map(([k,v])=>[k,v.length]));
    // The bytes read here are the ones measured, so they are checked here and not
    // only when the selection was made.
    const bytes=fs.readFileSync(file),sourceSha256=createHash('sha256').update(bytes).digest('hex');
    assert.equal(sourceSha256,expectedSha256,'Measured bytes differ from the selected source: '+file);
    let text=bytes.toString('utf8'),version=1;const originalText=text,workload=workloadByFile.get(file),uri=pathToFileURL(file).href;
    const cold=performance.now();
    rpc.notify('textDocument/didOpen',{textDocument:{uri,languageId:'solidity',version,text}});
    const ref=()=>({uri,version});
    const symbols=await request('textDocument/documentSymbol',{textDocument:ref()});assert.ok(symbols.length,'real compiler symbols');
    const coldAnalysisMs=performance.now()-cold;
    const doc=server.service.docs.get(uri),index=doc.index;
    let adapted,binding=null;
    try{binding=workload?bindSelection(workload,index):null;adapted=adaptFunctional(index,text,binding);}catch(error){error.message=file+': '+error.message;throw error;}
    const {fn,parent,signature,point,signaturePoint}=adapted;
    const options={contract:parent.name,function:signature,counterexamples:true};
    activeView=view(rpc,uri,text,index.nodeRange(fn).start,{beside:workload?.contractVersion===2,treeOnly:binding?.treeOnly===true});
    const verify=()=>request('solidityLean/verify',{textDocument:ref(),options});
    const firstVerifyStart=performance.now();
    const first=await verify();assert.equal(first.results[0].status,'refuted');assert.ok(latestReport);
    const firstVerifyMs=performance.now()-firstVerifyStart;
    const firstViewStart=performance.now();
    const firstShown=await activeView.show();
    const firstViewMs=performance.now()-firstViewStart;
    if(workload?.contractVersion===2)assertDeclaredStateViewEvidence(firstShown,bindSelection(workload,index),index);
    else if(workload)assertWorkloadViewEvidence(firstShown,viewEvidence(index,fn,first.results[0]),text,bindSelection(workload,index));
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
      if(workload?.contractVersion===2)assertDeclaredStateViewEvidence(shown,bindSelection(workload,doc.index),doc.index);
      else if(workload)assertWorkloadViewEvidence(shown,viewEvidence(doc.index,doc.index.declarations.get(fn.id),result),text,bindSelection(workload,doc.index));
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
        assert.throws(()=>bindSelection(workload,doc.index),/snapshot mismatch|hash mismatch/);
        // This edit is not a sample: the verify request analyzes the restored
        // version at once, so the idle debounce wait of an edit is not repeated.
        // Its compiled diagnostics are still awaited and its bytes rebound.
        const restored=version+1;
        const published=notificationTiming({waiters,accept:p=>p.uri===uri&&p.version===restored&&!!doc.compiled,
          send:()=>rpc.notify('textDocument/didChange',{textDocument:{uri,version:restored},contentChanges:[{text:originalText}]})});
        text=originalText;version=restored;shift=0;activeView.update(text,version,selection);
        // Both are awaited together so that neither failure is left unhandled.
        const [receipt]=await Promise.all([published,verify()]);
        assert.equal(receipt.params.sourceHash,hash(originalText),'restored diagnostics identify the original source');
        bindSelection(workload,doc.index);
      }else await verify(); // restore current report outside language-service measurements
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
    const recorded=Object.fromEntries(Object.entries(samples).map(([k,v])=>[k,v.slice(before[k])]));
    const row={file:path.relative(root,file),sourceSha256,coldAnalysisMs,brokenControlMs,firstVerifyMs,firstViewMs,features:summarize(recorded)};
    activeView.dispose();activeView=null;rpc.notify('textDocument/didClose',{textDocument:{uri}});
    return {row,samples:recorded,diagnosticPhases:diagnosticPhases.slice(phasesBefore),backendCalls:backendCalls-callsBefore,
      measuring:{startedAt:measuringStartedAt,finishedAt:wallNow()},worker:0,pid:process.pid};
  };
  return {measureFile,close,startupMs,get serviceDirectory(){return server.service.directory;}};
}
// Wall-clock milliseconds that cannot step backwards within a process, comparable across workers.
const wallNow=()=>performance.timeOrigin+performance.now();
const sha256File=file=>createHash('sha256').update(fs.readFileSync(file)).digest('hex');
const selectionDigest=selection=>hash(JSON.stringify(selection));
// Inputs run in `workers` pool processes, first come first served in corpus
// order. Any failure stops the run: no retry, and the remaining inputs are
// cancelled. Results come back in dispatch order.
async function measureConcurrently({root,perfRoot,backendRoot,workloads,files,digestByFile,workloadByFile,workers,deadline}){
  fs.mkdirSync(path.join(root,'.lake'),{recursive:true});
  const directory=fs.mkdtempSync(path.join(root,'.lake/editor-perf-pool-')),serviceDirectories=new Set();
  // The grace covers each worker's own LSP shutdown, which retires its compiler child.
  const pool=new WorkerPool(root,directory,workers,{script:__filename,args:['--pool-worker'],retireGraceMs:8000});
  const abort=new AbortController();let failed=false,spawned=0;
  const fail=()=>{if(!failed){failed=true;abort.abort();}};
  // The wrapper's timeout signals only this process: stop the workers and clean up before failing.
  const interrupted=()=>fail();
  for(const signal of ['SIGTERM','SIGINT'])process.once(signal,interrupted);
  try{
    const outcomes=await Promise.all(files.map(file=>{
      const workload=workloadByFile.get(file),dispatch={};
      const task={action:'measure',file,sha256:digestByFile.get(file),workloads,perfRoot,backendRoot,
        ...(workload?{input:workload.input,contractVersion:workload.contractVersion??1,selectionDigest:selectionDigest(workload)}:{})};
      // The pool's deadline runs from enqueue, so give every input what is left of the time limit of this run or batch.
      return pool.run(task,{signal:abort.signal,timeoutMs:Math.max(1,deadline-performance.now()),onStart:info=>Object.assign(dispatch,info),
        onProgress:progress=>{if(progress.serviceDirectory)serviceDirectories.add(progress.serviceDirectory);}})
        .then(outcome=>{
          assert.equal(outcome.pid,dispatch.pid,'Measurement must come from the worker it was dispatched to');
          return {...outcome,worker:dispatch.worker};
        }).catch(error=>{
          fail();
          // The pool forwards only message and diagnostics; restore the harness fields.
          const detail=error.diagnostics;
          if(detail?.editorPerf){delete error.diagnostics;if(detail.code!==undefined)error.code=detail.code;if(detail.missing!==undefined)error.missing=detail.missing;error.workerStack=detail.stack;}
          throw error;
        });
    }));
    spawned=pool.spawned;
    return {outcomes,spawned};
  }finally{
    // Disposal is part of the run; after a failure its own errors must not hide the first one.
    try{await pool.dispose();}catch(error){if(!failed)throw error;}
    finally{
      for(const signal of ['SIGTERM','SIGINT'])process.removeListener(signal,interrupted);
      if(failed)for(const leftover of serviceDirectories)fs.rmSync(leftover,{recursive:true,force:true});
      fs.rmSync(directory,{recursive:true,force:true});
    }
  }
}
// The harness code, its catalogs and the Solidity it measures, which the source
// fingerprint does not cover: each batch loads them anew, so an edit during or
// between two batches must not go unnoticed.
function harnessDigest(directory=__dirname){
  const workloads=path.join(directory,'../editor-workloads');
  const files=[directory,...(fs.existsSync(workloads)?[workloads]:[])].flatMap(at=>['.cjs','.json','.sol'].flatMap(suffix=>sources(at,suffix))).sort();
  return hash(JSON.stringify(files.map(file=>[path.relative(directory,file),sha256File(file)])));
}
// One worker count for all batches: no batch has more workers than inputs, so the
// smallest batch bounds the count of every batch.
function batchWorkers(concurrent,inputs,cores=os.availableParallelism()){
  if(concurrent===false)return false;
  return Math.min(concurrent===true?cores:concurrent,...Array.from({length:batchCount},(_,i)=>batchRows(inputs,i+1).length));
}
// One batch in a process of its own, stopped at the same point as a single run was.
// A batch that had to be stopped has failed, whatever it still answers.
function spawnBatch(number,concurrent,{script=__filename,limitMs=batchLimitMs-3000}={}){
  const args=[script,'--corpus','--batch',String(number),...(concurrent===false?[]:concurrent===true?['--concurrent']:['--concurrent='+concurrent])];
  return new Promise((resolve,reject)=>{
    const child=spawn(process.execPath,args,{stdio:['ignore','pipe','inherit']}),chunks=[];let hard,stopped=false;
    const stop=()=>{stopped=true;child.kill('SIGTERM');hard??=setTimeout(()=>child.kill('SIGKILL'),1000);};
    const limit=setTimeout(stop,limitMs);
    for(const signal of ['SIGTERM','SIGINT'])process.once(signal,stop);
    child.stdout.on('data',chunk=>chunks.push(chunk));child.on('error',reject);
    child.on('close',(code,signal)=>{
      clearTimeout(limit);clearTimeout(hard);for(const name of ['SIGTERM','SIGINT'])process.removeListener(name,stop);
      let report;try{report=JSON.parse(Buffer.concat(chunks));}catch{}
      if(code===0&&!stopped&&report)resolve(report);
      else reject(Object.assign(new Error('Batch '+number+' of '+batchCount+' failed: '+(stopped?'stopped':signal?'ended by '+signal:code!==0?'exit '+code:'no report')),{report}));
    });
  });
}
// Any failing batch fails the run: no retry, and no later batch is started.
// Its wall time runs from the start of this process, through discovery, the start
// and end of every batch process, to the end of the final checks.
async function runBatches({concurrent=false}={},measureBatch=spawnBatch){
  // Taken before anything else, so that an edit during discovery is noticed too.
  const harness=harnessDigest(),sourceFingerprint=fingerprint(root,{sourcesOnly:true});
  const discovery=discoverCorpus(),selected=selectCorpus(discovery).map(e=>({...e,sha256:selectedDigest(e,{manifest:discovery.manifest})})),workers=batchWorkers(concurrent,selected),owed=owedOriginals(root,__dirname),reports=[];
  let merged;
  try{
    for(let number=1;number<=batchCount;number++)reports.push(await measureBatch(number,workers));
    merged=mergeBatches(selected,reports);
    assert.deepEqual(reports[0].head,headLabel(root,sourceFingerprint),'Sources changed during the run');
    assert.equal(fingerprint(root,{sourcesOnly:true}),sourceFingerprint,'Sources changed during the run');
    for(const digest of [reports[0].batch.harness,harnessDigest()])assert.equal(digest,harness,'The harness or a measured source changed during the run');
  }catch(error){
    // What was measured stays available, marked as a failure.
    console.log(JSON.stringify({schemaVersion:4,kind:'corpus-batches-failed',error:error.message,wallMs:performance.now(),requestedWorkers:concurrent,batches:reports,failedBatch:error.report}));delete error.report;throw error;
  }
  const {files,samples,elapsedMs}=merged,{head,load}=reports[0];
  const coverage=originalCoverage(owed,selected.map(r=>r.input),{equivalenceComplete:discovery.provenance.originalCoverageComplete===true});
  const label='['+(load.mode==='concurrent'?'concurrent, '+load.workers+' workers':'serial')+', '+headText(head)+']',total=elapsedMs.reduce((a,b)=>a+b,0),wallMs=performance.now();
  console.log(JSON.stringify({schemaVersion:4,kind:'corpus-batches',head,coverage,batchLimitMs,elapsedMs,wallMs,requestedWorkers:concurrent,files,results:summarize(samples),batches:reports}));
  console.error('coverage '+label+': measured '+coverage.measuredInputs+' of '+coverage.originalInputs+' original inputs in '+batchCount+' batches; '+coverage.statement);
  for(const name of Object.keys(featureBudgets)){
    const worst=files.reduce((a,b)=>b.features[name].p95Ms>a.features[name].p95Ms?b:a);
    console.error(name+' '+label+': worst p95='+worst.features[name].p95Ms.toFixed(2)+'ms budget<'+featureBudgets[name]+'ms '+worst.file);
  }
  console.error('batches '+label+': '+elapsedMs.map(ms=>(ms/1000).toFixed(1)+'s').join(' ')+', each budget<'+batchLimitMs/1000+'s; together '+(total/1000).toFixed(1)+'s; wall time of the whole check '+(wallMs/1000).toFixed(1)+'s');
}
async function run({prepared=false,workloads=false,corpusMode=false,batches=false,batch,only,concurrent=false,repositoryRoot=root,perfRoot=path.join(repositoryRoot,'vscode/test/perf'),backendRoot=repositoryRoot}={}){
  const root=repositoryRoot,corpus=path.join(root,'Solidity/Examples/Benchmark');
  assert.ok(!batches&&batch===undefined||corpusMode&&only===undefined&&!(batches&&batch!==undefined),'--batches and --batch need --corpus alone');
  if(batches){assert.ok(!prepared&&!workloads&&repositoryRoot===ownRoot,'--batches measures the corpus of this repository');return runBatches({concurrent});}
  assert.ok(prepared+workloads+corpusMode<=1,'--corpus, --workloads and --prepared are separate modes');
  assert.ok(concurrent===false||concurrent===true||Number.isSafeInteger(concurrent)&&concurrent>=1,'--concurrent takes a positive worker count');
  const inputs=only===undefined?null:[].concat(only);
  assert.ok(!inputs||inputs.length&&new Set(inputs).size===inputs.length,'--input values must be distinct');
  // Whole-run time starts here in both modes and ends after every worker and
  // server has shut down.
  const began=performance.now(),beganWall=performance.timeOrigin+began,loadavgStart=os.loadavg();
  // A batch takes both before discovery, so that an edit during it is noticed too.
  // Other modes first report missing inputs, also in a tree without the sources.
  const [harness,early]=batch===undefined?[]:[harnessDigest(perfRoot),fingerprint(backendRoot,{sourcesOnly:true})];
  const corpusDiscovery=corpusMode?discoverCorpus(root,perfRoot):null,workloadDiscovery=workloads?discoverWorkloads(root,perfRoot):null,discovery=corpusDiscovery??(workloadDiscovery?{manifest:workloadDiscovery.baseline,provenance:workloadDiscovery.provenance}:prepared?discoverPrepared(root,perfRoot):null);
  if(discovery)console.error(JSON.stringify({kind:'prepared-discovery',mapping:discovery.manifest.inputs,provenance:discovery.provenance,acceptance:'Preparatory only; injected backend transport evidence is not native verification or original-corpus equivalence'}));
  assert.ok(!inputs||prepared||workloads||corpusMode,'--input requires --prepared, --workloads or --corpus');
  const each=select=>inputs?inputs.flatMap(input=>select(input)):select(undefined);
  const selected=batch!==undefined?batchRows(selectCorpus(corpusDiscovery),batch):corpusDiscovery?each(input=>selectCorpus(corpusDiscovery,input)):workloadDiscovery?each(input=>selectWorkloads(workloadDiscovery,input)).map(w=>({file:w.sourceFile,workload:w})):discovery?each(input=>selectPrepared(discovery,input)):null;
  const owed=owedOriginals(root,perfRoot);
  // Reported in every mode: modules on no list owe nothing, but are never dropped silently.
  console.error(JSON.stringify({kind:'modules-without-contract',modules:unlistedModules(loadManifest(perfRoot),root)}));
  const workloadByFile=new Map((selected||[]).filter(e=>e.workload).map(e=>[e.file,e.workload]));
  const files=selected?selected.map(e=>e.file):sources(corpus);assert.ok(files.length,'No benchmark Solidity sources');
  const expectedFiles=files.map(file=>path.relative(root,file));
  // Catalogued digests where a catalog exists; otherwise the bytes at the start.
  const digestByFile=new Map(selected?selected.map(e=>[e.file,selectedDigest(e,{repository:root,fixtureRoot:perfRoot,manifest:discovery.manifest})]):files.map(file=>[file,sha256File(file)]));
  const requestedWorkers=concurrent===false?undefined:concurrent===true?os.availableParallelism():concurrent;
  // One input cannot be measured under concurrent load: it runs, and is labelled, serial.
  const workers=Math.min(requestedWorkers??1,files.length);
  const sourceFingerprint=early??fingerprint(backendRoot,{sourcesOnly:true}),head=headLabel(root,sourceFingerprint);
  assert.ok(workers===1||head.commit,'Concurrent rows need a tested git head: '+head.reason);
  let outcomes,startupMs,dispatchReadyMs,spawned=1,workerSessions;
  if(workers===1){
    const session=await openSession({root,backendRoot,workloads:workloads||corpusMode,workloadByFile,began});
    startupMs=session.startupMs;outcomes=[];
    try{for(const file of files)outcomes.push(await session.measureFile(file,digestByFile.get(file)));}
    finally{await session.close();}
  }else{
    // No single server start exists here: record when dispatch began; workerSessions has each worker's own startup.
    dispatchReadyMs=performance.now()-began;
    ({outcomes,spawned}=await measureConcurrently({root,perfRoot,backendRoot,workloads:workloads||corpusMode,files,digestByFile,workloadByFile,workers,deadline:began+batchLimitMs}));
    for(const outcome of outcomes)assert.equal(outcome.sourceFingerprint,sourceFingerprint,'Sources changed between the parent and a worker');
    workerSessions=[...new Map(outcomes.map(o=>[o.pid,{worker:o.worker,pid:o.pid,...o.session,inputs:outcomes.filter(x=>x.pid===o.pid).length}])).values()].sort((a,b)=>a.worker-b.worker);
  }
  assert.equal(fingerprint(backendRoot,{sourcesOnly:true}),sourceFingerprint,'Sources changed during the run');
  assert.equal(batch===undefined?undefined:harnessDigest(perfRoot),harness,'The harness or a measured source changed during the run');
  const elapsedMs=performance.now()-began;
  const {samples,perFile,diagnosticPhases,backendCalls}=mergeMeasurements(expectedFiles,outcomes);
  const load=loadLabel({workers:spawned,requestedWorkers,peak:overlap(outcomes.map(o=>o.measuring)).peak,loadavgStart});
  assert.ok(workers===1||spawned===workers,'Every requested worker must have run');
  labelRows(perFile,diagnosticPhases,outcomes,load,head,beganWall);assertLabels(perFile,load,head);
  const results=summarize(samples),label='['+(load.mode==='concurrent'?'concurrent, '+load.workers+' workers':'serial')+', '+headText(head)+']';
  assertAccounting(perFile,expectedFiles,samples);
  const rel=file=>path.relative(root,file).split(path.sep).join('/');
  const coverage=originalCoverage(owed,
    selected?selected.map(e=>e.input??e.workload.input):files.map(rel).map(file=>file.replace(/\.sol$/,'.lean')).filter(input=>fs.existsSync(path.join(root,input))),
    {subset:!!inputs||batch!==undefined,equivalenceComplete:discovery?discovery.provenance.originalCoverageComplete===true:true});
  console.error('coverage '+label+': measured '+coverage.measuredInputs+' of '+coverage.originalInputs+' original inputs; '+coverage.statement);
  console.log(JSON.stringify({schemaVersion:4,load,head,coverage,prepared:!!discovery,workloadMode:workloads,workloadSelections:workloads?selected.map(e=>e.workload):undefined,corpusMode,batch:batch===undefined?undefined:{number:batch,of:batchCount,harness},corpusSelections:corpusMode?selected.map(({input,route,workload})=>({input,route,workload})):undefined,subset:!!inputs||batch!==undefined,preparedMapping:discovery?.manifest.inputs,provenance:discovery?.provenance,startupMs,dispatchReadyMs,workerSessions,node:process.version,scope:'Selected physical inputs (prepared mode preserves full mapping separately);  real compiler and LSP byte framing; injected backend transport evidence, no verifier execution; VS Code API mock, no renderer timing; '+loadText(load),diagnosticsEndpoint:'client receipt of post-analysis diagnostics; awaitCompletionMs retains the former endpoint',warmups:1,trialsPerFile,files:perFile,backendCalls,elapsedMs,elapsedOrigin:'start of run() before discovery, to after all servers and workers shut down',samples,diagnosticPhases,results},null,2));
  for(const [name,r] of Object.entries(results))console.error(name+' '+label+': p50='+r.p50Ms.toFixed(2)+'ms p95='+r.p95Ms.toFixed(2)+'ms budget<'+r.budgetMs+'ms');
  console.error((batch===undefined?'whole run ':'batch '+batch+' of '+batchCount+' ')+label+': '+(elapsedMs/1000).toFixed(1)+'s budget<120s');
  assertBudgets(perFile,elapsedMs,load);
}
// Pool worker entry (forked by measureConcurrently with the pool's IPC
// protocol). One session per worker; inputs arrive one at a time. Any failure
// ends the worker, so a half-measured session never takes another input.
function poolWorker(){
  let session,sessionInfo,discovery,stopping=false,queue=Promise.resolve();const workloadByFile=new Map();
  const stop=code=>{
    if(stopping)return;stopping=true;
    setTimeout(()=>process.exit(1),6000).unref();
    Promise.resolve(session?.close()).then(()=>process.exit(code),()=>process.exit(1));
  };
  const measureTask=async task=>{
    const {root,file,workloads,perfRoot,backendRoot}=task,started=performance.now();
    assert.equal(task.action,'measure','unknown worker action');
    assert.equal(sha256File(file),task.sha256,'Worker input bytes differ from the dispatched input');
    if(task.input){
      // Selections are authenticated per process: repeat discovery here and
      // require the same selection the parent made.
      const v2=task.contractVersion===2;
      discovery??={v1:discoverWorkloads(root,perfRoot)};
      if(v2)discovery.v2??=discoverWorkloadsV2(root,perfRoot,discovery.v1);
      const selection=(v2?selectWorkloadsV2(discovery.v2,task.input):selectWorkloads(discovery.v1,task.input))[0];
      assert.equal(selection.sourceFile,file,'Worker selection names a different source');
      assert.equal(selectionDigest(selection),task.selectionDigest,'Worker selection differs from the dispatched selection');
      workloadByFile.set(file,selection);
    }
    if(!session){
      const discoveryMs=performance.now()-started;
      session=await openSession({root,backendRoot,workloads,workloadByFile});
      sessionInfo={discoveryMs,sessionStartupMs:session.startupMs};
    }
    process.send({id:task.id,progress:{serviceDirectory:session.serviceDirectory}});
    const outcome=await session.measureFile(file,task.sha256);
    return {...outcome,session:sessionInfo,sourceFingerprint:fingerprint(backendRoot,{sourcesOnly:true})};
  };
  process.on('message',task=>{
    if(task.action==='shutdown'){queue.then(()=>stop(0));return;}
    queue=queue.then(async()=>{
      if(stopping)return;
      try{const result=await measureTask(task);if(!stopping)process.send({id:task.id,result});}
      catch(error){
        const send=()=>new Promise(resolve=>process.send({id:task.id,error:{message:error.message,diagnostics:{editorPerf:true,code:error.code,missing:error.missing,stack:error.stack}}},resolve));
        if(!stopping&&process.connected)await send().catch(()=>{});
        stop(1);
      }
    });
  });
  process.on('disconnect',()=>stop(0));
  for(const signal of ['SIGTERM','SIGINT'])process.on(signal,()=>stop(0));
}
function cliOptions(args){
  const inputs=[];let concurrent;
  args.forEach((arg,i)=>{
    if(arg==='--input'){assert.ok(typeof args[i+1]==='string'&&!args[i+1].startsWith('--'),'--input needs an original input path');inputs.push(args[i+1]);}
    // --concurrent, --concurrent N or --concurrent=N; without N one worker per core.
    const count=arg==='--concurrent'?(/^[0-9]+$/.test(args[i+1]??'')?args[i+1]:true):arg.startsWith('--concurrent=')?arg.slice(13):undefined;
    if(arg==='--concurrent'&&count===true)assert.ok(args[i+1]===undefined||args[i+1].startsWith('--'),'--concurrent takes a positive worker count');
    if(count!==undefined){
      assert.equal(concurrent,undefined,'--concurrent given twice');
      assert.ok(count===true||/^[1-9][0-9]*$/.test(count)&&Number.isSafeInteger(Number(count)),'--concurrent takes a positive worker count');
      concurrent=count===true?true:Number(count);
    }
  });
  const batchAt=args.indexOf('--batch'),batches=args.includes('--batches');let batch;
  if(batchAt>=0){batch=Number(args[batchAt+1]);assert.ok(/^[1-9][0-9]*$/.test(args[batchAt+1]??'')&&batch<=batchCount&&args.lastIndexOf('--batch')===batchAt,'--batch takes a number from 1 to '+batchCount);}
  assert.ok(!batches&&batchAt<0||args.includes('--corpus')&&!inputs.length&&!(batches&&batchAt>=0),'--batches and --batch need --corpus alone');
  assert.ok(['--prepared','--workloads','--corpus'].filter(mode=>args.includes(mode)).length<=1,'--corpus, --workloads and --prepared are separate modes');
  return {prepared:args.includes('--prepared'),...(args.includes('--workloads')?{workloads:true}:{}),...(args.includes('--corpus')?{corpusMode:true}:{}),...(batches?{batches:true}:{}),...(batch===undefined?{}:{batch}),only:inputs.length>1?inputs:inputs[0],...(concurrent===undefined?{}:{concurrent})};
}
if(require.main===module&&process.argv.includes('--pool-worker')&&process.send)poolWorker();
else if(require.main===module)Promise.resolve().then(()=>run(cliOptions(process.argv.slice(2)))).catch(error=>{
  // Error inspection abbreviates nested ranges/arrays; retain a complete record
  // for consumers auditing unsupported fixture prerequisites.
  if(error.missing)console.error(JSON.stringify({kind:'unmet-prerequisites',code:error.code,message:error.message,missing:error.missing}));
  console.error(error);process.exitCode=1;
});
module.exports={sources,owedOriginals,originalCoverage,moved,percentile,summarize,assertBudgets,assertAccounting,loadLabel,loadText,headLabel,overlap,mergeMeasurements,labelRows,assertLabels,cliOptions,discoverPrepared,selectPrepared,discoverCorpus,selectCorpus,batchCount,batchRows,mergeBatches,runBatches,spawnBatch,harnessDigest,batchWorkers,selectedDigest,adaptFunctional,sourceLinkedResult,assertSourceLinkedResult,viewEvidence,run};
