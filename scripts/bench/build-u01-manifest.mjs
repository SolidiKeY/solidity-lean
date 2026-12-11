#!/usr/bin/env node
/** H4585 committed U01 suite manifest: every selected declaration in both modes.
 *
 * Builds on prepare-u01-sources.mjs (never re-selects or rewrites a source) and
 * the pinned compilers, then lists every FunctionDefinition of every selected
 * contract from the compiler AST. Each declaration appears in fast (`native`
 * marker) and certified mode with its expected verdict from the existing oracle,
 * or as incomplete with explicit reasons. Unsupported members stay listed;
 * inputs that do not compile stay listed with unknown declarations. This is a
 * manifest, not admission, verification, measurement or a baseline.
 *
 * Output is deterministic (no times, hosts or absolute paths); `--check FILE`
 * regenerates it and compares bytes against the committed copy.
 */
import fs from 'node:fs';
import path from 'node:path';
import {createRequire} from 'node:module';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';

const defaultRoot=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'../..');
export const MANIFEST_PATH='docs/benchmarks/u01-manifest.json';
/** Groups whose full declaration rows are committed; the upstream group is bulk (H44)
 * and is committed only as sha256 digests that a regeneration must reproduce. */
export const TABLE_GROUPS=['testsuite','velvet','typical-token','typical-vault','typical-multisig'];
export const BULK_GROUPS=['upstream-semantic'];
const sha=bytes=>createHash('sha256').update(bytes).digest('hex');
function need(condition,message){if(!condition)throw new Error(message);}

/** The two pinned compilers (scripts/solc-unit.mjs COMPILERS). SolKey sources take
 * the SolKey build.gradle pin that solc-ast.mjs admits; upstream archive members
 * take the upstream snapshot pin of solidity-upstream.mjs. */
export const ROUTES={
  solkey:{compiler:'0.8.34+commit.80d5c536.Emscripten.clang',
    invocation:'runSolidityTests (scripts/test-solidity.mjs) per declaration with contract and function; TestSuite with renaming {Triple:FixedTriple} as scripts/test-solidity.test.mjs; archive members from the verified upstream snapshot, generated Velvet sources from scripts/testsuite-performance.mjs',
    preamble:false},
  upstream:{compiler:'0.8.38+commit.1835d247.Emscripten.clang',
    invocation:'node scripts/solidity-upstream.mjs (semantic stage: withPreamble, evmVersion osaka, fixture pipelines)',
    preamble:true},
};
export const GROUP_ROUTE={testsuite:'solkey','typical-token':'solkey','typical-vault':'solkey',velvet:'solkey',
  'typical-multisig':'solkey','upstream-semantic':'upstream'};
/** Existing per-declaration oracles; nothing else yields an expected verdict.
 * TestSuite: tests/solkey/expected.tsv rows `taclets TestSuite NAME STATUS`.
 * Velvet: scripts/testsuite-performance.mjs asserts `proved` from the native
 * backend only, so it covers fast mode and leaves certified mode unestablished. */
export const ORACLE_FILE='tests/solkey/expected.tsv';
export function parseOracle(text){
  const rows=new Map();
  for(const line of text.split('\n')){
    const [area,contract,name,status]=line.split('\t');
    if(area!=='taclets'||contract!=='TestSuite')continue;
    need(!rows.has('TestSuite.'+name),'duplicate TestSuite oracle row: '+name);
    rows.set('TestSuite.'+name,status);
  }
  return rows;
}
const ORACLE_VERDICT={derived:'proved',refuted:'refuted'};
export const MODES=[{id:'fast',verification:'native',trust:'native verdict, never a theorem'},
  {id:'certified',verification:'certified',trust:'kernel-checked theorem with transitive axiom audit'}];

/** Standard JSON for one prepared record, following the route's existing settings.
 * Returns {input, compiledUnits, blocked} where blocked records an existing route refusal. */
export function standardInput(record,{withPreamble,evmCompatible,runtimePipelines,EVM}){
  const route=ROUTES[GROUP_ROUTE[record.group]];
  need(route,'no route for group '+record.group);
  const units=record.sourceUnits.map(unit=>({name:unit.name,
    text:Buffer.from(unit.bytesBase64,'base64').toString('utf8')}));
  const blocked=[];
  let pipelines=['legacy'], v1=false, evmVersion='osaka';
  if(route.preamble && record.settings){
    try{pipelines=runtimePipelines(record.settings);}catch(error){blocked.push('pipeline-setting: '+error.message);}
    // The route runs at osaka and refuses other constraints (kept in routeBlocked).
    // Declarations are still listed at the newest EVM the fixture admits.
    try{if(!evmCompatible(record.settings.EVMVersion)){
      blocked.push('upstream EVM constraint excludes osaka: '+record.settings.EVMVersion);
      evmVersion=[...EVM].reverse().find(evm=>evmCompatible(record.settings.EVMVersion,evm))??'osaka';
    }}
    catch(error){blocked.push('evm-setting: '+error.message);}
    v1=record.settings.ABIEncoderV1Only==='true';
  }
  // solc-ast.mjs compiles a SolKey file under its basename; upstream keeps fixture names.
  const compiledName=name=>route.preamble?name:name.split('/').pop();
  const sources={}, compiledUnits=[];
  for(const unit of units){
    const content=route.preamble?withPreamble(unit.text,v1):unit.text;
    const name=compiledName(unit.name);
    need(!Object.hasOwn(sources,name),'duplicate compiled unit name');
    sources[name]={content};
    compiledUnits.push({name:unit.name,compiledName:name,compiledSha256:sha(Buffer.from(content,'utf8'))});
  }
  const settings={viaIR:pipelines.length===1&&pipelines[0]==='viaIR',evmVersion,
    optimizer:{enabled:false,runs:200},libraries:{},remappings:[],outputSelection:{'*':{'':['ast']}}};
  return {route:GROUP_ROUTE[record.group],compiler:route.compiler,pipelines,blocked,compiledUnits,evmVersion,
    mainCompiledName:record.mainSource===null?null:compiledName(record.mainSource),
    input:{language:'Solidity',sources,settings}};
}

const docText=node=>typeof node?.documentation==='string'?node.documentation:node?.documentation?.text??'';
/** NatSpec @custom:key clause names, as the compiler delivered the documentation. */
export function customKeys(node){
  return [...docText(node).matchAll(/@custom:key\s+(\S+)/g)].map(match=>match[1]);
}
const typeOf=parameter=>parameter?.typeDescriptions?.typeString??null;
export function signature(node){
  const name=node.kind==='function'||node.kind==='freeFunction'?node.name:node.kind;
  return name+'('+(node.parameters?.parameters??[]).map(typeOf).join(',')+')';
}

/** Expected verdicts only from an existing oracle row for this exact declaration;
 * anything else (no row, `excluded`, `skip`, internal, bodiless, non-deployable,
 * argument-taking constructor) stays listed as incomplete with reasons. */
export function expectation(group,contract,node,testSuiteOracle=new Map()){
  const keys=customKeys(node), common=[];
  const perMode={fast:[],certified:[]};
  let oracle=null;
  if(group==='testsuite'){
    oracle=node.kind==='function'?testSuiteOracle.get(contract.name+'.'+node.name)??null:null;
    if(oracle===null)common.push('no-existing-oracle-row ('+ORACLE_FILE+')');
    else if(!ORACLE_VERDICT[oracle])common.push('existing-oracle-'+oracle+'-is-unmet-admission');
  }else if(group==='velvet'){
    oracle='proved (native, scripts/testsuite-performance.mjs)';
    perMode.certified.push('certified-oracle-not-established; the existing Velvet oracle is native only');
  }else if(group==='upstream-semantic')
    common.push('frontend-verdict-oracle-not-established; fixture expectations are EVM vectors, a separate claim');
  else common.push('frontend-verdict-oracle-not-established; no existing oracle for this contract');
  if(['internal','private'].includes(node.visibility))common.push('internal-declaration-has-no-standalone-verdict');
  if(keys.includes('skip')&&!common.some(r=>r.includes('-skip-')))common.push('existing-skip-annotation-is-unmet-admission');
  if(!node.implemented)common.push('declaration-without-body');
  if(contract.contractKind!=='contract'||contract.abstract)common.push('non-deployable-'+(contract.abstract?'abstract':contract.contractKind));
  if(node.kind==='constructor'&&(node.parameters?.parameters?.length??0)>0)
    common.push('constructor-shape-admission-pending (vu1c-u01-ctor-admission)');
  const verdict=group==='velvet'?'proved':ORACLE_VERDICT[oracle]??null;
  return {customKeys:keys,existingOracle:oracle,modes:Object.fromEntries(MODES.map(mode=>{
    const incomplete=[...common,...perMode[mode.id]];
    return [mode.id,{verification:mode.verification,expectedVerdict:incomplete.length?null:verdict,
      complete:incomplete.length===0,incomplete}];}))};
}

/** Every FunctionDefinition of every contract in every compiled unit, in AST order.
 * Overloads are separated by declaration id and signature, never by name alone.
 * Public getters and free functions are listed separately and never counted. */
export function declarationsOf(record,compiled,output,testSuiteOracle){
  const declarations=[], auxiliary=[];
  const selectedContracts=record.contracts==='all'||String(record.contracts).startsWith('all')?null:record.contracts;
  const seenContracts=new Set();
  for(const unit of compiled.compiledUnits){
    const ast=output.sources?.[unit.compiledName]?.ast;
    need(ast?.nodeType==='SourceUnit','missing AST for '+unit.compiledName);
    for(const top of ast.nodes){
      if(top.nodeType==='FunctionDefinition'){
        auxiliary.push({kind:'free-function',sourceUnit:unit.name,declarationId:top.id,name:top.name,signature:signature(top)});
        continue;
      }
      if(top.nodeType!=='ContractDefinition')continue;
      if(selectedContracts&&!selectedContracts.includes(top.name))continue;
      seenContracts.add(top.name);
      for(const node of top.nodes){
        if(node.nodeType==='VariableDeclaration'&&node.stateVariable&&node.visibility==='public'){
          auxiliary.push({kind:'public-getter',sourceUnit:unit.name,contract:top.name,contractId:top.id,
            declarationId:node.id,name:node.name,selector:node.functionSelector??null});
          continue;
        }
        if(node.nodeType!=='FunctionDefinition')continue;
        declarations.push({id:[record.inputId,unit.name,top.name,node.id].join('#'),
          sourceUnit:unit.name,contract:top.name,contractKind:top.contractKind,contractAbstract:!!top.abstract,
          contractId:top.id,declarationId:node.id,kind:node.kind,name:node.name,signature:signature(node),
          selector:node.functionSelector??null,visibility:node.visibility,stateMutability:node.stateMutability,
          implemented:!!node.implemented,parameterCount:node.parameters?.parameters?.length??0,
          src:node.src,...expectation(record.group,top,node,testSuiteOracle)});
      }
    }
  }
  const missingContracts=selectedContracts?selectedContracts.filter(name=>!seenContracts.has(name)):[];
  return {declarations,auxiliary,missingContracts};
}

/** One manifest input row per prepared record; failures stay rows with reasons. */
export function inputRow(record,{compile,adapters,testSuiteOracle}){
  const row={inputId:record.inputId,group:record.group,sourceKind:record.sourceKind,
    path:record.path??null,archive:record.archive??null,member:record.member??null,
    originalFunctionName:record.originalFunctionName??null,contracts:record.contracts,declarations:record.declarations,
    sourceSha256:record.raw?.sha256??record.expectedHash,bytes:record.raw?.bytes??record.expectedBytes??null,
    preparation:record.status,mainSource:record.mainSource,
    units:(record.sourceUnits??[]).map(unit=>({name:unit.name,sha256:unit.sha256,bytes:unit.bytes})),
    externalSources:record.externalSources??[],settings:record.settings,
    fixtureExpectations:record.fixtureExpectations===null?null:{count:record.fixtureExpectations.length,
      sha256:sha(Buffer.from(JSON.stringify(record.fixtureExpectations),'utf8'))},
    route:GROUP_ROUTE[record.group],compiler:ROUTES[GROUP_ROUTE[record.group]].compiler,pipelines:null,listingEvmVersion:null,
    routeBlocked:[],status:null,diagnostics:[],declarationsKnown:false,missingContracts:[],
    declarationRows:[],auxiliary:[]};
  if(record.status!=='prepared'){row.status='preparation-'+record.status;row.diagnostics=record.errors.map(e=>e.message);return row;}
  const compiled=standardInput(record,adapters);
  row.pipelines=compiled.pipelines;row.routeBlocked=compiled.blocked;row.listingEvmVersion=compiled.evmVersion;
  row.units=row.units.map((unit,i)=>({...unit,compiledName:compiled.compiledUnits[i].compiledName,
    compiledSha256:compiled.compiledUnits[i].compiledSha256}));
  let output;
  try{output=compile(compiled.compiler,compiled.input);}
  catch(error){row.status='compiler-execution-error';row.diagnostics=[String(error.message)];return row;}
  const errors=(output.errors??[]).filter(e=>e.severity==='error');
  if(errors.length){row.status='compile-error';row.diagnostics=errors.map(e=>e.formattedMessage??e.message);return row;}
  try{
    const found=declarationsOf(record,compiled,output,testSuiteOracle);
    row.declarationRows=found.declarations;row.auxiliary=found.auxiliary;row.missingContracts=found.missingContracts;
    row.declarationsKnown=found.missingContracts.length===0;
    row.status=row.declarationsKnown?'listed':'selected-contract-missing';
  }catch(error){row.status='ast-error';row.diagnostics=[String(error.message)];}
  return row;
}

export function summarize(inputs){
  const groups={};
  for(const row of inputs){
    const g=groups[row.group]??={inputs:0,inputsListed:0,inputsWithUnknownDeclarations:0,declarations:0,auxiliary:0,
      modes:Object.fromEntries(MODES.map(m=>[m.id,{complete:0,incomplete:0}]))};
    g.inputs++;g.declarations+=row.declarationRows.length;g.auxiliary+=row.auxiliary.length;
    if(row.declarationsKnown)g.inputsListed++;else g.inputsWithUnknownDeclarations++;
    for(const d of row.declarationRows)for(const m of MODES)g.modes[m.id][d.modes[m.id].complete?'complete':'incomplete']++;
  }
  const total={inputs:0,declarations:0,inputsWithUnknownDeclarations:0};
  for(const g of Object.values(groups)){total.inputs+=g.inputs;total.declarations+=g.declarations;
    total.inputsWithUnknownDeclarations+=g.inputsWithUnknownDeclarations;}
  return {groups,total};
}

export function buildManifest(preparation,{compile,adapters,builderSha256,compilers,oracle=null}){
  need(preparation.kind==='u01-source-preparation'&&preparation.preparationComplete===true,
    'source preparation must be complete; never build a manifest over a partial selection');
  const testSuiteOracle=oracle?parseOracle(oracle.text):new Map();
  const inputs=preparation.records.map(record=>inputRow(record,{compile,adapters,testSuiteOracle}));
  const ids=inputs.flatMap(row=>row.declarationRows.map(d=>d.id));
  need(new Set(ids).size===ids.length,'duplicate declaration identity');
  const summary=summarize(inputs);
  return {kind:'u01-suite-manifest',version:1,
    approval:{decision:'H4585',proposal:preparation.proposal,
      note:'docs/benchmarks/u01-proposal.json keeps its historical pending metadata; it does not supersede H4585.'},
    accepted:false,admission:'not-run',verification:'not-run',baseline:'not-measured',
    builder:{path:'scripts/bench/build-u01-manifest.mjs',sha256:builderSha256,
      command:'node scripts/bench/build-u01-manifest.mjs --snapshot-dir DIR --soljson-dir DIR --out FILE'},
    adapters:preparation.adapters,oracles:oracle?[{path:ORACLE_FILE,sha256:oracle.sha256,group:'testsuite'}]:[],compilers,routes:ROUTES,modes:MODES,
    selectionRule:preparation.selectionRule,groups:preparation.groups,
    denominator:'every declaration row of every input, in each mode; inputs with unknown declarations are incomplete, never zero',
    complete:summary.total.inputsWithUnknownDeclarations===0&&inputs.every(row=>row.declarationRows.every(d=>MODES.every(m=>d.modes[m.id].complete))),
    summary,inputs};
}

/** Deterministic bytes: one-space JSON, trailing newline. */
export const serialize=manifest=>JSON.stringify(manifest,null,1)+'\n';
const compact=value=>JSON.stringify(value);

/** Row id: inputId#units[unit].name#contracts[contractId].name#declarationId. */
export const TABLE_COLUMNS=['unit','contractId','declarationId','kind','name','signature','selector','visibility',
  'stateMutability','implemented','customKeys','existingOracle',
  'fastExpected','fastIncomplete','certifiedExpected','certifiedIncomplete'];
export function tableRow(d,unitIndex){
  return [unitIndex.get(d.sourceUnit),d.contractId,d.declarationId,d.kind,d.name,d.signature,d.selector,d.visibility,
    d.stateMutability,d.implemented,d.customKeys,d.existingOracle,
    d.modes.fast.expectedVerdict,d.modes.fast.incomplete,d.modes.certified.expectedVerdict,d.modes.certified.incomplete];
}
function tableInput(row){
  const unitIndex=new Map(row.units.map((unit,i)=>[unit.name,i]));
  const contracts={};
  for(const d of row.declarationRows)contracts[d.contractId]??={name:d.contract,kind:d.contractKind,abstract:d.contractAbstract,unit:unitIndex.get(d.sourceUnit)};
  return {inputId:row.inputId,group:row.group,sourceKind:row.sourceKind,path:row.path,
    archive:row.archive,member:row.member,originalFunctionName:row.originalFunctionName,selectedContracts:row.contracts,
    sourceSha256:row.sourceSha256,bytes:row.bytes,mainSource:row.mainSource,units:row.units,route:row.route,
    compiler:row.compiler,status:row.status,declarationsKnown:row.declarationsKnown,diagnostics:row.diagnostics,
    missingContracts:row.missingContracts,auxiliary:row.auxiliary,contracts,
    declarationRows:row.declarationRows.map(d=>tableRow(d,unitIndex))};
}
export const tablePath=group=>`docs/benchmarks/u01-manifest-${group}.json`;

/** The digest of one group's full input rows in the regenerated manifest. */
export const groupDigest=(manifest,group)=>sha(Buffer.from(serialize(manifest.inputs.filter(row=>row.group===group)),'utf8'));

/** Committed declaration tables of the non-bulk groups, one file per group:
 * every input and every declaration row in both modes. */
export function tablesOf(manifest){
  return Object.fromEntries(TABLE_GROUPS.map(group=>[tablePath(group),serializeTable({
    kind:'u01-suite-manifest-declarations',version:1,index:MANIFEST_PATH,group,columns:TABLE_COLUMNS,
    inputs:manifest.inputs.filter(row=>row.group===group).map(tableInput)})]));
}

/** Compact one-row-per-line rendering keeps each table reviewable and under the size limit. */
export function serializeTable(table){
  const {inputs,...head}=table;
  const lines=inputs.map(row=>{const {declarationRows,...rest}=row;
    return ' '+compact(rest).slice(0,-1)+',"declarationRows":['+(declarationRows.length?'\n':'')+
      declarationRows.map(r=>'  '+compact(r)).join(',\n')+']}';});
  return compact(head).slice(0,-1)+',"inputs":[\n'+lines.join(',\n')+'\n]}\n';
}

/** Committed index (H44 sha256 manifest): identities, counts, exceptions and
 * digests; the bulk upstream rows are regenerated by the builder, never committed. */
export function indexOf(manifest,tables){
  const {inputs,...header}=manifest;
  const reasons={};
  for(const row of inputs)for(const d of row.declarationRows)for(const m of MODES)
    for(const reason of d.modes[m.id].incomplete){const g=reasons[row.group]??={};const k=m.id+': '+reason;g[k]=(g[k]??0)+1;}
  const full=serialize(manifest);
  return {...header,
    files:{index:MANIFEST_PATH,
      tables:Object.entries(tables).map(([file,text])=>({path:file,sha256:sha(Buffer.from(text,'utf8')),bytes:Buffer.byteLength(text)})),
      bulk:{groups:BULK_GROUPS,regenerate:manifest.builder.command+' --check',
        fullManifestSha256:sha(Buffer.from(full,'utf8')),fullManifestBytes:Buffer.byteLength(full)}},
    groupDigests:Object.fromEntries(Object.keys(manifest.summary.groups).map(group=>[group,groupDigest(manifest,group)])),
    incompleteReasons:reasons,
    exceptions:inputs.filter(row=>row.status!=='listed'||row.routeBlocked.length).map(row=>({inputId:row.inputId,
      status:row.status,routeBlocked:row.routeBlocked,listingEvmVersion:row.listingEvmVersion,
      diagnostics:row.diagnostics.map(text=>text.split('\n')[0])}))};
}

/** Every committed file the regeneration determines, path -> exact text. */
export function committedFiles(manifest){
  const tables=tablesOf(manifest);
  return {[MANIFEST_PATH]:serialize(indexOf(manifest,tables)),...tables};
}

/** Consumers: compare a regenerated manifest with committed texts (path -> text or null). */
export function verifyAgainstCommitted(manifest,read){
  return Object.entries(committedFiles(manifest)).filter(([file,text])=>read(file)!==text)
    .map(([file])=>file+' differs from regeneration');
}

export function loadCompilers(directory,pins){
  const loaded=new Map();
  for(const pin of pins){
    const file=path.join(directory,pin.file);
    need(fs.existsSync(file),'missing pinned compiler '+pin.file+' (download it from binaries.soliditylang.org/bin)');
    need(sha(fs.readFileSync(file))===pin.sha256,'compiler SHA-256 mismatch: '+pin.file);
    const solc=createRequire(import.meta.url)(file);
    need(solc.cwrap('solidity_version','string',[])()===pin.version,'compiler version mismatch: '+pin.file);
    const raw=solc.cwrap('solidity_compile','string',['string','number','number']);
    loaded.set(pin.version,input=>JSON.parse(raw(JSON.stringify(input),0,0)));
  }
  return (version,input)=>{const run=loaded.get(version);need(run,'compiler not loaded: '+version);return run(input);};
}

async function main(args){
  if(args.includes('--help')){
    console.log('Usage: build-u01-manifest.mjs --snapshot-dir DIR --soljson-dir DIR [--out FULL.json] [--write-committed | --check]');
    console.log('--write-committed rewrites '+MANIFEST_PATH+' and its per-group tables; --check regenerates and compares them.');
    console.log('Manifest only; never admission, verification, measurement or a baseline.');return 0;
  }
  const options={};
  for(let i=0;i<args.length;i++){
    if(['--write-committed','--check'].includes(args[i])){need(!Object.hasOwn(options,args[i]),'duplicate option');options[args[i]]=true;continue;}
    need(['--snapshot-dir','--soljson-dir','--out'].includes(args[i]),'unknown option: '+args[i]);
    need(args[i+1]&&!args[i+1].startsWith('--'),'missing option value');
    need(!Object.hasOwn(options,args[i]),'duplicate option');options[args[i]]=args[++i];
  }
  need(options['--snapshot-dir']&&options['--soljson-dir'],'snapshot and compiler directories required');
  need(!(options['--write-committed']&&options['--check']),'--write-committed and --check exclude each other');
  need(options['--out']||options['--write-committed']||options['--check'],'nothing to do');
  const root=defaultRoot;
  const {prepareSources}=await import(pathToFileURL(path.join(root,'scripts/bench/prepare-u01-sources.mjs')).href);
  const upstream=await import(pathToFileURL(path.join(root,'scripts/solidity-upstream.mjs')).href);
  const {COMPILERS}=await import(pathToFileURL(path.join(root,'scripts/solc-unit.mjs')).href);
  const preparation=await prepareSources({repoRoot:root,snapshotDirectory:options['--snapshot-dir']});
  const pins=COMPILERS.filter(pin=>Object.values(ROUTES).some(route=>route.compiler===pin.version));
  need(pins.length===Object.keys(ROUTES).length,'route compiler is not a repository pin');
  const compile=loadCompilers(path.resolve(options['--soljson-dir']),pins);
  const oracleBytes=fs.readFileSync(path.join(root,ORACLE_FILE));
  const manifest=buildManifest(preparation,{compile,adapters:upstream,oracle:{text:oracleBytes.toString('utf8'),sha256:sha(oracleBytes)},
    builderSha256:sha(fs.readFileSync(fileURLToPath(import.meta.url))),
    compilers:pins.map(({version,file,sha256})=>({version,file,sha256}))});
  const fullBytes=serialize(manifest);
  const report={kind:manifest.kind,fullManifestSha256:sha(Buffer.from(fullBytes,'utf8')),complete:manifest.complete,total:manifest.summary.total};
  let status=0;
  if(options['--out']){
    const output=path.resolve(options['--out']);
    const relative=path.relative(root,output);
    need(relative.startsWith('..'+path.sep)||path.isAbsolute(relative)||relative.startsWith('.lake'+path.sep),
      'the full (bulk) manifest belongs outside the code tree or in .lake');
    fs.mkdirSync(path.dirname(output),{recursive:true});fs.writeFileSync(output,fullBytes);report.output=output;
  }
  const files=committedFiles(manifest);
  if(options['--write-committed']){
    for(const [file,text] of Object.entries(files))fs.writeFileSync(path.join(root,file),text);
    report.wrote=Object.keys(files);
  }
  if(options['--check']){
    report.problems=verifyAgainstCommitted(manifest,file=>{
      try{return fs.readFileSync(path.join(root,file),'utf8');}catch{return null;}});
    if(report.problems.length)status=1;
  }
  console.log(JSON.stringify(report));
  return status;
}
if(process.argv[1]&&path.resolve(process.argv[1])===fileURLToPath(import.meta.url)){
  try{process.exitCode=await main(process.argv.slice(2));}catch(error){console.error(error.message);process.exitCode=2;}
}
