#!/usr/bin/env node
/** H4585 source preparation only: NOT an accepted executable manifest.
 * No compiler, declaration discovery, admission, verdict, proof or measurement.
 * Raw inputs are retained byte-for-byte; only the existing approved adapters
 * split upstream fixtures and generate Velvet sources. Parsing failure is a row,
 * never an exclusion. Source units below are parser outputs, not rewritten files.
 */
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';

export const PROPOSAL_SHA256='b8f4392694b87a0bcf4183228e5028d4727a956fc087c315a8c1c92c8b91433f';
const proposalPath='docs/benchmarks/u01-proposal.json';
const groups=['testsuite','upstream-semantic','velvet','typical-token','typical-vault','typical-multisig'];
const defaultRoot=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'../..');
export const sha256=bytes=>createHash('sha256').update(bytes).digest('hex');
const failure=(stage,error)=>({stage,message:String(error?.message??error),code:error?.code??null});
function require(condition,message){if(!condition)throw new Error(message);}
function utf8(bytes){return new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(bytes);}
function payload(bytes){return {sha256:sha256(bytes),bytes:bytes.length,bytesBase64:bytes.toString('base64')};}

/** A pure boundary around the existing parser. Exact original bytes survive even
 * when its parser-derived units normalize the final newline or reject a fixture.
 * expectedHash/expectedBytes bind the proposal or verified snapshot selection.
 */
export function prepareSource(selection,{readBytes,parseFixture,externalSourceReader}){
  const row={...selection,status:'unprepared',raw:null,sourceUnits:null,settings:null,
    fixtureExpectations:null,mainSource:null,externalSources:null,errors:[]};
  let bytes;
  try{bytes=readBytes(selection);require(Buffer.isBuffer(bytes),'source reader must return bytes');}
  catch(error){row.status='read-error';row.errors.push(failure('read',error));return row;}
  row.raw=payload(bytes);
  if(row.raw.sha256!==selection.expectedHash ||
      (selection.expectedBytes!==undefined && row.raw.bytes!==selection.expectedBytes)){
    row.status='identity-error';row.errors.push(failure('source-identity',new Error('selected source bytes do not match recorded identity')));return row;
  }
  let text;
  try{text=utf8(bytes);}catch(error){row.status='decode-error';row.errors.push(failure('utf8',error));return row;}
  try{
    if(selection.sourceKind==='upstream-fixture'){
      const parsed=parseFixture(text,externalSourceReader?{readExternalSource:externalSourceReader(selection)}:{});
      require(parsed.sources instanceof Map,'existing fixture parser must return a source Map');
      row.sourceUnits=[...parsed.sources].map(([name,source])=>({name,...payload(Buffer.from(source,'utf8'))}));
      row.settings=parsed.settings;
      row.fixtureExpectations=parsed.expectations;
      row.mainSource=parsed.mainSource;
      row.externalSources=parsed.externalSources?[...parsed.externalSources].map(([name,identity])=>({name,...identity})):[];
    }else{
      row.sourceUnits=[{name:selection.unitName,...payload(bytes)}];
      row.settings=null;row.fixtureExpectations=null;row.mainSource=selection.unitName;
    }
    row.status='prepared';
  }catch(error){row.status='parse-error';row.sourceUnits=null;row.settings=null;row.fixtureExpectations=null;
    row.mainSource=null;row.externalSources=null;row.errors.push(failure('existing-fixture-parser',error));}
  return row;
}

/** Exhaust the selected records without filtering failed reads or parser errors. */
export function prepareSelections(selections,dependencies){
  const seen=new Set();
  return selections.map(selection=>{
    require(!seen.has(selection.inputId),'duplicate selected source identity');seen.add(selection.inputId);
    return prepareSource(selection,dependencies);
  });
}

/** Source-level selection from the frozen proposal and verified snapshot. The
 * named contracts and declarations="all" are retained, never expanded by regex.
 */
export function selectedSources(proposal,snapshot,velvetRows){
  require(JSON.stringify(proposal.groups.map(g=>g.id))===JSON.stringify(groups),'unexpected approved groups');
  const selected=[];
  for(const group of proposal.groups){
    const base={group:group.id,contracts:group.contracts,declarations:group.declarations};
    if(group.id==='upstream-semantic'){
      const members=snapshot.files.filter(f=>f.path.startsWith(group.memberPrefix)&&f.path.endsWith(group.memberSuffix));
      require(members.length===group.memberCount,'selected upstream member denominator mismatch');
      require(new Set(members.map(f=>f.path)).size===members.length,'duplicate selected upstream member');
      for(const member of members)selected.push({...base,inputId:group.id+':'+member.path,
        sourceKind:'upstream-fixture',archive:group.archive,member:member.path,
        expectedHash:member.sha256,expectedBytes:member.bytes,unitName:null});
    }else if(group.id==='velvet'){
      // suiteSources itself rejects duplicate names; retain every returned row.
      if(velvetRows===null)continue; // Explicit unresolved group; caller must retain its reference and83 obligations.
      require(velvetRows.length===83,'approved Velvet workload denominator mismatch');
      for(const row of velvetRows){
        require(typeof row.name==='string'&&typeof row.source==='string','invalid approved Velvet adapter row');
        selected.push({...base,inputId:group.id+':'+row.name,sourceKind:'approved-velvet-generated',
          selectionSource:group.path,adapter:group.adapter,originalFunctionName:row.name,
          unitName:row.name+'.sol',expectedHash:sha256(Buffer.from(row.source,'utf8')),
          expectedBytes:Buffer.byteLength(row.source,'utf8')});
      }
    }else if(group.member){
      selected.push({...base,inputId:group.id+':'+group.member,sourceKind:'solidity-file',
        archive:group.archive,member:group.member,expectedHash:group.sha256,unitName:group.member});
    }else selected.push({...base,inputId:group.id+':'+group.path,sourceKind:'solidity-file',
      path:group.path,expectedHash:group.sha256,unitName:group.path});
  }
  return selected;
}

/** Reuse snapshot verification and existing parsers. snapshotDirectory is explicit
 * because verifySnapshot may populate it; never rewrite sources or emitted units.
 * The optional second argument is a read/check/import test seam. CLI calls use
 * only real repository adapters; no result from this stage is accepted telemetry.
 */
export async function prepareSources({repoRoot=defaultRoot,snapshotDirectory}, {
  readFile=fs.readFileSync,
  checkProposal=root=>execFileSync('python3',['-B','scripts/bench/check-u01-proposal.py'],{cwd:root,encoding:'utf8',maxBuffer:1024*1024}),
  loadModule=url=>import(url),
}={}){
  const root=path.resolve(repoRoot);
  require(snapshotDirectory,'explicit snapshot destination required');
  const proposalBytes=readFile(path.join(root,proposalPath));
  require(sha256(proposalBytes)===PROPOSAL_SHA256,'H4585 proposal bytes changed; do not infer a replacement approval');
  const proposal=JSON.parse(utf8(proposalBytes));
  // Historical pending metadata is preserved, not reinterpreted as revoking H4585.
  const report={kind:'u01-source-preparation',version:1,accepted:false,executableManifest:false,
    declarationInventory:false,admission:'not-run',verification:'not-run',sourceToVerdictBaseline:false,
    preparationComplete:false,expectedSourceCount:1788,unexpandedGroups:[],proposal:{path:proposalPath,sha256:PROPOSAL_SHA256,approvalDecision:'H4585'},
    modes:proposal.modes,selectionRule:proposal.selectionRule,groups:proposal.groups,
    adapters:{},sourceReferences:[],records:[],errors:[],selectedSourceCount:null};
  const upstream=proposal.groups.find(g=>g.id==='upstream-semantic');
  const snapshotBytes=readFile(path.join(root,upstream.snapshot));
  require(sha256(snapshotBytes)===upstream.snapshotSha256,'snapshot metadata differs from approved identity');
  const snapshot=JSON.parse(utf8(snapshotBytes));
  require(snapshot.commit===upstream.upstreamCommit&&snapshot.archiveSha256===upstream.archiveSha256,'snapshot provenance mismatch');
  // The existing checker validates every frozen identity before either adapter
  // module is loaded. A failing check never authorizes a different adapter.
  try{checkProposal(root);}
  catch(error){report.errors.push(failure('existing-proposal-identity-check',error));}
  for(const [name,file] of [['upstream','scripts/solidity-upstream.mjs'],['velvet','scripts/testsuite-performance.mjs']])
    report.adapters[name]={path:file,sha256:sha256(readFile(path.join(root,file)))};
  const {verifySnapshot,parseFixture,createSnapshotExternalSourceReader}=await loadModule(pathToFileURL(path.join(root,report.adapters.upstream.path)).href);
  let verifiedSnapshot;
  try{verifiedSnapshot=verifySnapshot(path.resolve(snapshotDirectory));}
  catch(error){report.errors.push(failure('existing-snapshot-verification',error));}
  const velvet=proposal.groups.find(g=>g.id==='velvet');
  let velvetRows=null;
  try{
    const reference=readFile(path.join(root,velvet.path));
    report.sourceReferences.push({group:velvet.id,path:velvet.path,...payload(reference)});
    require(sha256(reference)===velvet.sha256,'Velvet selection source identity mismatch');
    require(report.adapters.velvet.sha256===velvet.adapterSha256,'Velvet adapter identity mismatch');
    const {suiteSources}=await loadModule(pathToFileURL(path.join(root,report.adapters.velvet.path)).href);
    velvetRows=suiteSources(utf8(reference));
    require(velvetRows.length===83,'approved Velvet workload denominator mismatch');
  }catch(error){
    velvetRows=null;
    report.errors.push(failure('approved-velvet-adapter',error));
    report.unexpandedGroups.push({group:'velvet',expectedSources:83,path:velvet.path,
      expectedHash:velvet.sha256,error:failure('approved-velvet-adapter',error)});
  }
  // Failed group expansion cannot invent83 function names or suppress the other
  // selected groups. Its original reference and denominator remain explicit.
  const selections=selectedSources(proposal,snapshot,velvetRows);
  report.selectedSourceCount=selections.length;
  const generated=new Map((velvetRows??[]).map(row=>[row.name,Buffer.from(row.source,'utf8')]));
  report.records=prepareSelections(selections,{parseFixture,
    externalSourceReader:selection=>createSnapshotExternalSourceReader(verifiedSnapshot,selection.member),
    readBytes:selection=>{
    if(selection.sourceKind==='approved-velvet-generated')return generated.get(selection.originalFunctionName);
    return readFile(selection.member?path.join(snapshotDirectory,selection.member):path.join(root,selection.path));
  }});
  for(const adapter of Object.values(report.adapters)){
    try{require(sha256(readFile(path.join(root,adapter.path)))===adapter.sha256, 'adapter changed during source preparation: '+adapter.path);}
    catch(error){report.errors.push(failure('adapter-identity-after',error));}
  }
  report.preparationComplete=report.errors.length===0&&report.records.every(row=>row.status==='prepared');
  report.counts=Object.fromEntries(groups.map(group=>[group,{selected:group==='velvet'?83:selections.filter(row=>row.group===group).length,
    expanded:selections.filter(row=>row.group===group).length,
    prepared:report.records.filter(row=>row.group===group&&row.status==='prepared').length}]));
  return report;
}

/** New evidence files only: O_EXCL refuses existing files, symlinks and hardlinks.
 * This function never replaces an input, prior report, or other saved artifact. */
export function writePreparationReport(output,report){
  fs.writeFileSync(output,JSON.stringify(report,null,2)+'\n',{flag:'wx',mode:0o600});
}

async function main(args){
  if(args.includes('--help')){
    console.log('Usage: prepare-u01-sources.mjs --snapshot-dir DIRECTORY --out REPORT.json');
    console.log('Source preparation only; NOT an accepted manifest, declaration inventory, admission or baseline.');return 0;
  }
  const options={};
  for(let i=0;i<args.length;i++){
    require(['--snapshot-dir','--out'].includes(args[i]),'unknown option: '+args[i]);
    require(args[i+1]&&!args[i+1].startsWith('--'),'missing option value');
    require(!Object.hasOwn(options,args[i]),'duplicate option');options[args[i]]=args[++i];
  }
  require(options['--snapshot-dir']&&options['--out'],'snapshot directory and report path required');
  const output=path.resolve(options['--out']);
  const relative=path.relative(defaultRoot,output);
  require(relative.startsWith('..'+path.sep)||path.isAbsolute(relative)||relative.startsWith('.lake'+path.sep),
    'preparation evidence belongs outside the code tree or in .lake');
  const {assertReportOutput}=await import(pathToFileURL(path.join(defaultRoot,'scripts/bench/report-path.mjs')).href);
  assertReportOutput(output,[path.join(defaultRoot,proposalPath),path.join(defaultRoot,'tests/upstream/snapshot.json')]);
  const report=await prepareSources({snapshotDirectory:options['--snapshot-dir']});
  fs.mkdirSync(path.dirname(output),{recursive:true});writePreparationReport(output,report);
  console.log(JSON.stringify({output,kind:report.kind,selectedSourceCount:report.selectedSourceCount,
    preparationComplete:report.preparationComplete,accepted:false}));
  return report.preparationComplete?0:1;
}
if(process.argv[1]&&path.resolve(process.argv[1])===fileURLToPath(import.meta.url)){
  try{process.exitCode=await main(process.argv.slice(2));}catch(error){console.error(error.message);process.exitCode=2;}
}
