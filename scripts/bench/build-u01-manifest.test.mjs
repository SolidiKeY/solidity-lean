/** Manifest builder controls over synthetic compiler output; no compiler or Lean run.
 * The real regeneration check runs when U01_SNAPSHOT_DIR and U01_SOLJSON_DIR are set. */
import test from 'node:test';
import assert from 'node:assert/strict';
import path from 'node:path';
import fs from 'node:fs';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {standardInput,expectation,declarationsOf,inputRow,buildManifest,committedFiles,verifyAgainstCommitted,
  signature,customKeys,MODES,TABLE_GROUPS,BULK_GROUPS,MANIFEST_PATH,tablePath} from './build-u01-manifest.mjs';
import {withPreamble,evmCompatible,runtimePipelines,EVM} from '../solidity-upstream.mjs';

const adapters={withPreamble,evmCompatible,runtimePipelines,EVM};
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'../..');
const unit=(name,text)=>({name,sha256:'0'.repeat(64),bytes:Buffer.byteLength(text),bytesBase64:Buffer.from(text).toString('base64')});
const param=type=>({typeDescriptions:{typeString:type}});
let next=1;
const fn=(name,extra={})=>({nodeType:'FunctionDefinition',id:next++,kind:'function',name,visibility:'public',
  stateMutability:'nonpayable',implemented:true,parameters:{parameters:[]},src:'0:1:0',...extra});
const contract=(name,nodes,extra={})=>({nodeType:'ContractDefinition',id:next++,name,contractKind:'contract',abstract:false,nodes,...extra});
const record=(group,units,extra={})=>({inputId:group+':x',group,sourceKind:'solidity-file',path:'x.sol',status:'prepared',
  raw:{sha256:'a'.repeat(64),bytes:1},expectedHash:'a'.repeat(64),contracts:'all',declarations:'all',
  sourceUnits:units,mainSource:units[0].name,settings:null,fixtureExpectations:null,errors:[],...extra});

test('overloads stay distinct by declaration id and signature; getters and free functions are separate',()=>{
  const a=fn('f',{parameters:{parameters:[param('uint256')]},functionSelector:'b3de648b'});
  const b=fn('f',{parameters:{parameters:[param('bool')]}});
  const ast={nodeType:'SourceUnit',nodes:[fn('free',{kind:'freeFunction'}),contract('C',[a,b,
    {nodeType:'VariableDeclaration',id:next++,stateVariable:true,visibility:'public',name:'x',functionSelector:'0c55699c'}])]};
  const rec=record('testsuite',[unit('dir/x.sol','contract C {}')]);
  const compiled=standardInput(rec,adapters);
  assert.equal(compiled.compiledUnits[0].compiledName,'x.sol');
  const found=declarationsOf(rec,compiled,{sources:{'x.sol':{ast}}});
  assert.deepEqual(found.declarations.map(d=>[d.name,d.signature,d.declarationId]),[['f','f(uint256)',a.id],['f','f(bool)',b.id]]);
  assert.notEqual(found.declarations[0].id,found.declarations[1].id);
  assert.deepEqual(found.auxiliary.map(x=>x.kind),['free-function','public-getter']);
});

test('multi-source fixtures list declarations of every unit and keep the upstream preamble route',()=>{
  const units=[unit('a.sol','contract A { function g() public {} }'),unit('b.sol','import "a.sol"; contract B {}')];
  const rec=record('upstream-semantic',units,{sourceKind:'upstream-fixture',settings:{compileViaYul:'true',EVMVersion:'<=london'}});
  const compiled=standardInput(rec,adapters);
  assert.ok(compiled.input.sources['a.sol'].content.startsWith('pragma solidity >=0.0;'));
  assert.deepEqual(compiled.pipelines,['viaIR']);
  assert.equal(compiled.input.settings.evmVersion,'london');
  assert.match(compiled.blocked[0],/excludes osaka/);
  const output={sources:{'a.sol':{ast:{nodeType:'SourceUnit',nodes:[contract('A',[fn('g')])]}},
    'b.sol':{ast:{nodeType:'SourceUnit',nodes:[contract('B',[fn('h')])]}}}};
  const found=declarationsOf(rec,compiled,output);
  assert.deepEqual(found.declarations.map(d=>[d.sourceUnit,d.contract,d.name]),[['a.sol','A','g'],['b.sol','B','h']]);
  assert.match(found.declarations[0].modes.certified.incomplete[0],/oracle-not-established/);
});

test('existing oracle gives proved only to complete rows; unsupported rows stay listed in both modes',()=>{
  const c=contract('C',[]),lib=contract('L',[],{contractKind:'library'});
  const proved=expectation('testsuite',c,fn('ok'));
  for(const m of MODES){assert.equal(proved.modes[m.id].expectedVerdict,'proved');assert.equal(proved.modes[m.id].complete,true);
    assert.equal(proved.modes[m.id].verification,m.verification);}
  const cases=[[fn('i',{visibility:'internal'}),'internal','internal-declaration'],
    [fn('s',{documentation:{text:' @custom:key skip'}}),'skip','existing-skip'],
    [fn('',{kind:'constructor',parameters:{parameters:[param('uint8')]}}),'proved','constructor-shape'],
    [fn('n',{implemented:false}),'proved','without-body']];
  for(const [node,oracle,reason] of cases){
    const e=expectation('typical-token',c,node);
    assert.equal(e.existingOracle,oracle);
    for(const m of MODES){assert.equal(e.modes[m.id].expectedVerdict,null);assert.equal(e.modes[m.id].complete,false);
      assert.ok(e.modes[m.id].incomplete.some(r=>r.includes(reason)),reason);}
  }
  assert.ok(expectation('testsuite',lib,fn('x')).modes.fast.incomplete.includes('non-deployable-library'));
  const multisig=expectation('typical-multisig',c,fn('x'));
  assert.equal(multisig.existingOracle,null);assert.equal(multisig.modes.certified.expectedVerdict,null);
  assert.deepEqual(customKeys({documentation:'@custom:key box\n@custom:key skip'}),['box','skip']);
  assert.equal(signature(fn('',{kind:'receive'})),'receive()');
});

test('compile, preparation and missing-contract failures remain distinct rows, never dropped',()=>{
  const rec=record('typical-vault',[unit('v.sol','contract V {}')],{contracts:['V']});
  const failing=inputRow(rec,{adapters,compile:()=>({errors:[{severity:'error',formattedMessage:'ParserError: x'}]})});
  assert.equal(failing.status,'compile-error');assert.equal(failing.declarationsKnown,false);
  const thrown=inputRow(rec,{adapters,compile:()=>{throw new Error('boom');}});
  assert.equal(thrown.status,'compiler-execution-error');
  const missing=inputRow(rec,{adapters,compile:()=>({sources:{'v.sol':{ast:{nodeType:'SourceUnit',nodes:[contract('W',[fn('f')])]}}}})});
  assert.equal(missing.status,'selected-contract-missing');assert.deepEqual(missing.missingContracts,['V']);
  const unprepared=inputRow({...rec,status:'parse-error',errors:[{message:'bad'}]},{adapters,compile:()=>assert.fail()});
  assert.equal(unprepared.status,'preparation-parse-error');assert.deepEqual(unprepared.diagnostics,['bad']);
});

function syntheticManifest(){
  next=1;
  const groups=['testsuite','upstream-semantic','velvet','typical-token','typical-vault','typical-multisig'];
  const records=groups.map(group=>record(group,[unit(group+'.sol','contract C {}')],{inputId:group+':1'}));
  const compile=(version,input)=>({sources:Object.fromEntries(Object.keys(input.sources).map(name=>[name,
    {ast:{nodeType:'SourceUnit',nodes:[contract('C',[fn('f'),fn('f',{parameters:{parameters:[param('uint256')]}})])]}}]))});
  return buildManifest({kind:'u01-source-preparation',preparationComplete:true,records,adapters:{},
    proposal:{approvalDecision:'H4585'},groups:[],selectionRule:''},{compile,adapters,builderSha256:'b'.repeat(64),compilers:[]});
}

test('committed files: index plus one table per non-bulk group, and any drift is reported',()=>{
  const manifest=syntheticManifest();
  assert.equal(manifest.summary.total.declarations,12);assert.equal(manifest.complete,false);
  const files=committedFiles(manifest);
  assert.deepEqual(Object.keys(files),[MANIFEST_PATH,...TABLE_GROUPS.map(tablePath)]);
  const index=JSON.parse(files[MANIFEST_PATH]);
  assert.deepEqual(index.files.bulk.groups,BULK_GROUPS);assert.equal(index.inputs,undefined);
  for(const group of TABLE_GROUPS)assert.equal(JSON.parse(files[tablePath(group)]).inputs[0].declarationRows.length,2);
  assert.deepEqual(verifyAgainstCommitted(manifest,file=>files[file]),[]);
  assert.deepEqual(committedFiles(syntheticManifest()),files,'deterministic');
  const changed=structuredClone(manifest);changed.inputs[1].declarationRows[0].signature='f(bool)';
  assert.deepEqual(verifyAgainstCommitted(changed,file=>files[file]),[MANIFEST_PATH+' differs from regeneration']);
  assert.throws(()=>buildManifest({kind:'u01-source-preparation',preparationComplete:false,records:[]},{}),/preparation must be complete/);
});

test('committed manifest reproduces from the pinned compilers',{skip:!(process.env.U01_SNAPSHOT_DIR&&process.env.U01_SOLJSON_DIR)},()=>{
  const out=execFileSync('node',['scripts/bench/build-u01-manifest.mjs','--snapshot-dir',process.env.U01_SNAPSHOT_DIR,
    '--soljson-dir',process.env.U01_SOLJSON_DIR,'--check'],{cwd:root,encoding:'utf8',maxBuffer:1<<26});
  assert.deepEqual(JSON.parse(out).problems,[]);
});

test('every committed manifest file stays under the repository size limit',()=>{
  for(const name of fs.readdirSync(path.join(root,'docs/benchmarks')).filter(n=>n.startsWith('u01-manifest')))
    assert.ok(fs.statSync(path.join(root,'docs/benchmarks',name)).size<=200*1024,name);
});
