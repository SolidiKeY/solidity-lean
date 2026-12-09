/** Consumer diagnostics only; synthetic controls are not selected U01 workloads. */
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {prepareSource} from './prepare-u01-sources.mjs';
import {reconcileSource, reconcileSelections} from './reconcile-u01-declarations.mjs';
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const repoRoot = '/u01-reconciliation-test';
const fn = (id, name, kind='function', visibility='public') =>
  ({nodeType:'FunctionDefinition', id, name, kind, visibility, src:`${id*10}:9:0`});
function fixture() {
  const bytes = Buffer.from('x'.repeat(1000));
  const selection = prepareSource({inputId:'test:C', group:'testsuite', sourceKind:'solidity-file',
    path:'C.sol', unitName:'C.sol', expectedHash:hash(bytes), expectedBytes:bytes.length,
    contracts:'all', declarations:'all'}, {readBytes:()=>bytes});
  const nodes = [fn(10,'f'),fn(11,'f'),fn(12,'','constructor'),fn(13,'','fallback'),
    fn(14,'','receive'),fn(15,'hidden','function','internal'),fn(16,'secret','function','private')];
  const ast = {nodeType:'SourceUnit', nodes:[{nodeType:'ContractDefinition',id:1,name:'C',
    src:'0:1000:0',nodes}]};
  const rows = nodes.map(n=>({source:repoRoot+'/C.sol',sourceHash:hash(bytes),contract:'C',
    sourceId:n.id,function:n.name||n.kind,signature:(n.name||n.kind)+(n.id===10?'(uint)':'(bool)'),
    tag:n.visibility==='internal'?'internal':'specified',status:n.visibility==='internal'?'internal':'ready',
    reason:'',invalidSpecification:false,reading:'solc',elapsedMs:0}));
  return {selection,compiled:{header:{sourceSha256:hash(bytes)},ast},report:{results:rows,errors:[]}};
}
function observation(f) {
  const fixtureBytes=Buffer.from(JSON.stringify(f.compiled)),reportBytes=Buffer.from(JSON.stringify(f.report));
  return {inputId:f.selection.inputId,sourcePath:repoRoot+'/C.sol',fixtureBytes,fixtureSha256:hash(fixtureBytes),
    reportBytes,reportSha256:hash(reportBytes)};
}
const reconcile = f => reconcileSource(f.selection,observation(f),{repoRoot});
const codes = r => r.issues.map(i=>i.code);

test('all direct declarations survive: overloads, unnamed kinds, internal and private',()=>{
  const f=fixture(), before=structuredClone(f), r=reconcile(f);
  assert.equal(r.structuralCoverageComplete,true);
  assert.equal(r.accepted,false);assert.equal(r.provenanceComplete,false);
  assert.equal(r.sourceDeclarationCount,7);
  assert.deepEqual(r.declarations.map(d=>d.declarationId),[10,11,12,13,14,15,16]);
  assert.deepEqual(r.declarations.map(d=>d.observations[0]),f.report.results);
  assert.deepEqual(r.declarations.slice(0,2).map(d=>d.observations[0].signature),['f(uint)','f(bool)']);
  r.declarations[0].ast.name='changed';r.producerReport.results[0].status='changed';
  assert.deepEqual(f,before,'consumer must not mutate supplied evidence');
});

test('skip, excluded, unsupported and interrupted rows never become admission',()=>{
  for(const status of ['skip','skipped','excluded','unsupported','notRun','pending','error','refuted']) {
    const f=fixture();f.report.results[0].status=status;f.report.results[0].reason='original diagnostic';
    const r=reconcile(f);assert.equal(r.accepted,false);assert.equal(r.structuralCoverageComplete,true);
    assert.deepEqual(r.declarations[0].observations,[f.report.results[0]]);
  }
});

test('missing, duplicate, foreign and legacy rows cannot satisfy declaration coverage',()=>{
  for(const change of [f=>f.report.results.shift(),f=>f.report.results.push({...f.report.results[0]}),
    f=>delete f.report.results[0].sourceId,f=>f.report.results[0].sourceHash='0'.repeat(64),
    f=>f.report.results[0].source='/other/C.sol',f=>f.report.results[0].contract='Other',
    f=>f.report.results[0].sourceId=999,f=>f.report.results[0].function='different',
    f=>f.report.results[0].status='new-producer-form',f=>f.report.results[0].signature='']) {
    const f=fixture();change(f);const r=reconcile(f);
    assert.equal(r.structuralCoverageComplete,false);assert.ok(r.issues.length);
    assert.deepEqual(r.producerReport,f.report);
  }
});

test('getters and synthesized constructors remain auxiliary, not source declarations',()=>{
  const f=fixture();f.compiled.ast.nodes[0].nodes=f.compiled.ast.nodes[0].nodes.filter(n=>n.kind!=='constructor');
  f.report.results=f.report.results.filter(r=>r.sourceId!==12);
  f.compiled.ast.nodes[0].nodes.push({nodeType:'VariableDeclaration',id:30,name:'balance',visibility:'public',stateVariable:true});
  f.report.results.push({...f.report.results[0],sourceId:-1,function:'constructor',signature:'constructor()'},
    {...f.report.results[0],sourceId:30,function:'balance',signature:'balance()'});
  const r=reconcile(f);assert.equal(r.structuralCoverageComplete,true);assert.equal(r.sourceDeclarationCount,6);
  assert.deepEqual(r.auxiliaryObservations.map(r=>r.kind),['synthesized-constructor','public-getter']);
  f.report.results.push({...f.report.results.at(-1)});
  assert.equal(reconcile(f).structuralCoverageComplete,false,'duplicate getter is ambiguous');
  const explicit=fixture();explicit.report.results.find(r=>r.sourceId===12).sourceId=-1;
  assert.ok(codes(reconcile(explicit)).includes('missing-declaration-row'));
});

test('inherited/helper rows cannot stand in for direct declarations',()=>{
  const f=fixture();f.compiled.ast.nodes.push({nodeType:'ContractDefinition',id:2,name:'Base',src:'0:1000:0',nodes:[fn(20,'base')]});
  f.selection.contracts=['C'];f.report.results[0]={...f.report.results[0],sourceId:20,function:'base'};
  const r=reconcile(f);assert.equal(r.structuralCoverageComplete,false);
  assert.ok(codes(r).includes('non-direct-or-unknown-declaration'));
});

test('ambiguous and malformed ASTs fail closed without inventing a denominator',()=>{
  for(const change of [f=>f.compiled.ast.nodes.push({...f.compiled.ast.nodes[0],id:2,nodes:[]}),
    f=>f.compiled.ast.nodes[0].nodes[1].id=10,f=>delete f.compiled.ast.nodes[0].nodes[0].id,
    f=>f.compiled.ast.nodes[0].nodes[0].src='2000:5:0',f=>f.compiled.ast.nodes[0].nodes[0].src='100:5:1',
    f=>f.compiled.ast.nodes[0].nodes[0].kind='unknown',f=>f.selection.contracts=['Missing'],
    f=>f.compiled.sourceUnits=[],f=>f.compiled.header.sourceSha256='0'.repeat(64),
    f=>{f.compiled.ast.nodes[0].src='0:1000:99';for(const n of f.compiled.ast.nodes[0].nodes)n.src=n.src.replace(/:0$/,':99');}]) {
    const f=fixture();change(f);const r=reconcile(f);assert.equal(r.structuralCoverageComplete,false);assert.ok(r.issues.length);
  }
});

test('source and artifact identity checks reject changed bytes and paths',()=>{
  for(const change of [f=>f.selection.raw.bytesBase64='eA==',f=>f.selection.expectedHash='0'.repeat(64),
    f=>f.selection.sourceUnits[0].name='other.sol',f=>f.selection.path='other.sol']) {
    const f=fixture();change(f);assert.equal(reconcile(f).structuralCoverageComplete,false);
  }
  for(const field of ['fixtureSha256','reportSha256']) {
    const f=fixture(),o=observation(f);o[field]='0'.repeat(64);
    assert.ok(codes(reconcileSource(f.selection,o,{repoRoot})).includes('artifact-hash-mismatch'));
  }
});

test('compiler and discovery failures remain distinct and verbatim',()=>{
  const f=fixture();f.report.errors.push({stage:'lean',reason:'timeout',tool:{timedOut:true}});
  const o=observation(f);o.failure={stage:'compile',reason:'compiler failed',exitCode:1};delete o.fixtureBytes;
  const r=reconcileSource(f.selection,o,{repoRoot});assert.deepEqual(r.producerFailure,o.failure);
  assert.deepEqual(r.producerReport,f.report);assert.equal(r.structuralCoverageComplete,false);
});

test('full selection retains unresolved, duplicate and foreign attempts; never accepted manifest',()=>{
  const f=fixture(), unsupported={...f.selection,inputId:'upstream:multi',sourceKind:'upstream-fixture'},
    failed={...f.selection,inputId:'bad-source',status:'parse-error',errors:[{stage:'parser',message:'bad'}]};
  const prep={records:[f.selection,unsupported,failed],errors:[{stage:'adapter'}],unexpandedGroups:[{group:'velvet',expectedSources:83}]};
  const o=observation(f), r=reconcileSelections(prep,[o,{...o,inputId:unsupported.inputId},{...o,inputId:'foreign'}],{repoRoot});
  assert.equal(r.inputs.length,3);assert.deepEqual(r.inputs.map(i=>i.inputId),prep.records.map(s=>s.inputId));
  assert.deepEqual(r.preparationErrors,prep.errors);assert.deepEqual(r.unexpandedGroups,prep.unexpandedGroups);
  assert.equal(r.unmatchedInputs.length,1);assert.equal(r.accepted,false);assert.equal(r.declarationInventoryComplete,false);
  assert.ok(codes(r.inputs[1].attempts[0]).includes('unsupported-source-route'));
  assert.ok(codes(r.inputs[2].attempts[0]).includes('missing-observation'));
  const duplicates=reconcileSelections({records:[f.selection,f.selection]},[o,o],{repoRoot});
  assert.equal(duplicates.inputs.length,2);assert.equal(duplicates.inputs[0].attempts.length,2);
  assert.deepEqual(duplicates.issues,['duplicate-selected-input']);
});

test('committed TestSuite AST is compatible; historical rows are not fresh ID-bound evidence',()=>{
  const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'../..');
  const rel='tests/migration/solkey/keyext.solidity.examples/TestSuite.sol',bytes=fs.readFileSync(path.join(root,rel));
  const selection=prepareSource({inputId:'testsuite:'+rel,sourceKind:'solidity-file',path:rel,unitName:rel,
    expectedHash:hash(bytes),contracts:['PairLib'],declarations:'all'}, {readBytes:()=>bytes});
  const compiled=fs.readFileSync(path.join(root,'tests/solc/TestSuite.ast.json'));
  const historical=JSON.parse(fs.readFileSync(path.join(root,'tests/migration/expectations.json'))).results.filter(r=>r.contract==='PairLib');
  const report=Buffer.from(JSON.stringify({results:historical,errors:[]}));
  const r=reconcileSource(selection,{sourcePath:path.join(root,rel),fixtureBytes:compiled,fixtureSha256:hash(compiled),
    reportBytes:report,reportSha256:hash(report)},{repoRoot:root});
  assert.ok(r.declarations.some(d=>d.declarationId===42 && d.ast.name==='bump'));
  assert.equal(r.structuralCoverageComplete,false);assert.equal(r.accepted,false);
  assert.ok(codes(r).includes('invalid-or-foreign-row'));
});


test('special declaration kinds require their production source display names',()=>{
  for(const kind of ['constructor','fallback','receive']) {
    const f=fixture();f.report.results.find(r=>r.function===kind).function='unrelated';
    const r=reconcile(f);assert.equal(r.structuralCoverageComplete,false);
    assert.ok(codes(r).includes('function-name-mismatch'));
    assert.deepEqual(r.producerReport,f.report);
  }
});

test('malformed attempt identities are retained without suppressing valid attempts',()=>{
  const f=fixture(),o=observation(f),malformed=[null,42,'attempt',[],{}, {inputId:null}, {inputId:''}];
  const r=reconcileSelections({records:[f.selection]},[...malformed,o],{repoRoot});
  assert.deepEqual(r.unmatchedInputs,malformed);
  assert.deepEqual(r.issues,['invalid-observation-identity']);
  assert.equal(r.inputs[0].attempts.length,1);
  assert.equal(r.inputs[0].attempts[0].structuralCoverageComplete,true);
  assert.equal(r.accepted,false);
});
