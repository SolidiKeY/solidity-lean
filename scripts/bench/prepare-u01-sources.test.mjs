/** Source-stage controls only: no declaration discovery or admission. */
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {prepareSource,prepareSelections,selectedSources,sha256,PROPOSAL_SHA256,prepareSources,writePreparationReport} from './prepare-u01-sources.mjs';

// Pass the actual repository explicitly when testing this delegated scratch copy.
const root=process.env.U01_SOURCE_TEST_ROOT??path.resolve(path.dirname(fileURLToPath(import.meta.url)),'../..');
const {parseFixture}=await import(pathToFileURL(path.join(root,'scripts/solidity-upstream.mjs')).href);
const {suiteSources}=await import(pathToFileURL(path.join(root,'scripts/testsuite-performance.mjs')).href);
function selection(bytes,extra={}){return {inputId:'test:one',group:'upstream-semantic',sourceKind:'upstream-fixture',
  expectedHash:sha256(bytes),expectedBytes:bytes.length,contracts:'all',declarations:'all',...extra};}
const prepare=bytes=>prepareSource(selection(bytes),{readBytes:()=>bytes,parseFixture});

test('exact raw bytes and existing multi-source/settings/oracle outputs survive',()=>{
  const bytes=Buffer.from('==== Source: a.sol ====\ncontract A {}\n==== Source: b.sol ====\nimport "a.sol"; contract B {}\n// ====\n// EVMVersion: >=byzantium\n// compileViaYul: also\n// ----\n// f(uint256): 1 -> 2\n// gas legacy: 30');
  const expected=parseFixture(bytes.toString('utf8')),row=prepare(bytes);
  assert.equal(row.status,'prepared');assert.deepEqual(Buffer.from(row.raw.bytesBase64,'base64'),bytes);
  assert.deepEqual(row.sourceUnits.map(unit=>[unit.name,Buffer.from(unit.bytesBase64,'base64').toString('utf8')]),[...expected.sources]);
  assert.deepEqual(row.settings,expected.settings);assert.deepEqual(row.fixtureExpectations,expected.expectations);
  assert.equal(row.mainSource,expected.mainSource);
  assert.equal(row.sourceUnits[1].sha256,sha256(Buffer.from(expected.sources.get('b.sol'))));
});

test('plain files retain exact comments, skip and absent final newline without preamble',()=>{
  const bytes=Buffer.from('\ufeffpragma solidity ^0.4.0;\n/// @custom:key skip\ncontract C {}');
  const row=prepareSource(selection(bytes,{sourceKind:'solidity-file',unitName:'C.sol'}),{readBytes:()=>bytes,parseFixture});
  assert.equal(row.status,'prepared');assert.deepEqual(Buffer.from(row.sourceUnits[0].bytesBase64,'base64'),bytes);
  assert.equal(row.settings,null);assert.equal(row.fixtureExpectations,null);
});

test('identity mismatch, missing member, invalidUTF8 and parse failure remain distinct records',()=>{
  const original=Buffer.from('contract C {}\n'),invalid=Buffer.from([0xc3,0x28]);
  const external=Buffer.from('==== ExternalSource: helper.sol ====\ncontract C {}\n');
  const selections=[selection(original,{inputId:'mismatch'}),selection(original,{inputId:'missing'}),
    selection(invalid,{inputId:'utf8'}),selection(external,{inputId:'parser'}),selection(original,{inputId:'good'})];
  const rows=prepareSelections(selections,{parseFixture,readBytes:row=>{
    if(row.inputId==='missing'){const error=new Error('no member');error.code='ENOENT';throw error;}
    return row.inputId==='mismatch'?Buffer.from('different'):row.inputId==='utf8'?invalid:row.inputId==='parser'?external:original;
  }});
  assert.equal(rows.length,selections.length);
  assert.deepEqual(rows.map(row=>row.status),['identity-error','read-error','decode-error','parse-error','prepared']);
  assert.equal(rows[1].raw,null);assert.equal(rows[1].errors[0].code,'ENOENT');
  for(const [index,bytes] of [[0,Buffer.from('different')],[2,invalid],[3,external]])
    assert.deepEqual(Buffer.from(rows[index].raw.bytesBase64,'base64'),bytes);
  assert.equal(rows[2].sourceUnits,null);assert.equal(rows[3].sourceUnits,null);
});

test('duplicate declarations are not inferred and duplicate source identities fail',()=>{
  const bytes=Buffer.from('contract C { function f(uint x) {} function f(bool x) {} }');
  const row=prepare(bytes);assert.equal(row.status,'prepared');assert.equal(row.declarations,'all');
  assert.equal(Object.hasOwn(row,'functions'),false);
  assert.throws(()=>prepareSelections([selection(bytes),selection(bytes)],{readBytes:()=>bytes,parseFixture}),/duplicate/);
});

test('frozen selection retains every1701 upstream,83Velvet and four original sources',()=>{
  const proposalBytes=fs.readFileSync(path.join(root,'docs/benchmarks/u01-proposal.json'));
  assert.equal(sha256(proposalBytes),PROPOSAL_SHA256);
  const proposal=JSON.parse(proposalBytes),snapshot=JSON.parse(fs.readFileSync(path.join(root,'tests/upstream/snapshot.json')));
  const velvet=proposal.groups.find(group=>group.id==='velvet');
  const original=fs.readFileSync(path.join(root,velvet.path));
  assert.equal(sha256(original),velvet.sha256);
  const rows=suiteSources(original.toString('utf8')),selected=selectedSources(proposal,snapshot,rows);
  assert.equal(selected.length,1788);assert.equal(new Set(selected.map(row=>row.inputId)).size,1788);
  assert.deepEqual(proposal.groups.map(g=>selected.filter(row=>row.group===g.id).length),[1,1701,83,1,1,1]);
  const selectedMembers=selected.filter(row=>row.group==='upstream-semantic').map(row=>row.member);
  assert.deepEqual(selectedMembers,snapshot.files.filter(row=>row.path.startsWith('test/libsolidity/semanticTests/')&&row.path.endsWith('.sol')).map(row=>row.path));
  assert.deepEqual(selected.filter(row=>row.group==='velvet').map(row=>row.originalFunctionName),rows.map(row=>row.name));
  const multisig=selected.find(row=>row.group==='typical-multisig');
  assert.equal(multisig.member,'test/compilationTests/MultiSigWallet/MultiSigWallet.sol');
  assert.equal(multisig.expectedHash,proposal.groups.find(row=>row.id==='typical-multisig').sha256);
  assert.deepEqual(selected.filter(row=>row.group==='typical-token').map(row=>row.contracts),[['ERC20']]);
  assert.equal(selectedSources(proposal,snapshot,null).length,1705,'unexpanded Velvet does not suppress other groups');
});

// Adapter tests reuse frozen small metadata and real adapter functions. Source
// bodies are deliberately unavailable; every selected read-error is retained.
function stageSeam(overrides={}){
  const events=[];
  const known=new Set(['docs/benchmarks/u01-proposal.json','tests/upstream/snapshot.json',
    'scripts/solidity-upstream.mjs','scripts/testsuite-performance.mjs',
    JSON.parse(fs.readFileSync(path.join(root,'docs/benchmarks/u01-proposal.json'))).groups.find(g=>g.id==='velvet').path]);
  return {events,options:{
    checkProposal:()=>{events.push('checked');},
    readFile:file=>{const relative=path.relative(root,file);if(known.has(relative))return fs.readFileSync(file);
      throw new Error('test intentionally lacks source body');},
    loadModule:async url=>{events.push(url);assert.equal(events[0],'checked');
      return url.endsWith('/scripts/solidity-upstream.mjs')?{verifySnapshot:directory=>({directory,manifest:{files:[]}}),parseFixture,
        createSnapshotExternalSourceReader:()=>()=>{throw new Error("test intentionally lacks external source body");}}:{suiteSources};},
    ...overrides}};
}
const stageOptions={repoRoot:root,snapshotDirectory:'/unused-u01-source-test-snapshot'};

test('proposal checker precedes imports; adapter failure retains all other source obligations',async()=>{
  const seam=stageSeam();const originalLoad=seam.options.loadModule;
  seam.options.loadModule=async url=>{if(url.endsWith('/scripts/testsuite-performance.mjs'))throw new Error('adapter failed');return originalLoad(url);};
  const report=await prepareSources(stageOptions,seam.options);
  assert.equal(report.records.length,1705);assert.equal(report.counts.velvet.selected,83);
  assert.ok(report.records.filter(row=>row.group==="upstream-semantic").every(row=>row.status==="read-error"));
  assert.equal(report.unexpandedGroups[0].expectedSources,83);
  assert.equal(report.errors[0].stage,'approved-velvet-adapter');
  assert.equal(report.accepted,false);assert.equal(report.preparationComplete,false);
});

test('mismatching frozen Velvet adapter is never imported',async()=>{
  const seam=stageSeam();const originalRead=seam.options.readFile;
  seam.options.readFile=file=>file.endsWith('/scripts/testsuite-performance.mjs')?Buffer.from('throw new Error("must not execute")'):originalRead(file);
  const report=await prepareSources(stageOptions,seam.options);
  assert.equal(seam.events.some(event=>event.endsWith('/scripts/testsuite-performance.mjs')),false);
  assert.equal(report.records.length,1705);assert.equal(report.unexpandedGroups[0].expectedSources,83);
  assert.match(report.errors[0].message,/adapter identity mismatch/);
});

test('midrun adapter drift is a global error and never accepted',async()=>{
  const seam=stageSeam();const originalRead=seam.options.readFile;let reads=0;
  seam.options.readFile=file=>file.endsWith('/scripts/solidity-upstream.mjs')&&++reads===2?Buffer.from('changed'):originalRead(file);
  const report=await prepareSources(stageOptions,seam.options);
  assert.equal(report.records.length,1788);assert.equal(report.unexpandedGroups.length,0);
  assert.equal(report.errors.at(-1).stage,'adapter-identity-after');
  assert.match(report.errors.at(-1).message,/changed during source preparation/);
  assert.equal(report.accepted,false);assert.equal(report.preparationComplete,false);
});

test('failed existing proposal check is retained and cannot yield complete preparation',async()=>{
  const seam=stageSeam({checkProposal:()=>{throw new Error('identity check failed');},
    loadModule:async url=>url.endsWith('/scripts/solidity-upstream.mjs')?{verifySnapshot:directory=>({directory,manifest:{files:[]}}),parseFixture,
        createSnapshotExternalSourceReader:()=>()=>{throw new Error("test intentionally lacks external source body");}}:{suiteSources}});
  const report=await prepareSources(stageOptions,seam.options);
  assert.equal(report.errors[0].stage,'existing-proposal-identity-check');
  assert.equal(report.records.length,1788);assert.equal(report.accepted,false);assert.equal(report.preparationComplete,false);
});

test('report writes are exclusive and preserve existing files, symlinks and hardlinks',()=>{
  const directory=fs.mkdtempSync(path.join(os.tmpdir(),'u01-source-report-'));
  try{
    const input=path.join(directory,'input'),hardlink=path.join(directory,'hardlink'),symlink=path.join(directory,'symlink');
    fs.writeFileSync(input,'original bytes');fs.linkSync(input,hardlink);fs.symlinkSync(input,symlink);
    for(const output of [input,hardlink,symlink])assert.throws(()=>writePreparationReport(output,{accepted:false}),{code:'EEXIST'});
    assert.equal(fs.readFileSync(input,'utf8'),'original bytes');
    const fresh=path.join(directory,'new.json');writePreparationReport(fresh,{accepted:false});
    assert.deepEqual(JSON.parse(fs.readFileSync(fresh,'utf8')),{accepted:false});
    assert.throws(()=>writePreparationReport(fresh,{accepted:true}),{code:'EEXIST'});
    assert.deepEqual(JSON.parse(fs.readFileSync(fresh,'utf8')),{accepted:false});
  }finally{fs.rmSync(directory,{recursive:true,force:true});}
});


test('approved external callback retains dependency identity and raw source bytes',()=>{
  const bytes=Buffer.from('==== ExternalSource: alias.sol=../dep.sol ====\ncontract C {}\n// ----\n// f() -> 3\n');
  const dependency=Buffer.from('\ufeffcontract D {}');
  const selected=selection(bytes,{member:'test/fixture.sol'});
  let requested;
  const row=prepareSource(selected,{readBytes:()=>bytes,parseFixture,
    externalSourceReader:s=>{assert.equal(s.member,selected.member);return request=>{
      requested=request;return {bytes:dependency,member:'dep.sol',sha256:sha256(dependency),byteLength:dependency.length};
    };}});
  assert.equal(row.status,'prepared');
  assert.deepEqual(requested,{sourceName:'alias.sol',target:'../dep.sol',lineNumber:1});
  assert.deepEqual(Buffer.from(row.raw.bytesBase64,'base64'),bytes);
  assert.deepEqual(Buffer.from(row.sourceUnits.find(u=>u.name==='alias.sol').bytesBase64,'base64'),dependency);
  assert.equal(row.externalSources[0].member,'dep.sol');
  assert.equal(row.externalSources[0].sha256,sha256(dependency));
  assert.deepEqual(row.fixtureExpectations,['f() -> 3']);
  const failed=prepareSource(selected,{readBytes:()=>bytes,parseFixture,
    externalSourceReader:()=>()=>{throw new Error('dependency drift');}});
  assert.equal(failed.status,'parse-error');assert.equal(failed.externalSources,null);
  assert.deepEqual(Buffer.from(failed.raw.bytesBase64,'base64'),bytes);
});
