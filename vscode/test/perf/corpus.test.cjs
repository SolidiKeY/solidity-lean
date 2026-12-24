'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {execFileSync}=require('node:child_process');
const {sha256,lists,contractText,contractDigest,contractDigests,validateRecord,validate,requireOriginals,loadManifest,correspondenceText,solidityBlocks,solidityText,evidenceFixtureHeader,renderEvidenceFixture,originalOutcome,blockContract,constructFixtureHeader,renderConstructFixture}=require('./corpus.cjs');
const {createProof}=require('./git-corpus.cjs');
require('./git-corpus.test.cjs');
const prefix='Solidity/Examples/Benchmark/';
// A small module with every construct shape: a contract block the frontend
// refuses as a whole, split into members; an accepted statement block; a statement
// block and an anonymous contract block the original refuses; a statement block
// refused only through its context.
const constructInput=prefix+'Syn.lean',constructSource=[
  '/-! Construct source. `sol{ … }` in prose is no block. -/',
  '/-- Elaborated. -/',
  'def Ok : Contract := contract!{ uint n;',
  '  Pair pair;',
  '  function get() public view returns (uint) { return n; } }',
  '',
  'local instance : InContract := ⟨Ok⟩',
  '',
  'example : sol{ n = 1; } = x := rfl -- not a block: sol{ n = 2; }',
  '',
  '/-- error: a unit is one of wei -/',
  '#guard_msgs in #check sol{ n = 1 parsecs; }',
  '',
  '/-- error: unknown type uint7 -/',
  '#guard_msgs in #check contract!{ uint7 small; }',
  '',
  'example : sol{ pair = pair; } = y := rfl',
  ''].join('\n');
function constructTable(entry,write,perf){
  const rows=solidityBlocks(constructSource).map(b=>({id:'L'+b.start.line,form:b.form,contract:blockContract(constructSource,b),start:b.start,end:b.end,text:b.text,original:originalOutcome(constructSource,b.opener)}));
  const member=(line,text)=>{const character=constructSource.split('\n')[line-1].indexOf(text);return {id:'L3.'+line,form:'member',parent:'L3',contract:'Ok',start:{line,character},end:{line,character:character+text.length},text,original:{outcome:'elaborates'}};};
  rows.splice(1,0,member(3,'uint n;'),member(4,'Pair pair;'),member(5,'function get() public view returns (uint) { return n; }'));
  const byId=Object.fromEntries(rows.map(r=>[r.id,r])),header=constructFixtureHeader(entry.input,entry.inputRevision);
  const pair={at:'Pair',type:'DeclarationError',errorCode:'7920',message:'Identifier not found or not unique.'};
  const layout=[['fixtures/Syn.sol',['L3.3','L3.5','L9'],'Ok',null],
    ['fixtures/Syn/Line3.sol',['L3'],'Ok',pair],['fixtures/Syn/Line3Member4.sol',['L3.4'],'Ok',pair],
    ['fixtures/Syn/Line12.sol',['L3.3','L12'],'Ok',{at:'parsecs',type:'ParserError',errorCode:'2314',message:"Expected ';' but got identifier"}],
    ['fixtures/Syn/Line15.sol',['L15'],'Line15',{at:'uint7',type:'DeclarationError',errorCode:'7920',message:'Identifier not found or not unique.'}],
    ['fixtures/Syn/Line17.sol',['L3.4','L17'],'Ok',{...pair,context:true}]];
  const fixtures=layout.map(([file,ids,name,refusal])=>{
    const contracts=[{name,rows:ids}],g=renderConstructFixture(header,contracts,byId);write(perf,file,g.bytes);
    for(const span of g.spans)if(!refusal||span.row===ids.at(-1)){const {row,...rest}=span;byId[row].fixture=file;byId[row].fixtureSpan=rest;}
    const frontend=refusal?{outcome:'refused',errors:[{type:refusal.type,errorCode:refusal.errorCode,message:refusal.message,
      byteOffset:g.spans.at(refusal.context?0:-1).byteOffset+byId[ids.at(refusal.context?0:-1)].text.indexOf(refusal.at),byteLength:refusal.at.length}]}:{outcome:'accepted'};
    return {path:file,sha256:sha256(g.bytes),contracts,frontend};
  });
  entry.fixture=fixtures[0].path;entry.fixtureSha256=fixtures[0].sha256;
  // The one construct refused only through context has evidence beside its refusal.
  const home=byId.L17,refusal=fs.readFileSync(path.join(perf,home.fixture));
  const edits=[{byteOffset:refusal.indexOf('Pair pair;'),remove:'',insert:'struct Pair { uint a; }\n  ',reason:'Declares struct Pair.'}];
  const evidence={construct:'L17',refusalFixture:home.fixture,path:'fixtures/Syn/Line17Evidence.sol',edits,frontend:{outcome:'accepted'}};
  entry.constructCorrespondence={constructs:rows,fixtures,evidenceOnly:[evidence]};
  writeEvidence(entry,evidence,write,perf);
}
// Fresh bytes and digest for an evidence fixture whose edits changed.
function writeEvidence(entry,item,write,perf){
  const row=entry.constructCorrespondence.constructs.find(r=>r.id===item.construct);
  const g=renderEvidenceFixture(fs.readFileSync(path.join(perf,row.fixture)),Buffer.byteLength(constructFixtureHeader(entry.input,entry.inputRevision)),row.fixtureSpan,item.edits,evidenceFixtureHeader(row.fixture,entry.input,entry.inputRevision));
  write(perf,item.path,g.bytes);item.sha256=sha256(g.bytes);return g;
}
function fixture(t,withConstructs=false,source='/- Local adaptation source. -/\ndef A := 1\n'){
  const directory=fs.mkdtempSync(path.join(os.tmpdir(),'editor-corpus-')),root=path.join(directory,'repo'),perf=path.join(directory,'perf');
  fs.mkdirSync(root);fs.mkdirSync(perf);
  t.after(()=>fs.rmSync(directory,{recursive:true,force:true}));
  const write=(base,file,bytes)=>{const target=path.join(base,file);fs.mkdirSync(path.dirname(target),{recursive:true});fs.writeFileSync(target,bytes);};
  const git=(...args)=>execFileSync('git',['-C',root,...args],{stdio:['ignore','pipe','pipe']}).toString().trim();
  git('init','-q');
  const remoteRevision='a'.repeat(40),snapshotRevision='b'.repeat(40);
  const remotePath='keyext.solidity.examples/contracts/benchmark/Coin.sol',snapshotPath=remotePath.replace('/contracts/','/');
  const repository='https://github.com/SolidiKeY/solkey',url='https://raw.githubusercontent.com/SolidiKeY/solkey/'+remoteRevision+'/'+remotePath;
  const sourceBytes='pragma solidity 0.8.34; contract Coin { function f() public {} }\n';
  const original={
    [prefix+'A.lean']:source,
    [prefix+'Algorithms/LeafKit.lean']:'/- Lean-only helper. -/\ndef helper := 2\n',
    [prefix+'Open.lean']:'/- Undecided module. -/\ndef undecided := 4\n',
    [prefix+'Coin.lean']:'/- '+repository+'/blob/'+remoteRevision+'/'+remotePath+'; snapshot candidate '+snapshotPath+' -/\ndef Coin := 3\n',
    [prefix+'Defi/StakingPool.lean']:'solc_import "StakingPool.ast.json"\n'
  };
  if(withConstructs)original[constructInput]=constructSource;
  for(const [file,bytes] of Object.entries(original))write(root,file,bytes);
  const stakingPath=prefix+'Defi/StakingPool.sol',stakingBytes='pragma solidity 0.8.34; contract StakingPool {}\n';
  write(root,stakingPath,stakingBytes);
  const astPath=prefix+'Defi/StakingPool.ast.json',astBytes=JSON.stringify({header:{source:stakingPath,sourceSha256:sha256(stakingBytes)}});
  write(root,astPath,astBytes);
  write(root,'tests/migration/solkey/'+snapshotPath,sourceBytes);
  const snapshotBytes=JSON.stringify({version:1,commit:snapshotRevision,files:[{path:snapshotPath,sha256:sha256(sourceBytes),bytes:Buffer.byteLength(sourceBytes)}]});
  const snapshotHash=sha256(snapshotBytes);
  write(root,'tests/migration/solkey/snapshot.json',snapshotBytes);
  write(root,'tests/migration/solkey.pin.json',JSON.stringify({commit:snapshotRevision,manifestSha256:snapshotHash}));
  git('add','.');git('-c','user.name=Corpus Test','-c','user.email=corpus-test@example.invalid','-c','commit.gpgsign=false','commit','-qm','fixture');
  const revision=git('rev-parse','HEAD');
  const entry=(input,kind,fixture,bytes)=>{
    const e={input,inputRevision:revision,inputSha256:sha256(original[input]),fixture,fixtureSha256:fixture?sha256(bytes):null,kind,
      source:{revision,path:input,sha256:sha256(original[input])},transformations:kind==='reconstructed'?['Reconstructed fixture from local source.']:[],
      provenance:[{kind:'local-module-narrative',text:input.endsWith('Open.lean')?'Undecided module.':input===constructInput?'Construct source.':'Local adaptation source.'}],
      originalEquivalence:{status:'UNVERIFIABLE',reason:'No original-equivalence claim.'}};
    if(fixture)write(perf,fixture,bytes);
    return e;
  };
  const reconstructed=entry(prefix+'A.lean','reconstructed','fixtures/A.sol','pragma solidity 0.8.34; contract A {}\n');
  const unresolved=entry(prefix+'Open.lean','unresolved',null,null);unresolved.openQuestion='DP3-Q0';
  const helper=prefix+'Algorithms/LeafKit.lean',excluded={input:helper,inputRevision:revision,inputSha256:sha256(original[helper]),kind:'excluded',decision:'H12463',reason:'Lean-only helper.'};
  const remote=entry(prefix+'Coin.lean','pinned-source','fixtures/Coin.sol',sourceBytes);
  remote.source={repository,revision:remoteRevision,path:remotePath,sha256:sha256(sourceBytes),url,trackedCandidate:{repository,revision:snapshotRevision,path:snapshotPath,sha256:sha256(sourceBytes),trackedPath:'tests/migration/solkey/'+snapshotPath,snapshotManifestSha256:snapshotHash}};
  remote.provenance=[{kind:'historical-citation',url,revision:remoteRevision,path:remotePath,sha256:sha256(sourceBytes),snapshotByteIdentity:true}];
  const adjacent=entry(prefix+'Defi/StakingPool.lean','pinned-source','fixtures/Defi/StakingPool.sol',stakingBytes);
  adjacent.source={repository:'https://github.com/SolidiKeY/solidity-lean',revision,path:stakingPath,sha256:sha256(stakingBytes)};
  adjacent.provenance=[{kind:'adjacent-solc-import',path:astPath,sha256:sha256(astBytes)}];
  adjacent.originalEquivalence={status:'verified-adjacent-source',reason:'Exact adjacent source bytes only.'};
  const manifest={schemaVersion:1,corpusRevision:revision,gitProof:'git-corpus-proof.json',inputs:[reconstructed,unresolved,remote,adjacent],exclusions:[excluded]};
  let constructs;
  if(withConstructs){constructs=entry(constructInput,'reconstructed',null,null);constructTable(constructs,write,perf);manifest.inputs.push(constructs);}
  const bound=[...Object.keys(original),stakingPath,astPath,'tests/migration/solkey.pin.json','tests/migration/solkey/snapshot.json',remote.source.trackedCandidate.trackedPath];
  write(perf,manifest.gitProof,JSON.stringify(createProof(root,revision,bound,prefix)));
  // Republish correspondence.json for a manifest whose construct table changed.
  const publish=(m=manifest)=>{const result=validate(m,root,perf,{checkCorrespondence:false});for(const c of result.correspondences)write(perf,c.workload.fixture.replace(/\.sol$/,'/correspondence.json'),correspondenceText(c));};
  if(withConstructs)publish();
  return {root,perf,manifest,reconstructed,unresolved,excluded,remote,adjacent,constructs,write,git,publish,check:m=>validate(m??manifest,root,perf)};
}
test('corpus validates Git-bound bytes while preserving every unresolved original',t=>{
  const f=fixture(t),result=f.check();
  assert.equal(result.inputs,4);assert.equal(result.physicalFixtures,3);assert.equal(result.unresolved.length,3);
  assert.equal(result.originalCoverageComplete,false);assert.equal(result.externalRetrievalClaims.length,1);
  assert.match(result.externalRetrievalClaims[0].boundary,/external retrieval claim.*not reauthenticated/);
  assert.throws(()=>requireOriginals(result),/UNVERIFIABLE/);
});
test('corpus rejects omitted, duplicated, newly added and removed original inputs',t=>{
  const f=fixture(t);
  const missing=structuredClone(f.manifest);missing.inputs.pop();assert.throws(()=>f.check(missing),/every original input exactly once/);
  const duplicate=structuredClone(f.manifest);duplicate.inputs[1]=duplicate.inputs[0];assert.throws(()=>f.check(duplicate),/every original input exactly once/);
  f.write(f.root,prefix+'Extra.lean','def extra := 0');assert.throws(()=>f.check(),/frozen Git inventory/);
  fs.unlinkSync(path.join(f.root,prefix+'Extra.lean'));fs.unlinkSync(path.join(f.root,f.unresolved.input));assert.throws(()=>f.check(),/frozen Git inventory/);
});
test('corpus rejects symbolic, nonexistent, noncommit and inconsistent revisions',t=>{
  const f=fixture(t);
  for(const value of ['HEAD','f'.repeat(40),f.git('rev-parse','HEAD^{tree}')]){
    const m=structuredClone(f.manifest);m.corpusRevision=value;assert.throws(()=>f.check(m));
  }
  const input=structuredClone(f.manifest);input.inputs[0].inputRevision='f'.repeat(40);assert.throws(()=>f.check(input),/Input revision/);
  const source=structuredClone(f.manifest);source.inputs[0].source.revision='f'.repeat(40);assert.throws(()=>f.check(source),/Reconstruction revision/);
});
test('self-consistent working input and manifest edits cannot replace frozen Git bytes',t=>{
  const f=fixture(t),bytes='/- Local adaptation source. -/\ndef A := 999\n';
  f.write(f.root,f.reconstructed.input,bytes);f.reconstructed.inputSha256=sha256(bytes);f.reconstructed.source.sha256=sha256(bytes);
  assert.throws(()=>f.check(),/Current bytes differ from corpus revision/);
});
test('reconstruction metadata cannot point at a different source or promote original identity',t=>{
  const f=fixture(t);
  for(const [field,value,pattern] of [['path',f.unresolved.input,/Reconstruction source/],['sha256','0'.repeat(64),/Reconstruction digest/]]){
    const m=structuredClone(f.manifest);m.inputs[0].source[field]=value;assert.throws(()=>f.check(m),pattern);
  }
  const promoted=structuredClone(f.manifest);promoted.inputs[0].originalEquivalence.status='verified-adjacent-source';assert.throws(()=>f.check(promoted),/cannot establish original identity/);
  const pinned=structuredClone(f.manifest);pinned.inputs[2].originalEquivalence.status='verified-adjacent-source';assert.throws(()=>f.check(pinned),/Only exact adjacent StakingPool/);
});
test('corpus refuses source and fixture path escapes, aliases and symlink inventory',t=>{
  const f=fixture(t);
  for(const value of ['../outside.sol','/tmp/outside.sol','fixtures/../A.sol','fixtures\\A.sol','fixtures//A.sol']){
    const m=structuredClone(f.manifest);m.inputs[0].fixture=value;assert.throws(()=>f.check(m),/canonical relative path/);
    const source=structuredClone(f.manifest);source.inputs[0].source.path=value;assert.throws(()=>f.check(source),/canonical relative path/);
  }
  fs.symlinkSync(path.join(f.perf,'fixtures/A.sol'),path.join(f.perf,'fixtures/Alias.sol'));assert.throws(()=>f.check(),/symlinks/);
});
test('all physical Solidity fixture files must be declared and hash accurate',t=>{
  const f=fixture(t);f.write(f.perf,'unlisted.sol','contract Hidden {}');assert.throws(()=>f.check(),/exactly match declared workload/);
  fs.unlinkSync(path.join(f.perf,'unlisted.sol'));f.write(f.perf,f.reconstructed.fixture,'contract Changed {}');assert.throws(()=>f.check(),/Fixture changed/);
});
test('tracked candidates bind pin, snapshot row, Git bytes and exact source metadata',t=>{
  const f=fixture(t);
  for(const [field,value] of [['revision','c'.repeat(40)],['snapshotManifestSha256','0'.repeat(64)],['sha256','0'.repeat(64)],['trackedPath','tests/migration/solkey/Other.sol'],['repository','https://github.com/Other/solkey']]){
    const m=structuredClone(f.manifest);m.inputs[2].source.trackedCandidate[field]=value;assert.throws(()=>f.check(m));
  }
  const tracked=f.remote.source.trackedCandidate;
  f.write(f.root,tracked.trackedPath,'contract Forged {}');assert.throws(()=>f.check(),/Current bytes differ from corpus revision/);
});
test('changing current pin or snapshot cannot be laundered through updated manifest fields',t=>{
  const f=fixture(t),pinPath='tests/migration/solkey.pin.json';
  const original=fs.readFileSync(path.join(f.root,pinPath));
  f.write(f.root,pinPath,JSON.stringify({commit:'c'.repeat(40),manifestSha256:'0'.repeat(64)}));assert.throws(()=>f.check(),/Current bytes differ from corpus revision/);
  f.write(f.root,pinPath,original);f.write(f.root,'tests/migration/solkey/snapshot.json','{}');assert.throws(()=>f.check(),/Current bytes differ from corpus revision/);
});
test('historical URL must bind the canonical immutable source and a real input citation',t=>{
  const f=fixture(t);
  for(const mutate of [s=>{s.url=s.url.replace('https:','http:');},s=>{s.repository='https://github.com/Other/solkey';},s=>{s.path=s.path.replace('Coin.sol','Other.sol');s.url=s.url.replace('Coin.sol','Other.sol');},s=>{s.revision='c'.repeat(40);s.url=s.url.replace('a'.repeat(40),'c'.repeat(40));}]){
    const m=structuredClone(f.manifest);mutate(m.inputs[2].source);assert.throws(()=>f.check(m));
  }
});
test('self-consistent remote fixture hashes remain unauthenticated retrieval claims',t=>{
  const f=fixture(t),bytes='contract DifferentHistoricalClaim {}\n',hash=sha256(bytes);
  f.write(f.perf,f.remote.fixture,bytes);f.remote.fixtureSha256=hash;f.remote.source.sha256=hash;
  f.remote.provenance[0].sha256=hash;f.remote.provenance[0].snapshotByteIdentity=false;
  const result=f.check();assert.equal(result.originalCoverageComplete,false);
  assert.equal(result.externalRetrievalClaims[0].sha256,hash);
  assert.match(result.externalRetrievalClaims[0].boundary,/not reauthenticated/);
  assert.throws(()=>requireOriginals(result),/UNVERIFIABLE/);
});
test('provenance and transformation schemas reject empty, fabricated and malformed evidence',t=>{
  const f=fixture(t);
  for(const value of [[],{},[null],[{}],[{kind:'local-module-narrative',text:'not in original'}]]){
    const m=structuredClone(f.manifest);m.inputs[0].provenance=value;assert.throws(()=>f.check(m));
  }
  for(const value of [[],[''],[null],[{}],[7]]){
    const m=structuredClone(f.manifest);m.inputs[0].transformations=value;assert.throws(()=>f.check(m));
  }
  const unknown=structuredClone(f.manifest);unknown.inputs[0].source.claimedVerified=true;assert.throws(()=>f.check(unknown),/unknown field/);
});
test('adjacent identity requires checked source, AST digest and actual import correspondence',t=>{
  const f=fixture(t);
  const m=structuredClone(f.manifest);m.inputs[3].provenance[0].sha256='0'.repeat(64);assert.throws(()=>f.check(m),/Adjacent AST digest/);
  const noAst=structuredClone(f.manifest);noAst.inputs[3].provenance=[{kind:'local-module-narrative',text:'solc_import'}];assert.throws(()=>f.check(noAst),/checked AST correspondence/);
  f.write(f.root,f.adjacent.source.path,'contract ChangedAdjacent {}');assert.throws(()=>f.check(),/Current bytes differ from corpus revision/);
});


test('direct tracked candidate still requires the input to name its source path',t=>{
  const f=fixture(t),m=structuredClone(f.manifest);
  m.inputs[2].source=structuredClone(m.inputs[2].source.trackedCandidate);
  m.inputs[2].provenance=[{kind:'input-citation',url:f.remote.source.repository+'/blob/'+f.remote.source.revision+'/'+f.remote.source.path}];
  assert.equal(f.check(m).externalRetrievalClaims.length,0);
  m.inputs[0].kind='pinned-source';m.inputs[0].source=structuredClone(m.inputs[2].source);
  assert.throws(()=>f.check(m),/must be named by checked input/);
});
test('unresolved inputs cannot be silently assigned synthetic physical workloads',t=>{
  const f=fixture(t);f.unresolved.fixture='fixtures/Invented.sol';
  f.unresolved.fixtureSha256=sha256('contract Invented {}');f.write(f.perf,f.unresolved.fixture,'contract Invented {}');
  assert.throws(()=>f.check(),/must not invent a physical workload/);
});

test('committed corpus keeps the frozen contract text and reports every other change',t=>{
  const root=path.resolve(__dirname,'../../..'),manifest=loadManifest(__dirname),result=validate(manifest,root,__dirname);
  const rows=[...manifest.inputs,...manifest.exclusions],changed=rows.filter(e=>sha256(fs.readFileSync(path.join(root,e.input)))!==e.inputSha256).map(e=>e.input).sort();
  assert.deepEqual(result.drift.map(d=>d.input).sort(),changed,'every changed module is reported, and no other');
  for(const input of result.withoutContract)assert.ok(!rows.some(e=>e.input===input),'a listed module is never dropped as contract-free');
  // Only the excluded helper and nothing owed has an empty contract text.
  const empty=contractDigest('');assert.deepEqual(Object.keys(manifest.contractDigests).filter(f=>manifest.contractDigests[f]===empty),manifest.exclusions.map(e=>e.input));
  let generated;try{generated=contractDigests(manifest,root,__dirname);}catch(error){assert.match(error.message,/not in local history/);t.diagnostic('shallow checkout: digests not regenerated');return;}
  assert.equal(generated,fs.readFileSync(path.join(__dirname,'corpus-current-contracts.json'),'utf8'),'contract digests are the generator output from the frozen blobs');
});
// H12781 (DP3-Q16-LIST-DRIFT, option C): the frozen contract text is compared, not proofs.
const contractSource='/- Local adaptation source. -/\nimport X\ndef A : Contract := contract!{\n  ensures x == 1;\n  function f() public { x = 1; }\n}\ntheorem t : p := by simp\n';
function contractFixture(t,withConstructs=false){
  const f=fixture(t,withConstructs,contractSource);
  f.manifest.contractDigests=JSON.parse(contractDigests(f.manifest,f.root,f.perf)).digests;return f;
}
test('proof edits keep a module accepted and every contract change is refused',t=>{
  const f=contractFixture(t),input=f.reconstructed.input,put=text=>f.write(f.root,input,text);
  assert.deepEqual(f.check().drift,[]);
  // Proofs, comments, imports and even the quoted narrative may change: the manifest
  // is still checked, on the frozen bytes.
  put(contractSource.replace('by simp','by decide').replace('Local adaptation source.','Rewritten.').replace('import X','import Y -- contract!{ uint z; }'));
  assert.deepEqual(f.check().drift,[{input,frozenTextChecked:true}]);
  const narrative=structuredClone(f.manifest);narrative.inputs[0].provenance[0].text='Rewritten.';assert.throws(()=>f.check(narrative),/Narrative provenance must occur/);
  const row=structuredClone(f.manifest);row.inputs[0].inputSha256=row.inputs[0].source.sha256=sha256(fs.readFileSync(path.join(f.root,input)));assert.throws(()=>f.check(row),/Original input digest mismatch/);
  for(const [from,to] of [['x = 1; }','x = 2; }'],['ensures x == 1','ensures x == 2'],['def A :','def B :'],['theorem t','def B : Contract := contract!{ uint y; }\ntheorem t']]){
    assert.ok(contractSource.includes(from));put(contractSource.replace(from,to));assert.throws(()=>f.check(),/Contract text differs from corpus revision/,to);
  }
  put('/- Local adaptation source. -/\n/-\n'+contractSource.split('\n').slice(1).join('\n')+'-/\n');assert.throws(()=>f.check(),/Contract text differs/,'a commented-out contract is gone');
  put(contractSource.replace('contract!{','contract! {'));assert.throws(()=>f.check(),/Unsupported spelling of a contract block/);
  put(contractSource+'def C : Contract := { A with name := "C" }\n');assert.throws(()=>f.check(),/Unsupported contract definition/);
  for(const text of ['def C : Solidity.Contract := { vars := [] }','def C : (Contract) := A','def C := { A with inv := [] }','def C := { A with\n  funs := [], inv := [] }','local instance : InContract := ⟨{ vars := [] }⟩','def C := Contract.mk [] []'])
    {put(contractSource+text+'\n');assert.throws(()=>f.check(),/Unsupported contract definition/,text);}
  for(const command of ['solc_import','solc_import_origins_v1','solc_payment_source'])
    {put(contractSource+command+' "N.ast.json" hash 1 as N\n');assert.throws(()=>f.check(),/Contract text differs/,command);}
  // Comment markers in strings neither hide a contract nor unbalance a proof edit.
  put(contractSource+'def a := "/-"\ndef B : Contract := contract!{ uint y; }\ndef b := "-/"\n');assert.throws(()=>f.check(),/Contract text differs/);
  put(contractSource+'#guard "/-".length == 2\n#guard \'"\' != \'x\' -- "\ntheorem u : p := by simp [Contract.mk.injEq]\n');assert.equal(f.check().drift.length,1);
  put(contractSource);assert.deepEqual(f.check().drift,[]);
  f.write(f.root,f.adjacent.input,'solc_import "Other.ast.json"\n');assert.throws(()=>f.check(),/Contract text differs/);
  f.write(f.root,f.adjacent.input,'solc_import "StakingPool.ast.json"\n-- a comment\n');assert.equal(f.check().drift.length,1);
});
test('contract digests are complete, frozen and bound to their revision',t=>{
  const f=contractFixture(t),input=f.reconstructed.input,changed=contractSource.replace('x = 1; }','x = 2; }');
  // A digest updated together with the module is not that of the frozen module.
  f.write(f.root,input,changed);f.manifest.contractDigests[input]=contractDigest(changed);assert.throws(()=>f.check(),/not that of the frozen module/);
  f.write(f.root,input,contractSource);assert.throws(()=>f.check(),/Contract text differs/);
  f.manifest.contractDigests[input]=contractDigest(contractSource);f.check();
  const lost=structuredClone(f.manifest);delete lost.contractDigests[input];assert.throws(()=>f.check(lost),/cover the frozen inventory/);
  const extra=structuredClone(f.manifest);extra.contractDigests[prefix+'New.lean']=contractDigest('');assert.throws(()=>f.check(extra),/cover the frozen inventory/);
});
test('the committed contract digests are pinned where the frozen blobs are absent',t=>{
  const perf=fs.mkdtempSync(path.join(os.tmpdir(),'corpus-digests-'));t.after(()=>fs.rmSync(perf,{recursive:true,force:true}));
  for(const name of [lists.accepted.manifest,lists.accepted.directory,'corpus-current-contracts.json'])fs.cpSync(path.join(__dirname,name),path.join(perf,name),{recursive:true});
  assert.equal(loadManifest(perf).inputs.length,152);
  const file=path.join(perf,'corpus-current-contracts.json'),value=JSON.parse(fs.readFileSync(file));value.digests[prefix+'Mapping.lean']='0'.repeat(64);
  fs.writeFileSync(file,JSON.stringify(value));assert.throws(()=>loadManifest(perf),/generated from the frozen modules/);
});
test('a module without a contract of its own owes no input, and one with a contract must be listed',t=>{
  const f=contractFixture(t),extra=prefix+'Shares.lean',put=text=>f.write(f.root,extra,text);
  put('import A\nvariable {C : Contract}\nlocal instance : InContract := ⟨A⟩\ntheorem s : dl{ x } := by simp\n');
  assert.deepEqual(f.check().withoutContract,[extra]);assert.equal(f.check().inputs,4);
  put('def N : Contract := contract!{ uint y; }\n');assert.throws(()=>f.check(),/Unlisted module defines a contract/);
  for(const command of ['solc_import','solc_import_origins_v1','solc_payment_source','solc_world_factory'])
    {put(command+' "N.ast.json" hash 1 as N\n');assert.throws(()=>f.check(),/Unlisted module defines a contract/,command);}
  put('def N : Solidity.Contract := { vars := [] }\n');assert.throws(()=>f.check(),/Unsupported contract definition/);
  put('solc_import "N.ast.json"\n');assert.throws(()=>f.check(),/Unlisted module defines a contract/);
  for(const text of ['def N : Contract := Other.C\n','def N : Contract where\n','def N := Contract.mk a b\n'])
    {put(text);assert.throws(()=>f.check(),/Unsupported contract definition/,text);}
  put('def N : Contract := contract!\n  { uint y; }\n');assert.throws(()=>f.check(),/Unsupported spelling/);
  fs.unlinkSync(path.join(f.root,extra));
  // A listed module cannot leave by losing its contract or its file.
  f.write(f.root,f.reconstructed.input,'def A := 1\n');assert.throws(()=>f.check(),/Contract text differs/);
  fs.unlinkSync(path.join(f.root,f.reconstructed.input));assert.throws(()=>f.check(),/frozen Git inventory/);
});
test('the excluded helper may change its proofs but gains no Solidity; construct inputs and bound sources stay exact',t=>{
  const f=contractFixture(t,true),helper=f.excluded.input;
  f.write(f.root,helper,'/- Lean-only helper, edited. -/\ndef helper := 3\n');assert.deepEqual(f.check().drift.map(d=>d.input),[helper]);
  for(const text of ['def helper := sol{ n = 1; }','solc_payment_source "P.ast.json" hash 1 as P'])
    {f.write(f.root,helper,text+'\n');assert.throws(()=>f.check(),/Excluded module contains Solidity text/);}
  f.write(f.root,helper,'/- Lean-only helper. -/\ndef helper := 2\n');
  f.write(f.root,constructInput,constructSource+'\n-- a comment\n');assert.throws(()=>f.check(),/Current bytes differ from corpus revision/);
  f.write(f.root,constructInput,constructSource);f.check();
  f.write(f.root,f.adjacent.source.path,'contract ChangedAdjacent {}');assert.throws(()=>f.check(),/Current bytes differ from corpus revision/);
});
test('a shallow checkout compares contract text and says that the frozen bytes were not read',t=>{
  const f=contractFixture(t),shallow=path.join(path.dirname(f.root),'shallow'),input=f.reconstructed.input;
  f.write(f.root,input,contractSource.replace('by simp','by decide'));f.git('add','.');
  f.git('-c','user.name=Corpus Test','-c','user.email=corpus-test@example.invalid','-c','commit.gpgsign=false','commit','-qm','proof edit');
  execFileSync('git',['clone','--quiet','--depth=1',require('node:url').pathToFileURL(f.root).href,shallow]);
  assert.deepEqual(validate(f.manifest,shallow,f.perf).drift,[{input,frozenTextChecked:false}]);
  f.write(shallow,input,contractSource.replace('x = 1; }','x = 2; }'));assert.throws(()=>validate(f.manifest,shallow,f.perf),/Contract text differs/);
  assert.throws(()=>contractDigests(f.manifest,shallow,f.perf),/not in local history/);
});
test('contract text is the named verbatim block, independent of comments and statement blocks around it',()=>{
  assert.deepEqual(contractText(contractSource),[{name:'A',text:'ensures x == 1;\n  function f() public { x = 1; }'}]);
  assert.deepEqual(contractText('/- contract!{ a } solc_import "x" -/\nexample : sol{ n = 1; } = x := rfl\n'),[]);
  assert.deepEqual(contractText('solc_import "S.ast.json" hash 0x1 \ndef B : Contract := contract!{ uint x; }\n').map(x=>x.name??x.text),['solc_import "S.ast.json" hash 0x1 def B : Contract := contract!{ uint x; }','B']);
  // Every line of an import command counts; the text after its blank line does not.
  const imported=name=>contractText('solc_import "S.ast.json"\n  hash 0x1\n  as '+name+' testing\n\ntheorem t : p := q\n');
  assert.deepEqual(imported('S'),[{name:null,text:'solc_import "S.ast.json" hash 0x1 as S testing'}]);assert.notDeepEqual(imported('T'),imported('S'));
});
// H12613: the replaced list is a record. It is checked against its own proof and
// its pinned bytes; only the accepted list is compared with current files.
function recordTree(t){
  const perf=fs.mkdtempSync(path.join(os.tmpdir(),'corpus-record-'));t.after(()=>fs.rmSync(perf,{recursive:true,force:true}));
  for(const name of [lists.record.manifest,lists.record.directory,'git-corpus-proof.json'])fs.cpSync(path.join(__dirname,name),path.join(perf,name),{recursive:true});
  const names=()=>{const m=JSON.parse(fs.readFileSync(path.join(perf,lists.record.manifest)));return [lists.record.manifest,m.gitProof,...m.fragments].sort();};
  const digest=()=>sha256(names().map(name=>name+' '+sha256(fs.readFileSync(path.join(perf,name)))+'\n').join(''));
  const edit=(name,change)=>{const file=path.join(perf,name),value=JSON.parse(fs.readFileSync(file));change(value);fs.writeFileSync(file,JSON.stringify(value));};
  return {perf,digest,edit};
}
test('the recorded list agrees with its own Git proof and is not the accepted list',t=>{
  const root=path.resolve(__dirname,'../../..'),record=validateRecord(__dirname),accepted=loadManifest(__dirname),old=loadManifest(__dirname,lists.record);
  assert.deepEqual(record,{record:true,corpusRevision:'b8cea4f11a575cd9433973d2df2e58e7970da583',inputs:152,exclusions:1});
  assert.notEqual(accepted.corpusRevision,record.corpusRevision);assert.notEqual(accepted.gitProof,old.gitProof);
  assert.deepEqual(accepted.inputs.map(e=>e.input),old.inputs.map(e=>e.input),'both lists owe the same inputs');
  assert.deepEqual(accepted.exclusions.map(e=>[e.input,e.inputSha256]),old.exclusions.map(e=>[e.input,e.inputSha256]));
  // The five modules whose bytes changed since the record, and no other.
  assert.deepEqual(accepted.inputs.filter((e,i)=>e.inputSha256!==old.inputs[i].inputSha256).map(e=>e.input.slice(prefix.length)),
    ['Defi/ERC4626.lean','Swc/WalletOk.lean','Swc/WalletRefundNoSub.lean','Tokens/ERC20.lean','Tokens/SolmateERC20.lean']);
  // The record cannot stand in for the accepted list: current files refuse it.
  assert.throws(()=>validate(old,root,__dirname),/Current bytes differ from corpus revision|exactly match frozen Git inventory|Excluded module digest mismatch/);
  assert.throws(()=>requireOriginals(record),/recorded list is not acceptance evidence/);
  // It needs neither current sources nor fixtures.
  assert.deepEqual(validateRecord(recordTree(t).perf),record);
});
test('the record check refuses changed bytes, and a consistent rewrite that its proof does not support',t=>{
  const refuses=(change,reason)=>{const f=recordTree(t);change(f);
    assert.throws(()=>validateRecord(f.perf),/must stay byte for byte unchanged|exactly match declared index/);assert.throws(()=>validateRecord(f.perf,f.digest()),reason);};
  const first='corpus/Algorithms.json';
  {const f=recordTree(t);fs.appendFileSync(path.join(f.perf,first),'\n');assert.throws(()=>validateRecord(f.perf),/must stay byte for byte unchanged/);}
  refuses(f=>f.edit(first,rows=>rows.pop()),/own frozen Git inventory/);
  refuses(f=>f.edit(first,rows=>{rows[0].input=rows[0].input.replace('.lean','X.lean');}),/own frozen Git inventory/);
  refuses(f=>f.edit(first,rows=>{rows[0].inputRevision='0'.repeat(40);}),/Recorded input revision/);
  refuses(f=>f.edit(first,rows=>{rows[0].inputSha256='';}),/must be SHA256/);
  refuses(f=>f.edit(lists.record.manifest,m=>{m.corpusRevision='0'.repeat(40);}),/only the exact frozen commit/);
  refuses(f=>f.edit('git-corpus-proof.json',p=>{delete p.objects[Object.keys(p.objects)[0]];}),/proof/i);
  assert.throws(()=>loadManifest(__dirname,{...lists.record}),/Unknown corpus list/);
});
test('an unresolved input must cite its open question and a resolved one must not',t=>{
  const f=fixture(t);
  assert.deepEqual(f.check().openObligations,[{input:f.unresolved.input,openQuestion:'DP3-Q0'}]);
  for(const value of [undefined,null,'','q8','DP3','see DP3-Q0',7]){
    const m=structuredClone(f.manifest);
    if(value===undefined)delete m.inputs[1].openQuestion;else m.inputs[1].openQuestion=value;
    assert.throws(()=>f.check(m),/must cite its open question/);
  }
  for(const at of [0,2,3]){
    const m=structuredClone(f.manifest);m.inputs[at].openQuestion='DP3-Q0';
    assert.throws(()=>f.check(m),/Only an unresolved input cites an open question/);
    const answered=structuredClone(f.manifest);answered.inputs[at].recordedAnswer='Accepted.';
    assert.throws(()=>f.check(answered),/Only an unresolved input cites an open question/);
  }
  // A recorded answer is text only: it cannot resolve the entry or stand in for a fixture.
  const answered=structuredClone(f.manifest);answered.inputs[1].recordedAnswer='Needs an authentic input.';
  const result=f.check(answered);assert.equal(result.physicalFixtures,3);assert.equal(result.openObligations.length,1);
  for(const value of ['',null,7]){const m=structuredClone(answered);m.inputs[1].recordedAnswer=value;assert.throws(()=>f.check(m),/Recorded answer/);}
});
// H12463: a module with no Solidity text owes no editor input. It leaves the
// corpus only by name, with a reason and its digest, never by omission.
test('an excluded module needs its name, reason, digest and decision, and must exist',t=>{
  const f=fixture(t);
  assert.deepEqual(f.check().exclusions,[f.excluded]);assert.equal(f.check().inputs,4);
  const mutate=(change,pattern)=>{const m=structuredClone(f.manifest);change(m.exclusions[0],m);assert.throws(()=>f.check(m),pattern);};
  // Neither in the corpus nor on the list, on both, or listed twice.
  mutate((e,m)=>{m.exclusions=[];},/neither in the corpus nor excluded: .*LeafKit\.lean/);
  mutate((e,m)=>{m.inputs.shift();},/neither in the corpus nor excluded: .*A\.lean/);
  mutate((e,m)=>{delete m.exclusions;},/needs its list of excluded modules/);
  mutate((e,m)=>{m.exclusions.push(structuredClone(e));},/exactly once, in the corpus or on the exclusion list/);
  mutate((e,m)=>{m.inputs.push({...structuredClone(m.inputs[1]),input:e.input});},/exactly once, in the corpus or on the exclusion list/);
  for(const field of ['input','inputRevision','inputSha256','kind','decision','reason'])mutate(e=>{delete e[field];},/Excluded module missing/);
  for(const value of ['',null,'  '])mutate(e=>{e.reason=value;},/Exclusion reason/);
  for(const value of ['',null,'DP3-Q8'])mutate(e=>{e.decision=value;},/must cite its decision/);
  mutate(e=>{e.inputSha256='0'.repeat(64);},/Excluded module digest mismatch/);
  mutate(e=>{e.inputRevision='0'.repeat(40);},/revision must equal frozen/);
  mutate(e=>{e.fixture='fixtures/Invented.sol';},/unknown field fixture/);
  mutate(e=>{e.input='../LeafKit.lean';},/canonical relative path/);
  mutate(e=>{e.input=prefix+'Gone.lean';},/Excluded module is missing/);
  // A new benchmark is not covered by the list, and a listed one cannot disappear.
  f.write(f.root,prefix+'Extra.lean','def extra := 0');assert.throws(()=>f.check(),/frozen Git inventory/);fs.unlinkSync(path.join(f.root,prefix+'Extra.lean'));
  // Edited bytes stay refused when the list follows them.
  f.write(f.root,f.excluded.input,'def helper := 3\n');mutate(e=>{e.inputSha256=sha256('def helper := 3\n');},/Current bytes differ from corpus revision/);
  fs.unlinkSync(path.join(f.root,f.excluded.input));assert.throws(()=>f.check(),/Excluded module is missing/);
});
test('a module holding any recognized form of Solidity text cannot be excluded',t=>{
  const f=fixture(t);
  for(const text of ['def C : Contract := contract!{ uint n; }','example : sol{ n = 1; } = x := rfl','example : sol[C]{ f(); } = x := rfl','solc_import "C.ast.json"',
    '/-- `C.sol` -/\ndef a := 1','/--\n```solidity\nn = 1;\n```\n-/\ndef a := 1','/-- function f() public {} -/\ndef a := 1','/-- contract C { uint n; } -/\ndef a := 1',
    'local instance : InContract := ⟨C⟩','/- sol{ n = 1; } -/',
    '/- contract C is A\n{ } -/','/- struct P\n{ uint n; } -/','/- receive() external payable { } -/','/- mapping(address => uint) m; -/','/- uint public x = 5; -/','/- address[] owners; -/','/-\n```\nn = 1;\n```\n-/']){
    assert.notDeepEqual(solidityText(text),[],text);
    f.write(f.root,f.excluded.input,text);const m=structuredClone(f.manifest);m.exclusions[0].inputSha256=sha256(text);
    assert.throws(()=>f.check(m),/Excluded module contains Solidity text/,text);
  }
  assert.deepEqual(solidityText('/-- `sol_prove` closes the contract leaf of a function by `sol_close`. -/\ntheorem t : True := trivial'),[]);
});
test('committed corpus owes 152 inputs and excludes exactly LeafKit',()=>{
  const root=path.resolve(__dirname,'../../..'),manifest=loadManifest(__dirname),result=validate(manifest,root,__dirname);
  assert.equal(result.inputs,152);assert.equal(result.physicalFixtures,152);
  assert.deepEqual(result.openObligations,[]);assert.ok(manifest.inputs.every(e=>e.kind!=='unresolved'&&e.fixture!==null));
  // Original identity is still claimed for the adjacent source alone.
  assert.equal(result.originalCoverageComplete,false);assert.throws(()=>requireOriginals(result),/UNVERIFIABLE/);
});
// Needs no frozen checkout: the list, the entries and the modules' own text.
test('the exclusion list is exactly LeafKit, the one listed module without Solidity text',()=>{
  const root=path.resolve(__dirname,'../../..'),manifest=loadManifest(__dirname),read=file=>fs.readFileSync(path.join(root,file),'utf8');
  assert.deepEqual(manifest.exclusions.map(e=>[e.input,e.inputSha256,e.decision]),[[prefix+'Algorithms/LeafKit.lean','42994f61d91e5ac6fbf8824998af0c89f7b006f27d52a0772eaed59be06e1643','H12463']]);
  assert.match(manifest.exclusions[0].reason,/^Proof-helper module with no Solidity text/);
  assert.deepEqual(solidityText(read(manifest.exclusions[0].input)),[]);
  assert.equal(manifest.inputs.length,152);
  for(const entry of manifest.inputs)assert.notDeepEqual(solidityText(read(entry.input)),[],'a module without Solidity text is no input: '+entry.input);
});
test('committed Syntax input maps every original construct to a fixture span or a pinned refusal',()=>{
  const root=path.resolve(__dirname,'../../..'),manifest=loadManifest(__dirname),result=validate(manifest,root,__dirname);
  const input=prefix+'Syntax.lean',entry=manifest.inputs.find(e=>e.input===input);
  assert.equal(entry.kind,'reconstructed');assert.equal(entry.fixture,'fixtures/Syntax.sol');assert.equal(entry.originalEquivalence.status,'UNVERIFIABLE');
  assert.deepEqual([...new Set(result.constructs.map(c=>c.input))],[input],'no other input changes shape');
  const blocks=solidityBlocks(fs.readFileSync(path.join(root,input),'utf8')),table=entry.constructCorrespondence.constructs;
  assert.equal(blocks.length,42);assert.equal(table.filter(row=>row.form!=='member').length,42);assert.equal(table.filter(row=>row.form==='member').length,13);
  // Every named contract definition of the input is a construct.
  assert.deepEqual(table.filter(row=>row.form==='contract'&&!/^Line[0-9]+$/.test(row.contract)).map(row=>row.contract),entry.sourceCorrespondence.contractDefinitions.map(d=>d.name));
  const refused=result.constructs.filter(c=>c.frontend==='refused'),accepted=result.constructs.filter(c=>c.frontend==='accepted');
  assert.equal(refused.length,38);assert.equal(accepted.length,17);
  assert.ok(accepted.every(c=>c.fixture===entry.fixture&&c.original==='elaborates'),'accepted constructs are spans of the workload');
  // Retained negative coverage: each construct the original refuses keeps a refusal
  // fixture of its own. For nine the frontend's error lies in the construct's text;
  // for six it lies only in context that is itself a pinned refusal, so the
  // frontend's verdict on the construct's own text is not observed.
  const negative=result.constructs.filter(c=>c.original==='refused');
  assert.equal(negative.length,15);assert.ok(negative.every(c=>c.frontend==='refused'&&c.fixture.startsWith('fixtures/Syntax/')));
  assert.deepEqual(negative.filter(c=>c.refusedBy==='construct').map(c=>c.id),['L72','L138','L142','L196','L244','L248','L252','L259','L266']);
  assert.deepEqual(negative.filter(c=>c.refusedBy==='context').map(c=>c.id),['L121','L124','L155','L234','L237','L240']);
  assert.deepEqual(refused.filter(c=>c.refusedBy==='context'&&c.original==='elaborates').map(c=>c.id),['L34.45','L108','L112','L116','L135','L167','L179','L193']);
  assert.ok(refused.every(c=>['construct','context'].includes(c.refusedBy))&&accepted.every(c=>!Object.hasOwn(c,'refusedBy')));
  assert.equal(new Set(refused.map(c=>c.fixture)).size,38);assert.equal(result.constructFixtures.length,39);
  // The published table (its bytes are checked by validate) covers each construct once.
  const [published]=result.correspondences;
  assert.deepEqual(published,JSON.parse(fs.readFileSync(path.join(__dirname,'fixtures/Syntax/correspondence.json'),'utf8')));
  assert.deepEqual({...published.coverage,note:undefined},{constructs:55,fixtureSpan:17,refusalFixture:38,refusedByConstruct:24,refusedByContext:14,note:undefined});
  assert.deepEqual(published.constructs.map(c=>c.id),table.map(row=>row.id));
  // H12464: the 14 refused only through context have evidence, which adds to no count.
  const context=refused.filter(c=>c.refusedBy==='context').map(c=>c.id);
  assert.equal(context.length,14);assert.deepEqual(result.evidenceOnly.map(e=>e.construct),context);
  assert.deepEqual(result.evidenceOnly.filter(e=>e.frontend.outcome==='accepted').map(e=>e.construct),['L108','L112','L116','L135','L155','L167','L179','L193','L234']);
  const evidence=new Set(result.evidenceOnly.map(e=>e.path));assert.equal(evidence.size,14);
  assert.ok(result.constructs.every(c=>!evidence.has(c.fixture))&&result.constructFixtures.every(x=>!evidence.has(x.path))&&manifest.inputs.every(e=>!evidence.has(e.fixture)));
  // Final disposition: accepted per construct, original identity never claimed.
  assert.match(entry.originalEquivalence.reason,/^Final disposition \(H9841, H12464\)/);assert.deepEqual(published.originalEquivalence,entry.originalEquivalence);
  assert.ok(result.unresolved.some(u=>u.input===input));
});
// The expected refusals are compiler facts: without the pinned compiler this
// fails, rather than trusting the recorded outcomes.
test('pinned compiler accepts the Syntax workload and refuses each refusal fixture exactly as recorded',async()=>{
  const root=path.resolve(__dirname,'../../..'),result=validate(loadManifest(__dirname),root,__dirname),{outcomeOf,close}=await compiler(root);
  try{
    assert.ok(result.constructFixtures.length);
    for(const item of result.constructFixtures)assert.deepEqual(outcomeOf(path.join(__dirname,item.path)),item.frontend,'frontend outcome changed: '+item.path);
  }finally{close();}
});
// Reads only the manifest and the fixtures, so it runs on any checkout.
test('pinned compiler reports each evidence verdict as recorded, and every declared edit is needed for it',async()=>{
  const root=path.resolve(__dirname,'../../..'),entry=loadManifest(__dirname).inputs.find(e=>e.constructCorrespondence),table=entry.constructCorrespondence;
  const {outcomeOf,out,close}=await compiler(root),bodyOffset=Buffer.byteLength(constructFixtureHeader(entry.input,entry.inputRevision));
  try{
    assert.equal(table.evidenceOnly.length,14);
    for(const item of table.evidenceOnly){
      assert.deepEqual(outcomeOf(path.join(__dirname,item.path)),item.frontend,'evidence verdict changed: '+item.path);
      const row=table.constructs.find(r=>r.id===item.construct),refusal=fs.readFileSync(path.join(__dirname,row.fixture));
      for(const edit of item.edits){
        // Without any one edit the frontend refuses, with an error outside the
        // construct or, for an accepted construct, with one it no longer reports.
        const g=renderEvidenceFixture(refusal,bodyOffset,row.fixtureSpan,item.edits.filter(e=>e!==edit),''),file=path.join(out,'less.sol');
        fs.writeFileSync(file,g.bytes);const less=outcomeOf(file);
        assert.equal(less.outcome,'refused','unneeded edit: '+item.path+': '+edit.reason);
        if(item.frontend.outcome==='refused')assert.ok(less.errors.some(e=>e.byteOffset<g.span.byteOffset||e.byteOffset+e.byteLength>g.span.byteOffset+g.span.byteLength),'unneeded edit: '+item.path+': '+edit.reason);
      }
    }
  }finally{close();}
});
async function compiler(root){
  const {compileFixture}=await import('../../../scripts/solc-ast.mjs');
  const out=fs.mkdtempSync(path.join(os.tmpdir(),'editor-corpus-constructs-'));
  function outcomeOf(file){
    try{compileFixture({args:['--source',file,'--out',path.join(out,'row.json'),'--no-wrapper','--project-root',root],analysisOnly:true,quiet:true});return {outcome:'accepted'};}
    catch(error){
      assert.ok(Array.isArray(error.diagnostics),file+': '+error.message);
      return {outcome:'refused',errors:error.diagnostics.filter(d=>d.severity==='error').map(d=>({type:d.type,errorCode:d.errorCode,message:d.message,byteOffset:d.sourceLocation.start,byteLength:d.sourceLocation.end-d.sourceLocation.start}))};
    }
  }
  return {outcomeOf,out,close:()=>fs.rmSync(out,{recursive:true,force:true})};
}
// Rebuild a table after moving constructs between fixtures, with fresh bytes, digests and spans.
function relayout(f,table,layout){
  const rows=Object.fromEntries(table.constructs.map(r=>[r.id,r])),header=constructFixtureHeader(constructInput,f.constructs.inputRevision);
  table.fixtures=layout.map(([file,contracts,frontend,subjects])=>{
    const g=renderConstructFixture(header,contracts,rows);f.write(f.perf,file,g.bytes);
    for(const span of g.spans)if(subjects.includes(span.row)){const {row,...rest}=span;rows[row].fixture=file;rows[row].fixtureSpan=rest;}
    return {path:file,sha256:sha256(g.bytes),contracts,frontend};
  });
  f.constructs.fixture=table.fixtures[0].path;f.constructs.fixtureSha256=table.fixtures[0].sha256;
}
test('construct correspondence is exhaustive, verbatim and regenerated from input spans',t=>{
  const f=fixture(t,true),result=f.check();
  assert.equal(result.inputs,5);assert.equal(result.physicalFixtures,4);assert.equal(result.constructFixtures.length,6);
  assert.deepEqual(result.constructs.map(c=>[c.id,c.original,c.frontend,c.refusedBy]),[['L3','elaborates','refused','construct'],['L3.3','elaborates','accepted',undefined],['L3.4','elaborates','refused','construct'],
    ['L3.5','elaborates','accepted',undefined],['L9','elaborates','accepted',undefined],['L12','refused','refused','construct'],['L15','refused','refused','construct'],['L17','elaborates','refused','context']]);
  const mutate=(change,pattern)=>{const m=structuredClone(f.manifest);change(m.inputs[4].constructCorrespondence,m.inputs[4]);assert.throws(()=>f.check(m),pattern);};
  const at=(c,id)=>c.constructs.find(row=>row.id===id);
  // Omitted, duplicated or invented constructs.
  mutate(c=>{c.constructs.pop();},/Every Solidity block of the input needs exactly one construct/);
  mutate(c=>{c.constructs.splice(c.constructs.indexOf(at(c,'L9')),1);},/Every Solidity block of the input needs exactly one construct/);
  mutate(c=>{c.constructs.push(structuredClone(c.constructs[0]));},/Duplicate construct/);
  // Text, position, contract and original outcome come from the input.
  mutate(c=>{at(c,'L9').text='n = 2;';},/verbatim input span/);
  mutate(c=>{at(c,'L9').start.character++;},/verbatim input span/);
  mutate(c=>{at(c,'L9').contract='Other';},/Construct L9 contract/);
  mutate(c=>{at(c,'L12').original={outcome:'elaborates'};},/must record the original outcome/);
  mutate(c=>{at(c,'L12').original.message='error: something else';},/must record the original outcome/);
  mutate(c=>{at(c,'L3').original={outcome:'refused',message:'error: invented'};},/must record the original outcome/);
  // Members tile their block: none dropped, none reaching past it into Lean text.
  mutate(c=>{c.constructs.splice(c.constructs.indexOf(at(c,'L3.4')),1);},/Members must tile L3 in order/);
  mutate(c=>{c.constructs.splice(c.constructs.indexOf(at(c,'L3.5')),1);},/Members must cover all of L3/);
  mutate(c=>{const m=at(c,'L3.5');m.end={line:7,character:35};m.text=constructSource.split('\n').slice(4,7).join('\n').trimStart();},/Member must lie inside L3/);
  mutate(c=>{const m=at(c,'L3.4');m.start=structuredClone(at(c,'L3.3').start);m.text='uint n;\n  Pair pair;';},/Member must lie inside L3/);
  mutate(c=>{at(c,'L3.4').original={outcome:'refused',message:'error: x'};},/Member shares its block outcome/);
  // Spans and fixture assignment.
  mutate(c=>{at(c,'L9').fixtureSpan.byteOffset++;},/Stale fixture span/);
  mutate(c=>{at(c,'L12').fixture='fixtures/Syn.sol';},/occur once in its fixture/);
  mutate(c=>{at(c,'L15').fixture='fixtures/Syn/Missing.sol';},/Construct fixture is not declared/);
  // Refusals: exact expected errors inside input text of the pinned construct.
  mutate(c=>{c.fixtures[3].frontend={outcome:'refused',errors:[]};},/Frontend refusal needs its expected errors/);
  mutate(c=>{c.fixtures[3].frontend.errors[0].byteOffset=0;},/not in the envelope/);
  mutate(c=>{c.fixtures[3].frontend.errors[0].byteOffset=at(c,'L3.3').fixtureSpan.byteOffset;c.fixtures[3].frontend.errors[0].byteLength=1;},/not itself a pinned refusal/);
  mutate(c=>{c.fixtures[0].frontend={outcome:'refused',errors:c.fixtures[3].frontend.errors};},/The workload fixture must be accepted by the frontend/);
  mutate(c=>{c.fixtures[3].frontend.claimed=true;},/Frontend refusal unknown field/);
  // The workload must be a declared, accepted construct fixture of this input.
  mutate((c,e)=>{e.fixture='fixtures/Syn/Line3.sol';e.fixtureSha256=c.fixtures[1].sha256;},/Construct fixture must be the workload or lie in its directory/);
  mutate((c,e)=>{e.kind='unresolved';e.openQuestion='DP3-Q9-SYNTAX';},/must not invent a physical workload/);
  mutate(c=>{c.fixtures[4].path='fixtures/Other/Line15.sol';},/lie in its directory/);
  // Offline, a recorded outcome is only a claim; the compiler test pins the committed ones.
  {const m=structuredClone(f.manifest);m.inputs[4].constructCorrespondence.fixtures[3].frontend={outcome:'accepted'};
    assert.throws(()=>f.check(m),/Construct correspondence is stale/);f.publish(m);
    assert.deepEqual(f.check(m).constructs.find(c=>c.id==='L12'),{input:constructInput,id:'L12',original:'refused',frontend:'accepted',fixture:'fixtures/Syn/Line12.sol'});}
});
test('evidence-only fixtures are declared context edits beside a refusal and are never counted',t=>{
  const f=fixture(t,true),result=f.check(),table=f.constructs.constructCorrespondence;
  assert.deepEqual(result.evidenceOnly,[{input:constructInput,construct:'L17',path:'fixtures/Syn/Line17Evidence.sol',refusalFixture:'fixtures/Syn/Line17.sol',frontend:{outcome:'accepted'}}]);
  // An accepted evidence verdict changes no count and no construct's coverage.
  assert.equal(result.physicalFixtures,4);assert.equal(result.constructFixtures.length,6);assert.equal(result.constructs.find(c=>c.id==='L17').frontend,'refused');
  const [published]=result.correspondences;assert.equal(published.evidenceOnly.counted,false);
  assert.deepEqual({...published.coverage,note:undefined},{constructs:8,fixtureSpan:3,refusalFixture:5,refusedByConstruct:4,refusedByContext:1,note:undefined});
  const mutate=(change,pattern)=>{const m=structuredClone(f.manifest),c=m.inputs[4].constructCorrespondence;change(c.evidenceOnly[0],c,m);assert.throws(()=>f.check(m),pattern);};
  // Counting it: as a construct fixture, as a construct's home, or as a workload.
  mutate((e,c)=>{c.fixtures.push({path:e.path,sha256:e.sha256,contracts:c.fixtures[5].contracts,frontend:{outcome:'accepted'}});},/exactly its input spans/);
  mutate((e,c)=>{c.constructs.find(r=>r.id==='L17').fixture=e.path;},/Construct fixture is not declared/);
  mutate((e,c,m)=>{m.inputs[0].fixture=e.path;m.inputs[0].fixtureSha256=e.sha256;},/evidence-only fixture is never counted/);
  mutate((e,c,m)=>{m.inputs[4].fixture=e.path;m.inputs[4].fixtureSha256=e.sha256;},/Construct fixture must be the workload or lie in its directory|workload fixture must be a construct fixture/);
  // Exactly the constructs refused through context, each beside its refusal.
  mutate((e,c)=>{c.evidenceOnly=[];},/Exactly the constructs refused only through context/);
  mutate((e,c)=>{delete c.evidenceOnly;},/Construct correspondence missing evidenceOnly/);
  mutate(e=>{e.construct='L12';},/Exactly the constructs refused only through context/);
  mutate((e,c)=>{c.evidenceOnly.push(structuredClone(e));},/Exactly the constructs refused only through context/);
  mutate(e=>{e.refusalFixture='fixtures/Syn/Line12.sol';},/must name the refusal fixture/);
  mutate(e=>{e.path='fixtures/Syn/Other.sol';},/must stand beside its refusal fixture/);
  mutate(e=>{e.counted=true;},/Evidence-only fixture unknown field/);
  // The transformation is declared, explained and complete.
  mutate(e=>{e.edits=[];},/must declare its transformation/);
  mutate(e=>{e.edits[0].reason='';},/Evidence edit reason/);
  mutate(e=>{e.edits[0].insert='';},/changes nothing/);
  mutate(e=>{e.edits[0].insert='struct Pair { uint b; }\n  ';},/exactly its refusal fixture with the declared edits/);
  mutate(e=>{e.edits[0].remove='Other';},/removes text the refusal fixture does not have/);
  mutate(e=>{e.edits.push(structuredClone(e.edits[0]));e.edits[1].byteOffset--;},/ascending and disjoint/);
  mutate(e=>{e.edits[0].byteOffset=0;},/context only/);
  const own=table.constructs.find(r=>r.id==='L17').fixtureSpan;
  mutate(e=>{e.edits[0]={byteOffset:own.byteOffset,remove:'pair',insert:'x',reason:'Rewrites the construct.'};},/context only/);
  // The verdict is a recorded outcome about the construct, not about its context.
  mutate(e=>{e.frontend={outcome:'UNVERIFIABLE'};},/Unknown frontend outcome/);
  mutate(e=>{e.frontend={outcome:'refused',errors:[]};},/Frontend refusal needs its expected errors/);
  const error=byteOffset=>({outcome:'refused',errors:[{type:'TypeError',errorCode:'1',message:'x',byteOffset,byteLength:1}]});
  mutate(e=>{e.frontend=error(0);},/still has a frontend error outside the construct/);
  {const m=structuredClone(f.manifest),e=m.inputs[4].constructCorrespondence.evidenceOnly[0],bytes=fs.readFileSync(path.join(f.perf,e.path));
    e.frontend=error(bytes.indexOf('pair = pair;'));f.publish(m);assert.deepEqual(f.check(m).evidenceOnly[0].frontend,e.frontend);f.publish();f.check();}
  // The file itself: changed, or present without being declared.
  const file=table.evidenceOnly[0].path,bytes=fs.readFileSync(path.join(f.perf,file));
  f.write(f.perf,file,bytes+'// more\n');assert.throws(()=>f.check(),/Fixture changed/);f.write(f.perf,file,bytes);
  f.write(f.perf,'fixtures/Syn/Line12Evidence.sol','contract X {}');assert.throws(()=>f.check(),/exactly match declared workload/);
});
test('the published correspondence must be the table derived from the manifest',t=>{
  const f=fixture(t,true),file='fixtures/Syn/correspondence.json',value=JSON.parse(fs.readFileSync(path.join(f.perf,file),'utf8'));f.check();
  for(const change of [v=>{v.constructs.pop();},v=>{v.coverage.fixtureSpan++;},v=>{v.constructs.at(-1).coverage='fixture-span';},v=>{v.constructs.at(-1).expectedRefusal=[];},
    v=>{v.constructs.at(-1).refusalFixture=v.evidenceOnly.fixtures[0].path;},v=>{v.evidenceOnly.counted=true;},v=>{v.originalEquivalence.status='verified-adjacent-source';},v=>{v.compiler='other';}]){
    const v=structuredClone(value);change(v);f.write(f.perf,file,correspondenceText(v));assert.throws(()=>f.check(),/Construct correspondence is stale/);
  }
  fs.unlinkSync(path.join(f.perf,file));assert.throws(()=>f.check(),/ENOENT/);
});
test('construct context is derived and the workload cannot shed or absorb constructs',t=>{
  const accepted={outcome:'accepted'};
  const pairError=(table,file,row)=>{const fx=table.fixtures.find(x=>x.path===file),r=table.constructs.find(x=>x.id===row),header=constructFixtureHeader(constructInput,'0'.repeat(40));
    const span=renderConstructFixture(header,fx.contracts,Object.fromEntries(table.constructs.map(x=>[x.id,x]))).spans.find(s=>s.row===row);
    fx.frontend={outcome:'refused',errors:[{type:'DeclarationError',errorCode:'7920',message:'Identifier not found or not unique.',byteOffset:span.byteOffset+r.text.indexOf('Pair'),byteLength:4}]};};
  const keep=table=>table.fixtures.filter(x=>!['fixtures/Syn.sol','fixtures/Syn/Line12.sol'].includes(x.path)).map(x=>[x.path,x.contracts,x.frontend,[x.contracts[0].rows.at(-1)]]);
  // An accepted statement block cannot be pushed out of the workload behind refused context it never reaches.
  {const f=fixture(t,true),table=f.constructs.constructCorrespondence,rest=keep(table);
    relayout(f,table,[['fixtures/Syn.sol',[{name:'Ok',rows:['L3.3','L3.5']}],accepted,['L3.3','L3.5']],['fixtures/Syn/Line9.sol',[{name:'Ok',rows:['L3.3','L3.4','L9']}],accepted,['L9']],
      ['fixtures/Syn/Line12.sol',[{name:'Ok',rows:['L3.3','L12']}],table.fixtures[3].frontend,['L12']],...rest]);
    pairError(table,'fixtures/Syn/Line9.sol','L3.4');
    assert.throws(()=>f.check(),/A construct fixture is its construct after its derived context/);}
  // Nor may a refusal drop the context its construct reaches.
  {const f=fixture(t,true),table=f.constructs.constructCorrespondence,rest=keep(table);
    relayout(f,table,[['fixtures/Syn.sol',[{name:'Ok',rows:['L3.3','L3.5','L9']}],accepted,['L3.3','L3.5','L9']],
      ['fixtures/Syn/Line12.sol',[{name:'Ok',rows:['L12']}],table.fixtures[3].frontend,['L12']],...rest]);
    table.fixtures[1].frontend.errors[0].byteOffset=table.constructs.find(r=>r.id==='L12').fixtureSpan.byteOffset;
    assert.throws(()=>f.check(),/A construct fixture is its construct after its derived context/);}
  // An accepted construct needs its context beside it.
  {const f=fixture(t,true),table=f.constructs.constructCorrespondence,rest=keep(table);
    relayout(f,table,[['fixtures/Syn.sol',[{name:'Ok',rows:['L3.5','L9']}],accepted,['L3.5','L9']],['fixtures/Syn/Line3Member3.sol',[{name:'Ok',rows:['L3.3']}],accepted,['L3.3']],
      ['fixtures/Syn/Line12.sol',[{name:'Ok',rows:['L3.3','L12']}],table.fixtures[3].frontend,['L12']],...rest]);
    assert.throws(()=>f.check(),/Construct L3\.5 lacks its context L3\.3/);}
  // An accepted construct the original elaborates belongs in the workload.
  {const f=fixture(t,true),table=f.constructs.constructCorrespondence,rest=keep(table);
    relayout(f,table,[['fixtures/Syn.sol',[{name:'Ok',rows:['L3.3','L3.5']}],accepted,['L3.3','L3.5']],['fixtures/Syn/Line9.sol',[{name:'Ok',rows:['L3.3','L9']}],accepted,['L9']],
      ['fixtures/Syn/Line12.sol',[{name:'Ok',rows:['L3.3','L12']}],table.fixtures[3].frontend,['L12']],...rest]);
    assert.throws(()=>f.check(),/A construct the original elaborates and the frontend accepts belongs in the workload/);}
  // An originally refused construct cannot be folded into the workload, even with regenerated bytes.
  {const f=fixture(t,true),table=f.constructs.constructCorrespondence,rest=keep(table);
    fs.unlinkSync(path.join(f.perf,'fixtures/Syn/Line12.sol'));
    relayout(f,table,[['fixtures/Syn.sol',[{name:'Ok',rows:['L3.3','L3.5','L9','L12']}],accepted,['L3.3','L3.5','L9','L12']],...rest]);
    assert.throws(()=>f.check(),/An originally refused construct keeps its own fixture: L12/);}
});
test('construct fixtures admit no text beyond input spans and no undeclared file',t=>{
  const f=fixture(t,true),table=f.constructs.constructCorrespondence;
  // Adding a visibility, a declaration or any other byte breaks regeneration even with a refreshed digest.
  const file=table.fixtures[0].path,bytes=fs.readFileSync(path.join(f.perf,file),'utf8');
  const edited=bytes.replace('uint n;','uint n; uint invented;');assert.notEqual(edited,bytes);
  f.write(f.perf,file,edited);assert.throws(()=>f.check(),/Fixture changed/);
  table.fixtures[0].sha256=sha256(edited);f.constructs.fixtureSha256=sha256(edited);assert.throws(()=>f.check(),/exactly its input spans/);
  f.write(f.perf,file,bytes);table.fixtures[0].sha256=sha256(bytes);f.constructs.fixtureSha256=sha256(bytes);f.check();
  f.write(f.perf,'fixtures/Syn/Extra.sol','contract Extra {}');assert.throws(()=>f.check(),/exactly match declared workload/);
  fs.unlinkSync(path.join(f.perf,'fixtures/Syn/Extra.sol'));
  // A refusal fixture cannot double as another input's workload.
  const m=structuredClone(f.manifest);m.inputs[0].fixture=table.fixtures[1].path;m.inputs[0].fixtureSha256=table.fixtures[1].sha256;
  assert.throws(()=>f.check(m),/another input's workload/);
});
test('Solidity blocks are found outside Lean comments with their contract and original outcome',()=>{
  const blocks=solidityBlocks(constructSource);
  assert.deepEqual(blocks.map(b=>[b.start.line,b.form,blockContract(constructSource,b),originalOutcome(constructSource,b.opener).outcome]),
    [[3,'contract','Ok','elaborates'],[9,'statements','Ok','elaborates'],[12,'statements','Ok','refused'],[15,'contract','Line15','refused'],[17,'statements','Ok','elaborates']]);
  assert.equal(blocks[0].text,'uint n;\n  Pair pair;\n  function get() public view returns (uint) { return n; }');
  assert.deepEqual(solidityBlocks('/- sol{ a; } /- contract!{ b } -/ -/ def x := 1'),[]);
  // A line comment hides neither a later block nor a comment opener's text.
  assert.deepEqual(solidityBlocks('-- see /-\nexample : sol{ a; } = y').map(b=>b.text),['a;']);
  assert.deepEqual(solidityBlocks('example : sol[C]{ f("}"); } = y').map(b=>[b.target,b.text]),[['C','f("}");']]);
  assert.throws(()=>solidityBlocks('sol{ a; '),/Unbalanced Solidity block/);
  // Refused means an attached #guard_msgs docstring pinning an error, in any of its messages.
  const outcome=source=>originalOutcome(source,source.indexOf('sol{')).outcome;
  assert.equal(outcome('/--\ninfo: x\n---\nerror: y\n-/\n#guard_msgs in #check sol{ a; }'),'refused');
  assert.equal(outcome('/-- error: y -/\nexample : sol{ a; } = z'),'elaborates');
  assert.equal(outcome('/-- error: y -/\n#guard_msgs in #check 1\n\nexample : sol{ a; } = z'),'elaborates');
  assert.equal(outcome('/--\ninfo: y\n-/\n#guard_msgs in #eval sol{ a; }'),'elaborates');
});

test('fragment index refuses duplicate, escaped and undeclared fragments',t=>{
  const f=fixture(t),index={schemaVersion:1,corpusRevision:f.manifest.corpusRevision,disposition:'Preparatory only',gitProof:f.manifest.gitProof,fragments:['corpus-current/Inputs.json']};
  const save=()=>f.write(f.perf,'corpus-current.json',JSON.stringify(index));
  f.write(f.perf,'corpus-current/Inputs.json',JSON.stringify([...f.manifest.inputs,...f.manifest.exclusions]));save();
  assert.deepEqual(loadManifest(f.perf).exclusions,f.manifest.exclusions);assert.deepEqual(loadManifest(f.perf).inputs,f.manifest.inputs);
  assert.doesNotThrow(()=>validate(loadManifest(f.perf),f.root,f.perf));
  index.fragments.push('corpus-current/Inputs.json');save();assert.throws(()=>loadManifest(f.perf),/Duplicate corpus fragment/);
  index.fragments=['corpus-current/../Inputs.json'];save();assert.throws(()=>loadManifest(f.perf),/canonical relative path/);
  index.fragments=['corpus-current/Inputs.json'];save();f.write(f.perf,'corpus-current/Unlisted.json','[]');
  assert.throws(()=>loadManifest(f.perf),/exactly match declared index/);
});

// A real depth-one clone must not need the pinned historical object or network.
test('corpus validates offline when its historical Git commit is absent',t=>{
  const f=fixture(t),shallow=path.join(path.dirname(f.root),'shallow');
  f.write(f.root,'later.txt','Descendant checkout only.');f.git('add','later.txt');
  f.git('-c','user.name=Corpus Test','-c','user.email=corpus-test@example.invalid','-c','commit.gpgsign=false','commit','-qm','later');
  execFileSync('git',['clone','--quiet','--depth=1',require('node:url').pathToFileURL(f.root).href,shallow]);
  assert.throws(()=>execFileSync('git',['-C',shallow,'cat-file','-e',f.manifest.corpusRevision],{stdio:'pipe'}));
  assert.equal(validate(f.manifest,shallow,f.perf).inputs,4);
  const changed='/- Local adaptation source. -/\ndef A := 999\n';
  f.write(shallow,f.reconstructed.input,changed);
  f.reconstructed.inputSha256=sha256(changed);f.reconstructed.source.sha256=sha256(changed);
  assert.throws(()=>validate(f.manifest,shallow,f.perf),/Current bytes differ from corpus revision/);
});
