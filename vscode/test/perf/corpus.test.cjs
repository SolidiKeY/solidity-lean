'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {execFileSync}=require('node:child_process');
const {sha256,validate,requireOriginals,loadManifest,solidityBlocks,originalOutcome,blockContract,constructFixtureHeader,renderConstructFixture}=require('./corpus.cjs');
const {createProof}=require('./git-corpus.cjs');
require('./git-corpus.test.cjs');
const prefix='Solidity/Examples/Benchmark/';
// A small module with every construct shape: an accepted contract and statement
// block, a statement block and an anonymous contract block the original refuses.
const constructInput=prefix+'Syn.lean',constructSource=[
  '/-! Construct source. `sol{ … }` in prose is no block. -/',
  '/-- Accepted. -/',
  'def Ok : Contract := contract!{ uint n;',
  '  function get() public view returns (uint) { return n; } }',
  '',
  'local instance : InContract := ⟨Ok⟩',
  '',
  'example : sol{ n = 1; } = x := rfl',
  '',
  '/-- error: a unit is one of wei -/',
  '#guard_msgs in #check sol{ n = 1 parsecs; }',
  '',
  '/-- error: unknown type uint7 -/',
  '#guard_msgs in #check contract!{ uint7 small; }',
  ''].join('\n');
function constructTable(entry,write,perf){
  const rows=solidityBlocks(constructSource).map(b=>({id:'L'+b.start.line,form:b.form,contract:blockContract(constructSource,b),start:b.start,end:b.end,text:b.text,original:originalOutcome(constructSource,b.opener)}));
  const byId=Object.fromEntries(rows.map(r=>[r.id,r])),header=constructFixtureHeader(entry.input,entry.inputRevision);
  const layout=[['fixtures/Syn.sol',[{name:'Ok',rows:['L3','L8']}],null],
    ['fixtures/Syn/Line11.sol',[{name:'Ok',rows:['L3','L11']}],{row:'L11',at:'parsecs',type:'ParserError',errorCode:'2314',message:"Expected ';' but got identifier"}],
    ['fixtures/Syn/Line14.sol',[{name:'Line14',rows:['L14']}],{row:'L14',at:'uint7',type:'DeclarationError',errorCode:'7920',message:'Identifier not found or not unique.'}]];
  const fixtures=layout.map(([file,contracts,refusal])=>{
    const g=renderConstructFixture(header,contracts,byId);write(perf,file,g.bytes);
    for(const span of g.spans){const row=byId[span.row];if(row.fixture===undefined&&(refusal?refusal.row===span.row:true)){row.fixture=file;const {row:_,...rest}=span;row.fixtureSpan=rest;}}
    const frontend=refusal?{outcome:'refused',errors:[{type:refusal.type,errorCode:refusal.errorCode,message:refusal.message,
      byteOffset:g.spans.at(-1).byteOffset+byId[refusal.row].text.indexOf(refusal.at),byteLength:refusal.at.length}]}:{outcome:'accepted'};
    return {path:file,sha256:sha256(g.bytes),contracts,frontend};
  });
  entry.fixture=fixtures[0].path;entry.fixtureSha256=fixtures[0].sha256;
  entry.constructCorrespondence={constructs:rows,fixtures};
}
function fixture(t,withConstructs=false){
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
    [prefix+'A.lean']:'/- Local adaptation source. -/\ndef A := 1\n',
    [prefix+'Algorithms/LeafKit.lean']:'/- Lean-only helper. -/\ndef helper := 2\n',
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
      provenance:[{kind:'local-module-narrative',text:input.endsWith('LeafKit.lean')?'Lean-only helper.':input===constructInput?'Construct source.':'Local adaptation source.'}],
      originalEquivalence:{status:'UNVERIFIABLE',reason:'No original-equivalence claim.'}};
    if(fixture)write(perf,fixture,bytes);
    return e;
  };
  const reconstructed=entry(prefix+'A.lean','reconstructed','fixtures/A.sol','pragma solidity 0.8.34; contract A {}\n');
  const unresolved=entry(prefix+'Algorithms/LeafKit.lean','unresolved',null,null);unresolved.openQuestion='DP3-Q8';
  const remote=entry(prefix+'Coin.lean','pinned-source','fixtures/Coin.sol',sourceBytes);
  remote.source={repository,revision:remoteRevision,path:remotePath,sha256:sha256(sourceBytes),url,trackedCandidate:{repository,revision:snapshotRevision,path:snapshotPath,sha256:sha256(sourceBytes),trackedPath:'tests/migration/solkey/'+snapshotPath,snapshotManifestSha256:snapshotHash}};
  remote.provenance=[{kind:'historical-citation',url,revision:remoteRevision,path:remotePath,sha256:sha256(sourceBytes),snapshotByteIdentity:true}];
  const adjacent=entry(prefix+'Defi/StakingPool.lean','pinned-source','fixtures/Defi/StakingPool.sol',stakingBytes);
  adjacent.source={repository:'https://github.com/SolidiKeY/solidity-lean',revision,path:stakingPath,sha256:sha256(stakingBytes)};
  adjacent.provenance=[{kind:'adjacent-solc-import',path:astPath,sha256:sha256(astBytes)}];
  adjacent.originalEquivalence={status:'verified-adjacent-source',reason:'Exact adjacent source bytes only.'};
  const manifest={schemaVersion:1,corpusRevision:revision,gitProof:'git-corpus-proof.json',inputs:[reconstructed,unresolved,remote,adjacent]};
  let constructs;
  if(withConstructs){constructs=entry(constructInput,'reconstructed',null,null);constructTable(constructs,write,perf);manifest.inputs.push(constructs);}
  const bound=[...Object.keys(original),stakingPath,astPath,'tests/migration/solkey.pin.json','tests/migration/solkey/snapshot.json',remote.source.trackedCandidate.trackedPath];
  write(perf,manifest.gitProof,JSON.stringify(createProof(root,revision,bound,prefix)));
  return {root,perf,manifest,reconstructed,unresolved,remote,adjacent,constructs,write,git,check:m=>validate(m??manifest,root,perf)};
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

test('committed corpus provenance matches frozen and working source bytes',()=>{
  const manifest=loadManifest(__dirname);
  validate(manifest,path.resolve(__dirname,'../../..'),__dirname);
});
test('an unresolved input must cite its open question and a resolved one must not',t=>{
  const f=fixture(t);
  assert.deepEqual(f.check().openObligations,[{input:f.unresolved.input,openQuestion:'DP3-Q8'}]);
  for(const value of [undefined,null,'','q8','DP3','see DP3-Q8',7]){
    const m=structuredClone(f.manifest);
    if(value===undefined)delete m.inputs[1].openQuestion;else m.inputs[1].openQuestion=value;
    assert.throws(()=>f.check(m),/must cite its open question/);
  }
  for(const at of [0,2,3]){
    const m=structuredClone(f.manifest);m.inputs[at].openQuestion='DP3-Q8';
    assert.throws(()=>f.check(m),/Only an unresolved input cites an open question/);
    const answered=structuredClone(f.manifest);answered.inputs[at].recordedAnswer='Accepted.';
    assert.throws(()=>f.check(answered),/Only an unresolved input cites an open question/);
  }
  // A recorded answer is text only: it cannot resolve the entry or stand in for a fixture.
  const answered=structuredClone(f.manifest);answered.inputs[1].recordedAnswer='Needs an authentic input.';
  const result=f.check(answered);assert.equal(result.physicalFixtures,3);assert.equal(result.openObligations.length,1);
  for(const value of ['',null,7]){const m=structuredClone(answered);m.inputs[1].recordedAnswer=value;assert.throws(()=>f.check(m),/Recorded answer/);}
});
// H9821: LeafKit holds no Solidity text, so no authentic physical input can be
// derived from it; it stays the one open obligation. H9841: Syntax is resolved by
// its per-construct correspondence.
test('committed corpus keeps exactly LeafKit unresolved, citing its question',()=>{
  const root=path.resolve(__dirname,'../../..'),manifest=loadManifest(__dirname),result=validate(manifest,root,__dirname);
  assert.equal(result.inputs,153);assert.equal(result.physicalFixtures,152);
  assert.deepEqual(result.openObligations,[{input:prefix+'Algorithms/LeafKit.lean',openQuestion:'DP3-Q8'}]);
  assert.deepEqual(manifest.inputs.filter(e=>e.kind==='unresolved'||e.fixture===null).map(e=>e.input),result.openObligations.map(o=>o.input));
  assert.equal(result.originalCoverageComplete,false);assert.throws(()=>requireOriginals(result),/UNVERIFIABLE/);
  const leafKit=manifest.inputs.find(e=>e.kind==='unresolved');
  assert.match(leafKit.recordedAnswer,/^H9821 .*authentic physical Solidity input.*stays unfinished/);
  assert.deepEqual(solidityBlocks(fs.readFileSync(path.join(root,leafKit.input),'utf8')),[],'LeafKit contains no Solidity text to derive an input from');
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
  // Retained negative coverage: each construct the original refuses is also
  // refused by the frontend here, in a fixture of its own.
  const negative=result.constructs.filter(c=>c.original==='refused');
  assert.equal(negative.length,15);assert.ok(negative.every(c=>c.frontend==='refused'&&c.fixture.startsWith('fixtures/Syntax/')));
  assert.equal(new Set(refused.map(c=>c.fixture)).size,38);assert.equal(result.constructFixtures.length,39);
});
// The expected refusals are compiler facts: without the pinned compiler this
// fails, rather than trusting the recorded outcomes.
test('pinned compiler accepts the Syntax workload and refuses each refusal fixture exactly as recorded',async()=>{
  const root=path.resolve(__dirname,'../../..'),result=validate(loadManifest(__dirname),root,__dirname);
  const {compileFixture}=await import('../../../scripts/solc-ast.mjs');
  const out=fs.mkdtempSync(path.join(os.tmpdir(),'editor-corpus-constructs-'));
  try{
    assert.ok(result.constructFixtures.length);
    for(const item of result.constructFixtures){
      let frontend={outcome:'accepted'};
      try{compileFixture({args:['--source',path.join(__dirname,item.path),'--out',path.join(out,'row.json'),'--no-wrapper','--project-root',root],analysisOnly:true,quiet:true});}
      catch(error){
        assert.ok(Array.isArray(error.diagnostics),item.path+': '+error.message);
        frontend={outcome:'refused',errors:error.diagnostics.filter(d=>d.severity==='error').map(d=>({type:d.type,errorCode:d.errorCode,message:d.message,byteOffset:d.sourceLocation.start,byteLength:d.sourceLocation.end-d.sourceLocation.start}))};
      }
      assert.deepEqual(frontend,item.frontend,'frontend outcome changed: '+item.path);
    }
  }finally{fs.rmSync(out,{recursive:true,force:true});}
});
test('construct correspondence is exhaustive, verbatim and regenerated from input spans',t=>{
  const f=fixture(t,true),result=f.check();
  assert.equal(result.inputs,5);assert.equal(result.physicalFixtures,4);assert.equal(result.constructFixtures.length,3);
  assert.deepEqual(result.constructs.map(c=>[c.id,c.original,c.frontend]),[['L3','elaborates','accepted'],['L8','elaborates','accepted'],['L11','refused','refused'],['L14','refused','refused']]);
  const mutate=(change,pattern)=>{const m=structuredClone(f.manifest);change(m.inputs[4].constructCorrespondence,m.inputs[4]);assert.throws(()=>f.check(m),pattern);};
  // Omitted, duplicated or invented constructs.
  mutate(c=>{c.constructs.pop();},/exactly one construct/);
  mutate(c=>{c.constructs.splice(2,1);},/exactly one construct/);
  mutate(c=>{c.constructs.push(structuredClone(c.constructs[0]));},/Duplicate construct/);
  // Text, position, contract and original outcome come from the input.
  mutate(c=>{c.constructs[1].text='n = 2;';},/verbatim input span/);
  mutate(c=>{c.constructs[1].start.character++;},/verbatim input span/);
  mutate(c=>{c.constructs[1].contract='Other';},/contract/);
  mutate(c=>{c.constructs[2].original={outcome:'elaborates'};},/original outcome/);
  mutate(c=>{c.constructs[2].original.message='error: something else';},/original outcome/);
  mutate(c=>{c.constructs[0].original={outcome:'refused',message:'error: invented'};},/original outcome/);
  // Spans and fixture assignment.
  mutate(c=>{c.constructs[1].fixtureSpan.byteOffset++;},/Stale fixture span/);
  mutate(c=>{c.constructs[2].fixture='fixtures/Syn.sol';},/occur once in its fixture/);
  mutate(c=>{c.constructs[3].fixture='fixtures/Syn/Missing.sol';},/not declared/);
  // An originally refused construct cannot be folded into the workload.
  mutate((c,e)=>{c.fixtures[0].contracts[0].rows.push('L11');},/Fixture changed|exactly its input spans/);
  // Refusals: exact expected errors inside input text of the pinned construct.
  mutate(c=>{c.fixtures[1].frontend={outcome:'refused',errors:[]};},/expected errors/);
  // Offline, a recorded outcome is only a claim (the compiler test above pins it); still, a
  // construct the original elaborates and the frontend accepts belongs in the workload.
  {const m=structuredClone(f.manifest);m.inputs[4].constructCorrespondence.fixtures[1].frontend={outcome:'accepted'};
    assert.deepEqual(f.check(m).constructs.find(c=>c.id==='L11'),{input:constructInput,id:'L11',original:'refused',frontend:'accepted',fixture:'fixtures/Syn/Line11.sol'});}
  {const g=fixture(t,true),table=g.constructs.constructCorrespondence,rows=Object.fromEntries(table.constructs.map(r=>[r.id,r]));
    const side=renderConstructFixture(constructFixtureHeader(constructInput,g.constructs.inputRevision),[{name:'Ok',rows:['L3','L8']}],rows);
    g.write(g.perf,'fixtures/Syn/Line8.sol',side.bytes);table.fixtures.push({path:'fixtures/Syn/Line8.sol',sha256:sha256(side.bytes),contracts:[{name:'Ok',rows:['L3','L8']}],frontend:{outcome:'accepted'}});
    rows.L8.fixture='fixtures/Syn/Line8.sol';assert.throws(()=>g.check(),/belongs in the workload/);}
  mutate(c=>{c.fixtures[1].frontend.errors[0].byteOffset=0;},/not in the envelope/);
  mutate(c=>{c.fixtures[1].frontend.errors[0].byteOffset=c.constructs[0].fixtureSpan.byteOffset;c.fixtures[1].frontend.errors[0].byteLength=1;},/not in the envelope|not itself a pinned refusal/);
  mutate(c=>{c.fixtures[0].frontend={outcome:'refused',errors:c.fixtures[1].frontend.errors};},/pins exactly|must be accepted/);
  mutate(c=>{c.fixtures[1].frontend.claimed=true;},/unknown field/);
  // The workload must be a declared, accepted construct fixture of this input.
  mutate((c,e)=>{e.fixture='fixtures/A.sol';},/workload/);
  mutate((c,e)=>{e.kind='unresolved';e.openQuestion='DP3-Q9-SYNTAX';},/must not invent|reconstructed input/);
  mutate(c=>{c.fixtures[2].path='fixtures/Other/Line14.sol';},/lie in its directory/);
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
    [[3,'contract','Ok','elaborates'],[8,'statements','Ok','elaborates'],[11,'statements','Ok','refused'],[14,'contract','Line14','refused']]);
  assert.equal(blocks[0].text,'uint n;\n  function get() public view returns (uint) { return n; }');
  assert.deepEqual(solidityBlocks('/- sol{ a; } /- contract!{ b } -/ -/ def x := 1'),[]);
  assert.deepEqual(solidityBlocks('example : sol[C]{ f("}"); } = y').map(b=>[b.target,b.text]),[['C','f("}");']]);
  assert.throws(()=>solidityBlocks('sol{ a; '),/Unbalanced Solidity block/);
});

test('fragment index refuses duplicate, escaped and undeclared fragments',t=>{
  const f=fixture(t),index={schemaVersion:1,corpusRevision:f.manifest.corpusRevision,disposition:'Preparatory only',gitProof:f.manifest.gitProof,fragments:['corpus/Inputs.json']};
  const save=()=>f.write(f.perf,'corpus-manifest.json',JSON.stringify(index));
  f.write(f.perf,'corpus/Inputs.json',JSON.stringify(f.manifest.inputs));save();
  assert.doesNotThrow(()=>validate(loadManifest(f.perf),f.root,f.perf));
  index.fragments.push('corpus/Inputs.json');save();assert.throws(()=>loadManifest(f.perf),/Duplicate corpus fragment/);
  index.fragments=['corpus/../Inputs.json'];save();assert.throws(()=>loadManifest(f.perf),/canonical relative path/);
  index.fragments=['corpus/Inputs.json'];save();f.write(f.perf,'corpus/Unlisted.json','[]');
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
