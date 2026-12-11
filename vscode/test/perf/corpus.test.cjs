'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {execFileSync}=require('node:child_process');
const {sha256,validate,requireOriginals,loadManifest}=require('./corpus.cjs');
const {createProof}=require('./git-corpus.cjs');
require('./git-corpus.test.cjs');
const prefix='Solidity/Examples/Benchmark/';
function fixture(t){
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
      provenance:[{kind:'local-module-narrative',text:input.endsWith('LeafKit.lean')?'Lean-only helper.':'Local adaptation source.'}],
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
  const bound=[...Object.keys(original),stakingPath,astPath,'tests/migration/solkey.pin.json','tests/migration/solkey/snapshot.json',remote.source.trackedCandidate.trackedPath];
  write(perf,manifest.gitProof,JSON.stringify(createProof(root,revision,bound,prefix)));
  return {root,perf,manifest,reconstructed,unresolved,remote,adjacent,write,git,check:m=>validate(m??manifest,root,perf)};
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
// The two inputs with no physical workload stay open obligations of the original
// 153-input assignment until their recorded questions are answered.
test('committed corpus keeps exactly LeafKit and Syntax unresolved, each citing its question',()=>{
  const manifest=loadManifest(__dirname),result=validate(manifest,path.resolve(__dirname,'../../..'),__dirname);
  assert.equal(result.inputs,153);assert.equal(result.physicalFixtures,151);
  assert.deepEqual(result.openObligations,[
    {input:prefix+'Algorithms/LeafKit.lean',openQuestion:'DP3-Q8'},
    {input:prefix+'Syntax.lean',openQuestion:'DP3-Q9-SYNTAX'}]);
  assert.deepEqual(manifest.inputs.filter(e=>e.kind==='unresolved'||e.fixture===null).map(e=>e.input),result.openObligations.map(o=>o.input));
  assert.equal(result.originalCoverageComplete,false);assert.throws(()=>requireOriginals(result),/UNVERIFIABLE/);
  // Both answers require an authentic physical input that has not been supplied.
  const answers=Object.fromEntries(manifest.inputs.filter(e=>e.kind==='unresolved').map(e=>[e.openQuestion,e.recordedAnswer]));
  assert.match(answers['DP3-Q8'],/^H9821 .*authentic physical Solidity input.*stays unfinished/);
  assert.match(answers['DP3-Q9-SYNTAX'],/^H9841 .*intentionally rejected.*stays unfinished/);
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
