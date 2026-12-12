'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {execFileSync}=require('node:child_process');
const {sha256,validate,requireOriginals,loadManifest,solidityBlocks,originalOutcome,blockContract,constructFixtureHeader,renderConstructFixture}=require('./corpus.cjs');
const {createProof}=require('./git-corpus.cjs');
require('./git-corpus.test.cjs');
const prefix='Solidity/Examples/Benchmark/';
// A small module with every construct shape: a contract block the frontend
// refuses as a whole, split into members; an accepted statement block; a statement
// block and an anonymous contract block the original refuses.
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
    ['fixtures/Syn/Line15.sol',['L15'],'Line15',{at:'uint7',type:'DeclarationError',errorCode:'7920',message:'Identifier not found or not unique.'}]];
  const fixtures=layout.map(([file,ids,name,refusal])=>{
    const contracts=[{name,rows:ids}],g=renderConstructFixture(header,contracts,byId);write(perf,file,g.bytes);
    for(const span of g.spans)if(!refusal||span.row===ids.at(-1)){const {row,...rest}=span;byId[row].fixture=file;byId[row].fixtureSpan=rest;}
    const frontend=refusal?{outcome:'refused',errors:[{type:refusal.type,errorCode:refusal.errorCode,message:refusal.message,
      byteOffset:g.spans.at(-1).byteOffset+byId[ids.at(-1)].text.indexOf(refusal.at),byteLength:refusal.at.length}]}:{outcome:'accepted'};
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
  assert.equal(result.inputs,5);assert.equal(result.physicalFixtures,4);assert.equal(result.constructFixtures.length,5);
  assert.deepEqual(result.constructs.map(c=>[c.id,c.original,c.frontend,c.refusedBy]),[['L3','elaborates','refused','construct'],['L3.3','elaborates','accepted',undefined],['L3.4','elaborates','refused','construct'],
    ['L3.5','elaborates','accepted',undefined],['L9','elaborates','accepted',undefined],['L12','refused','refused','construct'],['L15','refused','refused','construct']]);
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
    assert.deepEqual(f.check(m).constructs.find(c=>c.id==='L12'),{input:constructInput,id:'L12',original:'refused',frontend:'accepted',fixture:'fixtures/Syn/Line12.sol'});}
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
    [[3,'contract','Ok','elaborates'],[9,'statements','Ok','elaborates'],[12,'statements','Ok','refused'],[15,'contract','Line15','refused']]);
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
