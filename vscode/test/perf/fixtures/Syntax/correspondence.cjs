'use strict';
// H9821/H9841: correspondence.json maps every construct of
// Solidity/Examples/Benchmark/Syntax.lean either to its span in the accepted
// workload fixture or to its refusal fixture with the frontend's expected errors.
//
//   node vscode/test/perf/fixtures/Syntax/correspondence.cjs          check
//   node vscode/test/perf/fixtures/Syntax/correspondence.cjs --write  regenerate
//
// Both modes validate the corpus manifest and run the pinned compiler on every
// construct fixture: the recorded errors are what the frontend reports now, never
// a copy of an earlier record. Needs the pinned soljson (see scripts/solc-ast.mjs;
// SOLKEY_ROOT selects the checkout that holds it).
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const perf=path.resolve(__dirname,'../..'),root=path.resolve(perf,'../../..');
const {sha256,validate,loadManifest,constructFixtureHeader,renderConstructFixture}=require(path.join(perf,'corpus.cjs'));
const input='Solidity/Examples/Benchmark/Syntax.lean',target=path.join(__dirname,'correspondence.json');

async function derive(){
  const manifest=loadManifest(perf),result=validate(manifest,root,perf);
  const entry=manifest.inputs.find(e=>e.input===input),table=entry.constructCorrespondence;
  const rows=Object.fromEntries(table.constructs.map(row=>[row.id,row]));
  const {compileFixture}=await import(path.join(root,'scripts/solc-ast.mjs'));
  const out=fs.mkdtempSync(path.join(os.tmpdir(),'syntax-correspondence-')),observed={};let compiler;
  try{
    for(const fixture of table.fixtures){
      const file=path.join(out,'row.json');let frontend={outcome:'accepted'};
      try{
        compileFixture({args:['--source',path.join(perf,fixture.path),'--out',file,'--no-wrapper','--project-root',root],analysisOnly:true,quiet:true});
        compiler??=JSON.parse(fs.readFileSync(file,'utf8')).header?.solcVersion;
      }catch(error){
        assert.ok(Array.isArray(error.diagnostics),fixture.path+': '+error.message);
        frontend={outcome:'refused',errors:error.diagnostics.filter(d=>d.severity==='error').map(d=>({type:d.type,errorCode:d.errorCode,message:d.message,byteOffset:d.sourceLocation.start,byteLength:d.sourceLocation.end-d.sourceLocation.start}))};
      }
      assert.deepEqual(frontend,fixture.frontend,'Frontend outcome differs from the corpus manifest: '+fixture.path);
      observed[fixture.path]={fixture,frontend,spans:renderConstructFixture(constructFixtureHeader(entry.input,entry.inputRevision),fixture.contracts,rows).spans};
    }
  }finally{fs.rmSync(out,{recursive:true,force:true});}
  assert.ok(compiler,'The accepted workload must name its compiler');
  const verdict=Object.fromEntries(result.constructs.map(c=>[c.id,c]));
  const constructs=table.constructs.map(row=>{
    const home=observed[row.fixture],{frontend,refusedBy}=verdict[row.id];
    const base={id:row.id,form:row.form,contract:row.contract,...(row.parent?{parent:row.parent}:{}),input:{start:row.start,end:row.end},text:row.text,original:row.original};
    if(frontend==='accepted'){
      assert.equal(row.fixture,entry.fixture);assert.equal(home.frontend.outcome,'accepted');
      return {...base,coverage:'fixture-span',fixture:row.fixture,fixtureSha256:home.fixture.sha256,span:row.fixtureSpan};
    }
    assert.notEqual(row.fixture,entry.fixture);assert.equal(home.frontend.outcome,'refused');
    // Each error names the construct whose verbatim text it lies in: the
    // construct itself, or context that has a pinned refusal of its own.
    const expectedRefusal=home.frontend.errors.map(error=>({...error,
      within:home.spans.find(span=>span.byteOffset<=error.byteOffset&&error.byteOffset+error.byteLength<=span.byteOffset+span.byteLength).row}));
    assert.equal(refusedBy,expectedRefusal.some(error=>error.within===row.id)?'construct':'context');
    return {...base,coverage:'refusal-fixture',refusalFixture:row.fixture,fixtureSha256:home.fixture.sha256,span:row.fixtureSpan,refusedBy,expectedRefusal};
  });
  const count=kind=>constructs.filter(c=>c.coverage===kind).length;
  return {schemaVersion:1,input:entry.input,inputRevision:entry.inputRevision,inputSha256:entry.inputSha256,
    manifest:'corpus/Root.json',pathsRelativeTo:'vscode/test/perf',compiler,
    workload:{fixture:entry.fixture,sha256:entry.fixtureSha256},
    originalEquivalence:entry.originalEquivalence,
    coverage:{constructs:constructs.length,fixtureSpan:count('fixture-span'),refusalFixture:count('refusal-fixture'),
      refusedByConstruct:constructs.filter(c=>c.refusedBy==='construct').length,refusedByContext:constructs.filter(c=>c.refusedBy==='context').length,
      note:'refusedBy "context": every frontend error lies in context text that is itself a pinned refusal, so the frontend verdict on the construct\'s own text is not observed.'},
    constructs};
}
derive().then(expected=>{
  const text=JSON.stringify(expected,null,1)+'\n';
  if(process.argv.includes('--write')){fs.writeFileSync(target,text);console.log('wrote '+path.relative(root,target));return;}
  assert.equal(fs.readFileSync(target,'utf8'),text,'correspondence.json is stale: rerun with --write');
  console.log(JSON.stringify({ok:true,compiler:expected.compiler,...expected.coverage,note:undefined}));
}).catch(error=>{console.error(error.message);process.exitCode=1;});
