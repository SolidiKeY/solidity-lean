'use strict';
// H9841/H12464: correspondence.json maps every construct of
// Solidity/Examples/Benchmark/Syntax.lean either to its span in the accepted
// workload fixture or to its refusal fixture with the frontend's expected errors,
// and lists the evidence-only fixtures apart, outside every count.
//
//   node vscode/test/perf/fixtures/Syntax/correspondence.cjs          check
//   node vscode/test/perf/fixtures/Syntax/correspondence.cjs --write  regenerate
//
// corpus.cjs derives the table from the corpus manifest and checks this file
// offline. Both modes here also run the pinned compiler on every construct and
// evidence fixture: the recorded errors are what the frontend reports now, never
// a copy of an earlier record. Needs the pinned soljson (see scripts/solc-ast.mjs;
// SOLKEY_ROOT selects the checkout that holds it).
const assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const perf=path.resolve(__dirname,'../..'),root=path.resolve(perf,'../../..');
const {validate,loadManifest,correspondenceText}=require(path.join(perf,'corpus.cjs'));
const input='Solidity/Examples/Benchmark/Syntax.lean',target=path.join(__dirname,'correspondence.json');

async function derive(){
  const result=validate(loadManifest(perf),root,perf,{checkCorrespondence:false});
  const expected=result.correspondences.find(c=>c.input===input);
  const {compileFixture}=await import(path.join(root,'scripts/solc-ast.mjs'));
  const out=fs.mkdtempSync(path.join(os.tmpdir(),'syntax-correspondence-'));let compiler;
  try{
    for(const fixture of [...result.constructFixtures,...result.evidenceOnly].filter(f=>f.input===input)){
      const file=path.join(out,'row.json');let frontend={outcome:'accepted'};
      try{
        compileFixture({args:['--source',path.join(perf,fixture.path),'--out',file,'--no-wrapper','--project-root',root],analysisOnly:true,quiet:true});
        compiler??=JSON.parse(fs.readFileSync(file,'utf8')).header?.solcVersion;
      }catch(error){
        assert.ok(Array.isArray(error.diagnostics),fixture.path+': '+error.message);
        frontend={outcome:'refused',errors:error.diagnostics.filter(d=>d.severity==='error').map(d=>({type:d.type,errorCode:d.errorCode,message:d.message,byteOffset:d.sourceLocation.start,byteLength:d.sourceLocation.end-d.sourceLocation.start}))};
      }
      assert.deepEqual(frontend,fixture.frontend,'Frontend outcome differs from the corpus manifest: '+fixture.path);
    }
  }finally{fs.rmSync(out,{recursive:true,force:true});}
  assert.equal(compiler,expected.compiler,'The accepted workload must name the pinned compiler');
  return expected;
}
derive().then(expected=>{
  const text=correspondenceText(expected);
  if(process.argv.includes('--write')){fs.writeFileSync(target,text);console.log('wrote '+path.relative(root,target));return;}
  assert.equal(fs.readFileSync(target,'utf8'),text,'correspondence.json is stale: rerun with --write');
  console.log(JSON.stringify({ok:true,compiler:expected.compiler,...expected.coverage,note:undefined,evidenceOnly:expected.evidenceOnly.fixtures.length}));
}).catch(error=>{console.error(error.message);process.exitCode=1;});
