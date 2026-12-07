/** Synthetic consumer controls only; no generated formula or admitted workload. */
import test from 'node:test';
import assert from 'node:assert/strict';
import {canonicalJson,validateAdditionalSelector,bindAdditionalFormula,additionalRequestKey,
  validateAdditionalNativeRow} from './additional-constructor-identity.mjs';
const h = char => char.repeat(64);
function fixture() {
  const request = {requestVersion:2,sourceId:123,function:'constructor',
    signature:'constructor(string,string,uint8)',obligationKind:'erc20-constructor-initialization',
    obligationVersion:1,reading:'solc'};
  const input = {sourceUnit:'ERC20.sol',sourceHash:'4c4ec559d94bbe6bc02900964a074496f37e2c0b8f5bb49a4f632140658cba0c',
    contract:'ERC20',sourceId:123,signature:request.signature,compilerSha256:h('a'),
    compilationSha256:h('b'),fixtureSha256:h('c')};
  const ordinaryRow = {sourceHash:input.sourceHash,contract:'ERC20',sourceId:123,
    function:'constructor',signature:request.signature,reading:'solc',status:'skipped',tag:'skip',reason:'original skip'};
  const dependencyEntries = [{name:'Solidity.Frontend.Recipe',sha256:h('d')},{name:'Solidity.Calculus.Logic',sha256:h('e')}];
  return {args:{request,input,ordinaryRow,formulaDeclaration:'U01.ERC20.initialization',
    formulaBytes:Buffer.from('synthetic formula bytes'),dependencyEntries},
    expected:{expectedInput:structuredClone(input),expectedDependencies:structuredClone(dependencyEntries)}};
}
const bind = f => bindAdditionalFormula(f.args,f.expected);
function row(f,b,status='proved') {
  return {...f.args.request,ordinaryStatus:'skipped',ordinaryTag:'skip',
    formulaDeclaration:b.record.formulaDeclaration,formulaArtifactIdentity:b.formulaArtifactIdentity,
    verification:'native',status,reason:'observed response',elapsedMs:1};
}

test('canonical encoding sorts every object key and rejects non-JSON values',()=>{
  assert.equal(canonicalJson({'2':'b','10':'a',nested:{z:0,a:1}}),'{"10":"a","2":"b","nested":{"a":1,"z":0}}');
  for(const value of [undefined,NaN,Infinity,1n,()=>0,new Date(),[undefined],new Array(1)])
    assert.throws(()=>canonicalJson(value));
  const cycle={};cycle.self=cycle;assert.throws(()=>canonicalJson(cycle),/cyclic/);
  let evaluated=false;const accessor={get value(){evaluated=true;return 1;}};
  assert.throws(()=>canonicalJson(accessor),/non-data/);assert.equal(evaluated,false);
  const hidden={};Object.defineProperty(hidden,'secret',{value:1});
  assert.throws(()=>canonicalJson(hidden),/non-data/);
  assert.throws(()=>canonicalJson({[Symbol('hidden')]:1}),/symbol/);
});

test('only the exact approved additional selector has a versioned cache key',()=>{
  const f=fixture(),b=bind(f),request=f.args.request;
  assert.deepEqual(validateAdditionalSelector(request),request);
  assert.match(additionalRequestKey(request,b,'native'),/^u01-additional-v2:/);
  assert.notEqual(additionalRequestKey(request,b,'native'),additionalRequestKey(request,b,'certified'));
  for(const [field,value] of [['requestVersion',1],['sourceId',-1],['function','transfer'],
    ['signature','constructor()'],['obligationKind','ordinary'],['obligationVersion',2],['reading','clean']])
    assert.throws(()=>validateAdditionalSelector({...request,[field]:value}));
  assert.throws(()=>validateAdditionalSelector({sourceId:123}));
  assert.throws(()=>validateAdditionalSelector({...request,extra:true}));
});

test('formula and every bound identity affect the digest; key order does not',()=>{
  const f=fixture(),original=bind(f).formulaArtifactIdentity;
  for(const field of ['compilerSha256','compilationSha256','fixtureSha256','sourceUnit']) {
    const changed=fixture();changed.args.input[field]=field==='sourceUnit'?'logical/ERC20.sol':h('f');
    changed.expected.expectedInput=structuredClone(changed.args.input);
    assert.notEqual(bind(changed).formulaArtifactIdentity,original);
  }
  const bytes=fixture();bytes.args.formulaBytes=Buffer.from('different formula');
  assert.notEqual(bind(bytes).formulaArtifactIdentity,original);
  const declaration=fixture();declaration.args.formulaDeclaration='U01.ERC20.other';
  assert.notEqual(bind(declaration).formulaArtifactIdentity,original);
  const dependency=fixture();dependency.args.dependencyEntries[0].sha256=h('f');
  dependency.expected.expectedDependencies=structuredClone(dependency.args.dependencyEntries);
  assert.notEqual(bind(dependency).formulaArtifactIdentity,original);
  const reordered=fixture();reordered.args.input=Object.fromEntries(Object.entries(reordered.args.input).reverse());
  reordered.args.dependencyEntries.reverse();assert.equal(bind(reordered).formulaArtifactIdentity,original);
});

test('frozen source and independent registry mismatches reject before backend use',()=>{
  for(const change of [f=>f.args.input.sourceHash=h('f'),f=>f.args.input.contract='Other',
    f=>f.args.input.sourceId=124,f=>f.args.input.compilerSha256=h('f'),f=>delete f.args.input.fixtureSha256,
    f=>f.args.dependencyEntries.pop(),f=>f.args.dependencyEntries.push({...f.args.dependencyEntries[0]}),
    f=>f.expected.expectedDependencies.push({...f.expected.expectedDependencies[0]}),
    f=>f.args.dependencyEntries[0].sha256=h('f'),f=>f.args.formulaBytes=null,
    f=>f.args.formulaBytes=Buffer.alloc(0),f=>f.args.formulaDeclaration='unqualified']) {
    const f=fixture();change(f);assert.throws(()=>bind(f));
  }
});

test('ordinary skip is retained independently and cannot become the additional result',()=>{
  const f=fixture(),b=bind(f),original=structuredClone(f.args.ordinaryRow);
  assert.equal(b.accepted,false);assert.deepEqual(b.ordinaryRow,original);
  f.args.ordinaryRow.reason='changed caller';assert.deepEqual(b.ordinaryRow,original);
  assert.throws(()=>validateAdditionalNativeRow(original,f.args.request,b));
  assert.throws(()=>{b.ordinaryRow.status='proved';},TypeError);
  assert.throws(()=>{b.ordinaryRow={...original,status:'proved'};},TypeError);
  const substituted={...b,ordinaryRow:{...original,status:'proved'}};
  assert.throws(()=>additionalRequestKey(f.args.request,substituted,'native'),/ordinary skip/);
  assert.throws(()=>validateAdditionalNativeRow(row(f,b),f.args.request,substituted),/ordinary skip/);
  for(const field of ['status','tag','sourceHash','signature','reading']) {
    const bad=fixture();bad.args.ordinaryRow[field]='different';assert.throws(()=>bind(bad));
  }
});

test('native response binding preserves all statuses without claiming acceptance',()=>{
  const f=fixture(),b=bind(f);
  for(const status of ['proved','refuted','pending','unsupported','skipped','error']) {
    const response=row(f,b,status);
    if(status==='refuted') response.counterexample={certified:false,diagnostic:'synthetic'};
    const result=validateAdditionalNativeRow(response,f.args.request,b);
    assert.equal(result.accepted,false);assert.deepEqual(result.row,response);
    assert.deepEqual(result.ordinaryRow,b.ordinaryRow);
  }
  for(const change of [r=>r.requestVersion=1,r=>r.sourceId=124,r=>r.signature='constructor()',
    r=>r.reading='clean',r=>r.formulaDeclaration='Other.formula',r=>r.formulaArtifactIdentity=h('f'),
    r=>r.verification='certified',r=>r.ordinaryStatus='proved',r=>r.status='timeout',
    r=>r.theorem='claimed',r=>r.axiomAudit=[],r=>r.certified=true,r=>r.elapsedMs=Infinity]) {
    const response=row(f,b);change(response);assert.throws(()=>validateAdditionalNativeRow(response,f.args.request,b));
  }
  assert.throws(()=>validateAdditionalNativeRow(row(f,b,'refuted'),f.args.request,b));
  b.record.formulaDeclaration='Changed.formula';
  assert.throws(()=>additionalRequestKey(f.args.request,b,'native'),/changed formula binding/);
});

test('native witnesses reject nested non-JSON data without invoking accessors',()=>{
  const f=fixture(),b=bind(f);
  let evaluated=false;
  const response=row(f,b,'refuted');
  response.counterexample={get certified(){evaluated=true;return false;}};
  assert.throws(()=>validateAdditionalNativeRow(response,f.args.request,b),/non-data/);
  assert.equal(evaluated,false);
  for(const payload of [new Map(),undefined,NaN]) {
    response.counterexample={certified:false,payload};
    assert.throws(()=>validateAdditionalNativeRow(response,f.args.request,b));
  }
  response.counterexample={certified:false,payload:{nested:['retained',null,1]}};
  assert.deepEqual(validateAdditionalNativeRow(response,f.args.request,b).row,response);
});
