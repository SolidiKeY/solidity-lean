import test from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync,mkdirSync,writeFileSync,readFileSync,rmSync} from 'node:fs';
import {join,dirname} from 'node:path';
import {tmpdir} from 'node:os';
import {createHash} from 'node:crypto';
import {validateNativeManifest} from './native-manifest.mjs';
const sha=p=>createHash('sha256').update(readFileSync(p)).digest('hex');
function fixture() {
  const root=mkdtempSync(join(tmpdir(),'native-manifest-test-')), key='a'.repeat(64), directory=join(root,'.lake/verify/native',key);
  const put=(p,s)=>{mkdirSync(dirname(p),{recursive:true});writeFileSync(p,s);return p;};
  const modules=['Solidity.Tools.FastMode.Engine','Solidity.Examples.Benchmark.Counter'];
  const cPaths=Object.fromEntries(modules.map((m,i)=>[m,put(join(root,'artifacts',`${i}.c`),`c${i}`)]));
  modules.forEach((m,i)=>put(join(root,m.replaceAll('.','/')+'.lean'),`source${i}`));
  const artifacts=[...Object.values(cPaths),put(join(root,'artifacts','extra.olean'),'olean')];
  const inputs=['scripts/verify-build.py','scripts/verify_artifacts.py','scripts/direct-runtime-closure.py','web/browser/direct-bridge.c','lean-toolchain','lakefile.toml','sdk/bin/lean'].map(p=>put(join(root,p),p));
  const generatedInput=put(join(root,'.lake/verify/inputs',key,`VerifyInput${key}.lean`),'input');
  const generatedFixture=put(join(root,'.lake/verify/inputs',key,'source.ast.json'),'fixture');
  const executable=put(join(directory,'direct-check'),'binary');
  const leanCommit='b'.repeat(40),toolchain='leanprover/lean4:v4.24.0';
  writeFileSync(join(root,'lean-toolchain'),toolchain+'\n');
  const manifest={version:2,platform:'linux',arch:'x86_64',toolchain,leanCommit,rootModule:`VerifyInput${key}`,
    optimization:'-O2',compilerCommand:inputs.at(-1),generatedInput:{path:generatedInput,sha256:sha(generatedInput)},generatedFixture:{path:generatedFixture,sha256:sha(generatedFixture)},
    executable:sha(executable),bridgeSha256:sha(join(root,'web/browser/direct-bridge.c')),closureScriptSha256:sha(join(root,'scripts/direct-runtime-closure.py')),
    buildInputs:Object.fromEntries(inputs.map(p=>[p,sha(p)])),selectedArtifacts:Object.fromEntries(artifacts.map(p=>[p,sha(p)])),
    sourceFiles:modules.map(m=>({module:m,sourceSha256:sha(join(root,m.replaceAll('.','/')+'.lean')),cPath:cPaths[m],cSha256:sha(cPaths[m])}))};
  const manifestPath=join(directory,'build.json'), save=()=>writeFileSync(manifestPath,JSON.stringify(manifest)); save();
  return {root,directory,manifest,save,generatedFixture,executable,inputs,artifacts,cPaths,modules,
    args:{root,directory,expectedClosure:modules,expectedCPaths:cPaths,expectedArtifactPaths:artifacts,expectedBuildInputs:inputs,expectedCompilerCommand:inputs.at(-1),expectedInputSha:sha(generatedInput),expectedFixtureSha:sha(generatedFixture),toolchain,leanCommit,platform:'linux',arch:'x64'},
    cleanup:()=>rmSync(root,{recursive:true,force:true})};
}
test('accepts pinned expanded closure and returns stable identity',()=>{const f=fixture();try {assert.deepEqual(validateNativeManifest(f.args),validateNativeManifest(f.args));} finally {f.cleanup();}});
test('rejects missing, duplicate and unexpected source modules',()=>{const f=fixture();try {
  f.manifest.sourceFiles.pop();f.save();assert.throws(()=>validateNativeManifest(f.args),/closure/);
  f.manifest.sourceFiles.push(f.manifest.sourceFiles[0]);f.save();assert.throws(()=>validateNativeManifest(f.args),/duplicate/);
} finally {f.cleanup();}});
test('rejects changed executable, fixture, source, C and builder inputs',()=>{
  for(const select of [f=>f.executable,f=>f.generatedFixture,f=>join(f.root,'Solidity/Examples/Benchmark/Counter.lean'),f=>f.cPaths[f.modules[0]],f=>f.inputs[0]]) {
    const f=fixture();try {writeFileSync(select(f),'changed');assert.throws(()=>validateNativeManifest(f.args),/digest mismatch/);} finally {f.cleanup();}
  }
});
test('requires independent complete artifact and build input sets',()=>{const f=fixture();try {
  assert.throws(()=>validateNativeManifest({...f.args,expectedArtifactPaths:f.artifacts.slice(1)}),/set mismatch/);
  assert.throws(()=>validateNativeManifest({...f.args,expectedBuildInputs:f.inputs.slice(1)}),/required build input/);
  f.manifest.sourceFiles[0].cPath=f.cPaths[f.modules[1]];f.save();assert.throws(()=>validateNativeManifest(f.args),/C artifact mismatch/);
} finally {f.cleanup();}});
test('rejects untrusted identity fields and duplicate expected closure',()=>{const f=fixture();try {
  f.manifest.leanCommit='c'.repeat(40);f.save();assert.throws(()=>validateNativeManifest(f.args),/identity mismatch/);
  assert.throws(()=>validateNativeManifest({...f.args,expectedClosure:[...f.modules,f.modules[0]]}),/invalid expected closure/);
} finally {f.cleanup();}});
