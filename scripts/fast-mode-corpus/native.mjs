/** Execute one benchmark report obligation using the compiled fast engine.
 * Extended native readings require the separate attested plugin. */
import {createHash} from 'node:crypto';
import {execFileSync, spawnSync} from 'node:child_process';
import {existsSync, mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {decodeNative} from '../verify-native.mjs';
import {validateNativeManifest} from './native-manifest.mjs';
import {validateContract, wrapper} from './wrappers.mjs';
import {importedFixture, assertFixtureSnapshot, attestImportedModule} from './imported-fixture.mjs';
import {getterIdentity, getterWrapper} from './getter-wrapper.mjs';

const leanCommit = '797c613eb9b6d4ec95db23e3e00af9ac6657f24b';
const sha = value => createHash('sha256').update(value).digest('hex');
const stableEntries = object => JSON.stringify(Object.entries(object).sort(([a],[b]) => a < b ? -1 : a > b ? 1 : 0));
export function assertNativeIdentity(verdict, request) {
  if (!verdict || verdict.signature !== request.signature || verdict.tag !== request.tag)
    throw new Error('native verdict signature or tag mismatch');
}

export function attestWithRebuild(attest, rebuild) {
  try { return attest(); } catch { rebuild(); return attest(); }
}

const forbidden = ['LEAN_CC','LEAN_SYSROOT','CPATH','C_INCLUDE_PATH','CPLUS_INCLUDE_PATH','LIBRARY_PATH','COMPILER_PATH','LD_PRELOAD','LD_LIBRARY_PATH'];

/** The caller holds the writer lock and snapshots auxiliary corpus inputs. */
export function runNativeFunction({root, contract, request, getter, fullReport = false, timeoutMs = 1800000}) {
  if (typeof root !== 'string' || resolve(root) !== root || !Number.isSafeInteger(timeoutMs) || timeoutMs < 1)
    throw new Error('invalid native runner settings');
  validateContract(contract);
  if (typeof fullReport !== 'boolean' || (fullReport && (contract.hasReport || getter !== undefined)))
    throw new Error('full native report requires a handwritten contract');
  const id = request?.sourceId;
  let entry, name, signature, tag;
  if (getter !== undefined) {
    const identity = getterIdentity(contract,getter);
    if (id !== identity.sourceId || request.reading !== 'solc') throw new Error('native getter identity mismatch');
    entry = {name:identity.sourceName}; name=identity.sourceName; signature=identity.sourceSignature; tag='specified';
  } else if (contract.hasReport) {
    entry = contract.report.find(row => row.sourceId === id);
    name = entry && (entry.sourceName || entry.name);
    signature = entry && (entry.sourceSignature || `${name}(${entry.params.map(p=>p[1]).join(',')})`);
    tag = entry?.tag;
    if (!entry || entry.status !== 'elaborated' || !['specified','box','diamond'].includes(tag) ||
        (tag === 'specified' && request.reading !== 'solc') || !['solc','clean'].includes(request.reading))
      throw new Error('native request is not an eligible imported function');
  } else {
    entry = id === -1 ? (contract.constructor ? {name:'constructor',skip:false} : null) :
      Number.isSafeInteger(id) && id > 0 ? contract.functions[id - 1] : null;
    name = entry?.name; tag = 'specified'; signature = request?.signature;
    if (!entry || entry.skip || request.reading !== 'solc') throw new Error('native request is not an eligible discovered function');
  }
  if (!Number.isSafeInteger(id) || id === 0 || request.function !== name || request.tag !== tag ||
      typeof request.signature !== 'string' || !request.signature || request.signature !== signature)
    throw new Error('native request is not an eligible discovered function');
  for (const name of forbidden) if (process.env[name]) throw new Error(`unpinned native override: ${name}`);
  const env = {...process.env, LEAN_NUM_THREADS:'1'};
  const run = (command,args) => execFileSync(command,args,{cwd:root,env,encoding:'utf8',timeout:timeoutMs,
    stdio:['ignore','pipe','pipe'],maxBuffer:64*1024*1024});
  const prefix = run('lean',['--print-prefix']).trim();
  if (run(join(prefix,'bin/lean'),['--githash']).trim() !== leanCommit) throw new Error('unexpected Lean toolchain');
  const source = getter !== undefined ? getterWrapper(contract,getter,{mode:'native',sourceId:id}) :
    wrapper(contract,{mode:'native',...(!contract.hasReport ? (fullReport ? {fullReport:true} : {sourceId:id}) : {})});
  // Hand-written contracts use an identity fixture, not a solc AST. Imported
  // contracts retain and validate the actual pinned AST and its source.
  const imported = contract.hasReport ? importedFixture(root,contract) : null;
  const importedArtifact = imported ? attestImportedModule(root,contract,imported,timeoutMs) : null;
  const fixture = imported ? imported.fixture.toString('utf8') : JSON.stringify({module:contract.module,contract:contract.contract,sourceId:fullReport?'all':id});
  const key = sha(source+'\0'+fixture), inputDirectory = join(root,'.lake/verify/inputs',key);
  const input = join(inputDirectory,`VerifyInput${key}.lean`), fixturePath = join(inputDirectory,'source.ast.json');
  const output = join(root,'.lake/verify/native',key);
  mkdirSync(inputDirectory,{recursive:true});
  for (const [path,content] of [[input,source],[fixturePath,fixture]]) {
    if (existsSync(path) && readFileSync(path,'utf8') !== content) throw new Error(`native input cache collision: ${path}`);
    if (!existsSync(path)) writeFileSync(path,content);
  }
  const build = () => {
    try { run(process.execPath,['scripts/verify-build.mjs',input,output]); }
    catch (error) { throw Object.assign(error,{code:'FM_NATIVE_BUILD_FAILED'}); }
  };
  if (!existsSync(join(output,'build.json')) || !existsSync(join(output,'direct-check'))) build();
  const leanSource = resolve(process.env.VERIFY_LEAN_SOURCE ?? join(root,'.lake/verify/lean-source'));
  function checkLeanSource() {
    if (run('git',['-C',leanSource,'rev-parse','HEAD']).trim() !== leanCommit ||
        run('git',['-C',leanSource,'status','--porcelain']).trim()) throw new Error('pinned Lean source mismatch');
  }
  const graph = () => JSON.parse(run('python3',['scripts/fast-mode-corpus/artifact-graph.py',root,input,prefix]));
  function attest(independent) {
    const manifest = JSON.parse(readFileSync(join(output,'build.json'),'utf8'));
    for (const name of ['selectedArtifacts','buildInputs'])
      if (stableEntries(independent[name]) !== stableEntries(manifest[name])) throw new Error(`native ${name} differs from independent graph`);
    return validateNativeManifest({root,directory:output,expectedClosure:independent.modules,expectedCPaths:independent.cPaths,
      expectedArtifactPaths:Object.keys(independent.selectedArtifacts),expectedBuildInputs:Object.keys(independent.buildInputs),
      expectedInputSha:sha(source),expectedFixtureSha:sha(fixture),expectedCompilerCommand:independent.compilerCommand,
      toolchain:'leanprover/lean4:v4.24.0',leanCommit});
  }
  checkLeanSource();
  if (imported) assertFixtureSnapshot(imported.snapshot);
  const attestedGraph = () => {
    const current = graph();
    if (importedArtifact && (current.oleanPaths[contract.module] !== importedArtifact.selected ||
        current.selectedArtifacts[importedArtifact.selected] !== importedArtifact.sha256))
      throw new Error('imported olean is not the attested graph artifact');
    return {graph:current, identity:attest(current)};
  };
  const prepared = attestWithRebuild(attestedGraph, build);
  const beforeGraph = prepared.graph, before = prepared.identity;
  const child = spawnSync(join(output,'direct-check'),[],{input:JSON.stringify(request)+'\n',cwd:root,env,
    encoding:'utf8',timeout:timeoutMs,maxBuffer:64*1024*1024});
  if (child.error || child.status !== 0) throw child.error ?? new Error(`native runtime failed: ${child.signal ?? child.status}`);
  const verdict = decodeNative(child.stdout,[request])[0];
  assertNativeIdentity(verdict, request);
  const afterGraph = graph(), after = attest(afterGraph);
  checkLeanSource();
  if (imported) assertFixtureSnapshot(imported.snapshot);
  if (JSON.stringify(before) !== JSON.stringify(after) || JSON.stringify(beforeGraph) !== JSON.stringify(afterGraph))
    throw new Error('native build or artifact graph changed during execution');
  if (verdict.status === 'unsupported' && verdict.reason === 'native recursive/callback-frame verification is not implemented')
    throw Object.assign(new Error(`extended native verification required for ${contract.contract}.${request.function}`),
      {code:'FM_EXTENDED_REQUIRED'});
  return getter !== undefined ? {...verdict,obligationKind:'synthetic-getter'} : verdict;
}
