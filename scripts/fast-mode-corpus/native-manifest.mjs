/** Draft validator for a benchmark-extended verify-build manifest.
 * expectedClosure, expectedCPaths, expectedArtifactPaths, and expectedBuildInputs
 * MUST be independently derived from a fresh Lake graph / pinned SDK, not the
 * manifest. Validation does not launch or attest the native executable.
 */
import {closeSync, openSync, readFileSync, readSync} from 'node:fs';
import {basename, join, resolve} from 'node:path';
import {createHash} from 'node:crypto';

const hashBytes = bytes => createHash('sha256').update(bytes).digest('hex');
const hashFile = path => {
  const digest = createHash('sha256'), fd = openSync(path, 'r'), buffer = Buffer.allocUnsafe(1024 * 1024);
  try {
    for (;;) {
      const count = readSync(fd, buffer, 0, buffer.length, null);
      if (count === 0) break;
      digest.update(buffer.subarray(0, count));
    }
    return digest.digest('hex');
  } finally { closeSync(fd); }
};
const hashPattern = /^[a-f0-9]{64}$/;
const modulePattern = /^Solidity(?:\.[A-Za-z_][A-Za-z_0-9]*)+$/;
const aliases = {x86_64:'x64', AMD64:'x64', aarch64:'arm64'};
const sameArch = (a,b) => typeof a === 'string' && (aliases[a] ?? a) === (aliases[b] ?? b);
const fail = message => { throw new Error(`native manifest: ${message}`); };

function canonicalUnique(paths, label) {
  if (!Array.isArray(paths) || !paths.length) fail(`${label} expected set is empty`);
  const set = new Set();
  for (const path of paths) {
    if (typeof path !== 'string' || resolve(path) !== path || set.has(path)) fail(`invalid or duplicate ${label}: ${path}`);
    set.add(path);
  }
  return set;
}
function exactSet(actual, expected, label) {
  if (actual.size !== expected.size || [...expected].some(k => !actual.has(k))) fail(`${label} set mismatch`);
}
function checkDigest(path, expected, label) {
  if (!hashPattern.test(expected ?? '') || hashFile(path) !== expected) fail(`${label} digest mismatch: ${path}`);
}
function checkRecords(records, expected, label) {
  if (!records || typeof records !== 'object' || Array.isArray(records)) fail(`invalid ${label}`);
  exactSet(new Set(Object.keys(records)), expected, label);
  for (const [path, hash] of Object.entries(records)) checkDigest(path, hash, label);
}

/** Validate the files in one manifest and return comparable pre/post identity. */
export function validateNativeManifest({root, directory, expectedClosure, expectedCPaths,
    expectedArtifactPaths, expectedBuildInputs, expectedInputSha, expectedFixtureSha, expectedCompilerCommand, toolchain, leanCommit,
    platform = process.platform, arch = process.arch}) {
  if (typeof root !== 'string' || resolve(root) !== root || typeof directory !== 'string' || resolve(directory) !== directory)
    fail('root and directory must be absolute normalized paths');
  if (typeof toolchain !== 'string' || !toolchain || typeof leanCommit !== 'string' || !/^[a-f0-9]{40}$/.test(leanCommit))
    fail('missing pinned toolchain or Lean commit');
  const key = basename(directory);
  if (!hashPattern.test(key) || directory !== join(root, '.lake/verify/native', key)) fail('invalid native output path');
  if (!Array.isArray(expectedClosure) || !expectedClosure.length || expectedClosure.some(m => !modulePattern.test(m)) || new Set(expectedClosure).size !== expectedClosure.length)
    fail('invalid expected closure');
  const closure = new Set(expectedClosure);
  if (!closure.has('Solidity.Tools.FastMode.Engine')) fail('engine missing from expected closure');
  if (!expectedCPaths || typeof expectedCPaths !== 'object' || Array.isArray(expectedCPaths)) fail('missing expected C paths');
  exactSet(new Set(Object.keys(expectedCPaths)), closure, 'C module');
  canonicalUnique(Object.values(expectedCPaths), 'C artifact');
  const expectedArtifacts = canonicalUnique(expectedArtifactPaths, 'artifact');
  const expectedInputs = canonicalUnique(expectedBuildInputs, 'build input');
  if (typeof expectedCompilerCommand !== 'string' || resolve(expectedCompilerCommand) !== expectedCompilerCommand ||
      !expectedInputs.has(expectedCompilerCommand)) fail('compiler missing from independent inputs');
  const required = ['scripts/verify-build.py','scripts/verify_artifacts.py','scripts/direct-runtime-closure.py',
    'web/browser/direct-bridge.c','lean-toolchain','lakefile.toml'].map(p => join(root,p));
  if (required.some(path => !expectedInputs.has(path))) fail('required build input missing from independent set');
  if (readFileSync(join(root,'lean-toolchain'),'utf8').trim() !== toolchain) fail('checkout toolchain mismatch');
  const manifestPath = join(directory,'build.json');
  const raw = readFileSync(manifestPath);
  let manifest;
  try { manifest = JSON.parse(raw); } catch { fail('invalid JSON'); }
  if (!manifest || manifest.version !== 2 || manifest.platform !== platform || !sameArch(manifest.arch, arch) ||
      manifest.toolchain !== toolchain || manifest.leanCommit !== leanCommit || manifest.rootModule !== 'VerifyInput'+key ||
      manifest.optimization !== '-O2' || manifest.compilerCommand !== expectedCompilerCommand)
    fail('build identity mismatch');
  if (!hashPattern.test(expectedInputSha ?? '') || !hashPattern.test(expectedFixtureSha ?? '') ||
      manifest.generatedInput?.sha256 !== expectedInputSha || manifest.generatedFixture?.sha256 !== expectedFixtureSha)
    fail('generated input differs from independent snapshot');
  const inputDir = join(root,'.lake/verify/inputs',key);
  for (const [record,path] of [[manifest.generatedInput,join(inputDir,'VerifyInput'+key+'.lean')],
                               [manifest.generatedFixture,join(inputDir,'source.ast.json')]]) {
    if (!record || record.path !== path) fail('generated input belongs to a different cache');
    checkDigest(path,record.sha256,'generated input');
  }
  checkDigest(join(directory,'direct-check'),manifest.executable,'executable');
  checkRecords(manifest.buildInputs,expectedInputs,'build inputs');
  checkDigest(join(root,'web/browser/direct-bridge.c'),manifest.bridgeSha256,'bridge');
  checkDigest(join(root,'scripts/direct-runtime-closure.py'),manifest.closureScriptSha256,'closure script');
  checkRecords(manifest.selectedArtifacts,expectedArtifacts,'selected artifacts');
  if (!Array.isArray(manifest.sourceFiles)) fail('missing source modules');
  const seen = new Set();
  for (const entry of manifest.sourceFiles) {
    if (!entry || typeof entry.module !== 'string' || !modulePattern.test(entry.module) || seen.has(entry.module)) fail('invalid or duplicate module');
    seen.add(entry.module);
    const c = expectedCPaths[entry.module];
    if (typeof c !== 'string' || resolve(c) !== c || !c.endsWith('.c') || !expectedArtifacts.has(c) ||
        entry.cPath !== c || manifest.selectedArtifacts[c] !== entry.cSha256) fail(`C artifact mismatch: ${entry.module}`);
    checkDigest(join(root,entry.module.replaceAll('.','/')+'.lean'),entry.sourceSha256,'source');
  }
  exactSet(seen,closure,'source closure');
  return {manifestSha256:hashBytes(raw), executableSha256:manifest.executable};
}
