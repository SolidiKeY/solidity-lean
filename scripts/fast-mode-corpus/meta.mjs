/** Draft existing-meta adapter. Caller owns writer lock and must supply independently
 * derived exact expectedImports and expectedExtraFiles, frozen over the entire run.
 * Loading a plugin proves neither EVM equivalence nor agreement of the modes.
 */
import {execFileSync} from 'node:child_process';
import {createHash,randomBytes} from 'node:crypto';
import {closeSync,mkdtempSync,openSync,readFileSync,readSync,realpathSync,rmSync,writeFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {wrapper} from './wrappers.mjs';
import {getterIdentity,getterWrapper} from './getter-wrapper.mjs';
import {metaBuild,decodeMeta,decodeReadings} from '../verify-meta.mjs';
import {validateListing} from './certified.mjs';
const sha = path => {
  const h=createHash('sha256'), fd=openSync(path,'r'), buffer=Buffer.allocUnsafe(1024*1024);
  try { for (;;) { const n=readSync(fd,buffer,0,buffer.length,null); if (!n) break; h.update(buffer.subarray(0,n)); }
    return h.digest('hex'); } finally { closeSync(fd); }
};
const fail = message => { throw new Error(`meta corpus: ${message}`); };
const hashPattern = /^[a-f0-9]{64}$/;
const modulePattern = /^Solidity(?:\.[A-Za-z_][A-Za-z_0-9]*)+$/;
const equalSets = (a,b) => a.size === b.size && [...a].every(x=>b.has(x));
function checkFiles(files, label) {
  if (!files || typeof files !== 'object' || Array.isArray(files) || !Object.keys(files).length) fail(`missing ${label}`);
  for (const [path,expected] of Object.entries(files)) {
    if (resolve(path) !== path || realpathSync(path) !== path || !hashPattern.test(expected) || sha(path) !== expected)
      fail(`${label} changed or not canonical: ${path}`);
  }
}
/** Production callers can use these; mocks inject setup and run. */
export function leanMetaExecutor({root,timeoutMs=300000}) {
  if (typeof root !== 'string' || resolve(root) !== root || !Number.isSafeInteger(timeoutMs) || timeoutMs < 1) fail('invalid executor settings');
  const base={cwd:root,encoding:'utf8',stdio:['ignore','pipe','pipe'],timeout:timeoutMs,maxBuffer:64*1024*1024};
  return {
    setup:({source})=>JSON.parse(execFileSync('lake',['--quiet','--no-build','setup-file',source],{...base,env:{...process.env,LEAN_NUM_THREADS:'1'}})),
    run:({source,setupPath,plugin,nonce})=>execFileSync('lean',[
      `--setup=${setupPath}`,...(plugin?[`--plugin=${plugin}`]:[]),'-j1','--tstack=131072',source
    ],{...base,env:{...process.env,LEAN_NUM_THREADS:'1',...(nonce?{VERIFY_META_NATIVE_NONCE:nonce}:{})}}),
  };
}
/** Existing decoders and metaBuild validate the native plugin; injected hooks support tests. */
export function createMetaRunner({scratchParent,expectedImports,expectedImportArts,expectedExtraFiles,executor,
    build=metaBuild, nonceFactory=()=>randomBytes(16).toString('hex')}) {
  if (typeof scratchParent !== 'string' || resolve(scratchParent)!==scratchParent || !executor ||
      typeof executor.setup !== 'function' || typeof executor.run !== 'function' || typeof build !== 'function' || typeof nonceFactory !== 'function')
    fail('invalid runner configuration');
  if (!Array.isArray(expectedImports) || !expectedImports.length || expectedImports.some(m=>!modulePattern.test(m)) ||
      new Set(expectedImports).size !== expectedImports.length || !expectedImports.includes('Solidity.Tools.FastMode.Meta'))
    fail('invalid independent import closure');
  // Copy so callers cannot mutate the supposedly frozen expectations mid-run.
  const modules = new Set(expectedImports), extra = Object.freeze({...expectedExtraFiles});
  if (!expectedImportArts || typeof expectedImportArts !== 'object' || Array.isArray(expectedImportArts) ||
      !equalSets(new Set(Object.keys(expectedImportArts)),modules)) fail('missing independently paired import artifacts');
  const importArts = Object.fromEntries(Object.entries(expectedImportArts).map(([name,paths])=>{
    if (!Array.isArray(paths) || !paths.length || paths.some(p=>typeof p!=='string' || resolve(p)!==p || realpathSync(p)!==p) ||
        new Set(paths).size!==paths.length) fail(`invalid independently paired artifacts: ${name}`);
    return [name, new Set(paths)];
  }));
  checkFiles(extra,'benchmark snapshot');
  function requestsFor(contract,listing,requests,mode,modelName) {
    if (modelName === undefined) validateListing(contract,listing);
    else {
      const getter=getterIdentity(contract,modelName);
      const row=Array.isArray(listing) && listing.length===1 ? listing[0] : undefined;
      if (!row || row.obligationKind!=='synthetic-getter' || row.sourceId!==getter.sourceId ||
          row.function!==getter.sourceName || row.signature!==getter.sourceSignature || row.tag!=='specified' ||
          row.status!=='ready' || row.reading!=='solc' || row.invalidSpecification!==false)
        fail('getter listing identity mismatch');
    }
    if (!modules.has(contract.module) || !Array.isArray(requests) || !requests.length) fail('missing benchmark module or requests');
    const rows = new Map(listing.map(row=>[row.sourceId,row])), ids = new Set();
    for (const request of requests) {
      const row = rows.get(request?.sourceId);
      if (!row || row.status!=='ready' || request.function!==row.function || ids.has(request.sourceId) ||
          (modelName !== undefined && (request.signature!==row.signature || request.tag!==row.tag ||
            (request.reading !== undefined && request.reading !== 'solc'))) ||
          (mode==='extended' && request.reading!=='solc')) fail('invalid, duplicate, or non-ready request');
      ids.add(request.sourceId);
    }
    if ((modelName !== undefined || !contract.hasReport) && requests.length!==1) fail('synthetic report requires one selected function');
    return requests.map(r=>({sourceId:r.sourceId,function:r.function,...(mode==='extended'?{reading:'solc'}:{})}));
  }
  function invoke(contract,listing,requests,mode,modelName) {
    const selected = requestsFor(contract,listing,requests,mode,modelName);
    const scratch=mkdtempSync(join(scratchParent,'meta-'));
    try {
      const before=build();
      if (!before || typeof before.plugin !== 'string' || !hashPattern.test(before.identity ?? '') || !before.files) fail('invalid plugin attestation');
      checkFiles(extra,'benchmark snapshot');
      const source=join(scratch,'Case.lean'),output=join(scratch,'result.json'),setupPath=join(scratch,'setup.json');
      const request={mode,output,ids:selected.map(r=>r.sourceId),
        ...(!contract.hasReport || modelName !== undefined ? {sourceId:selected[0].sourceId} : {})};
      const input=modelName === undefined ? wrapper(contract,request) : getterWrapper(contract,modelName,request);
      writeFileSync(source,input);
      const sourceHash=sha(source), setup=executor.setup({source});
      if (!setup || !setup.importArts || typeof setup.importArts!=='object' || Array.isArray(setup.importArts) ||
          !equalSets(new Set(Object.keys(setup.importArts)),modules)) fail('setup import closure mismatch');
      for (const [name,paths] of Object.entries(setup.importArts)) {
        if (!Array.isArray(paths) || !paths.length) fail(`missing artifacts for ${name}`);
        const actual = paths.map(path=>realpathSync(path));
        if (new Set(actual).size!==actual.length || !equalSets(new Set(actual),importArts[name]))
          fail(`paired import artifacts mismatch: ${name}`);
        for (const path of paths) {
          const real=realpathSync(path), digest=sha(real), expected=before.files[real] ?? extra[real];
          if (!expected || digest!==expected) fail(`unattested runtime import: ${name}`);
          if (name===contract.module && extra[real]!==digest) fail('benchmark module missing from independent snapshot');
        }
      }
      writeFileSync(setupPath,JSON.stringify(setup));
      const setupHash=sha(setupPath), nonce=mode==='extended'?nonceFactory():undefined;
      if (nonce!==undefined && !/^[a-f0-9]{32}$/.test(nonce)) fail('invalid native nonce');
      // Nonce is supplied only to the child, not assigned to process.env.
      const diagnostics=executor.run({source,setupPath,output,plugin:mode==='extended'?before.plugin:undefined,nonce,mode});
      let text;try {text=readFileSync(output,'utf8');} catch (error) {fail(`missing output: ${error.message}`);}
      const decoded=mode==='extended'?decodeMeta(text,diagnostics,selected,nonce):decodeReadings(text,selected);
      for (const row of decoded) if (row.status === 'error')
        fail(`native extended error for ${row.function} (${row.sourceId}): ${row.reason ?? 'unknown error'}`);
      if (mode === 'extended') {
        const expected = new Map(listing.map(row => [row.sourceId, row]));
        for (const row of decoded) {
          const original = expected.get(row.sourceId);
          if (!original || row.signature !== original.signature || row.tag !== original.tag)
            fail('native extended signature or tag mismatch');
        }
      }
      const after=build();
      if (!after || after.identity!==before.identity || after.plugin!==before.plugin) fail('plugin changed during execution');
      if (sha(source)!==sourceHash || sha(setupPath)!==setupHash) fail('generated input changed during execution');
      checkFiles(extra,'benchmark snapshot');
      for (const paths of Object.values(setup.importArts)) for (const path of paths) {
        const real=realpathSync(path), expected=before.files[real] ?? extra[real];
        if (!expected || sha(real)!==expected) fail('runtime artifact changed during execution');
      }
      if (modelName !== undefined) {
        if (decoded.some(row=>row.reading !== 'solc')) fail('getter must retain the solc reading');
        return decoded.map(row=>({...row,obligationKind:'synthetic-getter'}));
      }
      return decoded;
    } finally {rmSync(scratch,{recursive:true,force:true});}
  }
  return {readings:(contract,listing,requests)=>invoke(contract,listing,requests,'readings'),
          extended:(contract,listing,requests)=>invoke(contract,listing,requests,'extended'),
          readingsGetter:(contract,modelName,listing,requests)=>invoke(contract,listing,requests,'readings',modelName),
          extendedGetter:(contract,modelName,listing,requests)=>invoke(contract,listing,requests,'extended',modelName)};
}
