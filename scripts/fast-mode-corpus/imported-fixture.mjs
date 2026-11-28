/** Bind an imported benchmark to the AST pin and source digest in its module. */
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync} from 'node:fs';
import {dirname, join, relative, resolve, sep} from 'node:path';

const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const fnv = bytes => { let h=0xcbf29ce484222325n; for(const b of bytes) h=BigInt.asUintN(64,(h^BigInt(b))*0x100000001b3n); return h; };
function inside(root, path) {
  const resolved=realpathSync(path), rel=relative(root,resolved);
  if (resolved !== resolve(path) || !rel || rel==='..' || rel.startsWith('..'+sep) || resolve(root,rel)!==resolved) throw new Error('imported fixture escapes checkout');
  return resolved;
}
// Mark only code positions: Lean comments can nest, and strings can contain
// text that resembles a solc_import command.
function codePositions(text) {
  const mask = new Uint8Array(text.length);
  let depth=0, string=false, line=false;
  for (let i=0;i<text.length;i++) {
    const ch=text[i], next=text[i+1];
    if (line) { if (ch==='\n') line=false; continue; }
    if (depth) {
      if (ch==='/' && next==='-') {depth++;i++;}
      else if (ch==='-' && next==='/') {depth--;i++;}
      continue;
    }
    if (string) { if (ch==='\\') i++; else if (ch==='"') string=false; continue; }
    // A quote inside a Lean character literal is not the start of a string.
    if (ch === "'" && (i === 0 || !/[A-Za-z0-9_']/u.test(text[i-1]))) {
      let end=i+1;
      if (text[end] === '\\') end+=2; else end++;
      if (text[end] === "'") {i=end;continue;}
    }
    if (ch==='r' && /^r#+"/.test(text.slice(i))) throw new Error('unsupported Lean raw string in imported module');
    if (ch==='-' && next==='-') {line=true;i++;continue;}
    if (ch==='/' && next==='-') {depth=1;i++;continue;}
    if (ch==='"') {string=true;continue;}
    mask[i]=1;
  }
  if (depth || string) throw new Error('unterminated Lean comment or string');
  return mask;
}
export function importedFixture(root, contract) {
  if (typeof root!=='string' || resolve(root)!==root || !contract?.hasReport ||
      !/^Solidity\.Examples\.Benchmark(?:\.[A-Za-z_][A-Za-z0-9_]*)+$/.test(contract.module))
    throw new Error('invalid imported benchmark identity');
  const module=inside(root,join(root,contract.module.replaceAll('.','/')+'.lean'));
  const moduleBytes=readFileSync(module), text=moduleBytes.toString('utf8');
  const code=codePositions(text);
  const imports=[...text.matchAll(/^[ \t]*solc_import\s+"([^"\r\n]+)"\s+hash\s+(0x[0-9a-fA-F]+)\s+as\s+([A-Za-z_][A-Za-z0-9_.]*)/gm)]
    .filter(match=>code[match.index+match[0].indexOf('solc_import')] && match[3]===contract.contract);
  if (imports.length!==1) throw new Error(`expected exactly one pinned import for ${contract.contract}`);
  const ast=inside(root,resolve(dirname(module),imports[0][1])), fixture=readFileSync(ast);
  if (!Buffer.from(fixture.toString('utf8'),'utf8').equals(fixture)) throw new Error('imported AST is not valid UTF-8');
  if (fnv(fixture)!==BigInt(imports[0][2])) throw new Error('imported AST FNV pin mismatch');
  let header;try {header=JSON.parse(fixture).header;} catch {throw new Error('invalid imported AST JSON');}
  if (!header || typeof header.source!=='string' || !/^[a-f0-9]{64}$/.test(header.sourceSha256 ?? ''))
    throw new Error('imported AST has no pinned source digest');
  const source=inside(root,resolve(root,header.source));
  if (!relative(join(root,'Solidity/Examples/Benchmark'),source).split(sep).every((part,i)=>i!==0 || (part!=='..' && part!=='')))
    throw new Error('imported source is outside benchmark corpus');
  const sourceBytes=readFileSync(source);
  if (sha(sourceBytes)!==header.sourceSha256) throw new Error('imported source SHA256 mismatch');
  const snapshot=Object.fromEntries([[module,sha(moduleBytes)],[ast,sha(fixture)],[source,sha(sourceBytes)]].sort(([a],[b])=>a<b?-1:a>b?1:0));
  return {fixture,snapshot};
}
export function assertFixtureSnapshot(snapshot) {
  for (const [path,hash] of Object.entries(snapshot))
    if (realpathSync(path)!==path || sha(readFileSync(path))!==hash) throw new Error(`imported benchmark input changed: ${path}`);
}

/** Re-elaborate the original module against the snapshotted AST and compare
 * its olean to Lake's selected artifact. The caller holds the writer lock. */
export function attestImportedModule(root, contract, imported, timeoutMs = 300000) {
  if (!Number.isSafeInteger(timeoutMs) || timeoutMs < 1) throw new Error('invalid imported attestation timeout');
  assertFixtureSnapshot(imported.snapshot);
  const parent=join(root,'.lake/fast-mode-corpus');mkdirSync(parent,{recursive:true});
  const scratch=mkdtempSync(join(parent,'import-attest-'));
  const run=(args)=>execFileSync('lake',args,{cwd:root,encoding:'utf8',timeout:timeoutMs,
    env:{...process.env,LEAN_NUM_THREADS:'1'},stdio:['ignore','pipe','pipe'],maxBuffer:64*1024*1024});
  try {
    const selected=realpathSync(run(['--quiet','query',`${contract.module}:olean`]).trim());
    const before=sha(readFileSync(selected)), fresh=join(scratch,'module.olean');
    const module=join(root,contract.module.replaceAll('.','/')+'.lean');
    run(['--quiet','lean',module,'--','-j1','--tstack=131072','-o',fresh]);
    if (sha(readFileSync(fresh))!==before || sha(readFileSync(selected))!==before)
      throw new Error('fresh imported module differs from selected olean');
    assertFixtureSnapshot(imported.snapshot);
    return {selected,sha256:before};
  } finally {rmSync(scratch,{recursive:true,force:true});}
}
