/** Snapshot the sources and checker code that define a corpus run. */
import {createHash} from 'node:crypto';
import {closeSync, openSync, readSync, readdirSync} from 'node:fs';
import {join, relative, resolve, sep} from 'node:path';

function fileHash(path) {
  const hash=createHash('sha256'), fd=openSync(path,'r'), buffer=Buffer.allocUnsafe(1024*1024);
  try {for (;;) {const n=readSync(fd,buffer,0,buffer.length,null);if (!n) break;hash.update(buffer.subarray(0,n));}return hash.digest('hex');}
  finally {closeSync(fd);}
}
export function snapshotCorpus(root) {
  if (typeof root!=='string' || resolve(root)!==root) throw new Error('invalid snapshot root');
  const paths=[];
  function walk(dir, accept) {
    for (const entry of readdirSync(dir,{withFileTypes:true})) {
      const path=join(dir,entry.name);
      if (entry.isSymbolicLink()) throw new Error(`source tree contains a symlink: ${path}`);
      if (entry.isDirectory()) walk(path,accept); else if (entry.isFile() && accept(path)) paths.push(path);
    }
  }
  const solidity=join(root,'Solidity'), benchmark=join(solidity,'Examples/Benchmark');
  walk(solidity,path=>path.endsWith('.lean') || (path.startsWith(benchmark+sep) && /\.(?:sol|json)$/.test(path)));
  walk(join(root,'scripts/fast-mode-corpus'),path=>/\.(?:mjs|py|lean|json)$/.test(path));
  for (const file of ['lean-toolchain','lakefile.toml','scripts/verify-native.mjs','scripts/verify-meta.mjs',
    'scripts/solidity-lean-assumptions.mjs','scripts/test-solidity.mjs','scripts/verify-source.mjs','scripts/source-locations.mjs',
    'scripts/verify-build.mjs','scripts/verify-build.py','scripts/verify_artifacts.py',
    'scripts/direct-runtime-closure.py','scripts/verify-agreement.mjs','web/browser/direct-bridge.c']) paths.push(join(root,file));
  const files=Object.fromEntries(paths.map(path=>[relative(root,path).split(sep).join('/'),fileHash(path)]).sort(([a],[b])=>a<b?-1:a>b?1:0));
  return {files,digest:createHash('sha256').update(JSON.stringify(files)).digest('hex')};
}
export function assertSnapshot(root, expected) {
  const current=snapshotCorpus(root);
  if (current.digest!==expected.digest || JSON.stringify(current.files)!==JSON.stringify(expected.files))
    throw new Error('corpus source or checker snapshot changed during execution');
}
