import test from 'node:test';import assert from 'node:assert/strict';
import {mkdtempSync,mkdirSync,rmSync,writeFileSync} from 'node:fs';import {join} from 'node:path';import {tmpdir} from 'node:os';
import {snapshotCorpus,assertSnapshot} from './snapshot.mjs';
test('snapshot detects edited and added benchmark sources',()=>{
  const root=mkdtempSync(join(tmpdir(),'fm-snapshot-'));try {
    for(const dir of ['Solidity/Examples/Benchmark','scripts/fast-mode-corpus','web/browser'])mkdirSync(join(root,dir),{recursive:true});
    for(const file of ['lean-toolchain','lakefile.toml','scripts/verify-native.mjs','scripts/verify-meta.mjs','scripts/solidity-lean-assumptions.mjs','scripts/test-solidity.mjs','scripts/verify-source.mjs','scripts/source-locations.mjs','scripts/verify-build.mjs','scripts/verify-build.py','scripts/verify_artifacts.py','scripts/direct-runtime-closure.py','scripts/verify-agreement.mjs','web/browser/direct-bridge.c','Solidity/Examples/Benchmark/C.lean'])writeFileSync(join(root,file),'x');
    const before=snapshotCorpus(root);assertSnapshot(root,before);
    writeFileSync(join(root,'scripts/solidity-lean-assumptions.mjs'),'changed');assert.throws(()=>assertSnapshot(root,before),/changed/);
    writeFileSync(join(root,'scripts/solidity-lean-assumptions.mjs'),'x');
    writeFileSync(join(root,'Solidity/Examples/Benchmark/C.lean'),'changed');assert.throws(()=>assertSnapshot(root,before),/changed/);
    writeFileSync(join(root,'Solidity/Examples/Benchmark/C.lean'),'x');writeFileSync(join(root,'Solidity/Examples/Benchmark/D.lean'),'x');assert.throws(()=>assertSnapshot(root,before),/changed/);
  } finally {rmSync(root,{recursive:true,force:true});}
});
