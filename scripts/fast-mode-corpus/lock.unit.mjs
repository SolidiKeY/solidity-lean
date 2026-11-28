import test from 'node:test';
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {mkdtempSync,copyFileSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';

test('missing pin fails before taking a lock; held-lock opt-in runs the child',()=>{
  const dir=mkdtempSync(join(tmpdir(),'fm-lock-test-'));
  try {
    copyFileSync(fileURLToPath(new URL('./run.mjs',import.meta.url)),join(dir,'run.mjs'));
    writeFileSync(join(dir,'run-locked.mjs'),'console.log("child ran")\n');
    const env={...process.env};delete env.FM_CORPUS_LOCK_HELD;
    assert.throws(()=>execFileSync(process.execPath,[join(dir,'run.mjs')],{env,encoding:'utf8',timeout:3000,stdio:'pipe'}),/missing corpus verdict pin/);
    writeFileSync(join(dir,'verdicts.json'),'[]');
    const out=execFileSync(process.execPath,[join(dir,'run.mjs')],{env:{...env,FM_CORPUS_LOCK_HELD:'1'},encoding:'utf8',timeout:3000});
    assert.equal(out,'child ran\n');
  } finally {rmSync(dir,{recursive:true,force:true});}
});
