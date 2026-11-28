import test from 'node:test';
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';

test('all benchmark functions agree with the pinned verdicts',{timeout:12*60*60*1000},()=>{
  const output=execFileSync(process.execPath,[fileURLToPath(new URL('./run.mjs',import.meta.url))],
    {encoding:'utf8',stdio:['ignore','pipe','inherit'],timeout:12*60*60*1000,maxBuffer:16*1024*1024});
  assert.match(output,/^Matched [1-9][0-9]* function verdicts\n$/);
});
