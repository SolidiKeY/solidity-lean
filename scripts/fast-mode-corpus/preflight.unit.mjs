import test from 'node:test';
import assert from 'node:assert/strict';
import {pinnedFindings} from './preflight.mjs';
const row={source:'M.lean',contract:'M.C',function:'f()',reading:'solc',fast:'proved',certified:'proved'};
test('known disagreements and unavailable verdicts fail before execution',()=>{
  assert.deepEqual(pinnedFindings([row]),[]);
  assert.match(pinnedFindings([{...row,certified:'pending'}]).join('\n'),/fast=proved, certified=pending/);
  assert.match(pinnedFindings([{...row,fast:null}]).join('\n'),/no verdict/);
  assert.match(pinnedFindings([row,row]).join('\n'),/duplicate/);
});
