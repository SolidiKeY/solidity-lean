// External behavior only. The Lean side now agrees: fuzzer-findings.lean.test.mjs.
import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {compiler, variants} from '../../evm-reference/generated.mjs';
import {referenceCompiler} from '../../test-compiler.mjs';
import {prepareFuzz, referenceFuzz} from '../run.mjs';

const compile = compiler(referenceCompiler());
const panic11 = '0x4e487b71' + '11'.padStart(64, '0');
// These finding IDs record solc 0.8.38 failure with this exact Panic(0x11).
// Solidity documents checked arithmetic overflow (including exponentiation) at:
// https://docs.soliditylang.org/en/latest/types.html#exponentiation
// https://docs.soliditylang.org/en/latest/control-structures.html#panic-via-assert-and-error-via-require
const findings = [
  'c7ce6c47b61f9ac9e0827492', 'eb1d3fa74d2b6510b86bb788',
  '95ea63a862272ce156f4f251', '53236b68642b9b968cc0bf28',
  'f0515df3eae65f85f4878a94', '3fab9cb6d2fcdf33883c97a8',
  'e681b46d6af65960b3b3844b', 'cef229ac2603456107ec7233',
].map(id => ({id, record:JSON.parse(readFileSync(
  new URL(`../findings/arithmetic-${id}.json`, import.meta.url), 'utf8'))}));

for (const variant of variants) {
  test(`signed-power reference payloads ${JSON.stringify(variant)}`, {timeout:300000}, async () => {
    for (const {id, record} of findings) {
      const expected = {status:'observed', failed:true, returnData:panic11};
      assert.deepEqual(record.reference, expected, `${id}: recorded reference`);
      const prepared = prepareFuzz(record, compile, variant);
      assert.equal(prepared.status, 'ready', `${id}: ${JSON.stringify(prepared)}`);
      assert.deepEqual(await referenceFuzz(prepared), expected, id);
    }
    const control = {
      program:'pragma solidity 0.8.38; contract Generated { function run() external pure returns (int8) { int8 a = -2; return a ** uint8(3); } }',
      function:'run()', args:[],
    };
    const prepared = prepareFuzz(control, compile, variant);
    assert.equal(prepared.status, 'ready');
    assert.deepEqual(await referenceFuzz(prepared), {
      status:'observed', failed:false,
      returnData:'0x' + ((1n << 256n) - 8n).toString(16),
    });
  });
}
