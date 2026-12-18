// Lean model against pinned solc 0.8.38 + EthereumJS on the H10233 findings, now fixed:
// unchecked signed `/=` at (minimum, -1) wraps to the minimum, and a checked signed `**`
// whose magnitude reaches 2^256 reverts with Panic(0x11). Needs the built Lean importer
// (`lake build Solidity.Tools.Upstream`) and the pinned reference compiler.
// Sources: the fixtures' recorded reference observations, and the Solidity documentation
// https://docs.soliditylang.org/en/latest/control-structures.html#checked-or-unchecked-arithmetic
// https://docs.soliditylang.org/en/latest/control-structures.html#panic-via-assert-and-error-via-require
import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync, mkdtempSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {compiler} from '../../evm-reference/generated.mjs';
import {referenceCompiler} from '../../test-compiler.mjs';
import {evaluateFuzzBatch, findingVerdict} from '../run.mjs';

const compile = compiler(referenceCompiler());
const dir = new URL('../findings/', import.meta.url);
// The H10233 fixtures, by id: a later open finding does not belong here.
const fixed = [
  '4e92529160f1e59a9b05e27c', // unchecked signed /=
  'c7ce6c47b61f9ac9e0827492', 'eb1d3fa74d2b6510b86bb788', '95ea63a862272ce156f4f251',
  '53236b68642b9b968cc0bf28', 'f0515df3eae65f85f4878a94', '3fab9cb6d2fcdf33883c97a8',
  'e681b46d6af65960b3b3844b', 'cef229ac2603456107ec7233', // checked signed **
].map(id => `arithmetic-${id}.json`)
  .map(f => ({name:f, record:JSON.parse(readFileSync(new URL(f, dir), 'utf8'))}));
const program = (ty, body) => ({family:'arithmetic', function:'run()', args:[],
  program:`pragma solidity 0.8.38; contract Generated { function run() external pure returns (${ty}) { ${body} } }`});
// Neighbours of the fixes: they must keep agreeing.
const controls = {
  'unchecked int8 /= -1 at the minimum': program('int8', 'int8 a = int8(-128); unchecked { a /= int8(-1); } return a;'),
  'unchecked int256 /= variable -1': program('int256', 'int256 a = type(int256).min; int256 b = -1; unchecked { a /= b; } return a;'),
  'checked int16 /= -1 at the minimum': program('int16', 'int16 a = int16(-32768); int16 b = int16(-1); a /= b; return a;'),
  'unchecked int16 /= 0': program('int16', 'int16 a = int16(5); int16 b = int16(0); unchecked { a /= b; } return a;'),
  'unchecked int16 /= truncates': program('int16', 'int16 a = int16(-7); int16 b = int16(2); unchecked { a /= b; } return a;'),
  'unchecked uint /=': program('uint256', 'uint256 a = 7; uint256 b = 2; unchecked { a /= b; } return a;'),
  'int8 ** at the minimum': program('int8', 'int8 a = -2; return a ** uint8(7);'),
  'int8 ** out of range': program('int8', 'int8 a = -2; return a ** uint8(8);'),
  'int256 ** at the minimum': program('int256', 'int256 a = -2; return a ** 255;'),
  'int256 ** at 2^255': program('int256', 'int256 a = 2; return a ** 255;'),
  'int256 ** unit base, large exponent': program('int256', 'int256 a = -1; return a ** 1001;'),
  'int256 ** large exponent overflow': program('int256', 'int256 a = 3; return a ** 300;'),
  'int256 0 ** 0': program('int256', 'int256 a = 0; return a ** 0;'),
};

test('fixed findings and their neighbours agree with solc', {timeout:900000}, async () => {
  const work = mkdtempSync(join(tmpdir(), 'fuzzer-findings-'));
  try {
    const records = [...fixed.map(f => f.record), ...Object.values(controls)];
    const results = await evaluateFuzzBatch(records, compile, work, 600000);
    for (const [i, {name, record}] of fixed.entries()) {
      assert.equal(results[i].status, 'agree', `${name}: ${JSON.stringify(results[i])}`);
      assert.equal(findingVerdict(record, results[i]), 'fixed', name);
      assert.deepEqual(results[i].reference, record.reference, `${name}: recorded reference`);
    }
    for (const [j, label] of Object.keys(controls).entries())
      assert.equal(results[fixed.length + j].status, 'agree', `${label}: ${JSON.stringify(results[fixed.length + j])}`);
  } finally { rmSync(work, {recursive:true, force:true}); }
});
