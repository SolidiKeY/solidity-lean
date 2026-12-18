// External behavior only. The Lean side now agrees: fuzzer-findings.lean.test.mjs.
import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {compiler, variants} from '../../evm-reference/generated.mjs';
import {machine, observation, creationObservation} from '../../evm-reference/replay.mjs';
import {referenceCompiler} from '../../test-compiler.mjs';

const finding = JSON.parse(readFileSync(new URL(
  '../findings/arithmetic-4e92529160f1e59a9b05e27c.json', import.meta.url), 'utf8'));
const compile = compiler(referenceCompiler());
// Solidity documents min / -1 wrapping to min in unchecked arithmetic:
// https://docs.soliditylang.org/en/latest/types.html#division
// int152 min is -2**151, sign extended to a 256-bit ABI word.
const minimumWord = '0xffffffffffffffffffffffffff80000000000000000000000000000000000000';
assert.equal(finding.reference.status, 'observed');
assert.equal(finding.reference.failed, false);
assert.equal(finding.reference.returnData, minimumWord);
const compound = 'a /= int152(-1);';
assert.equal(finding.program.split(compound).length, 2);
const sources = [
  ['recorded compound assignment', finding.program],
  ['plain assignment control', finding.program.replace(compound, 'a = a / int152(-1);')],
];
const bytes = hex => Uint8Array.from(Buffer.from(hex, 'hex'));

for (const variant of variants) for (const [label, source] of sources) {
  test(`${label} ${JSON.stringify(variant)}`, {timeout: 120_000}, async () => {
    const output = compile({language: 'Solidity', sources: {'generated.sol': {content: source}},
      settings: {viaIR: variant.viaIR, optimizer: {enabled: variant.optimizer, runs: 200},
        evmVersion: 'osaka', metadata: {appendCBOR: false},
        outputSelection: {'*': {'*': ['evm.bytecode.object', 'evm.methodIdentifiers']}}}});
    assert.deepEqual((output.errors ?? []).filter(e => e.severity === 'error'), []);
    const code = output.contracts['generated.sol'].Generated.evm;
    assert.match(code.bytecode.object, /^(?:[0-9a-f]{2})+$/);
    const vm = await machine();
    const deployed = await vm.call({data: bytes(code.bytecode.object)});
    const deployment = creationObservation(deployed.result.execResult, 'constructor', deployed.metrics);
    assert.equal(deployment.failed, false);
    assert.equal(deployment.exception, null);
    assert.ok(deployed.result.createdAddress);
    const selector = code.methodIdentifiers[finding.function];
    assert.match(selector, /^[0-9a-f]{8}$/);
    const executed = await vm.call({to: deployed.result.createdAddress, data: bytes(selector)});
    const actual = observation(executed.result.execResult, finding.function, executed.metrics);
    assert.equal(actual.exception, null);
    assert.equal(actual.failed, finding.reference.failed);
    assert.equal(actual.returnData, minimumWord);
  });
}
