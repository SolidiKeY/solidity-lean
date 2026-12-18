#!/usr/bin/env node
// Run with the same --soljson DIR and --solkey DIR as verify.mjs.
import assert from 'node:assert/strict';
import {readFileSync, mkdtempSync, writeFileSync, rmSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {compileSnapshot} from '../verify-source.mjs';
import {parseArgs} from '../solidity-lean.mjs';
import {instrument, natspecCandidates, run} from './run.mjs';

const file = fileURLToPath(new URL('Binding.sol', import.meta.url));
const source = readFileSync(file, 'utf8');
const verifyArgs = process.argv.slice(2);
const {options} = parseArgs(['verify', file, ...verifyArgs]);
const candidates = natspecCandidates(source, 'Binding');
let declarations;
const dir = mkdtempSync(join(tmpdir(), 'binding-'));
try {
  const copy = join(dir, 'Binding.sol');
  writeFileSync(copy, instrument(source, 'Binding', [candidates[0]]));
  const snapshot = compileSnapshot(copy, options);
  try {
    const {nodes} = snapshot.compiled.ast.nodes.find(n => n.name === 'Binding');
    declarations = nodes.filter(n => n.nodeType === 'FunctionDefinition')
      .map(n => [n.kind === 'constructor' ? n.kind : n.name, n.id]);
    const shadow = nodes.find(n => n.name === 'shadow');
    const [parameter] = shadow.parameters.parameters;
    const lhs = shadow.body.statements[0].expression.leftHandSide;
    assert.equal(parameter.name, 'x');
    assert.ok(Number.isInteger(parameter.id));
    assert.notEqual(parameter.id, nodes.find(n => n.name === 'x').id);
    assert.equal(lhs.referencedDeclaration, parameter.id);
    console.log('shadow parameter and assignment', parameter.id, lhs.referencedDeclaration);
  } finally { snapshot.close(); }
} finally { rmSync(dir, {recursive: true, force: true}); }

const result = run(file, 'Binding', candidates, {verifyArgs});
console.log(JSON.stringify(result, null, 2));
assert.deepEqual(result.rows.map(r => [r.function, r.sourceId]), declarations);
assert.deepEqual(result.kept, [{text: 'x == y'}]);
assert.deepEqual(result.dropped.map(({candidate, row}) => [candidate.text, row.function, row.status]),
  [['z == 2', 'constructor', 'refuted'], ['z == 1', 'poke', 'refuted']]);
assert.deepEqual(result.rows.map(r => [r.function, r.status, r.tag]),
  ['constructor', 'copy', 'set', 'poke', 'shadow'].map(f => [f, 'proved', 'specified']));

const loopFile = fileURLToPath(new URL('Loop.sol', import.meta.url));
const loopCandidates = natspecCandidates(readFileSync(loopFile, 'utf8'), 'Loop');
const loop = run(loopFile, 'Loop', loopCandidates, {verifyArgs});
console.log(JSON.stringify(loop, null, 2));
assert.deepEqual(loop.kept, [{text: 'x == 0', loop: 10}]);
assert.deepEqual(loop.dropped.map(({candidate, row}) => [candidate.text, row.function]),
  [['x == 1', 'f']]);
assert.deepEqual(loop.rows.map(r => [r.function, r.status, r.tag]),
  [['constructor', 'proved', 'diamond'], ['f', 'proved', 'box']]);
