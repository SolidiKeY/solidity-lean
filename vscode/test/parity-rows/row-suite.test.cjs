"use strict";
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {run, validatePlan} = require('../../parity/row-suite.cjs');
const inventory = {features: [{id: 'feature'}], mechanical: {rows: [{id: 'mechanical'}]}};
const entry = () => ({feature: 'feature', mode: 'injected', probe: async () => ({status: 'missing', reason: 'control', evidence: ['control assertion']})});
test('row suite refuses omitted and foreign inventory rows', () => {
  assert.throws(() => validatePlan(inventory, {feature: entry()}), /every inventory row/);
  assert.throws(() => validatePlan(inventory, {feature: entry(), mechanical: entry(), foreign: entry()}), /every inventory row/);
});
test('row suite preserves execution boundary and requires executable evidence', async () => {
  const plan = {feature: entry(), mechanical: entry()};
  const result = await run(inventory, plan);
  assert.equal(result.results.length, 2);
  assert.equal(result.results[1].mode, 'injected');
  plan.mechanical.probe = async () => ({status: 'unexamined', reason: 'control', evidence: ['control']});
  await assert.rejects(run(inventory, plan), /unexamined/);
  plan.mechanical.probe = async () => ({status: 'pass', reason: 'control', evidence: ['control']});
  await assert.rejects(run(inventory, plan), /requires regression/);
});
test('row suite enforces its wall time budget', async () => {
  await assert.rejects(run(inventory, {feature: entry(), mechanical: entry()}, {budgetMs: 0}), /exceeded/);
});
test('probe output cannot overwrite validated row ownership or boundary', async () => {
  const plan = {feature: entry(), mechanical: entry()};
  plan.mechanical.probe = async () => ({status: 'missing', reason: 'control', evidence: ['control'], id: 'foreign', feature: 'foreign', mode: 'native'});
  const {results} = await run(inventory, plan);
  assert.equal(results[1].id, 'mechanical');
  assert.equal(results[1].feature, 'feature');
  assert.equal(results[1].mode, 'injected');
});
test('passing regression references reject traversal and nonexistent files', async () => {
  const plan = {feature: entry(), mechanical: entry()};
  plan.mechanical.probe = async () => ({status: 'pass', reason: 'control', evidence: ['control']});
  plan.mechanical.regression = 'vscode/test/parity-rows/../foreign.test.cjs';
  await assert.rejects(run(inventory, plan), /requires regression/);
  plan.mechanical.regression = 'vscode/test/parity-rows/absent-control.test.cjs';
  await assert.rejects(run(inventory, plan), /ENOENT/);
});
