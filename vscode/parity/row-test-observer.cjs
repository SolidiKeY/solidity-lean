"use strict";
const {run} = require('node:test');
const {performance} = require('node:perf_hooks');
const path = require('node:path');
const fs = require('node:fs');
const root = path.resolve(__dirname, '../..');
async function observeTests(files, {signal} = {}) {
  const unique = [...new Set(files)].sort();
  for (const file of unique) {
    if (!/^vscode\/test\/(?:parity-rows\/|features\/[A-Za-z0-9_-]+\/)?[A-Za-z0-9_-]+\.test\.cjs$/.test(file)) throw Error('Invalid row test file: ' + file);
    if (!fs.statSync(path.join(root, file)).isFile()) throw Error('Missing row test file: ' + file);
  }
  const started = performance.now(), assertions = [];
  // The runner owns test-process isolation and lifecycle; row probes share this one execution.
  for await (const event of run({files: unique.map(file => path.join(root, file)), concurrency: 1, signal})) {
    if (event.type !== 'test:pass' && event.type !== 'test:fail') continue;
    const data = event.data;
    assertions.push({file: data.file ? path.relative(root, data.file).split(path.sep).join('/') : null,
      name: data.name, status: data.skip ? 'skip' : data.todo ? 'todo' : event.type === 'test:pass' ? 'pass' : 'fail',
      durationMs: data.details?.duration_ms ?? null});
  }
  return {elapsedMs: performance.now() - started, assertions};
}
function fileEvidence(observed, file) {
  const assertions = observed.assertions.filter(item => item.file === file);
  return {file, passed: assertions.filter(item => item.status === 'pass').length,
    failed: assertions.filter(item => item.status === 'fail').length,
    skipped: assertions.filter(item => item.status === 'skip' || item.status === 'todo').length,
    assertions};
}
module.exports = {observeTests, fileEvidence};
