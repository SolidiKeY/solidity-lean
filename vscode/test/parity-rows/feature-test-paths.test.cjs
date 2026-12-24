"use strict";
const {test} = require('node:test');
const assert = require('node:assert/strict');
const path = require('node:path');
const {execFileSync} = require('node:child_process');
const {observeTests} = require('../../parity/row-test-observer.cjs');
const admitted = 'vscode/test/features/contributions/keybindings.test.cjs';
test('a real feature test file is observed under its repository-relative path', () => {
  // node:test refuses a nested run() in a test process, so observe from a plain child process.
  // The script arrives on stdin: run() would forward an -e argument to the observed test.
  const env = {...process.env};
  delete env.NODE_TEST_CONTEXT;
  const script = 'require(process.argv[2]).observeTests([process.argv[3]]).then(value => process.stdout.write(JSON.stringify(value)), error => {console.error(error); process.exitCode = 1;})';
  const observer = path.resolve(__dirname, '../../parity/row-test-observer.cjs');
  const {assertions} = JSON.parse(execFileSync(process.execPath, ['-', observer, admitted], {env, input: script, encoding: 'utf8', timeout: 60000}));
  assert.ok(assertions.length > 0);
  assert.ok(assertions.every(item => item.file === admitted && item.status === 'pass'), JSON.stringify(assertions));
});
const refused = {
  traversal: ['vscode/test/features/../mock.test.cjs', 'vscode/test/features/../../test/controller.test.cjs', 'vscode/test/features/contributions/../keybindings.test.cjs'],
  'absolute path': [path.resolve(__dirname, '../features/contributions/keybindings.test.cjs')],
  'wrong directory': ['vscode/test/other/contributions/keybindings.test.cjs', 'vscode/src/features/contributions/keybindings.test.cjs', 'vscode/test/features/keybindings.test.cjs', 'vscode/test/parity-rows/contributions/keybindings.test.cjs'],
  'deeper nesting': ['vscode/test/features/contributions/nested/keybindings.test.cjs'],
  'non-test file': ['vscode/test/features/gutter/client-host.cjs', 'vscode/test/features/hover/fixtures.json'],
  'unrestricted characters': ['vscode/test/features/contri.butions/keybindings.test.cjs', 'vscode/test/features/contributions/key bindings.test.cjs', 'vscode/test/features/contributions/keybindings.test.cjs\n'],
};
for (const [kind, files] of Object.entries(refused)) {
  test('feature test admission refuses ' + kind, async () => {
    for (const file of files) await assert.rejects(observeTests([admitted, file]), /Invalid row test file/, file);
  });
}
test('feature test admission refuses a missing file', async () => {
  await assert.rejects(observeTests([admitted, 'vscode/test/features/contributions/absent-control.test.cjs']), /ENOENT/);
});
