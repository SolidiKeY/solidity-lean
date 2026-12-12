'use strict';
// Compile commands (Dafny compileCommands.ts): Build, Build with custom
// arguments, Run and Test are registered by source-commands.install and act on
// the active saved Solidity document. The compiler and typed-model runner are
// injected scripts under a temporary backend root (no solc, no proof work).
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {createHash} = require('node:crypto');
const commands = require('../../../src/source-commands.cjs');
const {mock} = require('../../mock.cjs');

const digest = text => createHash('sha256').update(text).digest('hex');
const operations = ['build', 'buildCustomArgs', 'run', 'test'];

function backend(t) {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'compile-commands-')), source = path.join(root, 'C.sol');
  t.after(() => fs.rmSync(root, {recursive: true, force: true}));
  fs.mkdirSync(path.join(root, 'scripts'));
  fs.writeFileSync(source, 'contract C { function f() external pure returns (uint) { return 42; } }');
  // Injected compiler: writes a source-bound AST artifact and records its arguments.
  fs.writeFileSync(path.join(root, 'scripts/solc-ast.mjs'), `import fs from 'node:fs';import {createHash} from 'node:crypto';
const args=process.argv.slice(2),source=args[args.indexOf('--source')+1],out=args[args.indexOf('--out')+1];
const text=fs.readFileSync(source,'utf8');fs.writeFileSync(out,JSON.stringify({header:{sourceSha256:createHash('sha256').update(text).digest('hex')},ast:{nodeType:'SourceUnit',nodes:[]},args}));`);
  // Injected typed-model runner.
  fs.writeFileSync(path.join(root, 'scripts/solidity-lean.mjs'), `const args=process.argv.slice(2),source=args.at(-1),contract=args[args.indexOf('--contract')+1],f=args[args.indexOf('--function')+1];
console.log(JSON.stringify({schemaVersion:1,command:'run',errors:[],results:[{source,contract,function:f,status:'ok',text:'ok\\nreturns 42'}]}));`);
  const tests = path.join(root, 'cases.json');
  fs.writeFileSync(tests, JSON.stringify({schemaVersion: 1, cases: [{target: 'C::f', args: [], expect: {status: 'ok', text: 'ok\nreturns 42'}}]}));
  return {root, source, tests, config: {backendPath: root, nodePath: process.execPath, projectRoot: root, timeoutMs: 10000, includePaths: [], remappings: []}};
}
function editor(e, answers) {
  const env = mock(), logs = [];
  env.doc.uri.fsPath = e.source; env.doc.text = fs.readFileSync(e.source, 'utf8');
  env.vscode.window.activeTextEditor = {document: env.doc};
  env.vscode.window.showInputBox = async options => {const answer = answers.shift(); env.prompts = [...(env.prompts || []), options.prompt]; return answer;};
  env.vscode.window.showOpenDialog = async () => [{fsPath: e.tests}];
  const api = commands.install(env.vscode, env.context, {settings: () => e.config, output: {show() {}, appendLine: text => logs.push(text)}});
  const receipts = () => logs.flatMap(line => {try {const value = JSON.parse(line); return value.kind === 'source-command' ? [value] : [];} catch {return [];}});
  return {env, api, receipts};
}

test('Build, Build with custom arguments, Run and Test are registered and each runs on the active saved document', async t => {
  const e = backend(t), u = editor(e, ['{"includePaths":["lib"],"remappings":["x/=lib/"]}', 'C::f', '[]']);
  t.after(() => u.api.dispose());
  for (const operation of operations) assert.equal(typeof u.env.commands.get('solidityLean.' + operation), 'function', operation);
  const text = u.env.doc.text;
  const build = await u.env.commands.get('solidityLean.build')();
  assert.equal(build.operation, 'build'); assert.equal(build.verification, 'not-run'); assert.equal(build.sourceHash, digest(text));
  assert.equal(path.dirname(path.dirname(build.artifact)), path.join(e.root, 'bin'));
  assert.equal(JSON.parse(fs.readFileSync(build.artifact, 'utf8')).header.sourceSha256, digest(text));
  const custom = await u.env.commands.get('solidityLean.buildCustomArgs')();
  assert.equal(custom.operation, 'buildCustomArgs');
  const args = JSON.parse(fs.readFileSync(custom.artifact, 'utf8')).args;
  assert.deepEqual([args[args.indexOf('--include-path') + 1], args[args.indexOf('--remapping') + 1]], [path.join(e.root, 'lib'), 'x/=lib/']);
  const run = await u.env.commands.get('solidityLean.run')();
  assert.deepEqual(u.env.notices, []);
  assert.equal(run.operation, 'run'); assert.equal(run.verification, 'not-run'); assert.notEqual(run.passed, false);
  const tested = await u.env.commands.get('solidityLean.test')();
  assert.equal(tested.operation, 'test'); assert.equal(tested.passed, true); assert.equal(tested.verification, 'not-run');
  assert.deepEqual(u.receipts().filter(r => r.phase === 'completed').map(r => r.operation), operations);
  assert.deepEqual(u.env.notices, []);
});

test('custom Build with no arguments shows the NoArgumentsGiven error before admission; a cancelled prompt stays silent', async t => {
  const e = backend(t);
  for (const answer of ['', '   \n']) {
    const u = editor(e, [answer]);
    try {
      assert.equal(await u.env.commands.get('solidityLean.buildCustomArgs')(), undefined);
      assert.deepEqual(u.env.notices, [commands.noArgumentsGiven]);
      const failed = u.receipts().filter(r => r.phase === 'failed');
      assert.equal(failed.length, 1);
      assert.equal(failed[0].admitted, false); assert.equal(failed[0].code, 'NO_ARGUMENTS_GIVEN'); assert.equal(failed[0].operation, 'buildCustomArgs');
      assert.equal(failed[0].sourceHash, digest(u.env.doc.text)); assert.equal(failed[0].verification, 'not-run');
      assert.equal(u.receipts().some(r => r.phase === 'started'), false);
      assert.equal(fs.existsSync(path.join(e.root, 'bin')), false, 'no compiler artifact directory before admission');
    } finally {await u.api.dispose();}
  }
  const cancelled = editor(e, [undefined]);
  try {
    assert.equal(await cancelled.env.commands.get('solidityLean.buildCustomArgs')(), undefined);
    assert.deepEqual(cancelled.env.notices, []);
    assert.deepEqual(cancelled.receipts(), []);
  } finally {await cancelled.api.dispose();}
});

test('compile commands do nothing for an untrusted workspace or a non-Solidity editor', async t => {
  const e = backend(t);
  for (const setup of [env => {env.vscode.workspace.isTrusted = false;}, env => {env.doc.languageId = 'plaintext';}]) {
    const u = editor(e, ['{}', 'C::f', '[]']);
    setup(u.env);
    try {
      for (const operation of operations) assert.equal(await u.env.commands.get('solidityLean.' + operation)(), undefined, operation);
      assert.deepEqual(u.receipts(), []); assert.deepEqual(u.env.notices, []); assert.equal(u.env.prompts, undefined);
    } finally {await u.api.dispose();}
  }
});

test('a dirty CRLF buffer with UTF-16 surrogate pairs and NatSpec is saved before Build and custom Build bind the saved bytes', async t => {
  const e = backend(t), text = 'contract C {\r\n  /// @notice returns \u{1D518} and ü\r\n  /// @dev CRLF NatSpec\r\n  function f() external pure returns (uint) { return 42; }\r\n}\r\n';
  const u = editor(e, ['{"includePaths":[],"remappings":[]}']);
  t.after(() => u.api.dispose());
  let saves = 0;
  u.env.doc.text = text; u.env.doc.isDirty = true;
  u.env.doc.save = async function () {saves++; fs.writeFileSync(e.source, this.text, 'utf8'); this.isDirty = false; return true;};
  assert.notEqual(fs.readFileSync(e.source, 'utf8'), text);
  for (const operation of ['build', 'buildCustomArgs']) {
    const report = await u.env.commands.get('solidityLean.' + operation)();
    assert.equal(report.operation, operation);
    assert.equal(report.sourceHash, digest(text), 'artifact binds the saved CRLF/UTF-8 bytes');
    assert.equal(JSON.parse(fs.readFileSync(report.artifact, 'utf8')).header.sourceSha256, digest(text));
  }
  assert.equal(saves, 2);
  assert.equal(fs.readFileSync(e.source, 'utf8'), text);
  assert.deepEqual(u.env.notices, []);
});
