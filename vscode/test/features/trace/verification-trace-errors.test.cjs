'use strict';
// Verification trace failure channel: request and copy failures reach showErrorMessage
// (pinned verificationTraceView.ts:88 and :112), while the absent-producer notice stays informational.
// Injected producers only: this does not establish a native positioned trace producer.
const test = require('node:test'), assert = require('node:assert/strict');
const {mock} = require('../../mock.cjs');
const {install, unavailable} = require('../../../src/trace-presentation.cjs');
const flush = async () => {for (let i = 0; i < 4; i++) await Promise.resolve();};

function fixture(request, {clipboard} = {}) {
  const e = mock(), errors = [], infos = [], decorations = [], writes = [];
  e.vscode.window.activeTextEditor = {document: e.doc, setDecorations(type, rows) {type.rows = rows;}};
  e.vscode.window.showErrorMessage = message => {errors.push(message);};
  e.vscode.window.showInformationMessage = message => {infos.push(message);};
  e.vscode.window.createTextEditorDecorationType = options => {const type = {options, disposed: false, dispose() {this.disposed = true;}}; decorations.push(type); return type;};
  e.vscode.env = {clipboard: clipboard || {async writeText(text) {writes.push(text);}}};
  const execute = e.vscode.commands.executeCommand;
  e.vscode.commands.executeCommand = (id, ...args) => id === 'setContext' ? undefined : execute(id, ...args);
  const api = install(e.vscode, e.context, {request, clock: {set: () => 0, clear() {}}});
  return Object.assign(e, {api, errors, infos, decorations, writes, command: async name => {await e.commands.get('solidityLean.' + name)(); await flush();}});
}
const trace = binding => ({binding, items: [{position: {line: 0, character: 1}, assumption: 'assume 1 == x;'}]});

test('show request failure is reported through showErrorMessage and publishes nothing', async () => {
  const e = fixture(async () => {throw Error('backend down');});
  try {
    await e.command('showVerificationTrace');
    assert.deepEqual(e.errors, ['Verification trace request failed: backend down']);
    assert.deepEqual(e.infos, []);
    assert.equal(e.decorations.length, 0);
  } finally {e.api.dispose();}
});

test('copy request failure is reported through showErrorMessage and writes nothing', async () => {
  const e = fixture(async () => {throw Error('backend down');});
  try {
    await e.command('copyVerificationTrace');
    assert.deepEqual(e.errors, ['Copying verification trace failed: backend down']);
    assert.deepEqual(e.writes, []);
    assert.deepEqual(e.infos, []);
  } finally {e.api.dispose();}
});

test('clipboard failure during copy is an error and keeps a shown trace', async () => {
  const e = fixture(async binding => trace(binding), {clipboard: {async writeText() {throw Error('clipboard denied');}}});
  try {
    await e.command('showVerificationTrace');
    assert.equal(e.decorations.length, 1);
    await e.command('copyVerificationTrace');
    assert.deepEqual(e.errors, ['Copying verification trace failed: clipboard denied']);
    assert.equal(e.decorations[0].disposed, false);
  } finally {e.api.dispose();}
});

test('an invalid producer response is an error, not a silent trace', async () => {
  const e = fixture(async () => ({binding: {}, items: []}));
  try {
    await e.command('showVerificationTrace');
    assert.equal(e.errors.length, 1);
    assert.match(e.errors[0], /^Verification trace request failed: Trace source\/session binding/);
    assert.equal(e.decorations.length, 0);
  } finally {e.api.dispose();}
});

test('absent producer stays an informational notice, never an error', async () => {
  const e = fixture(null);
  try {
    await e.command('showVerificationTrace');
    await e.command('copyVerificationTrace');
    assert.deepEqual(e.infos, [unavailable, unavailable]);
    assert.deepEqual(e.errors, []);
  } finally {e.api.dispose();}
});
