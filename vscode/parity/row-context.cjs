"use strict";
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const root = path.resolve(__dirname, '../..');
function source(file) {
  const resolved = path.resolve(root, file);
  assert.ok(resolved.startsWith(root + path.sep), 'source escapes checkout');
  const actual = fs.realpathSync(resolved);
  assert.ok(actual.startsWith(root + path.sep), 'source escapes checkout');
  return fs.readFileSync(actual, 'utf8');
}
function requireAssertion(observed, file, name) {
  const matches = observed.assertions.filter(item => item.file === file && item.name === name);
  if (matches.length !== 1) return {file, name, status: 'missing', reason: matches.length ? 'ambiguous assertion name' : 'assertion was not executed'};
  const item = matches[0];
  return {...item, status: item.status === 'todo' ? 'skip' : item.status};
}
function executable(name) {
  for (const dir of (process.env.PATH || '').split(path.delimiter)) {
    const file = path.resolve(dir, name);
    try {fs.accessSync(file, fs.constants.X_OK); if (fs.statSync(file).isFile()) return file;} catch {}
  }
  return null;
}
function nativePrerequisites() {
  const checks = ['code', 'dafny', 'dotnet'].map(name => {const file = executable(name); return {name, path: file, available: file !== null};});
  for (const [name, relative] of [['reference-extension', '.cache/dafny-extension/package.json'], ['reference-server', '.cache/dafny-server/Source/DafnyLanguageServer/DafnyLanguageServer.csproj']]) {
    const file = path.join(root, relative); checks.push({name, path: file, available: fs.existsSync(file)});
  }
  return {checks, pairedSession: false, independentJudgments: false, mode: 'offline'};
}
async function registrations() {
  const {fixture} = require('../test/controller-fixture.cjs');
  const result = {commands: [], providers: [], events: [], decorations: [], statusBars: [], outputChannels: [], scope: 'injected controller and optional feature registry'};
  const noop = () => ({dispose() {}});
  const e = fixture(undefined, e => {
    e.vscode.EventEmitter = class {constructor() {this.event = () => noop();} fire() {} dispose() {}};
    e.vscode.ThemeColor = class {constructor(id) {this.id = id;}};
    e.vscode.workspace.registerTextDocumentContentProvider = noop;
    e.vscode.window.createTreeView = noop;
    e.vscode.languages.onDidChangeDiagnostics = noop;
    e.service.onNotification = noop;
    const serial = value => JSON.parse(JSON.stringify(value, (key, item) => typeof item === 'function' ? '<function>' : item));
    for (const [area, object] of Object.entries({languages: e.vscode.languages, workspace: e.vscode.workspace, window: e.vscode.window})) {
      for (const name of Object.keys(object)) {
        if (typeof object[name] !== 'function') continue;
        const original = object[name];
        if (/^register/.test(name)) object[name] = function(...args) {result.providers.push({api: area + '.' + name, args: serial(args)}); return original.apply(this, args);};
        if (/^onDid/.test(name)) object[name] = function(...args) {result.events.push(area + '.' + name); return original.apply(this, args);};
      }
    }
    const decoration = e.vscode.window.createTextEditorDecorationType;
    e.vscode.window.createTextEditorDecorationType = options => {result.decorations.push(serial(options)); return options.gutterIconPath ? decoration(options) : {kind: 'after', dispose() {}};};
    const bar = e.vscode.window.createStatusBarItem;
    e.vscode.window.createStatusBarItem = (...args) => {result.statusBars.push(serial(args)); return bar(...args);};
    const output = e.vscode.window.createOutputChannel;
    e.vscode.window.createOutputChannel = (...args) => {result.outputChannels.push(args[0]); return output(...args);};
  });
  let features;
  try {
    features = require('../src/features/index.cjs').create(e.context, {vscode: e.vscode, client: e.service, service: e.service, output: e.api.output});
    await features.start({serverInfo: {name: 'injected row control', version: require('../package.json').version}});
    assert.ok(!e.logs.some(line => /Feature .* failed:|Feature registry failed:/.test(line)), 'feature registration failed: ' + e.logs.join('\n'));
    result.commands = [...e.commands.keys()].sort();
    return result;
  } finally {await features?.dispose(); await e.api.dispose();}
}
async function initialize(signal) {
  const {LanguageClient} = require('../src/lsp-client.cjs');
  const client = new LanguageClient({backendPath: root, nodePath: process.execPath, automaticVerification: 'never', workers: 1});
  const abort = () => {client.dispose().catch(() => {});};
  signal?.addEventListener('abort', abort, {once: true});
  if (signal?.aborted) abort();
  try {
    const result = await client.ready;
    return {capabilities: structuredClone(result.capabilities), serverInfo: result.serverInfo, mode: 'native-local-stdio-initialize-only', proof: 'not-run'};
  } finally {signal?.removeEventListener('abort', abort); await client.dispose();}
}
async function createContext(observed, {signal} = {}) {
  const walk = dir => fs.readdirSync(path.join(root, dir), {withFileTypes: true}).flatMap(item => item.isDirectory() ? walk(dir + '/' + item.name) : item.name.endsWith('.cjs') ? [dir + '/' + item.name] : []);
  const sourceFiles = walk('vscode/src').sort();
  const snapshot = new Map(sourceFiles.map(file => [file, source(file)]));
  snapshot.set('vscode/package.json', source('vscode/package.json'));
  const readSnapshot = file => {if (!snapshot.has(file)) snapshot.set(file, source(file)); return snapshot.get(file);};
  const runtime = await initialize(signal);
  const registry = await registrations();
  const missingAssertions = [];
  return {root, sourceFiles, manifest: JSON.parse(readSnapshot('vscode/package.json')), source: readSnapshot, observed, missingAssertions,
    requireAssertion: (file, name) => {const result = requireAssertion(observed, file, name); if (result.status === 'missing') missingAssertions.push(result); return result;},
    nativePrerequisites: nativePrerequisites(), capabilities: runtime.capabilities, runtime, registrations: registry, constituents: new Map()};
}
module.exports = {source, requireAssertion, nativePrerequisites, registrations, initialize, createContext};
