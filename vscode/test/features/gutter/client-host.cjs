// Shared injected VS Code boundary for the gutter feature tests; not rendered evidence.
'use strict';
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
function host(t, {storage = true} = {}) {
  const listeners = new Map(), events = new Map(), commands = new Map(), created = [], output = [], requests = [];
  const on = name => fn => {if (!events.has(name)) events.set(name, new Set()); events.get(name).add(fn); return {dispose() {events.get(name).delete(fn);}};};
  const fire = (name, value) => {for (const fn of [...events.get(name) || []]) fn(value);};
  const document = (file, lines = 6) => ({uri: {toString: () => 'file://' + file, fsPath: file}, version: 1, isClosed: false, lineCount: lines, text: 'contract C {}', getText() {return this.text;}});
  const editor = doc => ({document: doc, shown: new Map(), selection: {active: {line: 0, character: 0}}, setDecorations(type, ranges) {this.shown.set(type, ranges.map(range => range.line));},
    icons() {return Object.fromEntries([...this.shown].filter(([, lines]) => lines.length).map(([type, lines]) => [type.name, lines]));}});
  const config = {displayGutterStatus: true};
  const vscode = {
    Uri: {file: fsPath => ({fsPath})},
    Range: class {constructor(line) {this.line = line;}},
    window: {visibleTextEditors: [], activeTextEditor: undefined, showErrorMessage: message => output.push('error: ' + message),
      createTextEditorDecorationType(options) {const type = {options, name: path.basename(options.gutterIconPath.fsPath, '.svg'), disposed: false, dispose() {this.disposed = true;}}; created.push(type); return type;},
      onDidChangeActiveTextEditor: on('active'), onDidChangeVisibleTextEditors: on('visible')},
    workspace: {isTrusted: true, textDocuments: [], getConfiguration: () => ({get: (key, fallback) => config[key] ?? fallback}),
      onDidCloseTextDocument: on('close'), onDidChangeTextDocument: on('change'), onDidChangeConfiguration: on('config')},
    commands: {registerCommand(name, handler) {commands.set(name, handler); return {dispose() {commands.delete(name);}};}}
  };
  const service = {
    onNotification(method, handler) {if (!listeners.has(method)) listeners.set(method, new Set()); listeners.get(method).add(handler); return {dispose() {listeners.get(method).delete(handler);}};},
    emit(method, params) {for (const handler of [...listeners.get(method) || []]) handler(params);},
    reply: true,
    async request(method, doc, params) {requests.push({method, uri: doc.uri.toString(), version: doc.version, params}); if (service.reply instanceof Error) throw service.reply; return service.reply;}
  };
  const context = {subscriptions: []};
  if (storage) {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'gutter-icons-'));
    t.after(() => fs.rmSync(dir, {recursive: true, force: true}));
    context.globalStorageUri = {fsPath: dir};
  }
  const services = {vscode, service, output: {appendLine: line => output.push(line)}, onNotification: (method, handler) => service.onNotification(method, handler),
    registerCommand: (name, handler) => vscode.commands.registerCommand(name, handler)};
  const show = (...docs) => {vscode.workspace.textDocuments = docs; vscode.window.visibleTextEditors = docs.map(editor); vscode.window.activeTextEditor = vscode.window.visibleTextEditors[0]; return vscode.window.visibleTextEditors;};
  return {vscode, service, services, context, listeners, events, commands, created, output, requests, config, fire, document, editor, show};
}
module.exports = {host};
