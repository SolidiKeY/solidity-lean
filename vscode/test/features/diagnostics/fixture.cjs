/* Shared harness for diagnostics feature tests: an injected SolidityService (no
 * compiler, no kernel) and a minimal VS Code host that records decorations. */
'use strict';
const fs = require('node:fs'), os = require('node:os'), path = require('node:path');
const {pathToFileURL} = require('node:url'), {createHash} = require('node:crypto');
const {SolidityService} = require('../../../src/lsp-server.cjs');
const language = require('../../../src/language-services.cjs');
const hash = s => createHash('sha256').update(s).digest('hex');
const range = (a, b, c, d) => ({start: {line: a, character: b}, end: {line: c, character: d}});
const text = 'contract C { function f() public pure returns(uint) { return 1; } }';
function compiled(source, diagnostics = []) {
  const start = source.indexOf('function'), name = source.indexOf('f()');
  return {fixture: {header: {sourceSha256: hash(source)}}, rawAst: {nodeType: 'SourceUnit', id: 0, src: `0:${Buffer.byteLength(source)}:0`, nodes: [{nodeType: 'FunctionDefinition', id: 1, name: 'f', src: `${start}:${Math.max(0, source.length - start - 2)}:0`, nameLocation: `${name}:1:0`, typeDescriptions: {typeString: 'function () returns (uint256)'}}]}, diagnostics};
}
// status: function name -> verifier status for the next verify call.
function server(t, {source = text, statuses = {f: 'proved'}, analyze, features = []} = {}) {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'diagnostics-feature-')), events = [];
  const state = {statuses, compilerDiagnostics: []};
  const service = new SolidityService({notify: (method, params) => events.push({method, params: structuredClone(params)})}, root, {automaticVerification: 'never'}, {
    fingerprint: () => 'fixed-generation',
    analyze: analyze || (async doc => compiled(doc.text, state.compilerDiagnostics)),
    verify: async task => ({results: Object.entries(state.statuses).map(([name, status]) => {
      const at = task.text.indexOf(name + '()');
      return {source: task.source, sourceHash: hash(task.text), contract: 'C', function: name, signature: name + '()', status, range: language.byteRange(task.text, `${Buffer.byteLength(task.text.slice(0, Math.max(0, at)))}:${name.length + 2}:0`)};
    }), errors: []})
  });
  const owned = [];
  for (const feature of features) {
    const notify = (method, params) => events.push({method, params: structuredClone(params)});
    owned.push(feature.register({service, notify}));
  }
  const uri = pathToFileURL(path.join(root, 'C.sol')).href;
  const open = (version = 1, body = source) => {const doc = service.open({uri, version, text: body}); clearTimeout(doc.timer); return doc;};
  const change = (version, contentChanges) => {service.change({textDocument: {uri, version}, contentChanges}); clearTimeout(service.docs.get(uri).timer);};
  t.after(async () => {for (const item of owned) await item?.dispose?.(); await service.dispose(); fs.rmSync(root, {recursive: true, force: true});});
  const published = (method = 'textDocument/publishDiagnostics') => events.filter(e => e.method === method).map(e => e.params);
  const flush = () => new Promise(resolve => setImmediate(resolve));
  return {root, events, service, uri, open, change, published, flush, state};
}
// A VS Code host with documents, visible editors and recorded setDecorations calls.
function host() {
  const listeners = {}, on = name => handler => {(listeners[name] ||= new Set()).add(handler); return {dispose() {listeners[name].delete(handler);}};};
  const fire = (name, value) => {for (const handler of [...(listeners[name] || [])]) handler(value);};
  const documents = [], editors = [], decorations = [], diagnostics = new Map(), notifications = new Map(), types = [];
  const Uri = value => ({toString: () => value, fsPath: value});
  const config = {markGhostStatements: undefined};
  const vscode = {
    Range: class {constructor(a, b, c, d) {this.start = {line: a, character: b}; this.end = {line: c, character: d};}},
    ThemeColor: class {constructor(id) {this.id = id;}},
    DecorationRangeBehavior: {ClosedClosed: 1},
    workspace: {
      textDocuments: documents,
      getConfiguration: () => ({get: (name, fallback) => config[name] === undefined ? fallback : config[name]}),
      onDidCloseTextDocument: on('close'), onDidChangeTextDocument: on('change'), onDidChangeConfiguration: on('configuration')
    },
    window: {visibleTextEditors: editors, activeTextEditor: null, onDidChangeActiveTextEditor: on('active'), onDidChangeVisibleTextEditors: on('visible')},
    languages: {getDiagnostics: () => [...diagnostics].map(([uri, rows]) => [Uri(uri), rows]), onDidChangeDiagnostics: on('diagnostics')}
  };
  const services = {
    vscode,
    createDecorationType(options) {const type = {options, disposed: false, dispose() {this.disposed = true;}}; types.push(type); return type;},
    onNotification(method, handler) {notifications.set(method, handler); return {dispose() {notifications.delete(method);}};}
  };
  const subscriptions = [], context = {subscriptions};
  function document(uri, body, version = 1) {
    const doc = {uri: Uri(uri), version, text: body, isClosed: false, getText() {return this.text;}};
    documents.push(doc); return doc;
  }
  // Opened beside the current editor without focus: visible, not active.
  function reveal(doc) {
    const editor = {document: doc, setDecorations(type, ranges) {decorations.push({uri: doc.uri.toString(), type, ranges: structuredClone(ranges)});}};
    editors.push(editor); fire('visible', [...editors]); return editor;
  }
  function show(doc) {
    const editor = {document: doc, setDecorations(type, ranges) {decorations.push({uri: doc.uri.toString(), type, ranges: structuredClone(ranges)});}};
    editors.push(editor); vscode.window.activeTextEditor = editor; fire('active', editor); return editor;
  }
  function edit(doc, body) {
    const before = doc.text; doc.text = body; doc.version++;
    fire('change', {document: doc, contentChanges: [{text: body, before}]});
  }
  function close(doc) {
    doc.isClosed = true; documents.splice(documents.indexOf(doc), 1);
    for (let i = editors.length - 1; i >= 0; i--) if (editors[i].document === doc) editors.splice(i, 1);
    fire('close', doc);
  }
  function setDiagnostics(uri, rows) {if (rows.length) diagnostics.set(uri, rows); else diagnostics.delete(uri); fire('diagnostics', {uris: [Uri(uri)]});}
  const last = (uri, type) => decorations.filter(d => d.uri === uri && (!type || d.type === type)).at(-1)?.ranges;
  const dispose = async () => {for (const item of subscriptions.reverse()) await item?.dispose?.();};
  return {vscode, services, context, documents, editors, decorations, types, notifications, config, Uri, fire, document, reveal, show, edit, close, setDiagnostics, last, dispose};
}
module.exports = {hash, range, text, compiled, server, host};
