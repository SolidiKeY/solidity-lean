// Shared navigation fixture. The production SolidityService runs unchanged; only the
// compiler process is replaced by compiler-asts.json, the pinned compiler's own output
// recorded for exactly these sources. navigation-compiler.cjs re-runs every suite
// against the real pinned compiler and refuses any recording that differs.
// No verification, kernel or rendered-editor claim is made here.
'use strict';
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {createHash} = require('node:crypto');
const {pathToFileURL} = require('node:url');
const {SolidityService} = require('../../../src/lsp-server.cjs');
const projects = require('../../../src/project.cjs');

const RECORDED = path.join(__dirname, 'compiler-asts.json');
const hash = text => createHash('sha256').update(text).digest('hex');
const range = (a, b, c, d) => ({start: {line: a, character: b}, end: {line: c, character: d}});
const store = JSON.parse(fs.readFileSync(RECORDED, 'utf8'));
const used = new Set();

// Scalar compiler facts the language services read. Structure is always kept.
const scalars = new Set(['nodeType', 'id', 'src', 'name', 'nameLocation', 'memberLocation', 'nameLocations', 'referencedDeclaration',
  'baseFunctions', 'baseModifiers', 'linearizedBaseContracts', 'kind', 'visibility', 'memberName', 'typeString', 'text',
  'stateVariable', 'storageLocation', 'contractKind', 'virtual', 'abstract', 'scope', 'length']);
function trim(value, key) {
  if (Array.isArray(value)) return value.every(item => item === null || typeof item !== 'object') ? (scalars.has(key) ? value : undefined) : value.map(item => trim(item));
  if (value && typeof value === 'object') {
    const result = {};
    for (const [name, item] of Object.entries(value)) { const kept = trim(item, name); if (kept !== undefined) result[name] = kept; }
    return result;
  }
  return key === undefined || scalars.has(key) ? value : undefined;
}
const projectKey = project => hash(JSON.stringify([project.mainSource, Object.entries(project.files).map(([name, file]) => [name, file.hash]).sort(), project.remappings]));

// globalThis.navigationCompiler is installed only by navigation-compiler.cjs.
function compile(project, text) {
  const key = projectKey(project), real = globalThis.navigationCompiler;
  let entry = store[key];
  if (real) {
    const actual = real.compile(project, text, trim);
    if (real.record) store[key] = actual;
    else if (JSON.stringify(entry) !== JSON.stringify(actual)) throw new Error('Recorded compiler output differs from the pinned compiler for ' + project.mainSource + ' (' + key + ')');
    entry = actual;
  }
  if (!entry) throw new Error('No recorded compiler output for ' + project.mainSource + ' (' + key + '); record it with navigation-compiler.cjs --record');
  used.add(key);
  if (entry.error) throw Object.assign(new Error(entry.error), {diagnostics: entry.diagnostics});
  return {sourceHash: hash(text), rawAst: structuredClone(entry.asts[project.mainSource]), rawAsts: structuredClone(entry.asts), project, diagnostics: entry.diagnostics || []};
}

// files: {relativeName: text}. Every file is written to a private directory first.
function workspace(files, {settings = {}, projectRoot = true} = {}) {
  const root = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), 'navigation-'))), events = [], state = {compilations: 0, generation: 'fixed'};
  for (const [name, text] of Object.entries(files)) { fs.mkdirSync(path.dirname(path.join(root, name)), {recursive: true}); fs.writeFileSync(path.join(root, name), text); }
  const peer = {notify: (method, params) => events.push({method, params: structuredClone(params)})};
  let service;
  service = new SolidityService(peer, root, {automaticVerification: 'never', ...(projectRoot ? {projectRoot: root} : {}), ...settings},
    {fingerprint: () => state.generation, analyze: async doc => {
      // As in production: the project snapshot is known before the compiler answers, so its errors can be located.
      state.compilations++; const project = projects.snapshot(doc.path, doc.text, service.settings, service.projectDocuments()); doc.projectSnapshot = project;
      return compile(project, doc.text);
    }});
  // Unopened workspace files and rename validation compile through the analysis pool.
  const constructed = service.analysisPool;
  const pool = {workers: [], queue: [], run: async (task, options) => { if (options?.signal?.aborted) throw Object.assign(new Error('Request cancelled'), {code: -32800}); state.compilations++; return compile(task.project, task.text); }, dispose: async () => {}};
  Object.defineProperty(service, 'analysisPool', {get: () => pool, set() {}, configurable: true});
  const file = name => path.join(root, name), uri = name => pathToFileURL(file(name)).href;
  const api = {
    root, events, state, service, file, uri, range,
    doc: name => service.docs.get(uri(name)),
    open(name, text = fs.readFileSync(file(name), 'utf8'), version = 1) { const doc = service.open({uri: uri(name), version, text}); clearTimeout(doc.timer); return doc; },
    change(name, contentChanges) { const doc = api.doc(name); service.change({textDocument: {uri: doc.uri, version: doc.version + 1}, contentChanges}); clearTimeout(doc.timer); return doc; },
    replace(name, text) { return api.change(name, [{text}]); },
    close(name) { service.close(uri(name)); },
    request(method, name, params = {}, signal) { const doc = api.doc(name); return service.language('textDocument/' + method, {textDocument: {uri: uri(name), version: doc?.version}, ...params}, signal); },
    // Position of the nth (0-based) occurrence of needle in the open or saved text, plus a UTF-16 offset.
    at(name, needle, nth = 0, delta = 0) {
      const text = api.doc(name)?.text ?? fs.readFileSync(file(name), 'utf8');
      let index = -1; for (let i = 0; i <= nth; i++) { index = text.indexOf(needle, index + 1); if (index < 0) throw new Error('No occurrence ' + nth + ' of ' + needle + ' in ' + name); }
      const lines = text.slice(0, index + delta).split(/\r\n|\r|\n/); return {line: lines.length - 1, character: lines.at(-1).length};
    },
    // Range of the last `word` inside the nth occurrence of needle.
    span(name, needle, nth = 0, word = needle) {
      const start = api.at(name, needle, nth, needle.lastIndexOf(word));
      return {start, end: {line: start.line, character: start.character + word.length}};
    },
    async dispose() { for (const doc of service.docs.values()) clearTimeout(doc.timer); await constructed.dispose().catch(() => {}); await service.dispose().catch(() => {}); fs.rmSync(root, {recursive: true, force: true}); }
  };
  return api;
}
// Text of a range in a source, for assertions that name what a range covers.
function slice(text, r) {
  const starts = [0]; for (const m of text.matchAll(/\r\n|\r|\n/g)) starts.push(m.index + m[0].length);
  return text.slice(starts[r.start.line] + r.start.character, starts[r.end.line] + r.end.character);
}
module.exports = {workspace, compile, trim, range, slice, hash, store, used, RECORDED, projectKey};
