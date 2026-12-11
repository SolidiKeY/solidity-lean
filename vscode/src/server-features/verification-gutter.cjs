'use strict';
// Dafny verification wire protocol, produced from the server's own document
// state: symbol status, per-line gutter status, compilation status, the
// verification started/completed bracket, the server version and the
// verify/cancel symbol requests. Presentation of reported outcomes only: no
// proof is inferred, and a document job never claims per-function progress.
// Document notifications add sourceHash to the Dafny payload so a client can
// reject a packet that was in transit across a close and reopen.
const model = require('../model.cjs');
const language = require('../language-services.cjs');
const {createHash} = require('node:crypto');
const {failure, cancellable} = require('../rpc.cjs');

const methods = Object.freeze({
  symbolStatus: 'dafny/textDocument/symbolStatus',
  gutter: 'dafny/verification/status/gutter',
  started: 'dafny/verification/started',
  completed: 'dafny/verification/completed',
  compilation: 'dafny/compilation/status',
  version: 'dafnyLanguageServerVersionReceived',
  verifySymbol: 'dafny/textDocument/verifySymbol',
  cancelVerifySymbol: 'dafny/textDocument/cancelVerifySymbol'
});
const PublishedVerificationStatus = Object.freeze({Stale: 0, Queued: 1, Running: 2, Error: 4, Correct: 5});
// Obsolete is +1 and Verifying is +2 on each base status, as in Dafny.
const LineVerificationStatus = Object.freeze({
  Nothing: 0, Scheduled: 1,
  Verified: 200, VerifiedObsolete: 201, VerifiedVerifying: 202,
  ErrorContext: 300, ErrorContextObsolete: 301, ErrorContextVerifying: 302,
  AssertionFailed: 400, AssertionFailedObsolete: 401, AssertionFailedVerifying: 402,
  ResolutionError: 500
});
const CompilationStatus = Object.freeze({ResolutionStarted: 'ResolutionStarted', ParsingFailed: 'ParsingFailed', ResolutionFailed: 'ResolutionFailed', ResolutionSucceeded: 'ResolutionSucceeded'});
const cancelCodes = [-32800, -32801];

// Mirrors Solidity.Frontend.Testing.functionSelectorKey: uint256/int256 aliases.
const selectorKey = selector => String(selector).replace(/[A-Za-z0-9_$]+/g, word => word === 'uint256' ? 'uint' : word === 'int256' ? 'int' : word);

/** Named verifiables of the current compiler index, joined with retained report rows by declaration id. */
function symbols(doc) {
  const index = doc?.index;
  if (!index || !Array.isArray(index.nodes)) return null;
  const rows = Array.isArray(doc.report?.results) ? doc.report.results : [];
  const counts = new Map(), out = [];
  for (const node of index.nodes) {
    if (node?.nodeType !== 'FunctionDefinition') continue;
    let parent = index.parents.get(node);
    while (parent && parent.nodeType !== 'ContractDefinition') parent = index.parents.get(parent);
    const nameRange = index.nameRange(node);
    if (!parent?.name || !model.validRange(nameRange)) continue;
    const whole = typeof index.nodeRange === 'function' ? index.nodeRange(node) : null, range = model.validRange(whole) ? whole : nameRange;
    const name = node.name || node.kind || 'constructor', label = parent.name + '.' + name, ordinal = counts.get(label) || 0;
    counts.set(label, ordinal + 1);
    const row = rows.find(r => r && r.contract === parent.name && (Number.isSafeInteger(r.sourceId) && r.sourceId >= 0 ? r.sourceId === node.id : (r.function === name || String(r.signature || '').startsWith(name + '(')) && model.validRange(r.range) && r.range.start.line === range.start.line && r.range.start.character === range.start.character)) || null;
    out.push({id: node.id, key: label + '#' + ordinal, contract: parent.name, name, nameRange, range, row});
  }
  return out;
}
/** Reported outcome of a retained row: 'correct', 'error', or null when nothing was decided.
 * Only a reported failure is an error; unknown, unsupported, skipped, not-run rows and a
 * proof with an incomplete entry audit stay undecided. */
function outcome(row) {
  if (!row) return null;
  if (row.status === 'proved') return model.resultKind(row) === 'passed' ? 'correct' : null;
  return ['refuted', 'error'].includes(row.status) ? 'error' : null;
}
/** The selection of the document's verification job, read from its cache key. */
function jobSelection(doc) {
  try {
    const key = JSON.parse(doc.verifyKey);
    if (!Array.isArray(key) || key.length < 7) return null;
    return {listing: key[4] === true, contract: key[5] || undefined, function: key[6] || undefined};
  } catch {return null;}
}
function selected(symbol, selection) {
  if (!selection || selection.listing) return false;
  if (selection.contract && selection.contract !== symbol.contract) return false;
  if (!selection.function) return true;
  const signature = symbol.row?.signature;
  return selection.function === symbol.name || (signature ? selectorKey(selection.function) === selectorKey(signature) : String(selection.function).startsWith(symbol.name + '('));
}
/** queued/running/idle per symbol. A job naming one function is the only one that reports Running. */
function phases(table, state, selection) {
  const active = ['queued', 'running'].includes(state) && selection && !selection.listing;
  return new Map(table.map(symbol => [symbol, !active || !selected(symbol, selection) ? 'idle' : state === 'running' && selection.function ? 'running' : 'queued']));
}
function symbolStatus(doc, table, phase) {
  const S = PublishedVerificationStatus;
  return {uri: doc.uri, version: doc.version, namedVerifiables: table.map(symbol => {
    const active = phase.get(symbol), result = outcome(symbol.row);
    return {nameRange: symbol.nameRange, status: active === 'running' ? S.Running : active === 'queued' ? S.Queued : result === 'correct' ? S.Correct : result === 'error' ? S.Error : S.Stale};
  })};
}
const lineCount = text => text.split(/\r\n|\r|\n/).length;
/** One status per document line. `previous` holds outcomes reported for earlier versions. */
function perLineStatus(doc, table, phase, previous = new Map()) {
  const L = LineVerificationStatus, lines = new Array(lineCount(doc.text)).fill(L.Nothing);
  for (const symbol of table) {
    const active = phase.get(symbol), now = outcome(symbol.row), base = now || previous.get(symbol.key) || null;
    const variant = active === 'running' ? 2 : active === 'queued' || !now ? 1 : 0;
    const first = Math.min(symbol.range.start.line, lines.length - 1), last = Math.min(symbol.range.end.line, lines.length - 1);
    for (let line = first; line <= last; line++) lines[line] = !base ? (active === 'idle' ? L.Nothing : L.Scheduled) : (base === 'correct' ? L.Verified : L.ErrorContext) + variant;
    // The backend reports one outcome per declaration, so the failure is marked at its name.
    if (base === 'error' && symbol.nameRange.start.line < lines.length) lines[symbol.nameRange.start.line] = L.AssertionFailed + variant;
  }
  return lines;
}
function resolutionLines(doc) {
  const L = LineVerificationStatus, lines = new Array(lineCount(doc.text)).fill(L.Nothing);
  for (const diagnostic of doc.publishedDiagnostics?.values || []) {
    if (diagnostic?.source !== 'solc' || diagnostic.severity !== 1 || !model.validRange(diagnostic.range)) continue;
    for (let line = diagnostic.range.start.line; line <= Math.min(diagnostic.range.end.line, lines.length - 1); line++) lines[line] = L.ResolutionError;
  }
  return lines;
}
function symbolAt(table, position) {
  if (!table) return null;
  const named = table.find(symbol => language.contains(symbol.nameRange, position));
  if (named) return named;
  const size = symbol => (symbol.range.end.line - symbol.range.start.line) * 1e6 + symbol.range.end.character - symbol.range.start.character;
  return table.filter(symbol => language.contains(symbol.range, position)).sort((a, b) => size(a) - size(b))[0] || null;
}
/** The backend selector for one symbol: its reported signature, else its source name. */
function selectionOf(symbol) {
  return {contract: symbol.contract, function: symbol.row?.signature || symbol.row?.function || symbol.name};
}
function validPosition(params) {
  const position = params?.position, valid = n => Number.isSafeInteger(n) && n >= 0;
  if (!params || typeof params.textDocument?.uri !== 'string' || !position || !valid(position.line) || !valid(position.character)) throw failure('Invalid symbol position', -32602);
  if (params.textDocument.version !== undefined && !Number.isSafeInteger(params.textDocument.version)) throw failure('Invalid document version', -32602);
}

function create(server) {
  const service = server.service, memory = new Map();
  let versionSent = false, disposed = false;
  const emit = (name, params) => {try {server.notify(name, params);} catch {}};
  const entry = doc => {
    let state = memory.get(doc.uri);
    if (!state || state.doc !== doc) {state = {doc, last: new Map(), job: null, sent: new Map()}; memory.set(doc.uri, state);}
    return state;
  };
  // Identical consecutive payloads are sent once.
  const once = (state, name, params) => {
    const text = JSON.stringify(params);
    if (state.sent.get(name) === text) return;
    state.sent.set(name, text); emit(name, params);
  };
  function observe(params) {
    for (const [uri, state] of memory) if (service.docs.get(uri) !== state.doc) memory.delete(uri);
    const doc = service.docs.get(params?.uri);
    if (!doc || doc.version !== params.version) return;
    if (!versionSent) {versionSent = true; emit(methods.version, require('../../package.json').version);}
    const state = entry(doc), table = symbols(doc), selection = jobSelection(doc), identity = {uri: doc.uri, version: doc.version, sourceHash: createHash('sha256').update(doc.text).digest('hex')};
    const compileFailed = params.state === 'error' && params.phase === 'compilation';
    if (params.state === 'compiling') once(state, methods.compilation, {...identity, status: CompilationStatus.ResolutionStarted, message: null});
    else if (compileFailed) {
      const parsing = (doc.publishedDiagnostics?.values || []).some(d => d?.source === 'solc' && d.severity === 1 && /^ParserError\b/.test(String(d.message)));
      once(state, methods.compilation, {...identity, status: parsing ? CompilationStatus.ParsingFailed : CompilationStatus.ResolutionFailed, message: typeof params.message === 'string' ? params.message : null});
    } else if (table) once(state, methods.compilation, {...identity, status: CompilationStatus.ResolutionSucceeded, message: null});
    const verifying = selection && !selection.listing;
    // A job replaced by another one never reports its own end; close its bracket first.
    if (state.job && state.job !== doc.verifyJob && ['queued', 'running', 'complete'].includes(params.state)) {state.job = null; emit(methods.completed, {...identity, verified: false});}
    if (params.state === 'running' && verifying && doc.verifyJob && state.job !== doc.verifyJob) {state.job = doc.verifyJob; emit(methods.started, identity);}
    if (table) {
      // Earlier outcomes follow a declaration by name; any change to the set or
      // order of declarations drops them instead of guessing which is which.
      const shape = table.map(symbol => symbol.key).join('\n');
      if (state.shape !== undefined && state.shape !== shape) state.last.clear();
      state.shape = shape;
      if (params.state === 'complete') {
        const live = new Set(table.map(symbol => symbol.key));
        for (const key of [...state.last.keys()]) if (!live.has(key)) state.last.delete(key);
        for (const symbol of table) {
          const result = outcome(symbol.row);
          if (result) state.last.set(symbol.key, result); else if (symbol.row) state.last.delete(symbol.key);
        }
      }
      const phase = phases(table, params.state, selection);
      once(state, methods.symbolStatus, {...symbolStatus(doc, table, phase), sourceHash: identity.sourceHash});
      once(state, methods.gutter, {...identity, perLineStatus: perLineStatus(doc, table, phase, state.last)});
    } else if (compileFailed) once(state, methods.gutter, {...identity, perLineStatus: resolutionLines(doc)});
    if (params.state === 'complete' && verifying) {
      // A cached result completes without a running phase; it still gets its bracket.
      if (!state.job) emit(methods.started, identity);
      state.job = null;
      const rows = (doc.report?.results || []).filter(row => (!selection.contract || row.contract === selection.contract) && (!selection.function || row.function === selection.function || selectorKey(selection.function) === selectorKey(row.signature || '')));
      emit(methods.completed, {...identity, verified: rows.length > 0 && !(doc.report?.errors || []).length && rows.every(row => outcome(row) === 'correct')});
    } else if (['error', 'cancelled'].includes(params.state) && state.job) {state.job = null; emit(methods.completed, {...identity, verified: false});}
  }
  // The service sends every document notification through notify; the feature
  // only observes it and never changes what the core sends.
  const original = service.notify, own = Object.hasOwn(service, 'notify');
  const wrapped = function(name, params) {
    const result = original.call(this, name, params);
    if (!disposed && name === 'solidityLean/status') try {observe(params);} catch (error) {try {server.notify('window/logMessage', {type: 2, message: 'Verification status projection failed: ' + (error?.message || error)});} catch {}}
    return result;
  };
  if (typeof original === 'function') service.notify = wrapped;
  async function resolve(params, id) {
    validPosition(params);
    const doc = service.docs.get(params.textDocument.uri);
    if (!doc || params.textDocument.version !== undefined && params.textDocument.version !== doc.version) return null;
    return {doc, version: doc.version};
  }
  async function verifySymbol(params, id) {
    const target = await resolve(params, id);
    if (!target) return false;
    const {doc, version} = target, controller = new AbortController();
    service.requests?.set(id, controller);
    try {
      try {await cancellable(service.analyze(doc), controller.signal);} catch (error) {if (error?.code === -32800 && controller.signal.aborted) throw error; return false;}
      if (!service.current(doc, version)) return false;
      const symbol = symbolAt(symbols(doc), params.position);
      if (!symbol) return false;
      // Dafny replies once verification is scheduled; results arrive as notifications.
      service.verify(doc.uri, {...selectionOf(symbol), version}).catch(error => {
        if (!cancelCodes.includes(error?.code)) emit('window/logMessage', {type: 2, message: 'Symbol verification failed: ' + (error?.message || error)});
      });
      return true;
    } finally {service.requests?.delete(id);}
  }
  async function cancelVerifySymbol(params, id) {
    const target = await resolve(params, id);
    if (!target) return false;
    const {doc} = target, symbol = symbolAt(symbols(doc), params.position), selection = jobSelection(doc);
    if (!symbol || !doc.verifyPromise || !doc.verifyAbort || doc.verifyAbort.signal.aborted || !selected(symbol, selection)) return false;
    doc.verifyAbort.abort();
    return true;
  }
  return {verifySymbol, cancelVerifySymbol, observe, dispose() {
    disposed = true; memory.clear();
    if (service.notify === wrapped) {if (own) service.notify = original; else delete service.notify;}
  }};
}
/** Symbols covered by the document's unfinished verification job, for other server features (code lenses). */
function activeSymbols(doc) {
  const table = symbols(doc), selection = jobSelection(doc);
  if (!table || !doc.verifyPromise || !doc.verifyAbort || doc.verifyAbort.signal.aborted) return [];
  return table.filter(symbol => selected(symbol, selection));
}
function register(server) {
  const feature = create(server);
  try {
    server.onRequest(methods.verifySymbol, feature.verifySymbol);
    server.onRequest(methods.cancelVerifySymbol, feature.cancelVerifySymbol);
  } catch (error) {feature.dispose(); throw error;}
  return feature;
}
module.exports = {register, create, methods, PublishedVerificationStatus, LineVerificationStatus, CompilationStatus, symbols, outcome, jobSelection, selected, phases, symbolStatus, perLineStatus, resolutionLines, symbolAt, selectionOf, activeSymbols, selectorKey};
