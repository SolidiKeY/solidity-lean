'use strict';
// Client side of the Dafny verification protocol: symbol status, the
// started/completed bracket, compilation status and server version
// notifications, and the verify/cancel symbol requests. It records what the
// server reported for open documents and never derives an outcome itself.
const {createHash} = require('node:crypto');
const methods = Object.freeze({
  symbolStatus: 'dafny/textDocument/symbolStatus',
  started: 'dafny/verification/started',
  completed: 'dafny/verification/completed',
  compilation: 'dafny/compilation/status',
  version: 'dafnyLanguageServerVersionReceived',
  verifySymbol: 'dafny/textDocument/verifySymbol',
  cancelVerifySymbol: 'dafny/textDocument/cancelVerifySymbol'
});
const PublishedVerificationStatus = Object.freeze({Stale: 0, Queued: 1, Running: 2, Error: 4, Correct: 5});
const published = new Set(Object.values(PublishedVerificationStatus));
const compilationStatuses = new Set(['Parsing', 'ParsingFailed', 'ResolutionStarted', 'ResolutionFailed', 'ResolutionSucceeded']);
const cancelCodes = [-32800, -32801, 'CANCELLED'];
const position = value => value && Number.isSafeInteger(value.line) && value.line >= 0 && Number.isSafeInteger(value.character) && value.character >= 0;
const range = value => value && position(value.start) && position(value.end);
const plain = value => ({line: value.line, character: value.character});

function activate(context, services) {
  const {vscode, output} = services, states = new Map();
  let disposed = false, serverVersion = null;
  const openDocument = uri => (vscode.workspace.textDocuments || []).find(doc => !doc.isClosed && doc.uri.toString() === uri);
  // Closed, foreign and obsolete notifications never create or replace state.
  const current = params => {
    if (disposed || !params || typeof params.uri !== 'string') return null;
    const document = openDocument(params.uri);
    if (!document || params.version !== undefined && params.version !== null && params.version !== document.version) return null;
    if (params.sourceHash !== undefined && params.sourceHash !== createHash('sha256').update(document.getText()).digest('hex')) return null;
    let state = states.get(params.uri);
    if (!state || state.document !== document || state.version !== document.version) {state = {document, version: document.version, namedVerifiables: [], compilation: null, verifying: false, verified: null}; states.set(params.uri, state);}
    return state;
  };
  const handlers = {
    [methods.symbolStatus](params) {
      if (!Array.isArray(params?.namedVerifiables) || params.namedVerifiables.some(item => !item || !range(item.nameRange) || !published.has(item.status))) return;
      const state = current(params);
      if (state) state.namedVerifiables = params.namedVerifiables.map(item => ({nameRange: {start: plain(item.nameRange.start), end: plain(item.nameRange.end)}, status: item.status}));
    },
    [methods.started](params) {const state = current(params); if (state) {state.verifying = true; state.verified = null;}},
    [methods.completed](params) {
      if (typeof params?.verified !== 'boolean') return;
      const state = current(params);
      if (!state) return;
      state.verifying = false; state.verified = params.verified;
      output?.appendLine?.(`Verification completed for ${params.uri}: ${params.verified ? 'every selected obligation was reported correct' : 'not verified'}`);
    },
    [methods.compilation](params) {
      if (!compilationStatuses.has(params?.status)) return;
      const state = current(params);
      if (state) state.compilation = {status: params.status, message: typeof params.message === 'string' ? params.message : null};
    },
    [methods.version](version) {if (!disposed && typeof version === 'string' && version.length <= 128) serverVersion = version;}
  };
  if (typeof services.service?.onNotification === 'function') for (const [name, handler] of Object.entries(handlers)) services.onNotification(name, handler);
  else output?.appendLine?.('Symbol status is idle: server notifications are unavailable in this host');

  // target: {uri, position} from a caller, else the active editor's cursor.
  function resolve(target) {
    if (target !== undefined && target !== null) {
      if (typeof target.uri !== 'string' || !position(target.position)) return null;
      const document = openDocument(target.uri);
      return document && (target.version === undefined || target.version === document.version) ? {document, position: plain(target.position)} : null;
    }
    const editor = vscode.window.activeTextEditor, active = editor?.selection?.active;
    return editor?.document && !editor.document.isClosed && position(active) ? {document: editor.document, position: plain(active)} : null;
  }
  async function send(method, target) {
    if (disposed || vscode.workspace.isTrusted === false || typeof services.service?.request !== 'function') return false;
    const resolved = resolve(target);
    if (!resolved) return false;
    try {return await services.service.request(method, resolved.document, {position: resolved.position}) === true;}
    catch (error) {
      if (!cancelCodes.includes(error?.code)) {output?.appendLine?.(`${method} failed: ${error?.message || error}`); vscode.window.showErrorMessage?.('Solidity Lean: ' + (error?.message || error));}
      return false;
    }
  }
  const snapshot = uri => {
    const state = states.get(String(uri));
    return state && openDocument(String(uri)) === state.document && state.document.version === state.version
      ? structuredClone({version: state.version, namedVerifiables: state.namedVerifiables, compilation: state.compilation, verifying: state.verifying, verified: state.verified, serverVersion}) : null;
  };
  services.registerCommand('solidityLean.verifySymbol', target => send(methods.verifySymbol, target));
  services.registerCommand('solidityLean.cancelVerifySymbol', target => send(methods.cancelVerifySymbol, target));
  // Read-only view of the recorded state for other features and tests.
  services.registerCommand('solidityLean.symbolStatus', uri => snapshot(uri ?? vscode.window.activeTextEditor?.document?.uri));
  const subscriptions = [
    vscode.workspace.onDidCloseTextDocument?.(document => states.delete(document.uri.toString())),
    vscode.workspace.onDidChangeTextDocument?.(event => {if (event?.contentChanges?.length) states.delete(event.document.uri.toString());})
  ].filter(Boolean);
  return {dispose() {disposed = true; states.clear(); for (const subscription of subscriptions) subscription.dispose?.();}};
}
module.exports = {activate, methods, PublishedVerificationStatus};
