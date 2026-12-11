'use strict';
// Compilation status view: the left status-bar item that shows the active
// Solidity document's latest dafny/compilation/status packet (emitted by
// server-features/compile-status.cjs). It mirrors Dafny's compilation status
// view: one status per open document, refreshed on document change and active
// editor change, dropped on close. Clicking it opens the status actions menu
// (solidityLean.openStatusBarMenu, registered by the core extension).
const {isSolidityFile} = require('../editor-document.cjs');

const method = 'dafny/compilation/status';
const command = 'solidityLean.openStatusBarMenu';
const priority = 10;
const texts = {
  Parsing: '$(sync~spin) Parsing...',
  Resolving: '$(sync~spin) Resolving...',
  ParsingFailed: '$(error) Parsing Failed',
  ResolutionFailed: '$(error) Resolution Failed',
  ResolutionSucceeded: '$(book) Resolved (not verified)',
  CompilationSucceeded: '$(book) Resolved (not verified)',
  PreparingVerification: '$(sync~spin) Preparing verification...'
};

function activate(context, {vscode, createStatusBarItem, onNotification, output}) {
  const statuses = new Map();
  const item = createStatusBarItem(vscode.StatusBarAlignment?.Left ?? 1, priority);
  item.command = command;
  const openDocument = uri => (vscode.workspace.textDocuments || []).find(doc => doc.uri.toString() === uri && !doc.isClosed);
  function update() {
    const doc = vscode.window.activeTextEditor?.document, entry = isSolidityFile(doc) ? statuses.get(doc.uri.toString()) : undefined;
    if (!entry) {item.hide(); return;}
    item.text = texts[entry.status];
    item.tooltip = `Solidity Lean compilation: ${entry.status} (version ${entry.version})${entry.message ? '\n' + entry.message : ''}`;
    item.show();
  }
  function received(params) {
    if (!params || typeof params.uri !== 'string' || !Number.isSafeInteger(params.version) || !Object.hasOwn(texts, params.status)) {
      output?.appendLine?.(`Ignored malformed ${method} packet`); return;
    }
    // A closed document cannot be revived and an older version cannot
    // overwrite a newer one, whatever order the packets arrive in.
    const doc = openDocument(params.uri), previous = statuses.get(params.uri);
    if (!doc || params.version > doc.version || params.version < doc.version) return;
    if (previous && params.version < previous.version) return;
    statuses.set(params.uri, {version: params.version, status: params.status, ...(typeof params.message === 'string' ? {message: params.message} : {})});
    update();
  }
  onNotification(method, received);
  // A cancelled document without a compilation has no Dafny status: drop the
  // entry so a Parsing spinner cannot outlive the cancelled work.
  onNotification('solidityLean/status', params => {
    if (params?.state !== 'cancelled' || typeof params.uri !== 'string') return;
    const previous = statuses.get(params.uri);
    if (previous && params.version >= previous.version) {statuses.delete(params.uri); update();}
  });
  // Hosts without one of these events (test doubles) simply miss that refresh.
  for (const subscription of [
    vscode.workspace.onDidCloseTextDocument?.(doc => {statuses.delete(doc.uri.toString()); update();}),
    vscode.workspace.onDidChangeTextDocument?.(() => update()),
    vscode.window.onDidChangeActiveTextEditor?.(() => update())
  ]) if (subscription) context.subscriptions.push(subscription);
  update();
  return {dispose() {statuses.clear();}};
}
module.exports = {activate, texts, method, command};
