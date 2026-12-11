'use strict';
const {createHash} = require('node:crypto');
const {migrateRanges, incrementalChange} = require('../diagnostic-state.cjs');
const hash = text => createHash('sha256').update(text, 'utf8').digest('hex');
const method = 'dafny/ghost/diagnostics';
const point = p => p && Number.isSafeInteger(p.line) && p.line >= 0 && Number.isSafeInteger(p.character) && p.character >= 0;
const plainRange = r => r && point(r.start) && point(r.end) ? {start: {line: r.start.line, character: r.start.character}, end: {line: r.end.line, character: r.end.character}} : null;

// Ghost highlighting (Dafny ghostDiagnosticsView): dims the ranges of the latest
// `dafny/ghost/diagnostics` batch for the document version it describes. Edits move
// unaffected ranges until the server's next batch and drop ranges they touch;
// closing a document forgets its batch. The setting solidityLean.markGhostStatements
// (default true when not contributed) turns the decoration off.
function activate(context, services) {
  const {vscode} = services, ghostDiagnostics = new Map();
  const GhostDecoration = services.createDecorationType({opacity: '0.5', rangeBehavior: vscode.DecorationRangeBehavior?.ClosedClosed ?? 1});
  const enabled = uri => {try {return vscode.workspace.getConfiguration?.('solidityLean', uri)?.get?.('markGhostStatements', true) !== false;} catch {return true;}};
  const key = doc => doc.uri.toString();
  const toRange = r => vscode.Range ? new vscode.Range(r.start.line, r.start.character, r.end.line, r.end.character) : r;
  function refreshGhostDiagnostics(editor) {
    if (!editor?.document) return;
    const doc = editor.document, entry = ghostDiagnostics.get(key(doc));
    const ranges = entry && entry.version === doc.version && enabled(doc.uri) ? entry.ranges : [];
    editor.setDecorations(GhostDecoration, ranges.map(toRange));
  }
  const refreshDocument = uri => {for (const editor of vscode.window.visibleTextEditors || []) if (key(editor.document) === uri) refreshGhostDiagnostics(editor);};
  function clearGhostDiagnostics(uri) {ghostDiagnostics.delete(uri); refreshDocument(uri);}
  function receive(params) {
    if (!params || typeof params.uri !== 'string' || !Array.isArray(params.diagnostics)) return;
    const doc = (vscode.workspace.textDocuments || []).find(d => key(d) === params.uri);
    if (!doc || doc.isClosed) {ghostDiagnostics.delete(params.uri); return;}
    if (params.version !== doc.version) return; // Describes other text; the next batch follows.
    const text = doc.getText();
    if (typeof params.sourceHash === 'string' && params.sourceHash !== hash(text)) return;
    const ranges = params.diagnostics.map(d => plainRange(d?.range)).filter(Boolean);
    ghostDiagnostics.set(params.uri, {version: doc.version, text, ranges});
    refreshDocument(params.uri);
  }
  function changed(event) {
    const doc = event?.document, entry = doc && ghostDiagnostics.get(key(doc));
    if (!entry || doc.version === entry.version) return;
    const text = doc.getText();
    ghostDiagnostics.set(key(doc), {version: doc.version, text, ranges: migrateRanges(entry.ranges, entry.text, [incrementalChange(entry.text, text)])});
    refreshDocument(key(doc));
  }
  context.subscriptions.push(
    services.onNotification(method, receive),
    vscode.workspace.onDidCloseTextDocument(doc => clearGhostDiagnostics(key(doc))),
    vscode.window.onDidChangeActiveTextEditor(editor => refreshGhostDiagnostics(editor)),
    ...(vscode.window.onDidChangeVisibleTextEditors ? [vscode.window.onDidChangeVisibleTextEditors(editors => {for (const editor of editors || []) refreshGhostDiagnostics(editor);})] : []),
    vscode.workspace.onDidChangeTextDocument(changed),
    ...(vscode.workspace.onDidChangeConfiguration ? [vscode.workspace.onDidChangeConfiguration(e => {
      if (!e?.affectsConfiguration || e.affectsConfiguration('solidityLean.markGhostStatements')) for (const editor of vscode.window.visibleTextEditors || []) refreshGhostDiagnostics(editor);
    })] : []),
    {dispose() {ghostDiagnostics.clear();}}
  );
  return {ghostDiagnostics, refreshGhostDiagnostics};
}
module.exports = {activate, method};
