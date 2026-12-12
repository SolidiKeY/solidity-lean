'use strict';
const {relatedDecorations} = require('../diagnostic-state.cjs');
const sources = new Set(['solc', 'Solidity Lean']);
const point = p => ({line: p.line, character: p.character});
const plain = r => r && r.start && r.end ? {start: point(r.start), end: point(r.end)} : null;
const shorten = text => {const line = String(text).split(/\r\n|\r|\n/)[0]; return line.length > 120 ? line.slice(0, 119) + '…' : line;};

// Related errors (Dafny relatedErrorView): every related location of a current
// Solidity diagnostic is marked inline in its own document, whichever document
// owns the primary diagnostic (expanded related diagnostics). A related location in
// another file decorates only that file's editors. Data come from the editor's
// current diagnostics, so migrated (Outdated) and cleared batches carry over as is.
function activate(context, services) {
  const {vscode} = services, relatedErrors = new Map();
  const errorColor = vscode.ThemeColor ? new vscode.ThemeColor('editorError.foreground') : undefined;
  const RelatedErrorDecoration = services.createDecorationType({
    textDecoration: 'underline dotted', rangeBehavior: vscode.DecorationRangeBehavior?.ClosedClosed ?? 1,
    after: {margin: '0 0 0 1em', fontStyle: 'italic', color: errorColor}
  });
  const key = uri => uri.toString();
  const toRange = r => vscode.Range ? new vscode.Range(r.start.line, r.start.character, r.end.line, r.end.character) : r;
  function collect() {
    const entries = [];
    for (const [uri, diagnostics] of vscode.languages.getDiagnostics?.() || []) entries.push([key(uri), (diagnostics || []).filter(d => sources.has(d?.source)).map(d => ({
      range: plain(d.range), message: d.message, severity: d.severity,
      relatedInformation: (d.relatedInformation || []).map(info => ({location: {uri: info?.location?.uri ? key(info.location.uri) : '', range: plain(info?.location?.range)}, message: info?.message}))
    }))]);
    relatedErrors.clear();
    const targets = new Set(entries.flatMap(([, ds]) => ds.flatMap(d => d.relatedInformation.map(info => info.location.uri))));
    for (const uri of targets) {const rows = relatedDecorations(entries, uri); if (rows.length) relatedErrors.set(uri, rows);}
  }
  function refreshRelatedErrors(editor) {
    if (!editor?.document) return;
    const rows = relatedErrors.get(key(editor.document.uri)) || [];
    editor.setDecorations(RelatedErrorDecoration, rows.map(row => ({
      range: toRange(row.range),
      hoverMessage: `Related location of: ${row.primary.message}`,
      renderOptions: {after: {contentText: shorten(row.message || 'Related location')}}
    })));
  }
  const refreshAll = () => {for (const editor of vscode.window.visibleTextEditors || []) refreshRelatedErrors(editor);};
  function clearRelatedErrors(uri) {relatedErrors.delete(uri); for (const editor of vscode.window.visibleTextEditors || []) if (key(editor.document.uri) === uri) refreshRelatedErrors(editor);}
  collect();
  context.subscriptions.push(
    vscode.workspace.onDidCloseTextDocument(doc => clearRelatedErrors(key(doc.uri))),
    vscode.window.onDidChangeActiveTextEditor(editor => refreshRelatedErrors(editor)),
    ...(vscode.window.onDidChangeVisibleTextEditors ? [vscode.window.onDidChangeVisibleTextEditors(editors => {for (const editor of editors || []) refreshRelatedErrors(editor);})] : []),
    vscode.languages.onDidChangeDiagnostics(() => {collect(); refreshAll();}),
    {dispose() {relatedErrors.clear();}}
  );
  refreshAll();
  return {relatedErrors, refreshRelatedErrors};
}
module.exports = {activate};
