'use strict';
const {selector, isSolidityFile} = require('../editor-document.cjs');
const {validRange} = require('../model.cjs');
const METHOD = 'solidityLean/navigation/refinement';
// Refinement navigation for the editor. Solidity refines by overriding, so
//   Go to Declaration      opens what the selected declaration overrides or inherits from;
//   Go to Implementations  opens what overrides or inherits from it in every workspace file that compiles.
// Both ask the language server for compiler facts; nothing is guessed from text.
// Library sources are ordinary files, so every answer is a plain file location.
function activate(context, {vscode, client, output}) {
  const pending = new Set(), owned = [];
  let disposed = false;
  const quiet = error => [-32800, -32801].includes(error?.code) || error?.code === 'CANCELLED';
  async function query(direction, doc, position, token) {
    if (disposed || !isSolidityFile(doc) || vscode.workspace.isTrusted === false) return null;
    const version = doc.version, text = doc.getText(), abort = new AbortController();
    pending.add(abort);
    const subscription = token?.onCancellationRequested(() => abort.abort());
    if (token?.isCancellationRequested) abort.abort();
    const current = () => !disposed && !abort.signal.aborted && !doc.isClosed && doc.version === version && doc.getText() === text;
    try {
      if (!current()) return null;
      const result = await client.request(METHOD, doc, {position: {line: position.line, character: position.character}, direction}, {signal: abort.signal});
      if (!current()) return null;
      if (!Array.isArray(result)) throw new Error('Invalid refinement navigation response');
      return result.map(item => {
        if (typeof item?.uri !== 'string' || !validRange(item.range)) throw new Error('Invalid refinement navigation response');
        const uri = vscode.Uri.parse(item.uri);
        if (uri.scheme !== 'file') throw new Error('Refinement navigation target is not a file');
        return new vscode.Location(uri, new vscode.Range(item.range.start.line, item.range.start.character, item.range.end.line, item.range.end.character));
      });
    } catch (error) {
      if (!quiet(error) && !disposed) output?.appendLine(`Refinement navigation: ${error?.message || error}`);
      return null;
    } finally { pending.delete(abort); subscription?.dispose(); }
  }
  const own = item => { if (item) owned.push(item); };
  own(vscode.languages.registerDeclarationProvider?.(selector, {provideDeclaration: (doc, position, token) => query('refined', doc, position, token)}));
  own(vscode.languages.registerImplementationProvider?.(selector, {provideImplementation: (doc, position, token) => query('refining', doc, position, token)}));
  return {dispose() { disposed = true; for (const controller of pending) controller.abort(); for (const item of owned.reverse()) item.dispose(); }};
}
module.exports = {activate, METHOD};
