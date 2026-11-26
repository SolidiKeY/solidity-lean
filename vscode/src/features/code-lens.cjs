"use strict";
const {createHash} = require("node:crypto");
const {lenses} = require("../server-features/code-lens.cjs");
const {selector} = require("../editor-document.cjs");
const digest = text => createHash("sha256").update(text, "utf8").digest("hex");
function activate(context, {vscode, service, output}) {
  if (!vscode.EventEmitter || !vscode.languages.registerCodeLensProvider) return;
  const changed = new vscode.EventEmitter(), reports = new Map();
  const api = () => vscode.extensions.getExtension("SolidiKeY.solidity-lean")?.exports;
  function stateFor(doc) {
    const uri = doc.uri.toString(), hash = digest(doc.getText()), state = reports.get(uri);
    if (state) return state.version === doc.version && state.hash === hash ? state : null;
    const report = api()?.reports?.get(uri);
    if (!report || !report.results.length || report.results.some(row => row.sourceHash !== hash)) return null;
    return {version:doc.version, hash, report};
  }
  const onReport = params => {
    const doc = vscode.workspace.textDocuments.find(d => d.uri.toString() === params.uri);
    if (!doc || doc.isClosed || doc.version !== params.version || digest(doc.getText()) !== params.sourceHash) return;
    const old = reports.get(params.uri);
    const retained = old?.version === params.version && old.hash === params.sourceHash ? old.report : api()?.reports?.get(params.uri);
    let report = params.report;
    if (params.selection?.function && retained?.results?.every(row => row.sourceHash === params.sourceHash)) {
      const rows = report.results;
      report = {...report, results: [...retained.results.filter(a => !rows.some(b => a.contract === b.contract && (a.signature || a.function) === (b.signature || b.function))), ...rows]};
    }
    reports.set(params.uri, {version:params.version, hash:params.sourceHash, report}); changed.fire();
  };
  const invalidate = params => {reports.delete(params.uri); changed.fire();};
  service.on("report", onReport); service.on("invalidated", invalidate);
  const provider = vscode.languages.registerCodeLensProvider(selector, {
    onDidChangeCodeLenses: changed.event,
    provideCodeLenses(doc) {
      if (!vscode.workspace.getConfiguration("solidityLean", doc.uri).get("codeLens", true)) return [];
      const uri = doc.uri.toString(), state = stateFor(doc);
      if (!state) return [];
      return lenses(state.report, uri, doc.version).map(lens => new vscode.CodeLens(new vscode.Range(lens.range.start.line,lens.range.start.character,lens.range.end.line,lens.range.end.character), lens.command));
    }
  });
  const command = vscode.commands.registerCommand("solidityLean.codeLens.verify", async target => {
    try {
      if (!vscode.workspace.isTrusted || !target || typeof target.uri !== "string") return;
      const doc = vscode.workspace.textDocuments.find(d => d.uri.toString() === target.uri);
      const state = doc && stateFor(doc);
      if (!doc || doc.isClosed || doc.version !== target.version || !state || state.version !== doc.version || state.hash !== digest(doc.getText())) return;
      if (!state.report.results.some(r => r.contract === target.contract && (r.signature || r.function) === target.function)) return;
      const controller = api();
      if (typeof controller?.verify !== "function") throw new Error("Verification controller is unavailable");
      await vscode.window.withProgress({location:vscode.ProgressLocation.Notification, title:"Verifying Solidity", cancellable:true},
        (_, token) => controller.verify(doc, {contract:target.contract, function:target.function, token}));
    } catch (error) {if (![-32800,-32801].includes(error.code) && error.code !== "CANCELLED") {output.appendLine("Verification failed: " + error.message); vscode.window.showErrorMessage?.("Solidity Lean: " + error.message);}}
  });
  const config = vscode.workspace.onDidChangeConfiguration(event => {if (event.affectsConfiguration("solidityLean.codeLens")) changed.fire();});
  const close = vscode.workspace.onDidCloseTextDocument(doc => {reports.delete(doc.uri.toString());});
  context.subscriptions.push(provider, command, config, close, changed, {dispose() {service.removeListener("report",onReport);service.removeListener("invalidated",invalidate);reports.clear();}});
}
module.exports = {activate};
