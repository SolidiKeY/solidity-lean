"use strict";
const {createHash} = require("node:crypto");
const digest = text => createHash("sha256").update(text, "utf8").digest("hex");
function activate(context, {vscode, output}) {
  const api = () => vscode.extensions.getExtension("SolidiKeY.solidity-lean")?.exports;
  function stateFor(doc) {
    const text = doc.getText(), hash = digest(text), accepted = new Set([hash, digest("\uFEFF" + text)]), report = api()?.reports?.get(doc.uri.toString());
    if (!report || !report.results.length || report.results.some(row => !accepted.has(row.sourceHash))) return null;
    return {version:doc.version, hash, report};
  }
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
  context.subscriptions.push(command);
}
module.exports = {activate};
