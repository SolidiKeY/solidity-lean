'use strict';
// Server crash recovery. When a running language server stops unexpectedly the
// core retires it and reports the error; this feature reopens the documents
// that server owned, so a fresh server takes them over. Like the VS Code
// language client Dafny uses, it gives up after 5 crashes within 3 minutes:
// it then shows an error and a status-bar item whose action restarts the server.
// Startup failures are not crashes: the core shows them with configuration actions.
const crashLimit = 5;
const windowMs = 3 * 60 * 1000;
const restartCommand = 'solidityLean.restartServer';

function activate(_context, services) {
  const {vscode, service} = services;
  if (typeof service?.on !== 'function') return undefined;
  const now = services.now || Date.now;
  const log = message => services.output?.appendLine?.(message);
  const crashes = [];
  let live = true, halted = false, item = null;
  const statusItem = () => {
    if (!item) {
      item = services.createStatusBarItem(vscode.StatusBarAlignment?.Left ?? 1, 9);
      item.text = '$(error) Solidity Lean stopped';
      item.tooltip = `The language server crashed ${crashLimit} times in the last 3 minutes and was not restarted.\nClick to restart it.`;
      item.command = restartCommand;
    }
    return item;
  };
  const openDocument = uri => (vscode.workspace?.textDocuments || []).find(doc => !doc.isClosed && doc.uri?.toString() === uri);
  const onError = error => {
    if (!live || halted || !error || error.code === 'STARTUP' || error.code === 'CANCELLED') return;
    const uris = Array.isArray(error.uris) ? error.uris : [];
    if (!uris.length) return;
    const time = now();
    crashes.push(time);
    while (crashes.length && time - crashes[0] > windowMs) crashes.shift();
    if (crashes.length >= crashLimit) {
      halted = true;
      const message = `The Solidity Lean language server crashed ${crashLimit} times in the last 3 minutes. The server will not be restarted.`;
      log(message);
      statusItem().show();
      Promise.resolve(vscode.window?.showErrorMessage?.(message, 'Restart server')).then(selection => {
        if (live && halted && selection === 'Restart server') return vscode.commands.executeCommand(restartCommand);
      }).catch(failure => {if (live) log('Restart action failed: ' + (failure?.message || failure));});
      return;
    }
    const documents = uris.map(openDocument).filter(Boolean);
    log(`Solidity Lean language server stopped unexpectedly; restarting it for ${documents.length} open document(s) (${crashes.length} of ${crashLimit - 1} automatic restarts in 3 minutes).`);
    for (const doc of documents) Promise.resolve().then(() => live && !doc.isClosed ? service.open(doc) : undefined).catch(failure => {
      if (live && failure?.code !== 'CANCELLED' && ![-32800, -32801].includes(failure?.code)) log(`Automatic restart failed for ${doc.uri.toString()}: ${failure?.message || failure}`);
    });
  };
  // Once halted only a user action (restart command, configuration change or a
  // reopened document) starts a server again; its identity ends the halt.
  const onIdentity = () => {
    if (!live || !halted) return;
    halted = false; crashes.length = 0; item?.hide();
  };
  service.on('serverError', onError);
  service.on('identity', onIdentity);
  return {
    get halted() {return halted;},
    get crashes() {return crashes.length;},
    dispose() {live = false; service.removeListener?.('serverError', onError); service.removeListener?.('identity', onIdentity);}
  };
}

module.exports = {activate, crashLimit, windowMs};
