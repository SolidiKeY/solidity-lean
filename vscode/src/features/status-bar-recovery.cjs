'use strict';
// Server crash recovery. When a running language server stops unexpectedly the
// core retires it and reports the error; this feature reopens the documents
// that server owned, so a fresh server takes them over. Like the VS Code
// language client Dafny uses, it gives up after 5 crashes within 3 minutes:
// for that server it then shows an error and a status-bar item whose action
// restarts the servers.
// Startup failures are not crashes: the core shows them with configuration actions.
const crashLimit = 5;
const windowMs = 3 * 60 * 1000;
const restartCommand = 'solidityLean.restartServer';

function activate(_context, services) {
  const {vscode, service} = services;
  if (typeof service?.on !== 'function') return undefined;
  const now = services.now || Date.now;
  const log = message => services.output?.appendLine?.(message);
  // Crash windows and halts are kept per server configuration (one server each).
  const servers = new Map();
  let live = true, item = null;
  const statusItem = () => {
    if (!item) {
      item = services.createStatusBarItem(vscode.StatusBarAlignment?.Left ?? 1, 9);
      item.text = '$(error) Solidity Lean stopped';
      item.tooltip = `A language server crashed ${crashLimit} times in the last 3 minutes and was not restarted automatically.\nClick to restart it.`;
      item.command = restartCommand;
    }
    return item;
  };
  const openDocument = uri => (vscode.workspace?.textDocuments || []).find(doc => !doc.isClosed && doc.uri?.toString() === uri);
  const keyOf = doc => {try {return JSON.stringify(service.configuration?.(doc) ?? null);} catch {return null;}};
  const halted = () => [...servers.values()].some(state => state.halted);
  const onError = error => {
    if (!live || !error || error.code === 'STARTUP' || error.code === 'CANCELLED') return;
    const documents = (Array.isArray(error.uris) ? error.uris : []).map(openDocument).filter(Boolean);
    if (!documents.length) return;
    const key = keyOf(documents[0]);
    let state = servers.get(key);
    if (!state) servers.set(key, state = {crashes: [], halted: false});
    if (state.halted) return;
    const time = now();
    state.crashes.push(time);
    while (state.crashes.length && time - state.crashes[0] > windowMs) state.crashes.shift();
    if (state.crashes.length >= crashLimit) {
      state.halted = true;
      const message = `The Solidity Lean language server crashed ${crashLimit} times in the last 3 minutes. It will not be restarted automatically.`;
      log(message);
      statusItem().show();
      Promise.resolve(vscode.window?.showErrorMessage?.(message, 'Restart server')).then(selection => {
        if (live && state.halted && selection === 'Restart server') return vscode.commands.executeCommand(restartCommand);
      }).catch(failure => {if (live) log('Restart action failed: ' + (failure?.message || failure));});
      return;
    }
    log(`Solidity Lean language server stopped unexpectedly; restarting it for ${documents.length} open document(s) (${state.crashes.length} of ${crashLimit - 1} automatic restarts in 3 minutes).`);
    for (const doc of documents) Promise.resolve().then(() => live && !doc.isClosed ? service.open(doc) : undefined).catch(failure => {
      if (live && failure?.code !== 'CANCELLED' && ![-32800, -32801].includes(failure?.code)) log(`Automatic restart failed for ${doc.uri.toString()}: ${failure?.message || failure}`);
    });
  };
  // Once halted, only a user action (restart command, configuration change or
  // an edit or reopen of one of its documents) starts that server again; its
  // identity ends the halt for that server only.
  const onIdentity = identity => {
    if (!live) return;
    for (const uri of identity?.uris || []) {
      const doc = openDocument(uri), state = doc && servers.get(keyOf(doc));
      if (state?.halted) {state.halted = false; state.crashes.length = 0;}
    }
    if (!halted()) item?.hide();
  };
  service.on('serverError', onError);
  service.on('identity', onIdentity);
  return {
    get halted() {return halted();},
    get crashes() {return [...servers.values()].reduce((sum, state) => sum + state.crashes.length, 0);},
    dispose() {live = false; service.removeListener?.('serverError', onError); service.removeListener?.('identity', onIdentity);}
  };
}

module.exports = {activate, crashLimit, windowMs};
