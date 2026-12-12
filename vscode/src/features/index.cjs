'use strict';
const fs = require('node:fs');
const path = require('node:path');

const manifestPath = path.join(__dirname, '..', '..', 'package.json');

// Every command vscode/package.json contributes. The registry keeps a stable
// fallback for each one the core extension does not register itself.
function contributedCommands(manifest = JSON.parse(fs.readFileSync(manifestPath, 'utf8'))) {
  const entries = manifest?.contributes?.commands;
  if (!Array.isArray(entries)) return [];
  return [...new Set(entries.map(entry => entry?.command).filter(name => typeof name === 'string' && name.length > 0))];
}

// Wraps the VS Code API given to the core extension and records the commands
// it registers, so the feature registry leaves those to the core.
function recordCommands(vscode) {
  const names = new Set();
  const registerCommand = (name, ...rest) => {const registration = vscode.commands.registerCommand(name, ...rest); names.add(name); return registration;};
  const commands = new Proxy({}, {get(_target, key) {return key === 'registerCommand' ? registerCommand : vscode.commands[key];}});
  return {names, vscode: new Proxy({}, {get(_target, key) {return key === 'commands' ? commands : vscode[key];}})};
}

// Features register commands through services.registerCommand (or
// services.vscode.commands.registerCommand), so the stable dispatcher can
// provide a fallback before a lazy language client is ready. They subscribe to
// server notifications with services.onNotification and own status-bar items
// and decorations through services.createStatusBarItem and
// services.createDecorationType (or the same calls on services.vscode.window);
// all of these are disposed with the feature.
function create(context, services, directory = __dirname) {
  const slots = new Map(), owned = [];
  let stopped = false, pending, finished;
  const log = message => services.output.appendLine(message);
  const disposeItems = async items => {for (const item of [...new Set(items)].reverse()) try {await item?.dispose?.();} catch (error) {log(`Feature disposal failed: ${error?.message || error}`);}};
  const core = new Set(services.coreCommands || []);
  for (const name of services.contributed || contributedCommands()) {
    if (core.has(name)) continue;
    const slot = {handler:null}; slots.set(name, slot);
    owned.push(services.vscode.commands.registerCommand(name, (...args) => slot.handler ? slot.handler(...args) : services.vscode.window.showInformationMessage(`${name} is not available in this build`)));
  }
  async function activate(identity) {
    for (const file of fs.readdirSync(directory).filter(name => name.endsWith('.cjs') && name !== 'index.cjs').sort()) {
      if (stopped) break;
      const subscriptions = [], featureContext = Object.create(context);
      Object.defineProperty(featureContext, 'subscriptions', {value: subscriptions});
      const own = registration => {subscriptions.push(registration); return registration;};
      const live = () => {if (stopped) throw new Error('Feature registry disposed');};
      const registerCommand = (name, handler, ...rest) => {
        live();
        const slot = slots.get(name);
        let registration;
        if (slot) {
          if (slot.handler) throw new Error(`Command already registered: ${name}`);
          if (typeof handler !== 'function') throw new Error(`Invalid command handler: ${name}`);
          const bound = rest.length ? handler.bind(rest[0]) : handler;
          slot.handler = bound;
          registration = {dispose() {if (slot.handler === bound) slot.handler = null;}};
        } else registration = services.vscode.commands.registerCommand(name, handler, ...rest);
        return own(registration);
      };
      const onNotification = (method, handler) => {
        live();
        if (typeof services.service?.onNotification !== 'function') throw new Error('Server notifications are unavailable');
        return own(services.service.onNotification(method, handler));
      };
      const createStatusBarItem = (...args) => {live(); return own(services.vscode.window.createStatusBarItem(...args));};
      const createDecorationType = (...args) => {live(); return own(services.vscode.window.createTextEditorDecorationType(...args));};
      const commandsApi = new Proxy({}, {get(_target, key) {return key === 'registerCommand' ? registerCommand : services.vscode.commands[key];}});
      const windowApi = new Proxy({}, {get(_target, key) {
        return key === 'createStatusBarItem' ? createStatusBarItem : key === 'createTextEditorDecorationType' ? createDecorationType : services.vscode.window?.[key];
      }});
      const vscode = new Proxy({}, {get(_target, key) {return key === 'commands' ? commandsApi : key === 'window' ? windowApi : services.vscode[key];}});
      try {
        const feature = require(path.join(directory, file));
        if (typeof feature.activate !== 'function') throw new Error('missing activate(context, services)');
        const result = await feature.activate(featureContext, {...services, vscode, registerCommand, onNotification, createStatusBarItem, createDecorationType, identity});
        if (result) subscriptions.push(result);
        if (stopped) await disposeItems(subscriptions); else owned.push({dispose:()=>disposeItems(subscriptions)});
      } catch (error) {
        await disposeItems(subscriptions);
        if (!stopped) log(`Feature ${file} failed: ${error?.message || error}`);
      }
    }
  }
  return {
    commands: [...slots.keys()],
    start(identity) {if (!stopped && !pending) pending = activate(identity).catch(error=>{if (!stopped) log(`Feature registry failed: ${error?.message || error}`);});return pending;},
    dispose() {
      if (finished) return finished;
      stopped = true;
      finished = Promise.resolve(pending).finally(()=>disposeItems(owned));
      return finished;
    }
  };
}
module.exports = {create, contributedCommands, recordCommands};
