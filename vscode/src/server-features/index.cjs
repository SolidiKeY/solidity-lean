'use strict';
const fs = require('node:fs');
const path = require('node:path');

const lensMethod = 'textDocument/codeLens';
const method = value => typeof value === 'string' && value.length > 0 && value.trim() === value;
const plain = value => value !== null && typeof value === 'object' && !Array.isArray(value) && Object.getPrototypeOf(value) === Object.prototype;

// register(server) may call onRequest, onNotification, registerCodeLensProvider
// and addCapabilities; it may call notify at any time while the feature is live.
// Request and notification methods are any LSP method that neither the core
// server nor another feature already handles. Registrations are committed
// atomically after the feature returns; a failing feature commits nothing.
async function register(peer, service, directory = __dirname) {
  const requests = new Map(), notifications = new Map(), capabilities = {}, lenses = [], disposables = [];
  const log = message => {if (!peer.closed) peer.notify('window/logMessage', {type: 1, message});};
  const cleanup = async items => {for (const item of items.reverse()) try {await item?.dispose?.();} catch (error) {log(`Server feature disposal failed: ${error.message}`);}};
  let disposed = false;
  for (const file of fs.readdirSync(directory).filter(name => name.endsWith('.cjs') && name !== 'index.cjs').sort()) {
    const pending = new Map(), pendingNotifications = new Map(), pendingCapabilities = {}, pendingLenses = [], owned = [];
    let live = true;
    const server = {
      service,
      onRequest(name, handler) {
        if (!method(name) || name.startsWith('$/') || typeof handler !== 'function') throw new Error('Invalid custom request');
        if (name === lensMethod) throw new Error(`Use registerCodeLensProvider for ${lensMethod}`);
        if (requests.has(name) || pending.has(name) || peer.requests.has(name)) throw new Error(`Request already registered: ${name}`);
        pending.set(name, handler);
      },
      onNotification(name, handler) {
        if (!method(name) || typeof handler !== 'function') throw new Error('Invalid notification handler');
        if (notifications.has(name) || pendingNotifications.has(name) || peer.notifications?.has(name)) throw new Error(`Notification already registered: ${name}`);
        pendingNotifications.set(name, handler);
      },
      notify(name, params) {
        if (!method(name)) throw new Error('Invalid notification');
        if (live && !disposed && !peer.closed) peer.notify(name, params);
      },
      addCapabilities(added) {
        if (!plain(added)) throw new Error('Invalid server capabilities');
        for (const key of Object.keys(added)) {
          if (key === 'experimental' || key === 'codeLensProvider') throw new Error(`Capability is owned by the server: ${key}`);
          if (Object.hasOwn(capabilities, key) || Object.hasOwn(pendingCapabilities, key)) throw new Error(`Capability already registered: ${key}`);
        }
        Object.assign(pendingCapabilities, structuredClone(added));
      },
      registerCodeLensProvider(handler) {
        if (typeof handler !== 'function') throw new Error('Invalid code lens provider');
        pendingLenses.push({file, handler});
      }
    };
    try {
      const feature = require(path.join(directory, file));
      if (typeof feature.register !== 'function') throw new Error('missing register(server)');
      const result = await feature.register(server);
      if (result) owned.push(result);
      // Re-check: the core or a handler may have claimed a method while register awaited.
      for (const name of pending.keys()) if (requests.has(name) || peer.requests.has(name)) throw new Error(`Request already registered: ${name}`);
      for (const name of pendingNotifications.keys()) if (notifications.has(name) || peer.notifications?.has(name)) throw new Error(`Notification already registered: ${name}`);
      for (const [name, handler] of pending) {requests.set(name, handler); peer.onRequest(name, handler);}
      for (const [name, handler] of pendingNotifications) notifications.set(name, peer.onNotification(name, handler));
      Object.assign(capabilities, pendingCapabilities);
      lenses.push(...pendingLenses); disposables.push(owned);
    } catch (error) {live = false; await cleanup(owned); log(`Server feature ${file} failed: ${error?.message || error}`);}
  }
  if (lenses.length) peer.onRequest(lensMethod, async (params, id) => {
    const results = await Promise.all(lenses.map(async ({file, handler}) => {
      try {return await handler(params, id);} catch (error) {log(`Server feature ${file} code lens failed: ${error?.message || error}`);return [];}
    }));
    return results.flatMap(result => result || []);
  });
  let disposal;
  return {requests: [...requests.keys()], notifications: [...notifications.keys()], capabilities, codeLens: lenses.length > 0, dispose() {
    if (disposal) return disposal;
    disposed = true;
    for (const [name, handler] of requests) if (peer.requests.get(name) === handler) peer.requests.delete(name);
    for (const registration of notifications.values()) registration.dispose();
    if (lenses.length) peer.requests.delete(lensMethod);
    disposal=(async()=>{for (const items of disposables.reverse()) await cleanup(items);})();
    return disposal;
  }};
}
module.exports = {register};
