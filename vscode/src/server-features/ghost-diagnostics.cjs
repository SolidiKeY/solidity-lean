'use strict';
const {createHash} = require('node:crypto');
const {ghostDiagnostics} = require('../diagnostic-state.cjs');
const hash = text => createHash('sha256').update(text).digest('hex');

// Wire contract (Dafny `dafny/ghost/diagnostics`): {uri, version, diagnostics:[
// {range, severity:4, source, message}]}, plus sourceHash and synchronizationId so a
// client can reject a batch for other text. Ranges cover SolKey `@custom:key`
// specification text. Every textDocument/publishDiagnostics for an open document is
// followed by its ghost batch; a closed document gets one empty batch.
const method = 'dafny/ghost/diagnostics';
function batch(doc) {
  return {uri: doc.uri, version: doc.version, sourceHash: hash(doc.text), synchronizationId: doc.synchronizationId, diagnostics: ghostDiagnostics(doc.text)};
}
function register(server) {
  const service = server.service;
  if (!service || typeof service.onDocumentStatus !== 'function' || !(service.docs instanceof Map)) return;
  let live = true, sent = new Map();
  const follow = params => queueMicrotask(() => {
    if (!live || service.closed || typeof params?.uri !== 'string') return;
    const doc = service.docs.get(params.uri);
    if (!doc) {if (sent.delete(params.uri)) server.notify(method, {uri: params.uri, version: params.version, synchronizationId: params.synchronizationId, diagnostics: []}); return;}
    if (doc.version !== params.version || doc.synchronizationId !== params.synchronizationId) return; // A newer publish follows.
    const next = batch(doc), key = next.version + '\0' + next.sourceHash + '\0' + next.synchronizationId;
    if (sent.get(doc.uri) === key) return;
    sent.set(doc.uri, key); server.notify(method, next);
  });
  const subscription = service.onDocumentStatus((name, params) => {if (name === 'textDocument/publishDiagnostics') follow(params);});
  return {dispose() {live = false; sent = new Map(); subscription.dispose();}};
}
module.exports = {register, method, batch};
