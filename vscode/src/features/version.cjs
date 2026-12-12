'use strict';
// Client half of the Dafny wire alias for the server version. Dafny's client
// listens for `dafnyLanguageServerVersionReceived` (a bare version string).
// The authoritative identity stays solidityLean/serverVersion, awaited by
// startup.cjs; this feature only checks that the alias, when a server sends it,
// is well formed and agrees with that identity, and records it per server.
const method = 'dafnyLanguageServerVersionReceived';
const lengthLimit = 128;
const pattern = /^\d+\.\d+\.\d+(?:[-+][0-9A-Za-z.-]+)?$/;

/** The version a notification carries, or null when it is malformed. */
function parseVersion(params) {
  const value = typeof params === 'string' ? params : params?.version;
  return typeof value === 'string' && value.length <= lengthLimit && pattern.test(value) ? value : null;
}

function activate(_context, services) {
  const log = message => services.output?.appendLine?.(message);
  const state = {identity: services.identity?.serverInfo?.version, received: null, mismatches: 0, malformed: 0};
  let live = true;
  const onIdentity = event => {if (live && typeof event?.serverInfo?.version === 'string') state.identity = event.serverInfo.version;};
  services.service?.on?.('identity', onIdentity);
  services.onNotification(method, params => {
    if (!live) return;
    const version = parseVersion(params);
    if (!version) {state.malformed++; log(`Ignored malformed ${method} notification.`); return;}
    state.received = version;
    if (state.identity && state.identity !== 'unknown' && state.identity !== version) {
      state.mismatches++;
      log(`Server reported version ${version} through ${method}, but its identity is ${state.identity}; keeping the identity.`);
    }
  });
  return {state, dispose() {live = false; services.service?.removeListener?.('identity', onIdentity);}};
}

module.exports = {activate, method, parseVersion};
