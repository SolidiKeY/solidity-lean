'use strict';
// Emits the Dafny wire notification dafny/compilation/status
// {uri, version, status, message?} for every document compilation phase the
// core reports through solidityLean/status. The core notification is sent
// unchanged; this feature only adds the Dafny-shaped packet after it.
//
// Mapping (Dafny CompilationStatus names):
//   compiling                         -> Parsing
//   ready                             -> ResolutionSucceeded
//   error, phase compilation, solc ParserError -> ParsingFailed
//   error, phase compilation, other   -> ResolutionFailed
//   queued (verification admitted)    -> PreparingVerification
// cancelled, running, complete and verification errors are not compilation
// phases and emit nothing. solc parses and resolves in one step, so Resolving
// is never sent: the next packet after Parsing is the outcome.
const method = 'dafny/compilation/status';

function compilationStatus(state, extra = {}) {
  if (state === 'compiling') return {status: 'Parsing'};
  if (state === 'ready') return {status: 'ResolutionSucceeded'};
  if (state === 'queued') return {status: 'PreparingVerification'};
  if (state === 'error' && extra.phase === 'compilation') {
    const message = typeof extra.message === 'string' ? extra.message : undefined;
    return {status: /\bParserError\b/.test(message || '') ? 'ParsingFailed' : 'ResolutionFailed', ...(message ? {message} : {})};
  }
  return null;
}

function register(server) {
  const service = server.service;
  if (!service || typeof service.status !== 'function') throw new Error('Compilation status needs the core document service');
  const original = service.status, own = Object.hasOwn(service, 'status');
  const status = function (doc, state, extra = {}) {
    const result = original.call(this, doc, state, extra);
    const packet = doc && Number.isSafeInteger(doc.version) && typeof doc.uri === 'string' ? compilationStatus(state, extra) : null;
    if (packet) server.notify(method, {uri: doc.uri, version: doc.version, ...packet});
    return result;
  };
  // An own property shadows the prototype method on this service only.
  service.status = status;
  return {dispose() {if (service.status !== status) return; if (own) service.status = original; else delete service.status;}};
}
module.exports = {register, compilationStatus, method};
