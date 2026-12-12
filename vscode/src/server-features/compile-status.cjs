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
//   running, complete, cancelled, verification error, while the document
//   has a current compilation         -> ResolutionSucceeded (closes the
//                                        PreparingVerification phase)
// A cancelled document without a compilation has no Dafny status; the client
// drops its entry on the core cancelled status instead. solc parses and
// resolves in one step, so Resolving is never sent. An analysis that succeeds
// without a core ready status (a recompile that keeps an earlier report)
// still closes Parsing with ResolutionSucceeded.
const method = 'dafny/compilation/status';

function compilationStatus(state, extra = {}, compiled = false) {
  if (compiled && (['running', 'complete', 'cancelled'].includes(state) || state === 'error' && extra.phase !== 'compilation')) return {status: 'ResolutionSucceeded'};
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
  const analyze = service.analyze, ownAnalyze = Object.hasOwn(service, 'analyze');
  const last = new Map();
  const send = (doc, packet) => {
    const previous = last.get(doc.uri);
    if (previous && previous.version === doc.version && previous.status === packet.status && previous.message === packet.message) return;
    last.set(doc.uri, {version: doc.version, status: packet.status, message: packet.message});
    server.notify(method, {uri: doc.uri, version: doc.version, ...packet});
  };
  const status = function (doc, state, extra = {}) {
    const result = original.call(this, doc, state, extra);
    if (!doc || !Number.isSafeInteger(doc.version) || typeof doc.uri !== 'string') return result;
    const packet = compilationStatus(state, extra, !!doc.compiled && doc.index !== null && doc.index !== undefined);
    if (packet) send(doc, packet);
    else if (state === 'cancelled') last.delete(doc.uri);
    return result;
  };
  const analyzed = function (doc, ...rest) {
    const version = doc?.version, promise = analyze.call(this, doc, ...rest);
    if (promise && typeof promise.then === 'function') promise.then(() => {
      const previous = last.get(doc.uri);
      if (this.docs?.get(doc.uri) === doc && doc.version === version && doc.compiled && previous?.version === version && previous.status === 'Parsing') send(doc, {status: 'ResolutionSucceeded'});
    }, () => {});
    return promise;
  };
  // Own properties shadow the prototype methods on this service only.
  service.status = status;
  service.analyze = analyzed;
  const restore = (name, wrapper, previous, wasOwn) => {if (service[name] !== wrapper) return; if (wasOwn) service[name] = previous; else delete service[name];};
  return {dispose() {restore('status', status, original, own); restore('analyze', analyzed, analyze, ownAnalyze); last.clear();}};
}
module.exports = {register, compilationStatus, method};
