'use strict';
const {fileURLToPath} = require('node:url');
const {failure, cancellable} = require('../rpc.cjs');
const projects = require('../project.cjs');

// Refinement navigation. Solidity refines a declaration by overriding it, so the
// compiler's own override and linearization facts are the only authority here:
//   refined   the declarations the selected one overrides or inherits from
//             (baseFunctions, baseModifiers, linearizedBaseContracts), nearest first;
//   refining  the declarations that override or inherit from the selected one; a dependent
//             workspace file that does not compile is skipped and named in the server log.
// Wire request: solidityLean/navigation/refinement
//   {textDocument:{uri,version},position,direction:'refined'|'refining'}
//   -> [{uri,range,name,kind,container}], range being the declaration's name.
// Library ("standard library") sources are ordinary project files reached through
// includePaths and remappings; they need no virtual document and are answered with
// their own file URI, here and by textDocument/definition.
// The request is read-only, never answers from historical lookup data, and refuses
// a document, project or configuration that changed while it ran.
const METHOD = 'solidityLean/navigation/refinement';
const directions = new Set(['refined', 'refining']);
const refinable = new Set(['ContractDefinition', 'FunctionDefinition', 'ModifierDefinition', 'VariableDeclaration']);
const validPosition = p => Number.isSafeInteger(p?.line) && Number.isSafeInteger(p?.character) && p.line >= 0 && p.character >= 0;

// Direct compiler-recorded bases of one declaration, nearest first.
function bases(index, node) {
  const ids = node.nodeType === 'ContractDefinition' ? (node.linearizedBaseContracts || []).slice(1)
    : node.nodeType === 'ModifierDefinition' ? node.baseModifiers || [] : node.baseFunctions || [];
  return ids.map(id => index.declarations.get(id)).filter(Boolean);
}
// Every declaration `node` refines: breadth first, so nearer bases come first.
function refined(index, node) {
  const seen = new Set([node]), queue = [node], result = [];
  while (queue.length) for (const base of bases(index, queue.shift())) if (!seen.has(base)) { seen.add(base); queue.push(base); result.push(base); }
  return result;
}
// Every declaration of this index that refines `node`, in compiler node order.
function refining(index, node) {
  return [...index.declarations.values()].filter(candidate => candidate !== node && refined(index, candidate).includes(node));
}
function describe(index, node, fallbackUri) {
  const location = index.location(node);
  if (!location.range) return null;
  let parent = index.parents.get(node);
  while (parent && parent.nodeType !== 'ContractDefinition') parent = index.parents.get(parent);
  return {uri: location.uri || fallbackUri, range: location.range, name: node.name || node.kind || '', kind: node.nodeType, container: parent?.name || ''};
}
const key = item => JSON.stringify([item.uri, item.range]);

function createHandler(service) {
  return async (params, id) => {
    const controller = new AbortController(), signal = controller.signal;
    service.requests.set(id, controller);
    try {
      const ref = params?.textDocument, doc = service.docs.get(ref?.uri);
      if (!directions.has(params?.direction) || !validPosition(params?.position)) throw failure('Invalid refinement navigation request', -32602);
      if (!doc || !Number.isSafeInteger(ref.version) || ref.version !== doc.version) throw failure('Document content changed', -32801);
      const version = doc.version, text = doc.text, generation = service.generation, settings = service.settings;
      const current = () => {
        if (signal.aborted) throw failure('Request cancelled', -32800);
        if (service.docs.get(doc.uri) !== doc || !service.current(doc, version, generation) || doc.text !== text || service.settings !== settings) throw failure('Document content changed', -32801);
      };
      current();
      // A failed compilation has no refinement facts; never fall back to outdated data.
      try { await cancellable(service.analyze(doc), signal); } catch (error) { if ([-32800, -32801].includes(error.code)) throw error; }
      current();
      const index = doc.index, target = index?.occurrence(params.position)?.declaration;
      if (!target || !refinable.has(target.nodeType)) return [];
      const identity = describe(index, target, doc.uri);
      if (!identity) return [];
      const found = (params.direction === 'refined' ? refined(index, target) : refining(index, target)).map(node => describe(index, node, doc.uri)).filter(Boolean);
      // Refining declarations usually live in files that import this one, which this
      // document's own compilation never saw: ask every dependent workspace root.
      if (params.direction === 'refining' && service.settings.projectRoot) {
        const indices = await service.workspaceIndices(signal, {target: identity.uri});
        indices.validate?.(); current();
        // Indexing re-analyses this document; facts captured from a replaced index are stale.
        if (doc.index !== index) throw failure('Document content changed', -32801);
        for (const {index: other} of indices) {
          const same = [...other.declarations.values()].find(node => { const location = other.location(node); return location.range && key({uri: location.uri, range: location.range}) === key(identity); });
          if (same) found.push(...refining(other, same).map(node => describe(other, node)).filter(item => item?.uri));
        }
        if (indices.some(({project}) => project && !projects.current(project, service.projectDocuments()))) throw failure('Workspace changed', -32801);
      }
      current();
      const sorted = [...new Map(found.filter(item => key(item) !== key(identity)).map(item => [key(item), item])).values()];
      // Workspace roots are visited in directory order; keep the answer independent of it.
      if (params.direction !== 'refining') return sorted;
      const paths = new Map(sorted.map(item => [item, projects.identity(fileURLToPath(item.uri))]));
      return sorted.sort((a, b) => paths.get(a).localeCompare(paths.get(b)) || a.range.start.line - b.range.start.line || a.range.start.character - b.range.start.character);
    } finally { service.requests.delete(id); }
  };
}
function register(server) { server.onRequest(METHOD, createHandler(server.service)); }
module.exports = {register, createHandler, METHOD, refined, refining};
