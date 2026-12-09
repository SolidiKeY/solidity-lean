/** Structural diagnostics over supplied production artifacts, never U01 admission.
 * No compilation, source rewriting, signature synthesis or oracle inference.
 * Listing rows do not bind compiler/fixture identity: even perfect structural
 * agreement cannot authenticate that the listing used this supplied AST.
 * Signatures are preserved observations, not validated canonical selectors.
 */
import path from 'node:path';
import {createHash} from 'node:crypto';

const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const copy = value => structuredClone(value);
const digestPattern = /^[0-9a-f]{64}$/;
const statuses = new Set(['ready','internal','skip','skipped','excluded','unsupported',
  'notRun','elaborated','proved','refuted','pending','error','possible','impossible','unknown']);
const kinds = new Set(['function','constructor','fallback','receive']);
function need(condition, code) { if (!condition) throw Object.assign(new Error(code), {code}); }
function payload(record) {
  need(record && typeof record.bytesBase64 === 'string', 'missing-source-bytes');
  const bytes = Buffer.from(record.bytesBase64, 'base64');
  need(bytes.toString('base64') === record.bytesBase64 && record.bytes === bytes.length &&
    hash(bytes) === record.sha256, 'source-payload-mismatch');
  return bytes;
}
function artifact(bytes, expected) {
  need(Buffer.isBuffer(bytes) && digestPattern.test(expected), 'missing-artifact-binding');
  need(hash(bytes) === expected, 'artifact-hash-mismatch');
  return JSON.parse(new TextDecoder('utf-8', {fatal:true}).decode(bytes));
}
function span(node, length) {
  need(typeof node.src === 'string' && /^\d+:\d+:\d+$/.test(node.src), 'invalid-source-span');
  const [start, size, unit] = node.src.split(':').map(Number);
  need([start,size,unit,start+size].every(Number.isSafeInteger) && start+size <= length,
    'source-span-out-of-range');
  return {start, size, unit};
}
function checkIds(value, ids = new Set()) {
  if (!value || typeof value !== 'object') return;
  if (value.nodeType && Object.hasOwn(value, 'id')) {
    need(Number.isSafeInteger(value.id) && value.id >= 0 && !ids.has(value.id), 'duplicate-or-invalid-ast-id');
    ids.add(value.id);
  }
  for (const child of Object.values(value)) checkIds(child, ids);
}

/** Original filesystem single-source route only. Checksums bind supplied bytes,
 * not producer authenticity. Unsupported routes and missing artifacts remain
 * unresolved; no declaration count is guessed from source text or listing rows.
 */
export function reconcileSource(selection, observation, {repoRoot}) {
  const result = {inputId:selection.inputId, selection:copy(selection), accepted:false,
    provenanceComplete:false, structuralCoverageComplete:false, sourceDeclarationCount:null,
    declarations:[], auxiliaryObservations:[], unmatchedObservations:[], issues:[],
    producerFailure:copy(observation?.failure ?? null), producerReport:null, compilationHeader:null};
  const issue = (code, detail = {}) => result.issues.push({code, ...detail});
  try {
    need(observation, 'missing-observation');
    if (result.producerFailure !== null) issue('producer-failure');
    // Preserve report failures even when compilation supplied no usable fixture.
    result.producerReport = artifact(observation.reportBytes, observation.reportSha256);
    need(Array.isArray(result.producerReport?.results) && Array.isArray(result.producerReport?.errors),
      'invalid-producer-report');
    if (result.producerReport.errors.length) issue('producer-errors');
    need(selection.status === 'prepared', 'source-not-prepared');
    need(selection.sourceKind === 'solidity-file' && typeof selection.path === 'string' &&
      !selection.archive && !selection.member, 'unsupported-source-route');
    need(selection.declarations === 'all', 'changed-declaration-selection');
    const bytes = payload(selection.raw);
    need(digestPattern.test(selection.expectedHash) && hash(bytes) === selection.expectedHash,
      'selected-source-hash-mismatch');
    need(Array.isArray(selection.sourceUnits) && selection.sourceUnits.length === 1,
      'unsupported-source-unit-count');
    const unit = selection.sourceUnits[0];
    need(unit.name === selection.unitName && unit.name === selection.mainSource &&
      payload(unit).equals(bytes), 'source-unit-mismatch');
    need(path.isAbsolute(repoRoot) && observation.sourcePath === path.resolve(repoRoot, selection.path),
      'source-path-mismatch');
    const fixture = artifact(observation.fixtureBytes, observation.fixtureSha256);
    need(!Object.hasOwn(fixture, 'sourceUnits') && fixture.ast?.nodeType === 'SourceUnit' &&
      Array.isArray(fixture.ast.nodes), 'unsupported-fixture-shape');
    need(fixture.header?.sourceSha256 === selection.expectedHash, 'fixture-source-hash-mismatch');
    result.compilationHeader = copy(fixture.header);
    result.artifactIdentities = {fixtureSha256:observation.fixtureSha256, reportSha256:observation.reportSha256};
    checkIds(fixture.ast);
    const contracts = fixture.ast.nodes.filter(n => n.nodeType === 'ContractDefinition');
    need(new Set(contracts.map(n => n.name)).size === contracts.length, 'ambiguous-contract-name');
    need(selection.contracts === 'all' || (Array.isArray(selection.contracts) && selection.contracts.length > 0 &&
      selection.contracts.every(n => typeof n === 'string' && n.length > 0) &&
      new Set(selection.contracts).size === selection.contracts.length), 'invalid-contract-selection');
    const selected = selection.contracts === 'all' ? contracts : selection.contracts.map(name => {
      const found = contracts.find(n => n.name === name); need(found, 'missing-selected-contract'); return found;
    });
    need(selected.length > 0, 'no-selected-contracts');
    const owners = new Map(), declarations = new Map();
    for (const owner of selected) {
      need(Number.isSafeInteger(owner.id) && typeof owner.name === 'string' && owner.name.length > 0 &&
        Array.isArray(owner.nodes), 'invalid-contract');
      const ownerSpan = span(owner, bytes.length);
      // This route is one ordinary compiler input, whose solc source ID is zero.
      // Multi-unit fixtures need their own delivered producer, never this escape.
      need(ownerSpan.unit === 0, 'foreign-source-unit');
      owners.set(owner.name, owner);
      for (const node of owner.nodes.filter(n => n.nodeType === 'FunctionDefinition')) {
        need(Number.isSafeInteger(node.id) && kinds.has(node.kind), 'invalid-declaration');
        const location = span(node, bytes.length);
        need(location.unit === ownerSpan.unit && location.start >= ownerSpan.start &&
          location.start+location.size <= ownerSpan.start+ownerSpan.size, 'declaration-outside-owner');
        const declaration = {sourceHash:selection.expectedHash, sourceUnit:unit.name,
          contractId:owner.id, contract:owner.name, declarationId:node.id,
          ast:copy(node), observations:[], issues:[]};
        result.declarations.push(declaration);
        declarations.set(`${owner.id}:${node.id}`, declaration);
      }
    }
    result.sourceDeclarationCount = result.declarations.length;
    const seen = new Set();
    for (const row of result.producerReport.results) {
      const reject = code => {issue(code); result.unmatchedObservations.push(copy(row));};
      if (!row || row.source !== observation.sourcePath || row.sourceHash !== selection.expectedHash ||
          !Number.isSafeInteger(row.sourceId) || row.sourceId < -1 ||
          typeof row.function !== 'string' || !row.function || typeof row.signature !== 'string' || !row.signature ||
          !statuses.has(row.status) || typeof row.reason !== 'string' || typeof row.tag !== 'string' ||
          typeof row.invalidSpecification !== 'boolean' || !['solc','clean'].includes(row.reading)) {
        reject('invalid-or-foreign-row'); continue;
      }
      const owner = owners.get(row.contract);
      if (!owner) {reject('unselected-or-unknown-contract'); continue;}
      const key = `${owner.id}:${row.sourceId}`;
      if (seen.has(key)) issue('duplicate-row', {contractId:owner.id, sourceId:row.sourceId});
      seen.add(key);
      const declaration = declarations.get(key);
      if (declaration) {
        declaration.observations.push(copy(row));
        // Match SolcJson.Contract.nameOfFun, including unnamed special kinds.
        const sourceName = declaration.ast.kind === 'function' ? declaration.ast.name : declaration.ast.kind;
        if (sourceName !== row.function)
          issue('function-name-mismatch', {declarationId:row.sourceId});
        continue;
      }
      const member = owner.nodes.find(n => n.id === row.sourceId);
      if (row.sourceId === -1 && row.function === 'constructor' &&
          !owner.nodes.some(n => n.nodeType === 'FunctionDefinition' && n.kind === 'constructor'))
        result.auxiliaryObservations.push({kind:'synthesized-constructor', row:copy(row)});
      else if (member?.nodeType === 'VariableDeclaration' && member.stateVariable === true &&
          member.visibility === 'public' && member.name === row.function)
        result.auxiliaryObservations.push({kind:'public-getter', row:copy(row)});
      else reject('non-direct-or-unknown-declaration');
    }
    for (const declaration of result.declarations) {
      if (declaration.observations.length !== 1) {
        const code = declaration.observations.length ? 'ambiguous-declaration-rows' : 'missing-declaration-row';
        declaration.issues.push(code); issue(code, {declarationId:declaration.declarationId});
      }
    }
    result.structuralCoverageComplete = result.issues.length === 0;
  } catch (error) {issue(error.code ?? 'invalid-artifact', {message:String(error.message)});}
  return result;
}

/** Keep every prepared source and every supplied attempt, including duplicates.
 * This is not a trusted reconstruction of the approved selection or its manifest.
 */
export function reconcileSelections(preparation, observations, options) {
  need(Array.isArray(preparation.records) && Array.isArray(observations), 'invalid-reconciliation-input');
  const ids = preparation.records.map(r => r.inputId);
  const issues = [];
  if (new Set(ids).size !== ids.length) issues.push('duplicate-selected-input');
  const hasInputId = o => o !== null && typeof o === 'object' && !Array.isArray(o) &&
    typeof o.inputId === 'string' && o.inputId.length > 0;
  if (observations.some(o => !hasInputId(o))) issues.push('invalid-observation-identity');
  const inputs = preparation.records.map(selection => {
    const attempts = observations.filter(o => hasInputId(o) && o.inputId === selection.inputId);
    return {inputId:selection.inputId, selection:copy(selection),
      issues:attempts.length === 1 ? [] : ['missing-or-ambiguous-observation'],
      attempts:(attempts.length ? attempts : [undefined]).map(o => reconcileSource(selection, o, options))};
  });
  const unmatchedInputs = observations.filter(o => !hasInputId(o) || !ids.includes(o.inputId)).map(copy);
  return {kind:'u01-declaration-reconciliation', accepted:false, provenanceComplete:false,
    declarationInventoryComplete:false, structuralCoverageComplete:false,
    preparationErrors:copy(preparation.errors ?? []), unexpandedGroups:copy(preparation.unexpandedGroups ?? []),
    issues, inputs, unmatchedInputs};
}
