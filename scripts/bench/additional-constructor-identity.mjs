/** H5711 constructor consumer bindings only. No producer, skip override or proof.
 * The caller must independently verify the complete input/dependency registry.
 * Digests bind supplied bytes and records; they do not prove compiler correctness,
 * formula reconstruction, exact-goal agreement, axiom audits or suite acceptance.
 */
import {createHash} from 'node:crypto';
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const digest = value => typeof value === 'string' && /^[0-9a-f]{64}$/.test(value);
const text = value => typeof value === 'string' && value.length > 0;
const plain = value => value !== null && typeof value === 'object' &&
  [Object.prototype, null].includes(Object.getPrototypeOf(value));
const need = (ok, message) => {if (!ok) throw new Error(message);};
const SOURCE = '4c4ec559d94bbe6bc02900964a074496f37e2c0b8f5bb49a4f632140658cba0c';
const SIGNATURE = 'constructor(string,string,uint8)';
const selectorFields = ['requestVersion','sourceId','function','signature','obligationKind','obligationVersion','reading'];
function dataKeys(value) {
  const keys = Reflect.ownKeys(value).filter(key=>!(Array.isArray(value) && key === 'length'));
  need(keys.every(key=>typeof key === 'string'), 'symbol identity field');
  need(keys.every(key=>{
    const descriptor = Object.getOwnPropertyDescriptor(value,key);
    return descriptor.enumerable && Object.hasOwn(descriptor,'value');
  }), 'non-data JSON field');
  return keys;
}
function exact(value, fields) {
  need(plain(value) && dataKeys(value).length === fields.length &&
    fields.every(key => Object.hasOwn(value,key)), 'unexpected or missing identity fields');
}

/** Sorted-key JSON, without coercion of undefined, nonfinite numbers or cycles. */
export function canonicalJson(value) {
  const active = new Set();
  function encode(item) {
    if (item === null || typeof item === 'string' || typeof item === 'boolean') return JSON.stringify(item);
    if (typeof item === 'number') {need(Number.isFinite(item), 'nonfinite JSON'); return JSON.stringify(item);}
    need(Array.isArray(item) || plain(item), 'non-JSON identity');
    need(!active.has(item), 'cyclic identity'); active.add(item);
    const keys = dataKeys(item);
    let encoded;
    if (Array.isArray(item)) {
      need(keys.length === item.length && keys.every((key,i)=>key === String(i)), 'non-dense JSON array');
      encoded = '['+Array.from(item,encode).join(',')+']';
    } else encoded = '{'+keys.sort().map(key=>JSON.stringify(key)+':'+encode(item[key])).join(',')+'}';
    active.delete(item); return encoded;
  }
  return encode(value);
}

export function validateAdditionalSelector(request) {
  exact(request,selectorFields);
  need(request.requestVersion === 2 && request.obligationVersion === 1 &&
    request.obligationKind === 'erc20-constructor-initialization' &&
    request.function === 'constructor' && request.signature === SIGNATURE && request.reading === 'solc' &&
    Number.isSafeInteger(request.sourceId) && request.sourceId >= 0, 'wrong additional constructor selector');
  return JSON.parse(canonicalJson(request));
}

function inputIdentity(input, request) {
  exact(input,['sourceUnit','sourceHash','contract','sourceId','signature','compilerSha256',
    'compilationSha256','fixtureSha256']);
  need(text(input.sourceUnit) && input.sourceHash === SOURCE && input.contract === 'ERC20' &&
    input.sourceId === request.sourceId && input.signature === SIGNATURE &&
    ['compilerSha256','compilationSha256','fixtureSha256'].every(key=>digest(input[key])), 'wrong frozen input identity');
}
function dependencies(entries) {
  need(Array.isArray(entries) && entries.length > 0, 'complete dependency registry required');
  const seen = new Set();
  for (const entry of entries) {
    exact(entry,['name','sha256']);
    need(text(entry.name) && digest(entry.sha256) && !seen.has(entry.name), 'invalid or duplicate dependency');
    seen.add(entry.name);
  }
  return Object.fromEntries(entries.map(entry=>[entry.name,entry.sha256]));
}

function ordinaryIdentity(ordinaryRow, input, request) {
  need(plain(ordinaryRow) && ordinaryRow.status === 'skipped' && ordinaryRow.tag === 'skip' &&
    ordinaryRow.sourceHash === input.sourceHash && ordinaryRow.contract === input.contract &&
    ordinaryRow.sourceId === request.sourceId && ordinaryRow.signature === request.signature &&
    ordinaryRow.function === request.function && ordinaryRow.reading === request.reading, 'ordinary skip identity mismatch');
}
function frozenJson(value) {
  const copy = JSON.parse(canonicalJson(value));
  function freeze(item) {
    if (item && typeof item === 'object') {Object.values(item).forEach(freeze); Object.freeze(item);}
    return item;
  }
  return freeze(copy);
}

/** Internal consumer representation of the approved canonical record. Both modes
 * use this same record. expectedInput/expectedDependencies must come from an
 * independent complete registry, not be copied from an untrusted response.
 * Ordinary dispatch and its cache keys are not changed by this module.
 */
export function bindAdditionalFormula({request, input, ordinaryRow, formulaDeclaration, formulaBytes,
    dependencyEntries}, {expectedInput, expectedDependencies}) {
  request = validateAdditionalSelector(request); inputIdentity(input,request);
  inputIdentity(expectedInput,request);
  need(canonicalJson(input) === canonicalJson(expectedInput), 'input identity mismatch');
  ordinaryIdentity(ordinaryRow,input,request);
  need(typeof formulaDeclaration === 'string' && formulaDeclaration.split('.').length > 1 && formulaDeclaration.split('.').every(text),
    'qualified formula declaration required');
  need(Buffer.isBuffer(formulaBytes) && formulaBytes.length > 0, 'formula artifact required');
  const imports = dependencies(dependencyEntries), registered = dependencies(expectedDependencies);
  need(canonicalJson(imports) === canonicalJson(registered), 'dependency registry mismatch');
  const record = JSON.parse(canonicalJson({schemaVersion:1,recipeVersion:1,selector:request,
    formulaDeclaration,formulaFileSha256:sha(formulaBytes),inputIdentity:input,dependencies:imports}));
  return Object.freeze({record,formulaArtifactIdentity:sha(canonicalJson(record)),ordinaryRow:frozenJson(ordinaryRow),accepted:false});
}

/** Distinct versioned key for the additional route; never an ordinary sourceId key. */
export function additionalRequestKey(request, binding, verification) {
  request = validateAdditionalSelector(request);
  need(['native','certified'].includes(verification), 'unknown verification mode');
  need(binding?.accepted === false && digest(binding.formulaArtifactIdentity) &&
    sha(canonicalJson(binding.record)) === binding.formulaArtifactIdentity &&
    canonicalJson(binding.record.selector) === canonicalJson(request), 'changed formula binding');
  ordinaryIdentity(binding.ordinaryRow,binding.record.inputIdentity,request);
  return 'u01-additional-v2:'+sha(canonicalJson({selector:request,verification,
    formulaArtifactIdentity:binding.formulaArtifactIdentity}));
}

/** Validate the proposed additional native row, not its logical truth. Ordinary
 * skipped rows remain separate. Certified theorem/audit acceptance is deliberately
 * absent; it requires the exact-goal theorem and existing independent axiom audit.
 */
export function validateAdditionalNativeRow(row, request, binding) {
  additionalRequestKey(request,binding,'native');
  const required = [...selectorFields,'ordinaryStatus','ordinaryTag','formulaDeclaration',
    'formulaArtifactIdentity','verification','status'];
  const allowed = new Set([...required,'reason','elapsedMs','counterexample']);
  need(plain(row) && required.every(key=>Object.hasOwn(row,key)) &&
    dataKeys(row).every(key=>allowed.has(key)), 'unexpected or missing native response fields');
  // Reject nested accessors and non-JSON values before reading witness fields.
  canonicalJson(row);
  need(selectorFields.every(key=>row[key] === request[key]) && row.ordinaryStatus === 'skipped' &&
    row.ordinaryTag === 'skip' && row.formulaDeclaration === binding.record.formulaDeclaration &&
    row.formulaArtifactIdentity === binding.formulaArtifactIdentity && row.verification === 'native', 'native binding mismatch');
  need(['proved','refuted','pending','unsupported','skipped','error'].includes(row.status), 'unknown native status');
  if (Object.hasOwn(row,'reason')) need(typeof row.reason === 'string','invalid reason');
  if (Object.hasOwn(row,'elapsedMs')) need(row.elapsedMs === null ||
    (typeof row.elapsedMs === 'number' && Number.isFinite(row.elapsedMs) && row.elapsedMs >= 0), 'invalid elapsed time');
  if (row.status === 'refuted' || Object.hasOwn(row,'counterexample'))
    need(plain(row.counterexample) && row.counterexample.certified === false,'uncertified witness required');
  return {row:structuredClone(row),ordinaryRow:structuredClone(binding.ordinaryRow),accepted:false};
}
