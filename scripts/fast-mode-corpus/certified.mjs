/** Draft certified frontend orchestration. Caller owns repository writer lock,
 * builds all inputs first, and snapshots sources/artifacts across these calls.
 * `readings` must be discovered independently with #fast_readings for ready rows.
 */
import {execFileSync} from 'node:child_process';
import {mkdtempSync,readFileSync,rmSync,writeFileSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {wrapper,validateContract} from './wrappers.mjs';
import {getterIdentity,getterWrapper} from './getter-wrapper.mjs';

const validVerdicts = new Set(['proved','refuted','pending','unsupported','excluded','skipped','skip','internal']);
const readyVerdicts = new Set(['proved','refuted','pending','unsupported']);
const standardAxioms = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const fail = message => { throw new Error(`certified corpus: ${message}`); };
const identityKeys = ['sourceId','function','signature','tag','invalidSpecification'];
const listingStatus = row => row.status !== 'elaborated' ? row.status :
  row.tag === 'skip' || row.tag === 'internal' ? row.tag :
  ['diamond','box','specified'].includes(row.tag) ? 'ready' : 'unsupported';

/** Reconcile listing with independent Lean inventory, preserving report index. */
export function validateListing(contract, rows) {
  validateContract(contract);
  if (!Array.isArray(rows)) fail('listing is not an array');
  const expected = contract.hasReport ? contract.report.map(row => {
    if (!Array.isArray(row.params) || row.params.some(p => !Array.isArray(p) || p.length !== 2 || p.some(v => typeof v !== 'string')) ||
        typeof row.sourceName !== 'string' || typeof row.sourceSignature !== 'string' || typeof row.status !== 'string' || typeof row.tag !== 'string')
      fail('invalid imported metadata');
    const name = row.sourceName || row.name;
    return {sourceId:row.sourceId, function:name, signature:row.sourceSignature || `${name}(${row.params.map(p=>p[1]).join(',')})`, tag:row.tag, status:listingStatus(row)};
  }) : [
    ...contract.functions.map((row,index)=>({sourceId:index+1,function:row.name,tag:row.skip?'skip':'specified',status:row.skip?'skip':'ready'})),
    ...(contract.constructor ? [{sourceId:-1,function:'constructor'}] : [])
  ];
  if (rows.length !== expected.length) fail('listing count differs from inventory');
  const seen = new Set();
  rows.forEach((row,i)=>{
    if (!row || typeof row !== 'object' || !Number.isSafeInteger(row.sourceId) || seen.has(row.sourceId) ||
        typeof row.function !== 'string' || !row.function || typeof row.signature !== 'string' || !row.signature ||
        typeof row.tag !== 'string' || typeof row.status !== 'string' || typeof row.invalidSpecification !== 'boolean' ||
        !['solc','clean'].includes(row.reading)) fail(`invalid listing row ${i}`);
    for (const [key,value] of Object.entries(expected[i])) if (row[key] !== value) fail(`inventory identity mismatch at ${i}: ${key}`);
    if (!contract.hasReport && row.sourceId === -1 && !['skip','specified'].includes(row.tag)) fail('invalid constructor tag');
    if (!contract.hasReport && row.sourceId === -1 && row.status !== (row.tag === 'skip' ? 'skip' : 'ready')) fail('invalid constructor status');
    seen.add(row.sourceId);
  });
  return rows;
}

/** Actual child process; no shell, no fallback. Treat any failure as fatal. */
export function leanExecutor({root,timeoutMs = 300000}) {
  if (resolve(root) !== root || !Number.isSafeInteger(timeoutMs) || timeoutMs < 1) fail('invalid executor settings');
  return ({source}) => execFileSync('lake', ['--quiet','--no-build','lean',source,'--','-j1','--tstack=131072'], {
    cwd:root,env:{...process.env,LEAN_NUM_THREADS:'1'},timeout:timeoutMs,
    encoding:'utf8',stdio:['ignore','pipe','pipe'],maxBuffer:64*1024*1024,
  });
}

/** `execute` is injectable for tests; real caller uses leanExecutor and writer lock. */
export function createCertifiedRunner({scratchParent,execute}) {
  if (typeof scratchParent !== 'string' || resolve(scratchParent) !== scratchParent || typeof execute !== 'function')
    fail('invalid runner configuration');
  function invoke(contract,request,modelName) {
    const scratch = mkdtempSync(join(scratchParent,'certified-'));
    try {
      const source = join(scratch,'Case.lean'), output = join(scratch,'result.json');
      const lean = modelName === undefined ? wrapper(contract,{...request,output}) : getterWrapper(contract,modelName,{...request,output});
      writeFileSync(source,lean);
      // On a thrown error/timeout, ignore a partial checkpoint even if present.
      execute({source,output,request,contract,modelName});
      let rows;
      try { rows = JSON.parse(readFileSync(output,'utf8')); } catch (error) { fail(`missing or invalid output: ${error.message}`); }
      if (!Array.isArray(rows)) fail('Lean output is not an array');
      return rows;
    } finally { rmSync(scratch,{recursive:true,force:true}); }
  }
  function list(contract) {
    if (!contract.hasReport && !contract.constructor && contract.functions.length === 0)
      return validateListing(contract, []);
    return validateListing(contract,invoke(contract,{mode:'listing'}));
  }
  function check(contract,listing,readings) {
    validateListing(contract,listing);
    if (!(readings instanceof Map)) fail('independent readings are required');
    const ready = new Set(listing.filter(row=>row.status==='ready').map(row=>row.sourceId));
    if (readings.size !== ready.size || [...ready].some(id=>!readings.has(id))) fail('incomplete or unexpected readings');
    return listing.map((_,index)=>one(contract,listing,readings,index));
  }
  function checkOne(contract,listing,readings,index) {
    validateListing(contract,listing);
    if (!(readings instanceof Map) || !Number.isSafeInteger(index) || index < 0 || index >= listing.length)
      fail('invalid single-function request');
    const ready = new Set(listing.filter(row=>row.status==='ready').map(row=>row.sourceId));
    if ([...readings.keys()].some(id=>!ready.has(id)) ||
        (listing[index].status==='ready' && !readings.has(listing[index].sourceId)))
      fail('missing selected or unexpected reading');
    return one(contract,listing,readings,index);
  }
  function one(contract,listing,readings,index) {
      const expected = listing[index];
      const reading = expected.status==='ready' ? readings.get(expected.sourceId) : 'solc';
      if (!['solc','clean'].includes(reading) || (expected.tag === 'specified' && reading !== 'solc')) fail(`invalid reading for ${expected.function}`);
      const request = {mode:'certified',index:contract.hasReport?index:0,
        ...(!contract.hasReport?{sourceId:expected.sourceId}:{})};
      const rows = invoke(contract,request);
      if (rows.length !== 1) fail(`expected one verdict for ${expected.function}`);
      const row = rows[0];
      return validateVerdict(expected,row,reading);
  }
  // Use the same exact verdict and witness checks for ordinary and synthetic rows.
  function validateVerdict(expected,row,reading) {
      if (!row || typeof row !== 'object' || identityKeys.some(key=>row[key] !== expected[key]) || row.reading !== reading)
        fail(`verdict identity or reading mismatch for ${expected.function}`);
      if (!validVerdicts.has(row.status) || (expected.status === 'ready' && !readyVerdicts.has(row.status)) ||
          (expected.status !== 'ready' && row.status !== expected.status))
        fail(`invalid verdict for ${expected.function}: ${row.status}${typeof row.reason === 'string' && row.reason ? `: ${row.reason}` : ''}`);
      if (row.status === 'refuted') {
        const witness = row.counterexample;
        if (row.tag !== 'specified' || row.reading !== 'solc' || !witness || typeof witness !== 'object' ||
            Array.isArray(witness) || witness.certified !== true || witness.goalKind !== 'fmlValid' ||
            typeof witness.certificateDeclaration !== 'string' || !witness.certificateDeclaration.endsWith('.refuted') ||
            !Array.isArray(witness.arguments) || !Array.isArray(witness.axioms) ||
            witness.axioms.some(axiom => !standardAxioms.has(axiom)))
          fail(`invalid certified refutation for ${expected.function}`);
      } else if (Object.hasOwn(row, 'counterexample')) fail(`unexpected witness for ${expected.function}`);
      if (typeof row.reason !== 'string' || Object.hasOwn(row,'verification')) fail(`unexpected verdict metadata for ${expected.function}`);
      return {...row,verification:'certified'};
  }
  function validateGetterListing(contract,modelName,rows,marked) {
    const getter = getterIdentity(contract,modelName);
    if (!Array.isArray(rows) || rows.length !== 1) fail('getter listing must contain exactly one row');
    const row = rows[0];
    if (!row || typeof row !== 'object' || row.sourceId !== getter.sourceId ||
        row.function !== getter.sourceName || row.signature !== getter.sourceSignature ||
        row.tag !== 'specified' || row.status !== 'ready' || row.reading !== 'solc' ||
        row.invalidSpecification !== false || (marked && row.obligationKind !== 'synthetic-getter'))
      fail('getter listing identity mismatch');
    return rows;
  }
  function listGetter(contract,modelName) {
    const rows = invoke(contract,{mode:'listing'},modelName);
    validateGetterListing(contract,modelName,rows,false);
    return rows.map(row=>({...row,obligationKind:'synthetic-getter'}));
  }
  function checkGetter(contract,modelName,listing,readings) {
    validateGetterListing(contract,modelName,listing,true);
    const expected = listing[0];
    if (!(readings instanceof Map) || readings.size !== 1 || readings.get(expected.sourceId) !== 'solc')
      fail('getter requires its own solc reading');
    const rows = invoke(contract,{mode:'certified',sourceId:expected.sourceId,index:0},modelName);
    if (rows.length !== 1) fail(`expected one verdict for ${expected.function}`);
    return {...validateVerdict(expected,rows[0],'solc'),obligationKind:'synthetic-getter'};
  }
  return {list,check,checkOne,listGetter,checkGetter};
}
