/** Prepare Lean frontend requests for a benchmark contract. */
const pathName = /^[A-Za-z_][A-Za-z0-9_]*$/;
const functionName = /^[A-Za-z_$][A-Za-z0-9_$]*$/;
function leanName(name) {
  if (typeof name !== 'string' || !name.split('.').every(part => pathName.test(part)))
    throw new Error(`invalid Lean identifier: ${JSON.stringify(name)}`);
  // Quoting each validated component also handles Lean reserved words.
  return name.split('.').map(part => `«${part}»`).join('.');
}
function leanString(value) {
  if (typeof value !== 'string' || /[\x00-\x1f\x7f]/.test(value))
    throw new Error('invalid Lean string');
  return JSON.stringify(value);
}
function nat(value) {
  if (!Number.isSafeInteger(value) || value < 0) throw new Error('expected natural index');
  return String(value);
}
function idsText(ids) {
  if (!Array.isArray(ids) || !ids.length || ids.some(id => !Number.isSafeInteger(id) || (id <= 0 && id !== -1)) || new Set(ids).size !== ids.length)
    throw new Error('invalid source IDs');
  return leanString(JSON.stringify(ids));
}
export function validateContract(contract) {
  if (!contract || typeof contract !== 'object' || typeof contract.hasReport !== 'boolean' ||
      typeof contract.constructor !== 'boolean' || !Array.isArray(contract.functions) || !Array.isArray(contract.report))
    throw new Error('malformed contract');
  const module = leanName(contract.module), name = leanName(contract.contract);
  if (!contract.module.startsWith('Solidity.Examples.Benchmark.'))
    throw new Error('contract outside its benchmark module');
  const names = new Set();
  for (const f of contract.functions) {
    if (!f || typeof f.name !== 'string' || !functionName.test(f.name) || typeof f.skip !== 'boolean' || names.has(f.name) || f.name === 'constructor')
      throw new Error('invalid or duplicate handwritten function');
    names.add(f.name);
  }
  if (!contract.hasReport && contract.report.length) throw new Error('unexpected existing report');
  if (contract.hasReport) {
    const ids = new Set();
    for (const row of contract.report) {
      if (!row || !Number.isSafeInteger(row.sourceId) || (row.sourceId <= 0 && row.sourceId !== -1) ||
          ids.has(row.sourceId) || typeof row.name !== 'string' || !functionName.test(row.name))
        throw new Error('invalid or duplicate imported report row');
      ids.add(row.sourceId);
    }
  }
  return {module, name};
}
export function syntheticReport(contract, sourceId) {
  const {name} = validateContract(contract);
  if (contract.hasReport) {
    if (sourceId !== undefined) throw new Error('cannot filter an imported report');
    return '';
  }
  if (sourceId !== undefined && (!Number.isSafeInteger(sourceId) ||
      (sourceId === -1 ? !contract.constructor : sourceId < 1 || sourceId > contract.functions.length)))
    throw new Error('unknown selected source ID');
  const selected = sourceId === undefined ? '' : `.filter (fun row => row.sourceId == (${sourceId} : Int))`;
  // A non-elaborated sentinel forces the existing frontend tail classifier to
  // solc before it looks for imported C.f program constants. Handwritten
  // specified obligations use solc in either case; this row is never selected.
  const sentinel = '[{ name := "__corpus_tail_sentinel", sourceId := 0, tag := .skip, params := [], status := .unsupported, reason := "synthetic tail classification" }] ++ '; 
  return `def ${name}.report : List Solidity.Frontend.ImportRow :=\n` +
    `  ${sentinel}((${name}.funs.zipIdx.map fun (entry, index) =>\n` +
    `    { name := entry.1, sourceId := Int.ofNat (index + 1),\n` +
    `      tag := if entry.2.spec.skip then .skip else .specified,\n` +
    `      params := entry.2.params.map (fun (n, t) => (n, reprStr t)),\n` +
    `      status := .elaborated, reason := "" }) ++\n` +
    `  (match ${name}.ctor with\n` +
    `   | none => []\n` +
    `   | some ctor => [{ name := "constructor", sourceId := -1, tag := if ctor.spec.skip then .skip else .specified, params := ctor.params.map (fun (n, t) => (n, reprStr t)), status := .elaborated, reason := "" }]))${selected}\n`;
}
export function wrapper(contract, request) {
  const {module, name} = validateContract(contract);
  if (!request || typeof request !== 'object') throw new Error('missing request');
  const mode = request.mode;
  let imports, command;
  switch (mode) {
    case 'native':
      imports = 'Solidity.Tools.FastMode.Engine'; command = `#fast_export ${name}`; break;
    case 'listing':
      imports = 'Solidity.Frontend.Testing'; command = `#solkey_test ${name}${contract.hasReport ? '' : ' from 1'} listing to ${leanString(request.output)}`; break;
    case 'certified':
      imports = 'Solidity.Frontend.Testing'; command = `#solkey_test ${name} from ${nat(contract.hasReport ? request.index : request.index + 1)} count 1 counterexamples to ${leanString(request.output)}`; break;
    case 'readings':
      imports = 'Solidity.Tools.FastMode.Meta'; command = `#fast_readings ${name} ids ${idsText(request.ids)} to ${leanString(request.output)}`; break;
    case 'extended':
      imports = 'Solidity.Tools.FastMode.Meta'; command = `#fast_meta ${name} ids ${idsText(request.ids)} to ${leanString(request.output)}`; break;
    default: throw new Error('invalid wrapper mode');
  }
  const fullReport = request.fullReport === true;
  if (fullReport && (mode !== 'native' || contract.hasReport)) throw new Error('full report is only for handwritten native export');
  const selected = !contract.hasReport && mode !== 'listing' && !fullReport ? request.sourceId : undefined;
  if (!contract.hasReport && mode !== 'listing' && !fullReport && selected === undefined)
    throw new Error('handwritten verification requires a selected source ID');
  if (selected !== undefined && (mode === 'extended' || mode === 'readings') &&
      (request.ids.length !== 1 || request.ids[0] !== selected))
    throw new Error('selected handwritten report requires exactly its own source ID');
  if (selected !== undefined && mode === 'certified' && request.index !== 0)
    throw new Error('selected handwritten report has index zero');
  return `import ${module}\nimport ${leanName(imports)}\n\n${syntheticReport(contract, selected)}\n${command}\n`;
}
