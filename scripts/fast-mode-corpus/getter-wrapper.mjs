/** Temporary frontend requests for an imported modeled public getter.
 * The report states a synthetic specification obligation over the modeled
 * getter; it is not an original imported source-obligation report row.
 */
import {validateContract} from './wrappers.mjs';

const identifier = /^[A-Za-z_$][A-Za-z0-9_$]*$/;
const signatureChars = /^[A-Za-z0-9_$(),\[\]]+$/;
const fail = message => { throw new Error(`getter wrapper: ${message}`); };
function string(value) {
  if (typeof value !== 'string' || /[\x00-\x1f\x7f]/.test(value)) fail('invalid Lean string');
  return JSON.stringify(value);
}
function validSignature(name, signature) {
  if (typeof signature !== 'string' || !signatureChars.test(signature) || !signature.startsWith(`${name}(`)) return false;
  const stack = [];
  const suffix = signature.slice(name.length);
  for (const [index, ch] of [...suffix].entries()) {
    if (ch === '(' || ch === '[') stack.push(ch);
    else if (ch === ')' || ch === ']') {
      if (stack.pop() !== (ch === ')' ? '(' : '[')) return false;
      if (!stack.length && index !== suffix.length - 1) return false;
    }
  }
  return stack.length === 0 && signature.endsWith(')');
}
/** Select solely from inventory metadata, never from a caller-provided identity. */
export function getterIdentity(contract, modelName) {
  const parsed = validateContract(contract);
  if (!contract.hasReport || typeof modelName !== 'string' || !identifier.test(modelName)) fail('requires an imported modeled getter');
  const matches = contract.functions.filter(f => f.name === modelName);
  if (matches.length !== 1) fail('unknown or ambiguous modeled getter');
  const getter = matches[0], source = getter.sourceDecl;
  if (getter.skip || !source || source.getter !== true || !Number.isSafeInteger(source.declaration) || source.declaration <= 0 ||
      typeof source.name !== 'string' || !identifier.test(source.name) || !validSignature(source.name, source.signature))
    fail('getter has no valid retained source identity');
  if (contract.functions.filter(f => f.sourceDecl?.declaration === source.declaration).length !== 1 ||
      contract.functions.filter(f => f.sourceDecl?.getter && f.sourceDecl.signature === source.signature).length !== 1 ||
      contract.report.some(r => r.sourceId === source.declaration || r.name === modelName || r.name === source.name ||
        r.sourceName === source.name || r.sourceSignature === source.signature))
    fail('getter identity is duplicated or already present in report');
  return {...parsed,modelName,sourceId:source.declaration,sourceName:source.name,sourceSignature:source.signature,
    alias:`«FastModeCorpus».«Getter_${source.declaration}»`};
}
/** Generate a one-getter wrapper; every selected getter uses the same alias. */
export function getterWrapper(contract, modelName, request) {
  const getter = getterIdentity(contract,modelName);
  if (!request || typeof request !== 'object') fail('missing request');
  const {module,name,alias,sourceId,sourceName,sourceSignature} = getter;
  const model = string(modelName), source = string(sourceName), signature = string(sourceSignature);
  if (request.sourceId !== undefined && request.sourceId !== sourceId) fail('wrong selected source ID');
  let imports, command;
  switch (request.mode) {
    case 'listing':
      imports='Solidity.Frontend.Testing'; command=`#solkey_test ${alias} from 1 count 1 listing to ${string(request.output)}`; break;
    case 'certified':
      if (request.index !== 0) fail('getter has one selected row at logical index zero');
      imports='Solidity.Frontend.Testing'; command=`#solkey_test ${alias} from 1 count 1 counterexamples to ${string(request.output)}`; break;
    case 'native':
      imports='Solidity.Tools.FastMode.Engine'; command=`#fast_export ${alias}`; break;
    case 'readings':
    case 'extended':
      if (!Array.isArray(request.ids) || request.ids.length !== 1 || request.ids[0] !== sourceId) fail('getter requires exactly its own source ID');
      imports='Solidity.Tools.FastMode.Meta';
      command=`#${request.mode === 'readings' ? 'fast_readings' : 'fast_meta'} ${alias} ids ${string(JSON.stringify(request.ids))} to ${string(request.output)}`; break;
    default: fail('invalid wrapper mode');
  }
  const importName=imports.split('.').map(part=>`«${part}»`).join('.');
  // The guard ties the JSON inventory identity to the actual imported contract.
  // It also ensures the parameter lookup used below cannot silently miss.
  return `import ${module}\nimport ${importName}\n\n` +
    `def ${alias} : Solidity.Contract := ${name}\n` +
    `#guard match Solidity.Semantics.lookupBy ${model} ${name}.funs with\n` +
    `  | some decl => match decl.sourceDecl with\n` +
    `    | some info => !decl.spec.skip && info.declaration == some (${sourceId} : Int) && info.name == ${source} &&\n` +
    `      info.signature == some ${signature} && (match info.callable with | .getter _ => true | _ => false)\n` +
    `    | none => false\n` +
    `  | none => false\n` +
    `def ${alias}.report : List Solidity.Frontend.ImportRow :=\n` +
    `  [{ name := "__corpus_tail_sentinel", sourceId := 0, tag := .skip, params := [], status := .unsupported, reason := "synthetic tail classification" },\n` +
    `   { name := ${model}, sourceName := ${source}, sourceSignature := ${signature}, sourceId := ${sourceId}, tag := .specified,\n` +
    `     params := ((Solidity.Semantics.lookupBy ${model} ${name}.funs).map fun d => d.params.map (fun (n, t) => (n, reprStr t))).getD [],\n` +
    `     status := .elaborated, reason := "" }]\n\n${command}\n`;
}
