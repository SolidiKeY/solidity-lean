'use strict';
// Validate the runner's certificate envelope before presenting a refutation.
// The backend checks the Lean declaration; this adapter checks the transport.
const standardAxioms = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const wordLimit = 1n << 256n;
const signedLimit = 1n << 255n;
const object = value => value !== null && typeof value === 'object' && !Array.isArray(value);
const nonempty = value => typeof value === 'string' && value.trim().length > 0;
function decimal(value, signed = false, bounded = true) {
  return typeof value === 'string' && (!bounded || value.length <= 79) && (signed ? /^(0|-?[1-9][0-9]*)$/ : /^(0|[1-9][0-9]*)$/).test(value);
}
function uint256(value) { return decimal(value) && BigInt(value) < wordLimit; }
function transaction(value) {
  return object(value) && ['msgSender', 'selfAddress', 'msgValue', 'timestamp'].every(field => uint256(value[field])) && Array.isArray(value.ext) && value.ext.length === 0;
}
function ledgerEntry(value) {
  return object(value) && uint256(value.address) && decimal(value.amount, true, false);
}
function outcome(value) {
  return object(value) && (value.kind === 'halt' && typeof value.halt === 'string' || value.kind === 'postStorage' && typeof value.storage === 'string');
}
function modelValue(argument) {
  if (!object(argument) || !nonempty(argument.modelName)) return false;
  if (argument.sourceName !== undefined && typeof argument.sourceName !== 'string') return false;
  if (argument.sourceType !== undefined && typeof argument.sourceType !== 'string') return false;
  if (argument.paramIndex !== undefined && (!Number.isSafeInteger(argument.paramIndex) || argument.paramIndex < 0)) return false;
  if (argument.type === 'bool') return typeof argument.value === 'boolean';
  if (argument.type === 'uint') return uint256(argument.value);
  if (argument.type === 'int') return decimal(argument.value, true) && BigInt(argument.value) >= -signedLimit && BigInt(argument.value) < signedLimit;
  return false;
}
function validateCounterexample(row) {
  const present = Object.prototype.hasOwnProperty.call(row, 'counterexample');
  if (row.status !== 'refuted') {
    if (present) throw new Error('Verifier attached counterexample evidence to a non-refuted obligation');
    return;
  }
  const evidence = row.counterexample;
  const direct=row.verification==='direct'&&evidence?.certified===false;
  const certificate=direct ? evidence.certificateDeclaration===undefined&&evidence.axioms===undefined : evidence?.certified===true&&nonempty(evidence.certificateDeclaration)&&Array.isArray(evidence.axioms)&&evidence.axioms.every(axiom=>standardAxioms.has(axiom));
  if (!object(evidence) || evidence.kind !== 'model-state' || !certificate || evidence.goalKind !== 'fmlValid'
      || !Array.isArray(evidence.arguments) || !evidence.arguments.every(modelValue)
      || !transaction(evidence.transaction) || typeof evidence.initialStorage !== 'string'
      || !Array.isArray(evidence.initialLedger) || !evidence.initialLedger.every(ledgerEntry)
      || !uint256(evidence.initialBalance)
      || evidence.outcome !== undefined && !outcome(evidence.outcome)
      || !Array.isArray(evidence.lines) || !evidence.lines.every(line => typeof line === 'string')) {
    throw new Error('Verifier returned invalid certified model prestate evidence');
  }
}
// Keep control characters from forging output lines. Markdown is escaped by
// MarkdownString.appendText at the UI boundary; TestMessage strings are plain.
function escapedText(text) {
  return String(text).replace(/[\u0000-\u001F\u007F]/g, character => `\\u${character.charCodeAt(0).toString(16).padStart(4, '0')}`);
}
function counterexampleDetail(row) {
  if (row.status !== 'refuted') return '';
  const evidence = row.counterexample;
  // Display only fields this adapter validates; future transport fields need
  // their own validation before they become user-visible certificate data.
  const tx = Object.fromEntries(['msgSender', 'selfAddress', 'msgValue', 'timestamp', 'ext'].map(field => [field, evidence.transaction[field]]));
  const ledger = evidence.initialLedger.map(({address,amount}) => ({address,amount}));
  const result = evidence.outcome === undefined ? undefined : evidence.outcome.kind === 'halt' ? {kind:'halt',halt:evidence.outcome.halt} : {kind:'postStorage',storage:evidence.outcome.storage};
  const lines = [
    ...(evidence.certified?['certified model prestate',`Certificate: ${escapedText(evidence.certificateDeclaration)}`]:['counterexample']),
    ...evidence.arguments.map(argument => {
      const source = argument.sourceName ? `; source ${escapedText(argument.sourceName)}${argument.sourceType ? `: ${escapedText(argument.sourceType)}` : ''}` : '';
      return `${escapedText(argument.modelName)} (${argument.type}${source}) = ${escapedText(argument.value)}`;
    }),
    `Initial balance: ${evidence.initialBalance}`,
    `Initial storage: ${escapedText(evidence.initialStorage)}`,
    `Initial ledger: ${escapedText(JSON.stringify(ledger))}`,
    `Transaction: ${escapedText(JSON.stringify(tx))}`,
    ...(evidence.outcome === undefined ? [] : [`Outcome: ${escapedText(JSON.stringify(result))}`]),
    ...evidence.lines.map(escapedText)
  ];
  return `\n${lines.join('\n')}`;
}
// Split only at the current nesting level of the backend's fmtFoldShadow text.
function split(text, delimiter, keepEmpty = false) {
  const result = []; let depth = 0, start = 0;
  for (let i = 0; i < text.length; i++) {
    if ('[{'.includes(text[i])) depth++;
    if (']}'.includes(text[i])) depth--;
    if (depth < 0) return [text];
    if (!depth && text[i] === delimiter) {result.push(text.slice(start, i).trim()); start = i + 1;}
  }
  if (depth) return [text];
  result.push(text.slice(start).trim()); return keepEmpty ? result : result.filter(Boolean);
}
// Storage is printed as `name = value; ...`; anything else stays one opaque value.
function storageEntries(text) {
  return split(text, ';').flatMap(entry => {
    const match = /^([A-Za-z_$][\w$]*) = (.+)$/s.exec(entry);
    return match ? [[match[1], match[2]]] : [];
  });
}
// counterExampleDepth bounds how many nested array/struct levels are shown;
// deeper levels are elided as `[…]` or `{…}`, never silently dropped.
function limitDepth(text, depth) {
  // A value whose brackets do not pair up is shown elided as a whole.
  const stack = [];
  for (const character of text) {
    if ('[{'.includes(character)) stack.push(character === '[' ? ']' : '}');
    else if (']}'.includes(character) && stack.pop() !== character) return '…';
  }
  if (stack.length) return '…';
  let out = '', level = 0;
  for (const character of text) {
    if ('[{'.includes(character)) {level++; if (level === depth + 1) out += character + '…'; if (level > depth) continue;}
    else if (']}'.includes(character)) {const inside = level > depth; level--; if (inside && level !== depth) continue; out += character; continue;}
    else if (level > depth) continue;
    out += character;
  }
  return out;
}
const DEFAULT_DEPTH = 5;
// Dafny's dafny/counterExample result shape: one item per refuted obligation of
// the latest verification, {position, variables: {name: value}}. Only evidence
// that passes validateCounterexample is shown; rows without it are skipped.
function counterExampleItems(report, {depth = DEFAULT_DEPTH} = {}) {
  if (!Number.isSafeInteger(depth) || depth < 0) throw new Error('Invalid counterexample depth');
  const items = [];
  for (const row of report?.results || []) {
    if (row?.status !== 'refuted' || !Object.prototype.hasOwnProperty.call(row, 'counterexample')) continue;
    try {validateCounterexample(row);} catch {continue;}
    const m = row.counterexample, variables = {};
    // Keys are namespaced (storage.*, ledger[*]) and never overwrite: a repeated key gets a #n suffix.
    const set = (name, value) => {let key = escapedText(name); for (let n = 2; Object.hasOwn(variables, key); n++) key = `${escapedText(name)}#${n}`; variables[key] = escapedText(limitDepth(String(value), depth));};
    for (const a of m.arguments) set(`${a.sourceName || a.modelName}:${a.sourceType || a.type}`, a.value);
    set('msg.sender', m.transaction.msgSender); set('msg.value', m.transaction.msgValue);
    set('block.timestamp', m.transaction.timestamp); set('address(this)', m.transaction.selfAddress);
    set('initialBalance', m.initialBalance);
    const storage = storageEntries(m.initialStorage);
    if (storage.length) for (const [name, value] of storage) set(`storage.${name}`, value); else set('initialStorage', m.initialStorage);
    for (const {address, amount} of m.initialLedger) set(`ledger[${address}]`, amount);
    const range = row.range, valid = p => Number.isSafeInteger(p?.line) && p.line >= 0 && Number.isSafeInteger(p?.character) && p.character >= 0;
    items.push({position: valid(range?.start) ? {line: range.start.line, character: range.start.character} : {line: 0, character: 0}, variables});
  }
  return items;
}
module.exports = { validateCounterexample, counterexampleDetail, escapedText, split, storageEntries, limitDepth, counterExampleItems, DEFAULT_DEPTH };
