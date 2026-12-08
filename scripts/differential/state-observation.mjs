/** Additive observation v2 wire primitives. These do not certify an executor,
 * a complete capture, a valid comparison, or a semantic agreement. */
import {createHash} from 'node:crypto';

export const schemaV2 = 'df2-observation/2.1.0';
export const comparisonPolicyV2 = 'allreads-transaction/2';
export const packetHashesV2 = Object.freeze([
  '7cce55ca171936d60c899ebc949764ab89f54453f208f3cffba4c960b2967f04',
  '5056208f35e23cdcc75bc9a1fb919815c591cbf3ee190540a145525aea2de4c8',
  'da4f52777682f86a85ddc12a058c2bdafd4c2019a29ec94716857e056a5fad7b',
  '3f80059fa7bf275ff1760c43acfb8d0dbb057bd43d0935cd84a53cec56afff8d',
]);

function check(ok, message) {
  if (!ok) throw new Error('observation v2 wire: ' + message);
}
function scalarString(value) {
  check(value.isWellFormed(), 'unpaired Unicode surrogate');
  return JSON.stringify(value);
}
// UTF-16's default sort disagrees with Unicode code point order above U+FFFF.
function codePointOrder(a, b) {
  const x = Array.from(a, c => c.codePointAt(0));
  const y = Array.from(b, c => c.codePointAt(0));
  for (let i = 0; i < Math.min(x.length, y.length); i++)
    if (x[i] !== y[i]) return x[i] - y[i];
  return x.length - y.length;
}

/** Compact UTF-8 JSON profile. Integers/bytes must already have their typed
 * decimal/hex string encoding; this layer never guesses or coerces a type. */
export function canonicalWireV2(value) {
  const ancestors = new Set();
  function encode(v) {
    if (v === null) return 'null';
    if (typeof v === 'string') return scalarString(v);
    if (typeof v === 'boolean') return v ? 'true' : 'false';
    check(typeof v === 'object', 'only null, booleans, strings, arrays and records');
    check(!ancestors.has(v), 'cyclic value');
    ancestors.add(v);
    try {
      const descriptors = Object.getOwnPropertyDescriptors(v);
      check(Reflect.ownKeys(v).every(k => typeof k === 'string'), 'symbol key');
      for (const [k, d] of Object.entries(descriptors)) {
        check(Object.hasOwn(d, 'value'), 'accessor property');
        check(d.enumerable || (Array.isArray(v) && k === 'length'), 'hidden property');
        scalarString(k);
      }
      if (Array.isArray(v)) {
        check(Object.keys(descriptors).length === v.length + 1, 'sparse or extended array');
        const parts = [];
        for (let i = 0; i < v.length; i++) {
          check(Object.hasOwn(descriptors, String(i)), 'sparse array');
          parts.push(encode(descriptors[String(i)].value));
        }
        return '[' + parts.join(',') + ']';
      }
      check(Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null,
        'non-record object');
      return '{' + Object.keys(descriptors).sort(codePointOrder)
        .map(k => scalarString(k) + ':' + encode(descriptors[k].value)).join(',') + '}';
    } finally { ancestors.delete(v); }
  }
  return encode(value);
}

/** Unlike JSON.parse alone this rejects duplicate (including escaped) keys
 * before they can be lost. Only canonical profile bytes are accepted. */
export function parseCanonicalWireV2(text) {
  check(typeof text === 'string', 'expected JSON text');
  check(text.isWellFormed(), 'unpaired Unicode surrogate');
  let at = 0;
  function string() {
    const begin = at++;
    while (at < text.length) {
      const c = text[at++];
      if (c === '\\') { at++; continue; }
      if (c === '"') {
        const result = JSON.parse(text.slice(begin, at));
        scalarString(result);
        return result;
      }
    }
    throw new Error('observation v2 wire: unterminated string');
  }
  function value() {
    if (text[at] === '"') return string();
    for (const [token, result] of [['null', null], ['true', true], ['false', false]]) {
      if (text.startsWith(token, at)) { at += token.length; return result; }
    }
    if (text[at] === '[') {
      at++;
      const result = [];
      if (text[at] === ']') { at++; return result; }
      for (;;) {
        result.push(value());
        if (text[at] === ']') { at++; return result; }
        check(text[at++] === ',', 'expected array delimiter');
      }
    }
    if (text[at] === '{') {
      at++;
      const result = Object.create(null);
      if (text[at] === '}') { at++; return result; }
      for (;;) {
        check(text[at] === '"', 'expected object key');
        const key = string();
        check(!Object.hasOwn(result, key), 'duplicate key');
        check(text[at++] === ':', 'expected colon');
        result[key] = value();
        if (text[at] === '}') { at++; return result; }
        check(text[at++] === ',', 'expected object delimiter');
      }
    }
    throw new Error('observation v2 wire: invalid value (numbers require typed string encoding)');
  }
  const result = value();
  check(at === text.length, 'trailing input');
  check(canonicalWireV2(result) === text, 'noncanonical JSON bytes');
  return result;
}

/** Fatal decoding prevents distinct malformed byte sequences from collapsing
 * into the same replacement-character text. Preserve BOM so parsing rejects it. */
export function parseCanonicalBytesV2(bytes) {
  check(bytes instanceof Uint8Array, 'expected UTF-8 bytes');
  const text = new TextDecoder('utf-8', {fatal:true, ignoreBOM:true}).decode(bytes);
  return parseCanonicalWireV2(text);
}

/** Byte integrity only. Full saved-record validation and recomputed semantic
 * comparison are separate mandatory obligations before replay or admission. */
export function wireDigestV2(value) {
  return createHash('sha256').update(canonicalWireV2(value), 'utf8').digest('hex');
}
