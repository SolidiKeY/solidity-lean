import test from 'node:test';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {canonicalWireV2, parseCanonicalWireV2, wireDigestV2,
  schemaV2, comparisonPolicyV2, packetHashesV2, parseCanonicalBytesV2} from './state-observation.mjs';

test('approved profile identities are exact and immutable', () => {
  assert.equal(schemaV2, 'df2-observation/2.1.0');
  assert.equal(comparisonPolicyV2, 'allreads-transaction/2');
  assert.equal(packetHashesV2.length, 4);
  assert.throws(() => packetHashesV2.reverse());
});

test('canonical bytes use code point key order, preserve array order and exact strings', () => {
  const input = {'\u{10000}': ['2','1'], '\ue000': 'é', a: '\n"\\', z: null};
  const expected = '{"a":"\\n\\"\\\\","z":null,"\ue000":"é","\u{10000}":["2","1"]}';
  assert.equal(canonicalWireV2(input), expected);
  assert.equal(canonicalWireV2(parseCanonicalWireV2(expected)), expected);
  assert.equal(wireDigestV2(input), createHash('sha256').update(expected, 'utf8').digest('hex'));
  assert.notEqual(wireDigestV2(input), wireDigestV2({...input, '\u{10000}': ['1','2']}));
  assert.notEqual(wireDigestV2({s:'é'}), wireDigestV2({s:'e\u0301'}));
});

test('wire values cannot silently lose information through JSON coercion', () => {
  const cyclic = {}; cyclic.self = cyclic;
  const hole = Array(1), named = ['0']; named.extra = '1';
  const hidden = Object.defineProperty({}, 'x', {value:'1'});
  const accessor = Object.defineProperty({}, 'x', {get: () => { throw Error('invoked'); }, enumerable:true});
  for (const bad of [0, -0, 1, 0.1, NaN, Infinity, 1n, undefined, Symbol(), () => {},
    new Date(), new Map(), new Uint8Array([1]), cyclic, hole, named, hidden, accessor,
    {[Symbol()]: '1'}, {x:undefined}, '\ud800', {'\udc00':'x'}]) {
    assert.throws(() => canonicalWireV2(bad), /observation v2 wire/);
  }
  assert.equal(canonicalWireV2({x:'9007199254740993'}), '{"x":"9007199254740993"}');
});

test('strict parser rejects ambiguous and noncanonical saved bytes', () => {
  for (const text of ['{"a":"0","a":"1"}', '{"a":"0","\\u0061":"1"}',
    '{"x":{"a":null,"a":true}}', '{"x":0}', '-0', '1e100',
    '{"b":true,"a":false}', '{ "a":true}', 'null\n', 'true false',
    '"\\u0061"', '"\\ud800"', '"\ud800"', '[null,]', '{"a":null,}',
    '"bad\nstring"', '"\\x00"', '"unterminated', '[', '{', '', 'undefined']) {
    assert.throws(() => parseCanonicalWireV2(text));
  }
});

test('prototype names stay data without prototype mutation', () => {
  const text = '{"__proto__":{"polluted":true},"constructor":"x","toString":null}';
  const parsed = parseCanonicalWireV2(text);
  assert.equal(Object.getPrototypeOf(parsed), null);
  assert.equal(Object.hasOwn(parsed, '__proto__'), true);
  assert.equal({}.polluted, undefined);
  assert.equal(canonicalWireV2(parsed), text);
});

test('nested round trips retain all data and shared subvalues without coercion', () => {
  const shared = {present:false, bytes:'0x00', value:'0'};
  for (const value of [null, true, false, '', '\u{1f600}', [], {},
    [shared, shared], {a:[{b:[null, 'false', true]}]}]) {
    const encoded = canonicalWireV2(value);
    assert.equal(canonicalWireV2(parseCanonicalWireV2(encoded)), encoded);
  }
});

test('raw ingestion rejects malformed UTF-8 and BOM without replacement decoding', () => {
  const bytes = Buffer.from('{"x":"é"}', 'utf8');
  assert.equal(canonicalWireV2(parseCanonicalBytesV2(bytes)), '{"x":"é"}');
  for (const bad of [Buffer.from([34, 0xff, 34]), Buffer.from([34, 0xc0, 0xaf, 34]),
    Buffer.from([34, 0xed, 0xa0, 0x80, 34]), Buffer.from([34, 0xe2, 0x82, 34]),
    Buffer.concat([Buffer.from([0xef, 0xbb, 0xbf]), bytes])])
    assert.throws(() => parseCanonicalBytesV2(bad));
  assert.throws(() => parseCanonicalBytesV2('"x"'));
});
