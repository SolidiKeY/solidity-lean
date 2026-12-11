/* Related and expanded related errors: inline decorations at every related
 * location of a current Solidity diagnostic. Injected compiler; no kernel proofs. */
'use strict';
const test = require('node:test'), assert = require('node:assert/strict');
const path = require('node:path'), {pathToFileURL} = require('node:url');
const {relatedDecorations} = require('../../../src/diagnostic-state.cjs');
const feature = require('../../../src/features/related-errors.cjs');
const {range, server, host} = require('./fixture.cjs');

const A = 'file:///A.sol', B = 'file:///B.sol';
const related = (uri, r, message) => ({location: {uri, range: r}, message});
const diag = (r, message, relatedInformation = [], source = 'solc') => ({range: r, message, severity: 0, source, relatedInformation});
const shown = rows => (rows || []).map(row => ({range: {start: row.range.start, end: row.range.end}, text: row.renderOptions.after.contentText, hover: row.hoverMessage}));

test('relatedDecorations keeps only valid locations in the requested document, from any owner', () => {
  const entries = [[A, [{range: range(0, 0, 0, 1), message: 'primary', relatedInformation: [related(A, range(2, 0, 2, 3), 'same'), related(B, range(1, 0, 1, 3), 'foreign'), related(A, {start: {line: -1, character: 0}, end: {line: 0, character: 0}}, 'invalid'), null]}]], [B, [{range: range(5, 0, 5, 1), message: 'from B', relatedInformation: [related(A, range(3, 0, 3, 1), 'back')]}]]];
  assert.deepEqual(relatedDecorations(entries, A).map(r => [r.message, r.primary.uri]), [['same', A], ['back', B]]);
  assert.deepEqual(relatedDecorations(entries, B).map(r => [r.message, r.primary.message]), [['foreign', 'primary']]);
  assert.deepEqual(relatedDecorations(entries, 'file:///C.sol'), []);
  assert.deepEqual(relatedDecorations([[A, null]], A), []);
});

test('related errors decorate same-file locations, expand foreign ones into their own editor, and ignore other sources', async t => {
  const h = host(); t.after(h.dispose);
  const a = h.document(A, 'a'), b = h.document(B, 'b');
  h.show(b); const editorA = h.show(a);
  feature.activate(h.context, h.services);
  const [type] = h.types;
  assert.equal(type.options.textDecoration, 'underline dotted'); assert.equal(type.options.after.color.id, 'editorError.foreground');
  h.setDiagnostics(A, [
    diag(range(4, 0, 4, 5), 'Postcondition might not hold', [related(A, range(1, 2, 1, 9), 'This postcondition'), related(B, range(0, 0, 0, 3), 'Declared here')]),
    diag(range(5, 0, 5, 1), 'unrelated linter', [related(A, range(7, 0, 7, 1), 'not ours')], 'other-linter')
  ]);
  assert.deepEqual(shown(h.last(A, type)), [{range: range(1, 2, 1, 9), text: 'This postcondition', hover: 'Related location of: Postcondition might not hold'}]);
  // Foreign range isolation: the B location decorates B's editor, never A's.
  assert.deepEqual(shown(h.last(B, type)), [{range: range(0, 0, 0, 3), text: 'Declared here', hover: 'Related location of: Postcondition might not hold'}]);
  // Long or multiline related messages stay one bounded line.
  h.setDiagnostics(B, [diag(range(0, 0, 0, 1), 'from B', [related(A, range(2, 0, 2, 1), 'x'.repeat(300) + '\nsecond line')])]);
  const texts = shown(h.last(A, type)).map(r => r.text);
  assert.equal(texts.length, 2); assert.equal(texts[1].length, 120); assert.ok(texts[1].endsWith('…'));
  // Clearing a document's diagnostics removes its expanded decorations elsewhere.
  h.setDiagnostics(A, []);
  assert.deepEqual(shown(h.last(B, type)), []); assert.equal(shown(h.last(A, type)).length, 1);
  // Switching editors re-applies; closing forgets until diagnostics change again.
  h.fire('active', editorA); assert.equal(shown(h.last(A, type)).length, 1);
  h.close(a); h.fire('active', h.show(h.document(A, 'a')));
  assert.deepEqual(shown(h.last(A, type)), []);
  h.setDiagnostics(B, []); assert.deepEqual(shown(h.last(A, type)), []);
  // An editor revealed without focus receives current decorations.
  h.setDiagnostics(B, [diag(range(0, 0, 0, 1), 'from B', [related('file:///C.sol', range(0, 0, 0, 1), 'in C')])]);
  h.reveal(h.document('file:///C.sol', 'c'));
  assert.deepEqual(shown(h.last('file:///C.sol', type)).map(r => r.text), ['in C']);
  void b;
});

test('server related information reaches decorations, migrates with edits and is cleared on close', async t => {
  const s = server(t);
  const foreign = pathToFileURL(path.join(s.root, 'Lib.sol')).href;
  const doc = s.open();
  doc.projectSnapshot = {files: {'C.sol': {path: doc.path, text: doc.text}, 'Lib.sol': {path: path.join(s.root, 'Lib.sol'), text: 'contract L {}'}}};
  s.service.diagnostics(doc, s.service.compilerDiagnostics(doc, [{severity: 'error', message: 'Identifier already declared', formattedMessage: 'DeclarationError: Identifier already declared', errorCode: '2333', sourceLocation: {file: 'C.sol', start: 13, end: 25}, secondarySourceLocations: [{file: 'C.sol', start: 0, end: 8, message: 'The previous declaration is here'}, {file: 'Lib.sol', start: 0, end: 8, message: 'Also declared here'}]}]));
  // Display stand-in for extension.cjs receiveDiagnostics: publishDiagnostics -> editor diagnostics.
  const h = host(); t.after(h.dispose);
  const local = h.document(s.uri, doc.text), lib = h.document(foreign, 'contract L {}');
  h.show(lib); h.show(local);
  feature.activate(h.context, h.services);
  const sync = () => {const p = s.published().at(-1); h.setDiagnostics(p.uri, p.diagnostics.map(d => ({...d, severity: d.severity - 1})));};
  sync();
  const [type] = h.types;
  assert.deepEqual(shown(h.last(s.uri, type)).map(r => [r.range, r.text]), [[range(0, 0, 0, 8), 'The previous declaration is here']]);
  assert.deepEqual(shown(h.last(foreign, type)).map(r => [r.range, r.text]), [[range(0, 0, 0, 8), 'Also declared here']]);
  // An insertion before the related location: the server migrates verification display only, so compiler rows go until re-analysis.
  doc.verificationDiagnostics = s.published().at(-1).diagnostics;
  s.change(2, [{range: range(0, 0, 0, 0), text: '\n'}]); sync();
  assert.deepEqual(shown(h.last(s.uri, type)).map(r => r.range), [range(1, 0, 1, 8)]);
  assert.deepEqual(shown(h.last(foreign, type)).map(r => r.range), [range(0, 0, 0, 8)], 'foreign ranges stay fixed');
  // An edit crossing the related range's edge drops that location (invalid old location).
  s.change(3, [{range: range(1, 6, 1, 10), text: 'X'}]); sync();
  assert.deepEqual(shown(h.last(s.uri, type)), []);
  assert.equal(shown(h.last(foreign, type)).length, 1);
  // Close publishes an empty batch: no decoration survives anywhere.
  s.service.close(s.uri); sync();
  assert.deepEqual(shown(h.last(foreign, type)), []);
});
