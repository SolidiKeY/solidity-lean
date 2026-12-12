// handler:DafnyDefinitionHandler
// textDocument/definition over recorded pinned-compiler output. No rendered-editor claim.
'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {workspace} = require('./fixture.cjs').suite(__filename);
const {shapes, token, tokenSettings} = require('./sources.cjs');

function open(t, files, name, options) { const w = workspace(files, options); t.after(() => w.dispose()); w.open(name); return w; }

test('handler:DafnyDefinitionHandler: every kind of use resolves to its compiler declaration name', async t => {
  const w = open(t, {'Shapes.sol': shapes}, 'Shapes.sol'), n = 'Shapes.sol';
  const define = (needle, nth, delta) => w.request('definition', n, {position: w.at(n, needle, nth, delta)});
  const target = (needle, nth, word) => ({uri: w.uri(n), range: w.span(n, needle, nth, word)});
  for (const [use, declaration] of [
    [['count = twice', 0, 0], ['public count', 0, 'count']],            // state variable
    [['count = twice', 0, 8], ['function twice', 0, 'twice']],          // free function
    [['positive(v) {', 0, 0], ['modifier positive', 0, 'positive']],    // modifier invocation
    [['positive(v) {', 0, 9], ['set(uint256 v)', 0, 'v']],              // parameter
    [['emit Changed', 0, 5], ['event Changed', 0, 'Changed']],          // event
    [['revert Low', 0, 7], ['error Low', 0, 'Low']],                    // custom error
    [['returns (Mode)', 0, 9], ['enum Mode', 0, 'Mode']],               // type name
    [['Mode.On', 0, 5], ['Off, On', 0, 'On']],                          // enum member
    [['Mode.On', 0, 0], ['enum Mode', 0, 'Mode']],                      // enum receiver
    [['=> Pair', 0, 3], ['struct Pair', 0, 'Pair']],                    // mapping value type
    [['pairs[a]', 0, 0], ['internal pairs', 0, 'pairs']],               // indexed state variable
    [['p.left', 0, 0], ['storage p', 0, 'p']],                          // local storage pointer
    [['p.left', 0, 2], ['uint256 left', 0, 'left']],                    // struct member
    [['pairs[a]', 0, 6], ['address a', 0, 'a']]                         // index argument
  ]) assert.deepEqual(await define(...use), target(...declaration), use.join(' '));
  // A declaration name defines itself; both range ends belong to the name.
  assert.deepEqual(await define('public count', 0, 7), target('public count', 0, 'count'));
  assert.deepEqual(await define('public count', 0, 12), target('public count', 0, 'count'));
});
test('handler:DafnyDefinitionHandler: keywords, literals, comments, builtins and whitespace have no definition', async t => {
  const w = open(t, {'Shapes.sol': shapes}, 'Shapes.sol'), n = 'Shapes.sol';
  for (const [needle, nth, delta] of [['contract Shapes', 0, 2], ['n * 2', 0, 4], ['// ', 1, 1], ['\u{1F600}', 1, 1], ['revert Low', 0, 2], ['external pure', 0, 10], ['uint256 public', 0, 3], ['  /*', 0, 0], ['pragma', 0, 0]])
    assert.equal(await w.request('definition', n, {position: w.at(n, needle, nth, delta)}), null, needle);
  assert.equal(await w.request('definition', n, {position: {line: 500, character: 0}}), null);
});
test('handler:DafnyDefinitionHandler: inherited, overridden, overloaded, imported and library declarations resolve across files', async t => {
  const w = open(t, token, 'Main.sol', {settings: tokenSettings}), n = 'Main.sol';
  const define = (needle, nth, delta) => w.request('definition', n, {position: w.at(n, needle, nth, delta)});
  const target = (file, needle, nth, word) => ({uri: w.uri(file), range: w.span(file, needle, nth, word)});
  assert.deepEqual(await define('supply < 10'), target('Base.sol', 'internal supply', 0, 'supply'));                    // inherited state
  assert.deepEqual(await define('is Base', 0, 3), target('Base.sol', 'contract Base', 0, 'Base'));                     // base specifier
  assert.deepEqual(await define('super.bump', 0, 6), target('Base.sol', 'function bump', 0, 'bump'));                  // super call
  assert.deepEqual(await define('emit Moved', 0, 5), target('Base.sol', 'event Moved', 0, 'Moved'));                   // inherited event
  assert.deepEqual(await define('override guarded', 0, 9), target('Main.sol', 'modifier guarded', 0, 'guarded'));      // most-derived modifier
  assert.deepEqual(await define('bump(a + b)'), target('Main.sol', 'function bump(uint256 by)', 0, 'bump'));           // overload chosen by arity
  assert.deepEqual(await define('total = total.add', 0, 8), target('Main.sol', 'override total', 0, 'total'));
  assert.deepEqual(await define('total.add', 0, 6), target('lib/math/SafeMath.sol', 'function add', 0, 'add'));       // using-for through an include path
  assert.deepEqual(await define('{Ownable}', 0, 1), target('vendor/oz/Ownable.sol', 'contract Ownable', 0, 'Ownable')); // import alias list through a remapping
  assert.deepEqual(await define('Base, Ownable', 0, 6), target('vendor/oz/Ownable.sol', 'contract Ownable', 0, 'Ownable'));
  w.open('Leaf.sol');
  assert.deepEqual(await w.request('definition', 'Leaf.sol', {position: w.at('Leaf.sol', 'Main.bump', 0, 5)}), target('Main.sol', 'function bump(uint256 by)', 0, 'bump'));
  assert.deepEqual(await w.request('definition', 'Leaf.sol', {position: w.at('Leaf.sol', 'is Main', 0, 3)}), target('Main.sol', 'contract Main', 0, 'Main'));
});
test('handler:DafnyDefinitionHandler: an unsaved imported buffer is the definition target, at its own positions', async t => {
  const w = open(t, token, 'Main.sol', {settings: tokenSettings});
  w.open('Base.sol'); w.replace('Base.sol', token['Base.sol'].replace('abstract contract Base', '\n\nabstract contract Base'));
  const result = await w.request('definition', 'Main.sol', {position: w.at('Main.sol', 'supply < 10')});
  assert.deepEqual(result, {uri: w.uri('Base.sol'), range: w.span('Base.sol', 'internal supply', 0, 'supply')}); assert.equal(result.range.start.line, 6);
});
test('handler:DafnyDefinitionHandler: shadowing follows compiler scopes, and edits, stale versions and cancellation are honoured', async t => {
  const source = token['lib/math/SafeMath.sol'].replace('{ return a + b; }', '{ { uint256 a = b; b = a; } return a + b; }');
  const w = open(t, {'Shadow.sol': source}, 'Shadow.sol'), n = 'Shadow.sol';
  const define = (needle, nth, delta) => w.request('definition', n, {position: w.at(n, needle, nth, delta)});
  assert.deepEqual(await define('b = a;', 0, 4), {uri: w.uri(n), range: w.span(n, 'uint256 a = b', 0, 'a')});      // inner block local
  assert.deepEqual(await define('return a', 0, 7), {uri: w.uri(n), range: w.span(n, 'add(uint256 a', 0, 'a')});    // parameter after the block
  const at = w.at(n, 'library SafeMath');
  w.change(n, [{range: {start: at, end: at}, text: '// moved\n'}]);
  const moved = await define('return a', 0, 7);
  assert.deepEqual(moved, {uri: w.uri(n), range: w.span(n, 'add(uint256 a', 0, 'a')}); assert.equal(moved.range.start.line, 3);
  await assert.rejects(w.service.language('textDocument/definition', {textDocument: {uri: w.uri(n), version: 1}, position: at}), {code: -32801});
  const controller = new AbortController(); controller.abort();
  await assert.rejects(w.request('definition', n, {position: at}, controller.signal), {code: -32800});
});
