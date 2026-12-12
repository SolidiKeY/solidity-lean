'use strict';
// Positioned trace wiring: extension.cjs's request -> compiler analysis of the open text ->
// direct-runtime.cjs trace -> the runtime's solidity_positioned_trace export -> validate().
// Doubles stand at the two process boundaries only: a stub scripts/solc-ast.mjs (no soljson here)
// and a fake generated runtime (direct.js) that answers direct_trace as the Lean producer's
// contract says (PositionedTrace.lean: caller's binding back, value-first assumptions, a gap on a
// source-hash mismatch). The extension, trace-presentation and direct-runtime code is production
// code. This shows the wiring, not the producer: no ed2-trace row is claimed here.
const test = require('node:test'), assert = require('node:assert/strict');
const fs = require('node:fs'), path = require('node:path'), os = require('node:os'), {createHash} = require('node:crypto');
const {mock} = require('../../mock.cjs');
const {evidence} = require('../../witness.cjs');
const presentation = require('../../../src/trace-presentation.cjs');
const {createExtension} = require('../../../src/extension.cjs');
const {traceDirect, traceAvailable, checkDirect, releaseDirect} = require('../../../src/direct-runtime.cjs');
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const text = 'contract C {\n  function f(uint x) public {\n    x = x + 1;\n    assert(x != 4);\n  }\n  function g() public {}\n}\n';
const ast = {nodeType: 'SourceUnit', nodes: [{nodeType: 'ContractDefinition', name: 'C', id: 9, nodes: [
  {nodeType: 'FunctionDefinition', name: 'f', id: 5, visibility: 'public', body: {statements: [{src: '47:10:0'}, {src: '62:15:0'}]}},
  {nodeType: 'FunctionDefinition', name: 'g', id: 7, visibility: 'public', body: {statements: []}}]}]};
// The compiler double: analysis of the bytes it is handed, never of the file on disk.
const compiler = `import {createHash} from 'node:crypto';
export function compileFixture(options) {
  if (!options.analysisOnly || !options.quiet || !options.args.includes('--no-wrapper')) throw new Error('unexpected compiler call');
  return {primaryAst: ${JSON.stringify(ast)}, sourceHash: createHash('sha256').update(options.sourceBytes).digest('hex')};
}
`;
// The runtime double. direct_trace follows the producer's contract on the input it is given.
const runtime = `const {createHash} = require('node:crypto');
module.exports = async () => ({ccall(name, _type, _args, args) {
  if (name === 'direct_init') return 0;
  if (name !== 'direct_trace') return JSON.stringify({gap: 'not a trace call'});
  const raw = args[0], input = JSON.parse(raw);
  if (createHash('sha256').update(input.source).digest('hex') !== input.binding.sourceHash) return JSON.stringify({gap: "refused: the binding's sourceHash is not the source text's"});
  if (input.counterexample == null) return 'null';
  const f = input.request.contract.nodes.find(n => n.id === input.request.sourceId && n.name === input.request.function);
  if (!f) return JSON.stringify({gap: 'the request does not select exactly one function'});
  if (input.counterexample.arguments.some(a => a.type === 'int')) return JSON.stringify({gap: 'counterexample: argument type'});
  const bytes = Buffer.from(input.source), value = Number(input.counterexample.arguments[0].value);
  const items = f.body.statements.map((s, k) => {
    const before = bytes.subarray(0, Number(s.src.split(':')[0])).toString().split('\\n');
    return {assumption: 'assume ' + (value + k) + ' == x;', position: {line: before.length - 1, character: before.at(-1).length}};
  });
  const start = raw.indexOf('"binding":') + 10, end = raw.indexOf(',"source":');
  return '{"binding":' + raw.slice(start, end) + ',"items":' + JSON.stringify(items) + '}';
}});
`;
const counterexample = (overrides = {}) => {
  const {certificateDeclaration, axioms, outcome, ...direct} = evidence({certified: false, arguments: [{modelName: 'x', type: 'uint', value: '3', paramIndex: 0}], ...overrides});
  return direct;
};
function backendRoot({exports = ['solidity_direct_check', 'solidity_positioned_trace']} = {}) {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'trace-wiring-')), dir = path.join(root, '.lake/direct-runtime');
  for (const d of [dir, path.join(root, 'Solidity/Tools'), path.join(root, 'scripts')]) fs.mkdirSync(d, {recursive: true});
  const model = path.join(root, 'Solidity/Tools/DirectRuntime.lean'); fs.writeFileSync(model, '-- explicit test-only model');
  const producer = path.join(root, 'Solidity/Tools/PositionedTrace.lean'); fs.writeFileSync(producer, '-- explicit test-only producer');
  fs.writeFileSync(path.join(root, 'lean-toolchain'), 'leanprover/lean4:v4.24.0');
  fs.writeFileSync(path.join(root, 'scripts/solc-ast.mjs'), compiler);
  fs.writeFileSync(path.join(dir, 'direct.js'), runtime); fs.writeFileSync(path.join(dir, 'direct.wasm'), 'test-only fake image');
  fs.writeFileSync(path.join(dir, 'build.json'), JSON.stringify({version: 1, toolchain: 'leanprover/lean4:v4.24.0', leanCommit: '797c613eb9b6d4ec95db23e3e00af9ac6657f24b',
    sourceFiles: [{module: 'Solidity.Tools.DirectRuntime', sourceSha256: sha(fs.readFileSync(model))}], javascript: sha(runtime), wasm: sha('test-only fake image'),
    ...(exports ? {exports, traceSourceFiles: [{module: 'Solidity.Tools.PositionedTrace', sourceSha256: sha(fs.readFileSync(producer))}]} : {})}));
  return root;
}
const settle = async () => {for (let i = 0; i < 3; i++) await new Promise(resolve => setImmediate(resolve));};
async function setup(rows, options) {
  const env = mock(), infos = [], decorations = [], writes = [], root = backendRoot(options);
  env.doc.text = text; env.config.backendPath = root;
  env.vscode.window.activeTextEditor = {document: env.doc, setDecorations(type, items) {type.rows = items;}};
  env.vscode.window.showInformationMessage = message => {infos.push(message);};
  env.vscode.window.createTextEditorDecorationType = style => {const type = {style, dispose() {this.disposed = true;}}; decorations.push(type); return type;};
  env.vscode.env = {clipboard: {async writeText(value) {writes.push(value);}}};
  const execute = env.vscode.commands.executeCommand;
  env.vscode.commands.executeCommand = (id, ...args) => id === 'setContext' ? undefined : execute(id, ...args);
  // The consumer's own validate() decides acceptance; this only records what reached it.
  const original = presentation.install, requested = [];
  presentation.install = (vscode, context, given) => original(vscode, context, {...given, request: async (...args) => {const value = await given.request(...args); requested.push(value); return value;}});
  const report = {results: rows.map(row => ({source: env.doc.uri.fsPath, sourceHash: sha(text), contract: 'C', verification: 'direct', reading: 'solc', tag: 'specified', ...row})), errors: []};
  try {env.api = createExtension(env.vscode, env.context, async () => report);}
  finally {presentation.install = original;}
  await env.commands.get('solidityLean.verify')();
  return Object.assign(env, {root, infos, decorations, writes, requested,
    command: async name => {await env.commands.get('solidityLean.' + name)(); await settle();},
    async close() {await env.api.dispose(); await releaseDirect(); fs.rmSync(root, {recursive: true, force: true});}});
}
const refuted = (overrides = {}) => ({sourceId: 5, function: 'f', signature: 'f(uint)', status: 'refuted', counterexample: counterexample(), ...overrides});
const proved = {sourceId: 7, function: 'g', signature: 'g()', status: 'proved'};

test('a refuted function gives positioned items that validate() accepts and the view shows', async () => {
  const env = await setup([refuted(), proved]);
  try {
    await env.command('showVerificationTrace');
    assert.deepEqual(env.notices, []); assert.deepEqual(env.infos, []);
    assert.equal(env.requested.length, 1);
    assert.deepEqual(env.requested[0].items, [
      {assumption: 'assume 3 == x;', position: {line: 2, character: 4}},
      {assumption: 'assume 4 == x;', position: {line: 3, character: 4}}]);
    // The binding is the producer's copy of the consumer's own; validate() compared the two.
    assert.deepEqual(Object.keys(env.requested[0].binding), ['uri', 'version', 'sourceHash', 'session', 'requestId']);
    assert.equal(env.requested[0].binding.sourceHash, sha(text));
    assert.equal(env.decorations.length, 1);
    assert.deepEqual(env.decorations[0].rows.map(row => [row.range.start.line, row.range.start.character, row.renderOptions.after.contentText]), [[2, 5, 'x == 3'], [3, 5, 'x == 4']]);
    await env.command('copyVerificationTrace');
    assert.deepEqual(env.writes, ['assume 3 == x;\n\nassume 4 == x;']);
    assert.deepEqual(fs.readdirSync(path.join(env.root, '.lake/editor-source-artifacts')), []);
  } finally {await env.close();}
});

test('a proved function gives null and shows the absent-producer notice', async () => {
  const env = await setup([{...refuted(), status: 'proved', counterexample: undefined}, proved].map(({counterexample: unused, ...row}) => row));
  try {
    await env.command('showVerificationTrace');
    assert.deepEqual(env.requested, [null]);
    assert.deepEqual(env.infos, [presentation.unavailable]); assert.deepEqual(env.notices, []);
    assert.equal(env.decorations.length, 0);
    // Nothing refuted: neither the compiler nor the runtime is asked.
    assert.equal(fs.existsSync(path.join(env.root, '.lake/editor-source-artifacts')), false);
  } finally {await env.close();}
});

test('a runtime without the export gives null and keeps the notice', async () => {
  const env = await setup([refuted()], {exports: null});
  try {
    assert.equal(await traceDirect(env.root, {binding: {sourceHash: sha(text)}, source: text, request: {}, counterexample: counterexample()}), null);
    await env.command('showVerificationTrace');
    assert.deepEqual(env.requested, [null]);
    assert.deepEqual(env.infos, [presentation.unavailable]); assert.deepEqual(env.notices, []);
    assert.equal(env.decorations.length, 0);
  } finally {await env.close();}
});

test('text edited after the report has no trace of the stale result', async () => {
  const env = await setup([refuted()]);
  try {
    env.doc.text = text + '\n'; env.doc.version++;
    await env.command('showVerificationTrace');
    assert.deepEqual(env.requested, [null]);
    assert.deepEqual(env.infos, [presentation.unavailable]);
  } finally {await env.close();}
});

test('a producer refusal is an error, and a refused function beside a traced one is reported', async () => {
  const refusal = counterexample({arguments: [{modelName: 'x', type: 'int', value: '3', paramIndex: 0}]});
  const alone = await setup([refuted({counterexample: refusal})]);
  try {
    await alone.command('showVerificationTrace');
    assert.deepEqual(alone.notices, ['Verification trace request failed: C.f(uint): counterexample: argument type']);
    assert.deepEqual(alone.infos, []); assert.equal(alone.decorations.length, 0);
  } finally {await alone.close();}
  const beside = await setup([refuted(), {...refuted({counterexample: refusal}), sourceId: 7, function: 'g', signature: 'g()'}]);
  try {
    await beside.command('showVerificationTrace');
    assert.equal(beside.requested[0].items.length, 2);
    assert.ok(beside.logs.includes('Verification trace omitted: C.g(): counterexample: argument type'));
    assert.deepEqual(beside.notices, []);
  } finally {await beside.close();}
});

test('a producer-only source edit withdraws the trace and leaves the check running', async () => {
  const root = backendRoot(), input = {binding: {sourceHash: sha(text)}, source: text, request: {contract: ast.nodes[0], function: 'f', sourceId: 5}, counterexample: counterexample()};
  const contract = {nodes: [{id: 1, name: 'f', nodeType: 'FunctionDefinition', parameters: {parameters: []}}]};
  try {
    assert.equal((await traceDirect(root, input)).items.length, 2);
    const producer = path.join(root, 'Solidity/Tools/PositionedTrace.lean'), built = fs.readFileSync(producer);
    // The runtime that just answered stays loaded: the edit alone withdraws its trace.
    fs.appendFileSync(producer, '\n-- changed');
    assert.equal(await traceAvailable(root), false);
    assert.equal(await traceDirect(root, input), null);
    fs.writeFileSync(producer, built);
    assert.equal((await traceDirect(root, input)).items.length, 2);
    fs.appendFileSync(producer, '\n-- changed');
    await releaseDirect();
    assert.equal(await traceAvailable(root), false);
    assert.equal(await traceDirect(root, input), null);
    // The check's runtime is still selected: its fake answers (a gap here), where a retired one gives null.
    await assert.doesNotReject(checkDirect(root, contract, {}));
    assert.equal(await traceDirect(root, input, {signal: AbortSignal.abort()}), null);
  } finally {await releaseDirect(); fs.rmSync(root, {recursive: true, force: true});}
});

test('the native line protocol sends a trace as a `trace ` line and a released queue loads nothing', {skip: process.platform === 'win32'}, async () => {
  const root = backendRoot(), dir = path.join(root, '.lake/direct-native'), executable = path.join(dir, 'direct-check');
  fs.mkdirSync(dir, {recursive: true});
  // The bridge's main(): `trace ` before a request asks for its trace; any other line is a check.
  fs.writeFileSync(executable, `#!${process.execPath}
console.log('{"ready":true}');
require('node:readline').createInterface({input: process.stdin}).on('line', line => {
  if (!line.startsWith('trace ')) {console.log('{"gap":"check"}'); return;}
  const raw = line.slice(6), start = raw.indexOf('"binding":') + 10, end = raw.indexOf(',"source":');
  console.log('{"binding":' + raw.slice(start, end) + ',"items":[]}');
});
`, {mode: 0o755});
  const manifest = JSON.parse(fs.readFileSync(path.join(root, '.lake/direct-runtime/build.json'), 'utf8'));
  delete manifest.wasm; delete manifest.javascript;
  fs.writeFileSync(path.join(dir, 'build.json'), JSON.stringify({...manifest, platform: process.platform, arch: os.machine(), executable: sha(fs.readFileSync(executable))}));
  const binding = {uri: 'file:///c.sol', version: 3, sourceHash: sha(text), session: 's', requestId: 'r'};
  try {
    assert.deepEqual(await traceDirect(root, {binding, source: text, request: {}, counterexample: counterexample()}), {binding, items: []});
    const first = traceDirect(root, {binding, source: text, request: {}, counterexample: counterexample()}), queued = traceDirect(root, {binding, source: text, request: {}, counterexample: counterexample()});
    await releaseDirect();
    await assert.rejects(first); await assert.rejects(queued, /superseded|retiring/);
    assert.deepEqual(await traceDirect(root, {binding, source: text, request: {}, counterexample: counterexample()}), {binding, items: []});
  } finally {await releaseDirect(); fs.rmSync(root, {recursive: true, force: true});}
});
