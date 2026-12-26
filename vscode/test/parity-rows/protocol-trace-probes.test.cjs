"use strict";
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const capabilities = require('../../parity/row-probes/capabilities.cjs');
const mechanical = require('../../parity/row-probes/mechanical.cjs');
const {source} = require('../../parity/row-context.cjs');
const root = path.resolve(__dirname, '../../..');
const server = 'vscode/src/lsp-server.cjs', extension = 'vscode/src/extension.cjs', control = 'vscode/src/server-features/control.cjs';
const walk = dir => fs.readdirSync(path.join(root, dir), {withFileTypes: true}).flatMap(item => item.isDirectory() ? walk(dir + '/' + item.name) : item.name.endsWith('.cjs') ? [dir + '/' + item.name] : []);
const production = Object.fromEntries(walk('vscode/src').map(file => [file, source(file)]));
function context(files) {
  return {manifest: JSON.parse(source('vscode/package.json')), sourceFiles: Object.keys(files), source: file => files[file] ?? source(file), constituents: new Map(),
    requireAssertion: (file, name) => ({file, name, status: 'pass', boundary: 'synthetic mutation control'}),
    nativePrerequisites: {checks: [], pairedSession: false, independentJudgments: false, mode: 'offline'}};
}
const core = Object.fromEntries(Object.entries(production).filter(([file]) => !file.startsWith('vscode/src/server-features/')));
const protocolRows = capabilities.specs.filter(spec => spec.kind === 'custom-protocol');
const feature = body => `'use strict';\n${body}\nmodule.exports={register};\n`;
async function protocol(method, files) {
  const spec = capabilities.specs.find(item => item.id === 'protocol:' + method);
  const result = await capabilities.probe(spec, {id: spec.id, kind: spec.kind, detail: spec.detail}, context(files));
  return {...result, wire: result.evidence.find(item => item.observation === 'exact-wire-method')};
}
async function seen(method, body) {
  const result = await protocol(method, {...core, [control]: feature(body)});
  assert.equal(result.status, result.wire.registered ? 'fail' : 'missing');
  assert.equal(result.wire.registered, result.wire.matches.length > 0);
  return result.wire.matches.map(match => [match.file, match.kind, match.via]);
}
const status = 'dafny/compilation/status';

test('every frozen protocol row is found in a production feature and stays a nonpass', async () => {
  assert.equal(protocolRows.length, 10);
  for (const row of protocolRows) {
    const result = await protocol(row.detail.method, production);
    assert.equal(result.status, 'fail', row.id);
    assert.ok(result.wire.matches.every(match => match.file.startsWith('vscode/src/server-features/') && match.line > 0), row.id);
    assert.ok(result.unmet.some(item => /paired native/.test(item)) && result.unmet.some(item => /independent full-row/.test(item)), row.id);
    assert.equal((await protocol(row.detail.method, core)).status, 'missing', row.id + ' without its feature file');
  }
});
test('registered and emitted methods are seen with their file and call kind', async () => {
  assert.deepEqual(await seen('dafny/counterExample', "function register(server){server.onRequest('dafny/counterExample',()=>[]);}"), [[control, 'registers-request', []]]);
  assert.deepEqual(await seen(status, `function register(host){host.onNotification("${status}",()=>{});}`), [[control, 'registers-notification', []]]);
  assert.deepEqual(await seen(status, `const method='${status}';function register(server){server.notify(method,{});}`), [[control, 'emits-notification', []]]);
  assert.deepEqual(await seen(status, `const methods=Object.freeze({status:'${status}'});
    function create(server){const emit=(name,params)=>{try{server.notify(name,params);}catch{}};const once=(state,name,params)=>{emit(name,params);};once({},methods.status,{});}
    function register(server){return create(server);}`), [[control, 'emits-notification', ['emit', 'once']]]);
});
test('a method that is only mentioned is not seen', async () => {
  for (const body of [
    `// server.notify('${status}',{});\nfunction register(server){/* server.onRequest('${status}',()=>{}); */}`,
    `const method='${status}';function register(server){}module.exports.method=method;`,
    `function register(server){server.notify('window/logMessage',{message:'${status}'});}`,
    `function register(server){server.log("server.notify('${status}',{})");}`,
    `function register(server){server.log(\`\${1}server.notify('${status}',{})\`);}`,
    `function register(server){return /["'\`]server.notify('${status.replaceAll('/', '\\/')}',{})/;}`,
    `function register(server){server.addCapabilities({name:'${status}'});server.requests.get('${status}');}`,
    `/** @type {'${status}'} */function register(server){server.notify('window/'+'${status}',{});}`,
    `const other={notify(){}};function register(server){other.notify('${status}',{});server.service.notify('${status}',{});}`,
    `function unused(server){server.notify('${status}',{});}function register(server){}`,
    `const method='${status}';function register(server){const send=method=>server.notify(method,{});send('window/logMessage');}`,
    `const method='${status}';function register(server){let method='window/logMessage';server.notify(method,{});}`,
    `const methods=Object.freeze({status:'${status}',other:'window/logMessage'});function register(server){server.notify(methods.other,{});}`,
    `function register(server){server.onRequest('${status}');}`,
    `function register(server){if(server){}\n/'/.test('')&&server.log('; server.notify("${status}",{}); ');//'\n}`,
    `function register(server){const emit=name=>{name='window/logMessage';server.notify(name,{});};emit('${status}');}`,
    `function register(server){server=null||{notify(){}};server.notify('${status}',{});}`,
    `function register(server){try{server.log();}catch(server){server.notify('${status}',{});}}`,
    `const method='${status}';function register(server){try{server.log();}catch(method){server.notify(method,{});}}`,
    `function register(server){const emit=(a,b)=>server.notify(b,{});emit(...[1,'window/logMessage'],'${status}');}`,
    `function register(server){server.notify('${status}',{});}module.exports={};`
  ]) assert.deepEqual(await seen(status, body), [], body);
});
test('a file that is not an installed feature does not count', async () => {
  const body = `function register(server){server.notify('${status}',{});}`;
  assert.equal((await protocol(status, {...core, [control]: body})).status, 'missing', 'register is not exported');
  assert.equal((await protocol(status, {...core, 'vscode/src/features/control.cjs': feature(body)})).status, 'missing', 'client feature');
  const uninstalled = core[server].replace("require('./server-features/index.cjs')", "require('./other.cjs')");
  assert.notEqual(uninstalled, core[server]);
  assert.equal((await protocol(status, {...core, [server]: uninstalled, [control]: feature(body)})).status, 'missing', 'registry is not installed');
});
test('valid slash, template and line-continuation forms do not hide a following call', async () => {
  for (const text of ["if(server){}\n/'/.test('');", 'const o={return:4};o.return/2;"/";', "o`${/'/.test('')}`;", "'a\\\r\nb';", "const half=(4)/2,ratio=[4][0]/2;'/';"])
    assert.deepEqual(await seen(status, `function register(server){${text}server.notify('${status}',{});}`), [[control, 'emits-notification', []]], text);
});
test('a similar but different method name is not seen', async () => {
  for (const name of [status + '/', status + 'es', 'dafny/compilation', 'Dafny/compilation/status', 'solidityLean/compilation/status', ' ' + status])
    assert.deepEqual(await seen(status, `function register(server){server.notify('${name}',{});server.onRequest('${name}',()=>{});}`), [], name);
});

const traceCapability = capabilities.specs.find(spec => spec.id.includes('showVerificationTrace')) || capabilities.specs.find(spec => /VerificationTrace|verification-trace/.test(spec.id));
const traceCallsite = mechanical.specs.find(spec => spec.id.includes('dafnyLanguageClient') && spec.detail.expression.includes('counterExample'));
async function trace(text) {
  const ctx = context({...production, [extension]: text});
  const capability = await capabilities.probe(traceCapability, {id: traceCapability.id, kind: traceCapability.kind, detail: traceCapability.detail}, ctx);
  const callsite = await mechanical.probe(traceCallsite, ctx);
  const boundary = capability.evidence.find(item => item.observation === 'positioned-trace-production-boundary');
  const query = callsite.evidence.find(item => item.kind === 'positioned-trace-producer-query');
  assert.equal(boundary.requestAdapter, query.requestAdapter, 'both probes judge one install call');
  assert.ok(capability.status !== 'pass' && callsite.status !== 'pass');
  return {adapter: boundary.requestAdapter, installs: boundary.installs, capability: capability.unmet.includes(capabilities.traceUnmet), callsite: callsite.unmet.includes(capabilities.traceUnmet), status: callsite.status};
}
test('the production install call passes a request adapter although install() defaults to null', async () => {
  assert.match(production['vscode/src/trace-presentation.cjs'], /request=null/);
  const result = await trace(production[extension]);
  assert.deepEqual([result.adapter, result.capability, result.callsite, result.status], [true, false, false, 'fail']);
  assert.deepEqual(result.installs.map(item => item.request), ['traceRequest']);
});
test('a production install call without a request adapter keeps the unmet trace reason', async () => {
  const passed = 'request:traceRequest,';
  assert.equal(production[extension].split(passed).length, 2);
  for (const text of ['', 'request:null,', 'request:undefined,', 'request:()=>null,', 'request:async()=>{return null;},', 'request:()=>void(0),', 'request:()=>{output.appendLine("no producer");return null;},',
    'request:()=>({get(){return null;}}),', 'request:()=>{function f(){return f();}return null;},', 'request:absentAdapter,', '/* request:traceRequest, */', 'requests:traceRequest,', "note:'request:traceRequest',", 'request:traceRequest,...options,']) {
    const result = await trace(production[extension].replace(passed, text));
    assert.deepEqual([result.installs.length, result.adapter, result.capability, result.callsite, result.status], [1, false, true, true, 'missing'], text);
  }
  const uninstalled = production[extension].replace("require('./trace-presentation.cjs').install(", "/* require('./trace-presentation.cjs') */ (() => {})(");
  assert.deepEqual((await trace(uninstalled)).installs, []);
  assert.equal((await trace(uninstalled)).capability, true);
});
