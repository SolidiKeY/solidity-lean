'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const editor = require('../../../src/features/index.cjs');

function fixture(t, files) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'solidity-client-hooks-'));
  t.after(() => fs.rmSync(dir, {recursive:true, force:true}));
  for (const [name, body] of Object.entries(files)) fs.writeFileSync(path.join(dir, name), body);
  return dir;
}
function host(events) {
  const commands = new Map(), items = [];
  const item = kind => (...args) => {const value = {kind, args, disposed:0, dispose() {this.disposed++; events.push(`dispose ${kind} ${args[0] ?? ''}`.trim());}}; items.push(value); return value;};
  const vscode = {
    commands:{registerCommand(name, handler) {assert.ok(!commands.has(name), name); commands.set(name, handler); return {dispose() {commands.delete(name);}};}},
    window:{showInformationMessage() {}, createStatusBarItem:item('status'), createTextEditorDecorationType:item('decoration')}
  };
  const listeners = new Map();
  const service = {onNotification(method, handler) {
    if (!listeners.has(method)) listeners.set(method, new Set());
    listeners.get(method).add(handler);
    return {dispose() {listeners.get(method).delete(handler); events.push(`unlisten ${method}`);}};
  }, emit(method, params) {for (const handler of listeners.get(method) || []) handler(params);}};
  return {vscode, commands, items, service, listeners};
}

test('contributed commands come from vscode/package.json and skip core registrations', t => {
  const manifest = JSON.parse(fs.readFileSync(path.join(__dirname, '../../../package.json'), 'utf8'));
  assert.deepEqual(editor.contributedCommands(), manifest.contributes.commands.map(entry => entry.command));
  assert.deepEqual(editor.contributedCommands({contributes:{commands:[{command:'a'}, {command:'a'}, {title:'no command'}, null, {command:''}, {command:'b'}]}}), ['a', 'b']);
  assert.deepEqual(editor.contributedCommands({}), []);
  const events = [], h = host(events);
  const registry = editor.create({subscriptions:[]}, {vscode:h.vscode, output:{appendLine() {}}, contributed:['x.core', 'x.feature'], coreCommands:new Set(['x.core'])}, fixture(t, {}));
  assert.deepEqual(registry.commands, ['x.feature']);
  assert.deepEqual([...h.commands.keys()], ['x.feature']);
});

test('recordCommands records core registrations and forwards everything else', () => {
  const calls = [], vscode = {commands:{registerCommand(name) {calls.push(name); return {name};}, executeCommand: name => `ran ${name}`}, window:{marker:1}};
  const core = editor.recordCommands(vscode);
  assert.deepEqual(core.vscode.commands.registerCommand('solidityLean.verify', () => {}), {name:'solidityLean.verify'});
  assert.equal(core.vscode.commands.executeCommand('x'), 'ran x');
  assert.equal(core.vscode.window, vscode.window);
  assert.deepEqual([...core.names], ['solidityLean.verify']); assert.deepEqual(calls, ['solidityLean.verify']);
  const failing = editor.recordCommands({commands:{registerCommand() {throw Error('exists');}}});
  assert.throws(() => failing.vscode.commands.registerCommand('dup'), /exists/);
  assert.equal(failing.names.size, 0);
});

test('features own notification listeners, status-bar items and decorations, disposed with the feature', async t => {
  const events = [], h = host(events), messages = [];
  const dir = fixture(t, {
    'a.cjs': `exports.activate=(c,s)=>{
      s.onNotification('example/a',p=>s.events.push('a '+p.n));
      s.createStatusBarItem('a-left',1);
      s.vscode.window.createTextEditorDecorationType('a-deco');
      s.held.late=()=>s.createStatusBarItem('a-late');
    }`,
    'b.cjs': `exports.activate=(c,s)=>{s.onNotification('example/b',()=>{});s.vscode.window.createStatusBarItem('b-left');s.createDecorationType('b-deco');throw Error('broken')}`,
    'c.cjs': `exports.activate=(c,s)=>{s.held.c=s;}`
  });
  const held = {};
  const registry = editor.create({subscriptions:[]}, {vscode:h.vscode, service:h.service, output:{appendLine:x=>messages.push(x)}, events, held, contributed:[]}, dir);
  await registry.start({});
  assert.match(messages[0], /b\.cjs.*broken/);
  assert.deepEqual(events.splice(0), ['dispose decoration b-deco', 'dispose status b-left', 'unlisten example/b']);
  assert.equal(h.listeners.get('example/b').size, 0);
  h.service.emit('example/a', {n:1});
  held.late();
  assert.equal(held.c.vscode.window.showInformationMessage, h.vscode.window.showInformationMessage);
  assert.deepEqual(events.splice(0), ['a 1']);
  await registry.dispose(); await registry.dispose();
  assert.deepEqual(events, ['dispose status a-late', 'dispose decoration a-deco', 'dispose status a-left', 'unlisten example/a']);
  assert.ok(h.items.every(item => item.disposed === 1));
  h.service.emit('example/a', {n:2});
  assert.equal(events.includes('a 2'), false);
  assert.throws(() => held.c.onNotification('example/c', () => {}), /disposed/);
  assert.throws(() => held.c.createStatusBarItem(), /disposed/);
  assert.throws(() => held.c.vscode.window.createTextEditorDecorationType({}), /disposed/);
  assert.equal(h.items.length, 5);
});

test('a feature without a notification service fails visibly and keeps nothing', async t => {
  const events = [], h = host(events), messages = [];
  const dir = fixture(t, {'a.cjs': `exports.activate=(c,s)=>{s.createStatusBarItem('kept?');s.onNotification('example/a',()=>{})}`});
  const registry = editor.create({subscriptions:[]}, {vscode:h.vscode, output:{appendLine:x=>messages.push(x)}, contributed:[]}, dir);
  await registry.start({});
  assert.match(messages[0], /a\.cjs.*Server notifications are unavailable/);
  assert.deepEqual(events, ['dispose status kept?']);
  await registry.dispose();
});

test('language servers deliver subscribed notifications from the document owner and stop after disposal', async t => {
  const {LanguageServers} = require('../../../src/lsp-client.cjs');
  const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'solidity-client-hooks-server-')), nodePath = path.join(directory, 'fixture'), root = path.resolve(__dirname, '../../../..');
  t.after(() => fs.rmSync(directory, {recursive:true, force:true}));
  fs.writeFileSync(nodePath, '#!' + process.execPath + '\n' + `if(process.argv.includes('--version')){console.log(process.version);process.exit(0);}
const {RpcPeer}=require(${JSON.stringify(require.resolve('../../../src/rpc.cjs'))});const peer=new RpcPeer(process.stdin,process.stdout);
peer.onRequest('initialize',()=>({capabilities:{},serverInfo:{name:'Hooks fixture',version:'1.0.0'}}));
peer.onNotification('initialized',()=>peer.notify('solidityLean/serverVersion',{name:'Hooks fixture',version:'1.0.0'}));
peer.onNotification('textDocument/didOpen',params=>{const uri=params.textDocument.uri;peer.notify('example/early',{uri,n:1});peer.notify('example/early',{uri:'file:///foreign.sol',n:2});peer.notify('example/global',{n:3});});
peer.onRequest('fixture/emit',params=>{for(const [method,value] of params)peer.notify(method,value);return true;});
peer.onRequest('shutdown',()=>null);peer.onNotification('exit',()=>process.exit(0));`, {mode:0o700});
  const servers = new LanguageServers(() => ({backendPath:root, nodePath, automaticVerification:'never'}));
  const seen = [], logs = [];
  servers.on('log', message => logs.push(message));
  const early = servers.onNotification('example/early', params => seen.push(['early', params.n]));
  servers.onNotification('example/global', params => seen.push(['global', params.n]));
  assert.throws(() => servers.onNotification('', () => {}), /Invalid notification listener/);
  const doc = {uri:new URL('file:///hooks.sol'), version:1, isClosed:false, getText:() => 'contract C {}'};
  try {
    const client = await servers.open(doc);
    const late = servers.onNotification('example/late', params => {seen.push(['late', params.n]); if (params.n === 5) throw Error('listener broke');});
    servers.onNotification('window/logMessage', params => seen.push(['log', params.message]));
    await client.peer.request('fixture/emit', [['example/late', {n:4}], ['example/late', {n:5}], ['window/logMessage', {type:3, message:'hello'}]]);
    early.dispose(); late.dispose();
    await client.peer.request('fixture/emit', [['example/early', {uri:doc.uri.href, n:6}], ['example/late', {n:7}], ['example/global', {n:8}]]);
    assert.deepEqual(seen, [['early', 1], ['global', 3], ['late', 4], ['late', 5], ['log', 'hello'], ['global', 8]]);
    assert.ok(logs.includes('hello'));
    assert.ok(logs.some(message => /Notification listener for example\/late failed: listener broke/.test(message)));
  } finally {await servers.dispose();}
  assert.throws(() => servers.onNotification('example/after', () => {}), /disposed/);
});
