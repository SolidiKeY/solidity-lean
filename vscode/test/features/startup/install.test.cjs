// Backend installation (features/install.cjs) against a local git repository.
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {execFileSync} = require('node:child_process');
const {pathToFileURL} = require('node:url');
const {EventEmitter} = require('node:events');
const install = require('../../../src/features/install.cjs');

const git = (cwd, ...args) => execFileSync('git', args, {cwd, encoding: 'utf8', env: {...process.env, GIT_CONFIG_NOSYSTEM: '1', GIT_AUTHOR_NAME: 't', GIT_AUTHOR_EMAIL: 't@t', GIT_COMMITTER_NAME: 't', GIT_COMMITTER_EMAIL: 't@t'}});
function temp(t, prefix) {const dir = fs.mkdtempSync(path.join(os.tmpdir(), prefix)); t.after(() => fs.rmSync(dir, {recursive: true, force: true})); return dir;}
// A backend repository with releases v0.5.4, v0.5.5 and v1.0.0 plus an untagged head.
function repository(t) {
  const dir = temp(t, 'solidity-install-repo-');
  git(dir, 'init', '-q', '-b', 'master');
  const release = version => {
    fs.mkdirSync(path.join(dir, 'scripts'), {recursive: true}); fs.mkdirSync(path.join(dir, 'vscode'), {recursive: true});
    fs.writeFileSync(path.join(dir, 'scripts/test-solidity.mjs'), '// backend\n'); fs.writeFileSync(path.join(dir, 'lean-toolchain'), 'leanprover/lean4:v4\n');
    fs.writeFileSync(path.join(dir, 'vscode/package.json'), JSON.stringify({version}));
    git(dir, 'add', '-A'); git(dir, 'commit', '-qm', version);
  };
  for (const version of ['0.5.4', '0.5.5', '1.0.0']) {release(version); git(dir, 'tag', 'v' + version);}
  git(dir, 'tag', 'not-a-release');
  release('1.1.0-dev');
  return {dir, url: pathToFileURL(dir).href, head: git(dir, 'rev-parse', 'HEAD').trim()};
}
function window(answers = {}) {
  const messages = [];
  const record = kind => (...args) => {messages.push([kind, ...args]); return Promise.resolve(answers[kind]?.(args[0]));};
  return {messages, window: {showInformationMessage: record('info'), showWarningMessage: record('warning'), showErrorMessage: record('error')}};
}

test('latest-tag selection, declared backend version and install validation', t => {
  assert.equal(install.latestTag('a\trefs/tags/v0.9.0\nb\trefs/tags/v0.10.0\nc\trefs/tags/v1.0.0-rc\nd\trefs/tags/x\n'), '0.10.0');
  assert.equal(install.latestTag(''), null);
  const dir = temp(t, 'solidity-install-version-');
  assert.equal(install.backendVersion(dir), 'unknown');
  fs.mkdirSync(path.join(dir, 'vscode')); fs.writeFileSync(path.join(dir, 'vscode/package.json'), '{"version":"0.5.5"}');
  assert.equal(install.backendVersion(dir), '0.5.5');
  fs.writeFileSync(path.join(dir, 'vscode/package.json'), '{"version":"0.5"}');
  assert.equal(install.backendVersion(dir), 'unknown');
  assert.equal(install.installedBackend(dir), false);
});

test('latest installs the newest release tag with the Dafny installer message sequence, once', async t => {
  const repo = repository(t), storage = temp(t, 'solidity-install-store-'), w = window();
  const installer = install.createInstaller({vscode: {window: w.window, workspace: {isTrusted: true}}, storage, repository: repo.url});
  const [first, shared] = [installer.install('latest'), installer.install('latest')];
  assert.equal(first, shared, 'concurrent installs share one download');
  const result = await first;
  const target = path.join(storage, 'backend', '1.0.0');
  assert.deepEqual(result, {version: '1.0.0', backendPath: target});
  assert.deepEqual(w.messages, [
    ['info', 'Using latest stable version: 1.0.0'],
    ['info', 'Installing Solidity Lean backend 1.0.0...'],
    ['info', `Downloading Solidity Lean 1.0.0 from ${repo.url}`],
    ['info', `Downloaded Solidity Lean 1.0.0 to ${target}`]
  ]);
  assert.equal(install.backendVersion(target), '1.0.0');
  assert.deepEqual(fs.readdirSync(path.join(storage, 'backend')), ['1.0.0'], 'no temporary checkout is left behind');
  // Another installer (another window) reuses the complete checkout.
  const other = await install.createInstaller({vscode: {window: {}}, storage: storage, repository: repo.url, now: () => -1}).install('1.0.0');
  assert.equal(other.backendPath, target);
  const [older, exact] = [installer.install('0.5.4'), installer.install('1.0.0')];
  assert.notEqual(older, exact, 'a different version is not answered by another download');
  assert.equal((await older).version, '0.5.4');
  w.messages.length = 0;
  await exact;
  w.messages.length = 0;
  await installer.install('1.0.0');
  assert.deepEqual(w.messages.map(message => message[1]), ['Installing Solidity Lean backend 1.0.0...'], 'an installed version is not downloaded again');
});

test('an exact version installs its tag; latest-nightly installs the default branch head', async t => {
  const repo = repository(t), storage = temp(t, 'solidity-install-store-'), w = window();
  const installer = install.createInstaller({vscode: {window: w.window}, storage, repository: repo.url});
  assert.equal(install.backendVersion((await installer.install('0.5.4')).backendPath), '0.5.4');
  const nightly = await installer.install('latest-nightly');
  assert.equal(nightly.version, 'nightly-' + repo.head.slice(0, 12));
  assert.equal(install.backendVersion(nightly.backendPath), 'unknown');
  assert.equal(JSON.parse(fs.readFileSync(path.join(nightly.backendPath, 'vscode/package.json'))).version, '1.1.0-dev');
  assert.ok(w.messages.some(([kind, text]) => kind === 'info' && text === `Using latest nightly version: ${nightly.version}`));
});

test('a failed nightly lookup warns and falls back to the latest stable release', async t => {
  const repo = repository(t), storage = temp(t, 'solidity-install-store-'), bin = temp(t, 'solidity-install-git-'), w = window();
  const fakeGit = path.join(bin, 'git');
  fs.writeFileSync(fakeGit, `#!${process.execPath}\nconst a=process.argv.slice(2);if(a[0]==='ls-remote'&&a.at(-1)==='HEAD'){process.stderr.write('no head');process.exit(2);}\nconst r=require('node:child_process').spawnSync('git',a,{stdio:'inherit'});process.exit(r.status);\n`, {mode: 0o700});
  const installer = install.createInstaller({vscode: {window: w.window}, storage, repository: repo.url, git: fakeGit});
  const result = await installer.install('latest-nightly');
  assert.equal(result.version, '1.0.0');
  const warning = w.messages.find(([kind]) => kind === 'warning');
  assert.match(warning[1], /^Failed to install latest nightly version of Solidity Lean\. Using latest stable version instead\.\n.*no head/s);
  assert.ok(w.messages.some(([, text]) => text === 'Using latest stable version: 1.0.0'));
});

test('invalid requests, missing tags, untrusted workspaces and missing storage fail without a checkout', async t => {
  const repo = repository(t), storage = temp(t, 'solidity-install-store-');
  const installer = install.createInstaller({vscode: {window: {}}, storage, repository: repo.url});
  await assert.rejects(installer.install('9.9.9'), /git clone exited/);
  await assert.rejects(installer.install('v1'), /must be "latest", "latest-nightly" or X\.Y\.Z/);
  await assert.rejects(install.createInstaller({vscode: {window: {}, workspace: {isTrusted: false}}, storage, repository: repo.url}).install('1.0.0'), /trusted workspace/);
  await assert.rejects(install.createInstaller({vscode: {window: {}}, repository: repo.url}).install('1.0.0'), /storage is unavailable/);
  const empty = temp(t, 'solidity-install-empty-'); git(empty, 'init', '-q', '-b', 'master'); fs.writeFileSync(path.join(empty, 'README'), 'x'); git(empty, 'add', '-A'); git(empty, 'commit', '-qm', 'x'); git(empty, 'tag', 'v2.0.0');
  await assert.rejects(install.createInstaller({vscode: {window: {}}, storage, repository: pathToFileURL(empty).href}).install('2.0.0'), /not a Solidity Lean backend/);
  assert.deepEqual(fs.readdirSync(path.join(storage, 'backend')), []);
});

test('disposal cancels a running download and removes its partial checkout', async t => {
  const storage = temp(t, 'solidity-install-store-'), bin = temp(t, 'solidity-install-git-');
  const fakeGit = path.join(bin, 'git'), started = path.join(bin, 'started');
  fs.writeFileSync(fakeGit, `#!${process.execPath}\nconst fs=require('node:fs');fs.mkdirSync(process.argv.at(-1),{recursive:true});fs.writeFileSync(${JSON.stringify(started)},'');setTimeout(()=>{},60000);\n`, {mode: 0o700});
  const abort = new AbortController();
  const installer = install.createInstaller({vscode: {window: {}}, storage, repository: 'file:///unused', git: fakeGit, signal: abort.signal});
  const pending = installer.install('1.0.0');
  while (!fs.existsSync(started)) await new Promise(resolve => setTimeout(resolve, 10));
  abort.abort();
  await assert.rejects(pending, error => error.code === 'CANCELLED');
  assert.deepEqual(fs.readdirSync(path.join(storage, 'backend')), []);
});

function activation(t, {config = {}, inspect = {}, answers = {}, backendPath}) {
  const repo = repository(t), storage = temp(t, 'solidity-install-store-'), w = window(answers), updates = [], commands = new Map(), opened = [];
  const doc = {uri: {toString: () => 'file:///w/a.sol'}};
  const service = Object.assign(new EventEmitter(), {configuration: () => ({backendPath})});
  const cfg = {get: (key, fallback) => config[key] ?? fallback, inspect: key => key === 'backendPath' ? inspect : undefined, update: (...args) => {updates.push(args); return Promise.resolve();}};
  const vscode = {window: w.window, workspace: {isTrusted: true, textDocuments: [doc], getConfiguration: () => cfg}, ConfigurationTarget: {Global: 1}, env: {openExternal: uri => opened.push(uri)}, Uri: {parse: text => text}};
  const services = {vscode, service, output: {appendLine() {}}, installStorage: storage, installRepository: repo.url, registerCommand: (name, handler) => {commands.set(name, handler); return {dispose() {commands.delete(name);}};}};
  return {repo, storage, w, updates, commands, opened, service, services, identity: {serverInfo: {version: '0.5.5'}, uris: ['file:///w/a.sol']}};
}
const settle = () => new Promise(resolve => setTimeout(resolve, 20));

test('a custom backend path is reported once, and the install command can switch to the installed backend', async t => {
  const backend = temp(t, 'solidity-install-backend-');
  const h = activation(t, {inspect: {globalValue: backend}, backendPath: backend, answers: {info: text => /installed at/.test(text) ? 'Use this backend' : undefined}});
  const feature = install.activate({}, {...h.services, identity: h.identity});
  h.service.emit('identity', h.identity);
  assert.deepEqual(h.w.messages, [['info', `Using ${backend} as Solidity Lean backend`]]);
  const result = await h.commands.get(install.command)('0.5.5');
  assert.equal(result.version, '0.5.5');
  assert.deepEqual(h.updates, [['backendPath', path.join(h.storage, 'backend', '0.5.5'), 1]]);
  feature.dispose();
});

test('a pinned major version change asks for confirmation before installing; a failure is an error message', async t => {
  const backend = temp(t, 'solidity-install-backend-');
  fs.mkdirSync(path.join(backend, 'vscode')); fs.writeFileSync(path.join(backend, 'vscode/package.json'), '{"version":"0.5.5"}');
  const h = activation(t, {config: {version: '1.0.0'}, backendPath: backend, answers: {info: text => /is out!/.test(text) ? 'Install' : undefined}});
  const feature = install.activate({}, {...h.services, identity: h.identity});
  h.service.emit('identity', h.identity);
  for (let n = 0; n < 500 && !h.w.messages.some(([, text]) => /installed at/.test(text)); n++) await settle();
  assert.ok(h.w.messages.some(([, text]) => /installed at/.test(text)), 'the confirmed install completes');
  assert.deepEqual(h.w.messages[0], ['info', 'Solidity Lean 1.0.0 is out! You are using backend 0.5.5, but because this is a major change, we want you to confirm the switch.', 'See migration instructions', 'Install', 'Decline']);
  assert.equal(h.w.messages.filter(([, text]) => /is out!/.test(text)).length, 1, 'asked once per backend and pin');
  assert.equal(h.updates.length, 0, 'the backend path changes only on request');
  const failed = await h.commands.get(install.command)('8.8.8');
  assert.equal(failed, undefined);
  assert.match(h.w.messages.at(-1)[1], /^Solidity Lean backend installation failed: git clone exited/);
  assert.equal(h.w.messages.at(-1)[0], 'error');
  feature.dispose();
});

test('a pinned minor difference offers an install; an unpinned or matching backend asks nothing', async t => {
  const backend = temp(t, 'solidity-install-backend-');
  fs.mkdirSync(path.join(backend, 'vscode')); fs.writeFileSync(path.join(backend, 'vscode/package.json'), '{"version":"0.5.5"}');
  for (const [version, expected] of [['latest', 0], ['0.5.5', 0], ['0.5.4', 1]]) {
    const h = activation(t, {config: {version}, backendPath: backend});
    const feature = install.activate({}, {...h.services, identity: h.identity});
    assert.equal(h.w.messages.length, expected, version);
    if (expected) assert.deepEqual(h.w.messages[0], ['info', `solidityLean.version is 0.5.4, but the backend at ${backend} is 0.5.5.`, 'Install', 'Decline']);
    feature.dispose();
    h.service.emit('identity', h.identity);
    assert.equal(h.w.messages.length, expected, 'disposed features stop checking');
  }
});
