'use strict';
// Backend installation. Dafny's extension downloads Dafny releases; Solidity
// Lean's backend is a checkout of this repository, so `solidityLean.installBackend`
// fetches a tagged source tree with git (no shell, bounded, cancellable) into
// the extension's global storage and offers to point solidityLean.backendPath
// at it. A fresh checkout builds its Lean code on first verification.
//
// solidityLean.version selects what to install: "latest" (newest vX.Y.Z tag,
// the default), "latest-nightly" (the default branch head) or an exact X.Y.Z.
// After each server start the feature reports a custom backend path and offers
// an install when the backend's version differs from a pinned version.
const fs = require('node:fs');
const path = require('node:path');
const {spawn} = require('node:child_process');
const {terminateTree} = require('../backend.cjs');
const {processState} = require('../process-state.cjs');

const repository = 'https://github.com/SolidiKeY/solidity-lean.git';
const command = 'solidityLean.installBackend';
const semver = /^(\d+)\.(\d+)\.(\d+)$/;
const outputLimit = 1 << 20;
const listTimeoutMs = 30000, cloneTimeoutMs = 10 * 60 * 1000;
const requiredFiles = ['scripts/test-solidity.mjs', 'lean-toolchain'];

const compare = (a, b) => {const x = semver.exec(a).slice(1).map(Number), y = semver.exec(b).slice(1).map(Number); return x[0] - y[0] || x[1] - y[1] || x[2] - y[2];};
const major = version => Number(semver.exec(version)?.[1]);

/** Run git without a shell; resolves stdout, rejects with stderr on failure, timeout or abort. */
function runGit(args, {signal, timeoutMs = listTimeoutMs, git = 'git', cwd} = {}) {
  return new Promise((resolve, reject) => {
    if (signal?.aborted) {reject(Object.assign(new Error('Installation cancelled'), {code: 'CANCELLED'})); return;}
    // Own git's process group, so a cancelled clone also stops its transport helpers.
    const child = spawn(git, args, {cwd, shell: false, windowsHide: true, detached: process.platform !== 'win32', stdio: ['ignore', 'pipe', 'pipe'], env: {...process.env, GIT_TERMINAL_PROMPT: '0'}});
    child.ownedGroup = process.platform !== 'win32'; child.processBirth = processState(child.pid)?.birth;
    let stdout = '', stderr = '', done = false;
    const finish = (error, value) => {if (done) return; done = true; clearTimeout(timer); signal?.removeEventListener('abort', abort); error ? reject(error) : resolve(value);};
    const stop = error => {try {terminateTree(child);} catch {} finish(error);};
    const abort = () => stop(Object.assign(new Error('Installation cancelled'), {code: 'CANCELLED'}));
    const timer = setTimeout(() => stop(new Error(`git ${args[0]} timed out after ${timeoutMs} ms`)), timeoutMs);
    signal?.addEventListener('abort', abort, {once: true});
    child.on('error', error => finish(new Error(`Cannot run git: ${error.message}`, {cause: error})));
    child.stdout.setEncoding('utf8'); child.stderr.setEncoding('utf8');
    child.stdout.on('data', chunk => {stdout += chunk; if (stdout.length > outputLimit) stop(new Error(`git ${args[0]} output exceeded 1 MiB`));});
    child.stderr.on('data', chunk => {stderr = (stderr + chunk).slice(-4000);});
    child.on('close', code => code === 0 ? finish(null, stdout) : finish(new Error(`git ${args[0]} exited ${code}${stderr.trim() ? ': ' + stderr.trim() : ''}`)));
  });
}

/** Newest vX.Y.Z tag in `git ls-remote --tags --refs` output, or null. */
function latestTag(listing) {
  const versions = [...String(listing).matchAll(/refs\/tags\/v(\d+\.\d+\.\d+)$/gm)].map(match => match[1]);
  return versions.sort(compare).at(-1) || null;
}

/** The version a backend checkout declares in vscode/package.json, or 'unknown'. */
function backendVersion(backendPath) {
  try {
    const file = path.join(backendPath, 'vscode', 'package.json');
    if (fs.statSync(file).size > 1 << 20) return 'unknown';
    const version = JSON.parse(fs.readFileSync(file, 'utf8')).version;
    return typeof version === 'string' && semver.test(version) ? version : 'unknown';
  } catch {return 'unknown';}
}

function installedBackend(directory) {
  try {return requiredFiles.every(file => fs.statSync(path.join(directory, file)).isFile());} catch {return false;}
}

function createInstaller({vscode, output, storage, repository: source = repository, git = 'git', signal, now = Date.now}) {
  const window = vscode.window || {};
  const log = message => output?.appendLine?.(message);
  const info = (...args) => signal?.aborted ? Promise.resolve() : Promise.resolve(window.showInformationMessage?.(...args));
  const pending = new Map();
  // git runs in the storage directory, never inside a repository whose config could apply.
  const gitOptions = extra => ({signal, git, cwd: storage, ...extra});
  async function resolveVersion(requested) {
    const stable = async () => {
      const version = latestTag(await runGit(['ls-remote', '--tags', '--refs', source], gitOptions()));
      if (!version) throw new Error(`No vX.Y.Z release tag found in ${source}`);
      info(`Using latest stable version: ${version}`);
      return {label: version, ref: 'v' + version};
    };
    if (requested === 'latest') return stable();
    if (requested === 'latest-nightly') {
      try {
        const head = /^([0-9a-f]{40})\s+HEAD$/m.exec(await runGit(['ls-remote', source, 'HEAD'], gitOptions()))?.[1];
        if (!head) throw new Error('no HEAD commit');
        const label = 'nightly-' + head.slice(0, 12);
        info(`Using latest nightly version: ${label}`);
        return {label, ref: null, commit: head};
      } catch (error) {
        if (error.code === 'CANCELLED') throw error;
        if (!signal?.aborted) Promise.resolve(window.showWarningMessage?.('Failed to install latest nightly version of Solidity Lean. Using latest stable version instead.\n' + `The nightly lookup failed with: ${error.message}`));
        return stable();
      }
    }
    if (semver.test(requested)) return {label: requested, ref: 'v' + requested};
    throw new Error(`solidityLean.version must be "latest", "latest-nightly" or X.Y.Z, not ${JSON.stringify(requested)}`);
  }
  async function install(requested) {
    if (vscode.workspace?.isTrusted === false) throw new Error('Installing a backend requires a trusted workspace');
    if (!storage) throw new Error('Extension storage is unavailable');
    fs.mkdirSync(storage, {recursive: true});
    const version = await resolveVersion(requested);
    info(`Installing Solidity Lean backend ${version.label}...`);
    const root = path.join(storage, 'backend'), target = path.join(root, version.label);
    if (!installedBackend(target)) {
      fs.mkdirSync(root, {recursive: true});
      const temporary = path.join(root, `.${version.label}-${process.pid}-${now()}`);
      info(`Downloading Solidity Lean ${version.label} from ${source}`);
      try {
        await runGit(['clone', '--quiet', '--depth', '1', ...(version.ref ? ['--branch', version.ref] : []), '--', source, temporary], gitOptions({timeoutMs: cloneTimeoutMs}));
        if (version.commit) {
          const head = (await runGit(['rev-parse', 'HEAD'], gitOptions({cwd: temporary}))).trim();
          if (head !== version.commit) throw new Error(`default branch moved from ${version.commit} to ${head} during download; retry`);
        }
        if (!installedBackend(temporary)) throw new Error(`${version.label} is not a Solidity Lean backend (missing ${requiredFiles.join(' or ')})`);
        // Another window may finish the same version first; its complete checkout wins.
        try {fs.renameSync(temporary, target);} catch (error) {if (!installedBackend(target)) throw error;}
      } finally {fs.rmSync(temporary, {recursive: true, force: true});}
      info(`Downloaded Solidity Lean ${version.label} to ${target}`);
    }
    log(`Solidity Lean backend ${version.label} installed at ${target}.`);
    return {version: version.label, backendPath: target};
  }
  return {
    install(requested = 'latest') {
      if (!pending.has(requested)) pending.set(requested, install(requested).finally(() => pending.delete(requested)));
      return pending.get(requested);
    },
    resolveVersion
  };
}

function activate(context, services) {
  const {vscode} = services;
  const log = message => services.output?.appendLine?.(message);
  const abort = new AbortController();
  const installer = createInstaller({vscode, output: services.output, storage: services.installStorage ?? context.globalStorageUri?.fsPath, repository: services.installRepository, signal: abort.signal});
  const configuration = uri => vscode.workspace?.getConfiguration?.('solidityLean', uri);
  const reported = new Set();
  let live = true;
  async function run(requested, uri) {
    const version = requested ?? configuration(uri)?.get?.('version', 'latest') ?? 'latest';
    try {
      const result = await installer.install(version);
      if (!live) return result;
      const selection = await Promise.resolve(vscode.window?.showInformationMessage?.(`Solidity Lean backend ${result.version} installed at ${result.backendPath}.`, 'Use this backend'));
      if (live && selection === 'Use this backend') await configuration(uri)?.update?.('backendPath', result.backendPath, vscode.ConfigurationTarget?.Global ?? 1);
      return result;
    } catch (error) {
      if (!live || error.code === 'CANCELLED') return undefined;
      log(`Solidity Lean backend installation failed: ${error.message}`);
      Promise.resolve(vscode.window?.showErrorMessage?.(`Solidity Lean backend installation failed: ${error.message}`));
      return undefined;
    }
  }
  services.registerCommand(command, version => run(typeof version === 'string' ? version : undefined));
  // After a server starts, report a custom backend and a version that differs from a pin.
  const check = identity => {
    if (!live) return;
    for (const uri of identity?.uris || []) {
      const doc = (vscode.workspace?.textDocuments || []).find(item => item.uri?.toString() === uri);
      let backendPath;
      try {backendPath = doc && services.service?.configuration?.(doc)?.backendPath;} catch {continue;}
      if (!backendPath) continue;
      const cfg = configuration(doc.uri), inspected = cfg?.inspect?.('backendPath');
      const custom = [inspected?.globalValue, inspected?.workspaceValue, inspected?.workspaceFolderValue].some(value => typeof value === 'string' && value !== '');
      if (custom && !reported.has('path ' + backendPath)) {reported.add('path ' + backendPath); vscode.window?.showInformationMessage?.(`Using ${backendPath} as Solidity Lean backend`);}
      const pinned = cfg?.get?.('version', 'latest');
      if (!semver.test(pinned ?? '') || reported.has(`pin ${backendPath} ${pinned}`)) continue;
      const current = backendVersion(backendPath);
      if (current === 'unknown' || pinned === current) continue;
      reported.add(`pin ${backendPath} ${pinned}`);
      const prompt = major(pinned) > major(current)
        ? [`Solidity Lean ${pinned} is out! You are using backend ${current}, but because this is a major change, we want you to confirm the switch.`, 'See migration instructions', 'Install', 'Decline']
        : [`solidityLean.version is ${pinned}, but the backend at ${backendPath} is ${current}.`, 'Install', 'Decline'];
      Promise.resolve(vscode.window?.showInformationMessage?.(...prompt)).then(selection => {
        if (!live) return undefined;
        if (selection === 'Install') return run(pinned, doc.uri);
        if (selection === 'See migration instructions') return vscode.env?.openExternal?.(vscode.Uri.parse('https://github.com/SolidiKeY/solidity-lean/blob/master/vscode/README.md'));
        return undefined;
      }).catch(error => {if (live) log('Installation action failed: ' + error.message);});
    }
  };
  services.service?.on?.('identity', check);
  check(services.identity);
  return {installer, run, dispose() {live = false; abort.abort(); services.service?.removeListener?.('identity', check);}};
}

module.exports = {activate, createInstaller, runGit, latestTag, backendVersion, installedBackend, command, repository};
