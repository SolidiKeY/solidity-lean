// The server declares the five navigation providers as empty option objects, the
// values the Dafny reference server sends. rename.test.cjs shows prepareRename is still answered.
'use strict';
const test = require('node:test'), assert = require('node:assert/strict'), path = require('node:path'), fs = require('node:fs'), os = require('node:os');
const {PassThrough} = require('node:stream'), {pathToFileURL} = require('node:url');
const {RpcPeer} = require('../../../src/rpc.cjs'), {startServer} = require('../../../src/lsp-server.cjs');

const rows = {
  'handler:DafnyDocumentSymbolHandler': 'documentSymbolProvider',
  'handler:DafnyDefinitionHandler': 'definitionProvider',
  'handler:DafnyReferencesHandler': 'referencesProvider',
  'handler:DafnyRenameHandler': 'renameProvider',
  'handler:DafnyWorkspaceSymbolHandler': 'workspaceSymbolProvider'
};

test(Object.keys(rows).join(', ') + ': the initialize reply of the production server declares each provider as {} and keeps every other capability', async t => {
  const root = path.resolve(__dirname, '../../../..');
  // Initialization fingerprints the compiler checkout but compiles nothing; a checkout that
  // pins no compiler keeps this test independent of where the pinned soljson is installed.
  const solkey = fs.mkdtempSync(path.join(os.tmpdir(), 'navigation-capabilities-')), previous = process.env.SOLKEY_ROOT;
  fs.mkdirSync(path.join(solkey, 'keyext.solidity.core')); fs.writeFileSync(path.join(solkey, 'keyext.solidity.core/build.gradle'), '');
  process.env.SOLKEY_ROOT = solkey;
  t.after(() => { if (previous === undefined) delete process.env.SOLKEY_ROOT; else process.env.SOLKEY_ROOT = previous; fs.rmSync(solkey, {recursive: true, force: true}); });
  const toServer = new PassThrough(), toClient = new PassThrough(), client = new RpcPeer(toClient, toServer), instance = startServer(toServer, toClient);
  try {
    const {capabilities} = await client.request('initialize', {rootUri: pathToFileURL(root).href, capabilities: {}, initializationOptions: {backendPath: root}});
    for (const key of Object.values(rows)) assert.deepEqual(capabilities[key], {}, key);
    assert.equal(capabilities.hoverProvider, true);
    assert.equal(capabilities.documentHighlightProvider, true);
    assert.equal(capabilities.documentFormattingProvider, true);
    assert.deepEqual(capabilities.completionProvider, {triggerCharacters: ['.']});
    assert.deepEqual(capabilities.codeActionProvider, {codeActionKinds: ['quickfix'], resolveProvider: true});
    assert.deepEqual(capabilities.signatureHelpProvider, {triggerCharacters: ['(', ',']});
    assert.deepEqual(capabilities.textDocumentSync, {openClose: true, change: 2, save: {includeText: true}});
    assert.ok(capabilities.experimental.solidityLeanRequests.includes('solidityLean/navigation/refinement'));
    await client.request('shutdown');
  } finally { client.close(); toServer.destroy(); toClient.destroy(); await instance.service?.dispose(); }
});
