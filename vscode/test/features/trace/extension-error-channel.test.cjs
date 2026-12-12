'use strict';
// extension.cjs routes verification trace request/copy failures to the output channel and
// showErrorMessage; the absent-producer notice stays informational (output + showInformationMessage).
// Production has no positioned producer, so a failing request is injected by wrapping install while
// keeping the handlers extension.cjs passes. This does not establish a native trace producer.
const test = require('node:test'), assert = require('node:assert/strict');
const {mock} = require('../../mock.cjs');
const presentation = require('../../../src/trace-presentation.cjs');
const {createExtension} = require('../../../src/extension.cjs');
const settle = () => new Promise(resolve => setImmediate(resolve));

function setup(request) {
  const env = mock(), infos = [], original = presentation.install;
  env.vscode.window.showInformationMessage = message => {infos.push(message);};
  const execute = env.vscode.commands.executeCommand;
  env.vscode.commands.executeCommand = (id, ...args) => id === 'setContext' ? undefined : execute(id, ...args);
  if (request) presentation.install = (vscode, context, options) => original(vscode, context, {...options, request});
  try {env.api = createExtension(env.vscode, env.context, async () => ({results: [], errors: []}));}
  finally {presentation.install = original;}
  return Object.assign(env, {infos, command: async name => {await env.commands.get('solidityLean.' + name)(); await settle();}});
}

for (const [name, message] of [['showVerificationTrace', 'Verification trace request failed: backend down'], ['copyVerificationTrace', 'Copying verification trace failed: backend down']])
  test(name + ' failure reaches the output channel and showErrorMessage', async () => {
    const env = setup(async () => {throw Error('backend down');});
    try {
      await env.command(name);
      assert.ok(env.logs.includes(message));
      assert.ok(env.notices.includes(message));
      assert.deepEqual(env.infos, []);
    } finally {await env.api.dispose();}
  });

test('absent producer notice stays informational', async () => {
  const env = setup(null);
  try {
    await env.command('showVerificationTrace');
    assert.ok(env.logs.includes(presentation.unavailable));
    assert.deepEqual(env.infos, [presentation.unavailable]);
    assert.ok(!env.notices.includes(presentation.unavailable));
  } finally {await env.api.dispose();}
});
