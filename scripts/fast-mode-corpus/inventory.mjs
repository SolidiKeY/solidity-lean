/** Discover the contracts and functions actually declared by each benchmark module. */
import {execFileSync} from 'node:child_process';
import {mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {benchmarkModules} from './modules.mjs';

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const run = (command, args, env = {}) => execFileSync(command, args, {
  cwd: root, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'],
  env: {...process.env, LEAN_NUM_THREADS: '1', ...env}, maxBuffer: 64 * 1024 * 1024,
  timeout: 30 * 60 * 1000,
});

export function inventory(modules = benchmarkModules()) {
  if (!modules.length) throw new Error('benchmark corpus is empty');
  const parent = join(root, '.lake', 'fast-mode-corpus');
  mkdirSync(parent, {recursive: true});
  const scratch = mkdtempSync(join(parent, 'inventory-'));
  try {
    run('lake', ['build', ...modules]);
    run('lake', ['lean', 'scripts/fast-mode-corpus/Inventory.lean', '--', '-j1',
      '-o', join(scratch, 'Inventory.olean')]);
    const output = join(scratch, 'inventory.json');
    const input = join(scratch, 'Main.lean');
    writeFileSync(input, `${modules.map(m => `import ${m}`).join('\n')}\nimport Inventory\n#benchmark_inventory ${JSON.stringify(output)}\n`);
    run('lake', ['lean', input, '--', '-j1'],
      {LEAN_PATH: [scratch, process.env.LEAN_PATH].filter(Boolean).join(':')});
    const contracts = JSON.parse(readFileSync(output, 'utf8'));
    if (!Array.isArray(contracts) || !contracts.length) throw new Error('no benchmark contracts discovered');
    const seen = new Set();
    for (const contract of contracts) {
      if (!modules.includes(contract.module) || typeof contract.contract !== 'string' || seen.has(contract.contract))
        throw new Error(`invalid or duplicate contract: ${JSON.stringify(contract)}`);
      if (!Array.isArray(contract.functions) || !Array.isArray(contract.report) ||
          typeof contract.constructor !== 'boolean' || typeof contract.hasReport !== 'boolean')
        throw new Error(`malformed contract inventory: ${contract.contract}`);
      const names = new Set();
      for (const row of contract.functions) {
        if (typeof row.name !== 'string' || !row.name || typeof row.skip !== 'boolean' || names.has(row.name))
          throw new Error(`invalid or duplicate function in ${contract.contract}`);
        if (row.sourceDecl !== null && (!row.sourceDecl || typeof row.sourceDecl !== 'object' ||
            (row.sourceDecl.declaration !== null && !Number.isSafeInteger(row.sourceDecl.declaration)) ||
            typeof row.sourceDecl.name !== 'string' ||
            (row.sourceDecl.signature !== null && typeof row.sourceDecl.signature !== 'string') ||
            typeof row.sourceDecl.getter !== 'boolean'))
          throw new Error(`invalid source identity in ${contract.contract}.${row.name}`);
        names.add(row.name);
      }
      const ids = new Set();
      for (const row of contract.report) {
        if (!Number.isSafeInteger(row.sourceId) || ids.has(row.sourceId) ||
            typeof row.name !== 'string' || !row.name || typeof row.sourceName !== 'string' ||
            typeof row.sourceSignature !== 'string' || !Array.isArray(row.params) ||
            typeof row.status !== 'string' || typeof row.tag !== 'string' || typeof row.reason !== 'string')
          throw new Error(`invalid or duplicate report row in ${contract.contract}`);
        ids.add(row.sourceId);
      }
      if (!contract.hasReport && contract.report.length) throw new Error(`unexpected report in ${contract.contract}`);
      seen.add(contract.contract);
    }
    const represented = new Set(contracts.map(contract => contract.module));
    const missing = modules.filter(module => !represented.has(module));
    if (missing.length) throw new Error(`benchmark modules without discovered contracts: ${missing.join(', ')}`);
    const compare = (a, b) => a < b ? -1 : a > b ? 1 : 0;
    contracts.sort((a, b) => compare(a.module, b.module) || compare(a.contract, b.contract));
    return {modules, contracts};
  } finally {
    rmSync(scratch, {recursive: true, force: true});
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  process.stdout.write(JSON.stringify(inventory(), null, 2) + '\n');
}
