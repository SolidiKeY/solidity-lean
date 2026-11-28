#!/usr/bin/env node
/** Compare the entire live benchmark corpus, or explicitly regenerate its pin. */
import {readFileSync,writeFileSync,renameSync} from 'node:fs';
import {dirname,join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {runCorpus} from './runtime.mjs';

const root=resolve(dirname(fileURLToPath(import.meta.url)),'../..');
const pin=join(root,'scripts/fast-mode-corpus/verdicts.json');
const args=process.argv.slice(2);
if (args.length>1 || (args.length===1 && args[0]!=='--write-pin')) throw Error('usage: node scripts/fast-mode-corpus/run.mjs [--write-pin]');
const writing=args[0]==='--write-pin';
let pinned;
if (!writing) {
  pinned=JSON.parse(readFileSync(pin,'utf8'));
  if (!Array.isArray(pinned) || !pinned.length) throw Error('invalid verdict pin');
}
const result=await runCorpus({root,pinned,allowUnpinned:writing,
  progress:event=>process.stderr.write(JSON.stringify(event)+'\n')});
for (const finding of result.findings) process.stderr.write(`FINDING ${finding}\n`);
if (writing && result.coverageComplete) {
  const temporary=pin+`.$${process.pid}.tmp`;
  writeFileSync(temporary,JSON.stringify(result.table,null,2)+'\n',{flag:'wx'});
  renameSync(temporary,pin);
  process.stdout.write(`Pinned ${result.table.length} function rows${result.verdictsComplete ? "" : " (null means no verdict)"}\n`);
}
if (result.status!=='agree') process.exitCode=1;
else if (!writing) process.stdout.write(`Matched ${result.table.length} function verdicts\n`);
