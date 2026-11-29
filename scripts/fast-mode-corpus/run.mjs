#!/usr/bin/env node
/** Serialize corpus checks with other repository writers. */
import {spawnSync} from 'node:child_process';
import {existsSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
// Fail before waiting on a lock when the required pin is absent.
if (!process.argv.includes('--write-pin') && !existsSync(fileURLToPath(new URL('./verdicts.json',import.meta.url))))
  throw Error('missing corpus verdict pin');
// Explicit opt-in for a caller that already holds the repository writer lock,
// such as the merged-head gate. The default always acquires it here.
const inner=fileURLToPath(new URL('./run-locked.mjs',import.meta.url));
const held=process.env.FM_CORPUS_LOCK_HELD==='1';
const child=held ? spawnSync(process.execPath,[inner,...process.argv.slice(2)],{stdio:'inherit'}) :
  spawnSync('flock',['/tmp/solidity-lean-feature-groups-20261025/writer.lock',process.execPath,inner,...process.argv.slice(2)],{stdio:'inherit'});
if (child.error) throw child.error;
if (child.signal) throw Error(`corpus runner terminated: ${child.signal}`);
process.exitCode=child.status;
