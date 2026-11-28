#!/usr/bin/env node
/** Serialize corpus checks with other repository writers. */
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
const child=spawnSync('flock',['/tmp/solidity-lean-feature-groups-20261025/writer.lock',process.execPath,
  fileURLToPath(new URL('./run-locked.mjs',import.meta.url)),...process.argv.slice(2)],{stdio:'inherit'});
if (child.error) throw child.error;
if (child.signal) throw Error(`corpus runner terminated: ${child.signal}`);
process.exitCode=child.status;
