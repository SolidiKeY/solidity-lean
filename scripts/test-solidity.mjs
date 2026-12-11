#!/usr/bin/env node
import {withTelemetryPhase, leanTelemetryFinish} from './bench/telemetry.mjs';
/** Solidity-file testing API. No npm dependencies; proofs are checked by Lean. */
import { existsSync, mkdtempSync, readdirSync, readFileSync, writeFileSync, rmSync, statSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { spawnSync, execFileSync } from "node:child_process";
import { openSync, writeSync, closeSync } from "node:fs";
import { createHash } from "node:crypto";
import { release } from "node:os";
import { Worker } from "node:worker_threads";
import { sourceHash, sourceLocations, sourceWitness } from './source-locations.mjs';
import { lakeCommand } from './lake-command.mjs';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const ignored = new Set([".git", ".lake", "node_modules"]);

/** Stable, deduplicated discovery, including nested suite directories. */
export function solidityFiles(paths) {
  const files = new Set();
  function visit(path) {
    const info = statSync(path);
    if (info.isDirectory()) {
      for (const entry of readdirSync(path, { withFileTypes: true })) {
        if (!ignored.has(entry.name) && !entry.isSymbolicLink()) visit(join(path, entry.name));
      }
    } else if (path.endsWith(".sol")) files.add(path);
  }
  for (const path of paths) visit(resolve(path));
  return [...files].sort();
}

/** Run one bounded tool job; a timed-out Lake job must not leave Lean running. */
export function runTool(command, args, timeoutMs) {
  const scratch = mkdtempSync(join(tmpdir(), 'solidity-job-'));
  const checkpoint = join(scratch, 'status.json');
  let p, status;
  try {
    p = spawnSync(process.execPath,
      [fileURLToPath(new URL('./tool-job.mjs', import.meta.url)), checkpoint, String(timeoutMs), command, ...args], {
      cwd: ROOT, encoding: "utf8", maxBuffer: 32 * 1024 * 1024,
      // The supervisor remains in the foreground group to receive Ctrl-C. It
      // owns a separate tool group and kills descendants before exiting.
      killSignal: 'SIGTERM',
      timeout: Math.min(2147483647, timeoutMs + 10000),
    });
    status = existsSync(checkpoint) ? JSON.parse(readFileSync(checkpoint, 'utf8')) : null;
  } finally { rmSync(scratch, {recursive:true, force:true}); }
  if (p.error || p.status !== 0 || !status || status.exitCode !== 0) {
    const tool = {command, exitCode:status ? status.exitCode : p.status,
      signal:status?.signal ?? p.signal,
      errorCode:status?.errorCode ?? p.error?.code ?? null,
      timedOut:status?.timedOut ?? (p.error?.code === 'ETIMEDOUT'), timeoutMs};
    const outcome = [p.error?.message,
      tool.errorCode, tool.signal ? `${command} terminated by ${tool.signal}` : null,
      tool.exitCode !== null ? `${command} exited ${tool.exitCode}` : null,
      !status ? 'tool supervisor exited without a checkpoint' : null].filter(Boolean).join('; ');
    const failure = new Error([outcome, p.stdout, p.stderr].filter(Boolean).join("\n").trim());
    failure.tool = tool;
    throw failure;
  }
  return p.stdout;
}

function leanString(s) { return JSON.stringify(s); }
function leanName(s) {
  if (!/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(s)) throw new Error(`unsupported contract name: ${s}`);
  return `SolTests.«${s}»`;
}
function renameClause(renaming = {}) {
  const entries = Object.entries(renaming).map(([from,to]) => {
    leanName(from); leanName(to); // Validate both names before constructing syntax.
    return `«${from}» => «${to}»`;
  });
  return entries.length ? ` renaming ${entries.join(', ')}` : '';
}

/**
 * Compile each source once, discover all its contracts, and test each selected
 * function. Returns { results, errors }; pending is never a counterexample.
 * options: contract, function, list, timeoutMs, solkey, soljson, build, selfAddress,
 * auditPreconditions, counterexamples. Entry audits are independent of the postcondition proof.
 * The timeout bounds each compiler/Lean subprocess, including a whole contract.
 */
export function runSolidityTests(paths, options = {}) {
  return withRunnerRecord('test-solidity.runSolidityTests',
    () => ({inputs: solidityFiles(paths).map(fileIdentity), options}),
    () => runSolidityTestsImpl(paths, options));
}
function runSolidityTestsImpl(paths, options) {
  const files = solidityFiles(paths);
  if (!files.length) throw new Error("no Solidity files selected");
  if (options.list && options.auditPreconditions)
    throw new Error('precondition auditing requires verification; omit --list');
  if (options.list && options.counterexamples)
    throw new Error('counterexample search requires verification; omit --list');
  const timeoutMs = options.timeoutMs ?? 300000;
  if (!Number.isSafeInteger(timeoutMs) || timeoutMs <= 0) throw new Error("timeout must be positive milliseconds");
  const batchSize = options.batchSize ?? 32;
  if (!Number.isSafeInteger(batchSize) || batchSize <= 0) throw new Error("batch size must be positive");
  // `--self-address A`: every obligation assumes `address(this) == A` (`Problem.selfPre`)
  let selfClause = '';
  if (options.selfAddress !== undefined) {
    if (!/^(0x[0-9a-fA-F]+|[0-9]+)$/.test(String(options.selfAddress))) throw new Error("self address must be a number");
    const selfAddress = BigInt(options.selfAddress);
    if (selfAddress >= (1n << 160n)) throw new Error("self address must fit 160 bits");
    selfClause = ` self ${selfAddress.toString()}`;
  }
  const api = options.action ? "Solidity.Frontend.Cli" : "Solidity.Frontend.Testing";
  const lake = lakeCommand(process.env, ROOT);
  if (options.build !== false) runTool(lake, ["build", api], timeoutMs);
  const results = [], errors = [];
  for (const source of files) {
    const scratch = mkdtempSync(join(tmpdir(), "solidity-test-"));
    let stage = "compile";
    try {
      const fixture = join(scratch, "source.ast.json");
      const args = ["scripts/solc-ast.mjs", "--source", source, "--out", fixture, "--no-wrapper"];
      for (const key of ["solkey", "soljson"]) if (options[key]) args.push(`--${key}`, resolve(options[key]));
      if(options.projectRoot)args.push('--project-root',resolve(options.projectRoot));
      for(const path of options.includePaths??[])args.push('--include-path',path);for(const rule of options.remappings??[])args.push('--remapping',rule);
      withTelemetryPhase('source-compile', () => runTool(process.execPath, args, timeoutMs));
      stage = "discovery";
      const data = readFileSync(fixture);
      const parsed = JSON.parse(data);
      const sourceBytes = readFileSync(source);
      const primaryUnit=parsed.sourceUnits?.find(u=>u.name===parsed.header.mainSource);
      const primaryAst=parsed.ast??primaryUnit?.ast;
      const compiledHash = parsed.header?.sourceSha256??primaryUnit?.sourceSha256;
      if (compiledHash !== sourceHash(sourceBytes))
        throw new Error('source changed during compilation; retry verification');
      const location = sourceLocations(primaryAst, sourceBytes);
      let hash = 0xcbf29ce484222325n;
      for (const byte of data) hash = BigInt.asUintN(64, (hash ^ BigInt(byte)) * 0x100000001b3n);
      const contracts = primaryAst.nodes.filter(n => n.nodeType === "ContractDefinition")
        .map(n => n.name).filter(n => !options.contract || n === options.contract).sort();
      if (!contracts.length) throw new Error("no contracts selected");
      for (const contract of contracts) {
        const firstResult = results.length;
        function assertSources(){for(const unit of parsed.sourceUnits??[]){const base=options.projectRoot??dirname(resolve(source));const candidates=[resolve(base,unit.name),...(options.includePaths??[]).map(p=>resolve(base,p,unit.name))];const path=candidates.find(p=>existsSync(p));if(!path)throw new Error('dependency disappeared: '+unit.name);if(sourceHash(readFileSync(path))!==unit.sourceSha256)throw new Error('dependency changed during verification: '+unit.name);}}
        function invoke(first, count, listing) {
          const output = join(scratch, `${contract}.${first ?? 'all'}.${listing ? 'list' : 'proof'}.json`);
          const found = [];
          try {
          assertSources();
          const name = leanName(contract);
          const wrapper = join(scratch, "Test.lean");
          const command = options.action
            ? `#solidity_cli ${name} request ${leanString(JSON.stringify({action:options.action,
                function:options.function ?? null, show:options.show ?? 'obligation',
                args:options.args ?? [], state:options.state ?? {}}))} to ${leanString(output)}`
            : `#solkey_test ${name}${options.function ? ` only ${leanString(options.function)}` : ""}${first === undefined ? '' : ` from ${first} count ${count}`}${listing ? " listing" : ""}${options.auditPreconditions && !listing ? " audit_preconditions" : ""}${options.counterexamples && !listing ? " counterexamples" : ""} to ${leanString(output)}`;
          writeFileSync(wrapper, `import ${api}
solc_import "source.ast.json" hash 0x${hash.toString(16)} as ${name}${renameClause(options.renaming)} testing
solc_scoped_problems ${name} decl${selfClause}
${command}
${leanTelemetryFinish()}`);
          // `lake lean` supplies the artifact-cache import map. `lake env lean`
          // only sees local oleans, which a freshly cached worktree need not have.
          // The API's build step above owns rebuilding; keep this check read-only.
          const diagnostics = withTelemetryPhase('import-elaborate', () => runTool(lake, ["--quiet", "--no-build", "lean", wrapper,
            "--", "--tstack=131072"], timeoutMs));
          // Keep other/legacy import warnings visible alongside refused deployment rows.
          if (diagnostics.includes("warning: solc_import:")) errors.push({ source, contract, reason: diagnostics.trim() });
          } catch (e) { errors.push({ source, contract, stage: "lean", reason: e.message,
            ...(e.tool ? {tool:e.tool} : {}) }); }
        assertSources();
        if (existsSync(output)) {
          try {
            for (const row of JSON.parse(readFileSync(output, "utf8"))) found.push({
              ...row, source, contract, sourceHash: compiledHash,
              ...(location(contract, row) ? { range: location(contract, row) } : {}),
              ...(row.counterexample ? {counterexample:sourceWitness(primaryAst,contract,row)} : {}),
            });
          } catch (e) { errors.push({ source, contract, reason: `invalid result checkpoint: ${e.message}` }); }
        }
          return found;
        }
        const node = primaryAst.nodes.find(n => n.nodeType === 'ContractDefinition' && n.name === contract);
        const large = node.nodes.filter(n => n.nodeType === 'FunctionDefinition').length > batchSize;
        if (!options.action && !options.list && !options.function && large) {
          const rows = invoke(undefined, undefined, true);
          for (let first=0; first<rows.length; first+=batchSize) {
            const part = invoke(first,batchSize,false);
            // A failed batch with no checkpoint must retain its discovered functions.
            results.push(...(part.length ? part : rows.slice(first,first+batchSize).map(r => ({
              ...r, status:'notRun', reason:'batch failed before checkpoint',
              ...(options.auditPreconditions ? {preconditions:'notRun',preconditionReason:'batch failed before checkpoint'} : {}),
            }))));
            options.onProgress?.({results,errors});
          }
        } else {
          results.push(...invoke(undefined, undefined, options.list));
          options.onProgress?.({results,errors});
        }
        // A mixed report keeps malformed clauses as local refusal rows. If
        // every selected verification candidate depends on invalid clause syntax,
        // there is no usable specification input; retain the rows and report
        // one input error. Ordinary implementation gaps/pending proofs never
        // satisfy this structured diagnostic test.
        const candidates = results.slice(firstResult)
          .filter(row => row.tag !== "internal" && row.tag !== "skip" &&
            !["internal", "skip", "skipped"].includes(row.status));
        if (candidates.length && candidates.every(row => row.status === "unsupported" && row.invalidSpecification === true)) {
          errors.push({ source, contract, stage: "specification",
            reason: `no selected well-formed specification: ${candidates.map(row => `${row.signature}: ${row.reason}`).join('; ')}` });
          options.onProgress?.({results,errors});
        }
      }
    } catch (e) { errors.push({ source, stage, reason: e.message,
      ...(e.tool ? {tool:e.tool} : {}) }); }
    finally { rmSync(scratch, { recursive: true, force: true }); }
  }
  return { results, errors };
}

/* U01 runner records: observation only, never admission or budget acceptance.
 * Opt-in: SOLKEY_U01_TELEMETRY (the existing phase context) and
 * SOLKEY_U01_RUNNER_RECORD=1 or a sampling interval in milliseconds. The
 * outermost runner process writes <workerId>.runner-v1.json beside its phase
 * stream at exit; descendants inherit an ownership marker and stay silent.
 * Each sample sums VmRSS over the runner and every descendant found in one
 * pass (one acquisition window), so the peak is a tree total, not a maximum of
 * per-process peaks. Polling misses processes and maxima between samples. */
export const RUNNER_RECORD_KIND = 'u01-runner-record';
const RUNNER_DEFAULT_INTERVAL_MS = 25;
const S = {count:0, peak:1, peakStart:2, peakEnd:3, peakProcesses:4, maxGap:5, lastStart:6, errors:7,
  stop:8, maxProcesses:9, maxWindow:10, firstStart:11, lastEnd:12, stored:13, lock:15,
  slots:16, slotCount:24, readings:128, readingCount:256};

/** One pass over /proc. Self-contained: the sampler thread runs its source. */
function scanTree(fs, rootPid, now, discovery) {
  const start = now(), members = [], seen = new Set();
  let errors = 0;
  const stat = pid => {
    const text = fs.readFileSync('/proc/' + pid + '/stat', 'latin1');
    const fields = text.slice(text.lastIndexOf(')') + 2).split(' ');
    return {ppid: Number(fields[1]), startTicks: fields[19]};
  };
  if (discovery === 'task-children') {
    const queue = [rootPid];
    while (queue.length) {
      const pid = queue.pop();
      if (seen.has(pid)) continue;
      seen.add(pid); members.push(pid);
      let tasks;
      try { tasks = fs.readdirSync('/proc/' + pid + '/task'); } catch { continue; }
      for (const task of tasks) {
        try {
          for (const child of fs.readFileSync('/proc/' + pid + '/task/' + task + '/children', 'latin1').split(' '))
            if (child) queue.push(Number(child));
        } catch { /* Task exited during the pass. */ }
      }
    }
  } else {
    const children = new Map();
    for (const name of fs.readdirSync('/proc')) {
      const code = name.charCodeAt(0);
      if (code < 48 || code > 57) continue;
      try {
        const {ppid} = stat(name);
        const list = children.get(ppid);
        if (list) list.push(Number(name)); else children.set(ppid, [Number(name)]);
      } catch { /* Process exited during the pass. */ }
    }
    const queue = [rootPid];
    while (queue.length) {
      const pid = queue.pop();
      if (seen.has(pid)) continue;
      seen.add(pid); members.push(pid);
      for (const child of children.get(pid) ?? []) queue.push(child);
    }
  }
  const readings = [];
  let total = 0;
  for (const pid of members) {
    try {
      const {startTicks} = stat(pid);
      const line = /^VmRSS:\s+([0-9]+) kB$/m.exec(fs.readFileSync('/proc/' + pid + '/status', 'latin1'));
      // A zombie has released its memory and reports no VmRSS line.
      const rssKiB = line ? Number(line[1]) : 0;
      readings.push([pid, startTicks, rssKiB]); total += rssKiB;
    } catch { if (pid === rootPid) errors++; /* A descendant that exited is absent, not zero. */ }
  }
  return {start, end: now(), readings, total, errors};
}

/** Commit one sample to shared memory; self-contained for the sampler thread. */
function commitSample(s, S, sample) {
  while (Atomics.compareExchange(s, S.lock, 0n, 1n) !== 0n) { /* Short critical sections only. */ }
  try {
    const start = sample.start, end = sample.end, total = BigInt(sample.total);
    const count = BigInt(sample.readings.length);
    if (s[S.count] === 0n) s[S.firstStart] = start;
    else if (start > s[S.lastStart] && start - s[S.lastStart] > s[S.maxGap]) s[S.maxGap] = start - s[S.lastStart];
    if (start > s[S.lastStart]) s[S.lastStart] = start;
    if (end > s[S.lastEnd]) s[S.lastEnd] = end;
    if (end - start > s[S.maxWindow]) s[S.maxWindow] = end - start;
    if (count > s[S.maxProcesses]) s[S.maxProcesses] = count;
    s[S.errors] += BigInt(sample.errors);
    s[S.count]++;
    for (let i = 0; i < S.slotCount; i++) {
      const base = S.slots + 4 * i;
      // A pass that began before the invocation opened belongs to an earlier window.
      if (s[base] !== 1n || start < s[base + 3]) continue;
      s[base + 2]++;
      if (total > s[base + 1]) s[base + 1] = total;
    }
    if (s[S.count] === 1n || total > s[S.peak]) {
      s[S.peak] = total; s[S.peakStart] = start; s[S.peakEnd] = end; s[S.peakProcesses] = count;
      const stored = Math.min(sample.readings.length, S.readingCount);
      s[S.stored] = BigInt(stored);
      for (let i = 0; i < stored; i++) {
        const [pid, ticks, rss] = sample.readings[i];
        s[S.readings + 3 * i] = BigInt(pid); s[S.readings + 3 * i + 1] = BigInt(ticks); s[S.readings + 3 * i + 2] = BigInt(rss);
      }
    }
  } finally { Atomics.store(s, S.lock, 0n); }
}

const SAMPLER_SOURCE = `const {workerData} = require('node:worker_threads');
const fs = require('node:fs');
${scanTree.toString()}
${commitSample.toString()}
const {shared, S, rootPid, intervalMs, discovery} = workerData;
const s = new BigInt64Array(shared), now = () => process.hrtime.bigint();
while (Atomics.load(s, S.stop) === 0n) {
  try { commitSample(s, S, scanTree(fs, rootPid, now, discovery)); }
  catch { Atomics.add(s, S.errors, 1n); }
  Atomics.wait(s, S.stop, 0n, intervalMs);
}`;

const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
function fileIdentity(path) {
  try { const bytes = readFileSync(path); return {path, sha256: sha256(bytes), bytes: bytes.length}; }
  catch (e) { return {path, sha256: null, bytes: null, error: e.code ?? e.message}; }
}
/** Content identity for in-memory runner inputs. */
export function bytesIdentity(name, bytes) {
  return {name, sha256: sha256(bytes), bytes: bytes.length};
}
function runnerDiagnostic(message) {
  try { writeSync(2, 'U01_TELEMETRY_ERROR: runner record: ' + message + '\n'); } catch {}
}
function quiet(command, args) {
  try {
    return execFileSync(command, args, {cwd: ROOT, encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'],
      timeout: 30000, maxBuffer: 256 * 1024 * 1024});
  } catch { return null; }
}
function toolchainIdentity() {
  const file = fileIdentity(join(ROOT, 'lean-toolchain'));
  let pinned = null;
  try { pinned = readFileSync(join(ROOT, 'lean-toolchain'), 'utf8').trim(); } catch {}
  const lake = lakeCommand(process.env, ROOT);
  const lean = lake.endsWith('lake') ? lake.slice(0, -4) + 'lean' : 'lean';
  return {leanToolchain: pinned, leanToolchainSha256: file.sha256,
    leanGithash: quiet(lean, ['--githash'])?.trim() || null,
    leanVersion: quiet(lean, ['--version'])?.trim() || null,
    lakeCommand: lake, lakeVersion: quiet(lake, ['--version'])?.trim() || null,
    node: {version: process.version, execPath: process.execPath},
    platform: process.platform, arch: process.arch, kernelRelease: release()};
}
function commitIdentity() {
  const head = quiet('git', ['rev-parse', 'HEAD'])?.trim() || null;
  const status = quiet('git', ['status', '--porcelain', '--untracked-files=no']);
  const diff = quiet('git', ['diff', 'HEAD', '--binary']);
  return {head, dirty: status === null ? null : status.length > 0,
    trackedDiffSha256: diff === null ? null : sha256(diff),
    scope: 'tracked files only; untracked files are not identified'};
}
/** Plain-data options only; functions (progress callbacks) are omitted. */
function optionIdentity(options) {
  try {
    const text = JSON.stringify(options ?? {}, (key, value) =>
      typeof value === 'function' ? undefined : typeof value === 'bigint' ? String(value)
        : Buffer.isBuffer(value) || value?.type === 'Buffer' ? undefined : value);
    return text.length <= 16384 ? JSON.parse(text) : {sha256: sha256(text), bytes: text.length, truncated: true};
  } catch (e) { return {error: e.message}; }
}

let runner; // undefined: unchecked, null: disabled, otherwise the active recorder.
function runnerRecorder() {
  if (runner !== undefined) return runner;
  runner = null;
  const flag = process.env.SOLKEY_U01_RUNNER_RECORD, raw = process.env.SOLKEY_U01_TELEMETRY;
  if (flag === undefined || raw === undefined || flag.startsWith('owned:')) return null;
  try {
    const intervalMs = flag === '1' ? RUNNER_DEFAULT_INTERVAL_MS : Number(flag);
    if (!Number.isSafeInteger(intervalMs) || intervalMs < 1 || intervalMs > 60000)
      throw new Error('SOLKEY_U01_RUNNER_RECORD must be 1 or an interval of 1..60000 ms');
    const context = JSON.parse(raw);
    for (const key of ['runId', 'selectionId', 'mode', 'parentSpanId', 'directory'])
      if (typeof context[key] !== 'string' || !context[key]) throw new Error('invalid U01 context: ' + key);
    if (!context.directory.startsWith('/')) throw new Error('absolute telemetry directory required');
    // The same context the phase collector accepts; a rejected context gets no record.
    if (context.schemaVersion !== 1 || !['fast', 'certified'].includes(context.mode)) throw new Error('invalid U01 telemetry context');
    // Without /proc there is no PID-reuse-safe worker identity and no tree RSS.
    const rawStat = readFileSync('/proc/self/stat', 'utf8');
    const started = rawStat.slice(rawStat.lastIndexOf(')') + 2).split(' ')[19];
    if (!/^[0-9]+$/.test(started ?? '')) throw new Error('worker start time unavailable');
    const workerId = process.pid + ':' + started;
    // Identity first, so these short probes stay outside the sampled window.
    const identity = {toolchain: toolchainIdentity(), commit: commitIdentity(),
      command: {argv: process.argv, execArgv: process.execArgv, cwd: process.cwd(), entry: process.argv[1] ?? null,
        entrySha256: process.argv[1] ? fileIdentity(resolve(process.argv[1])).sha256 : null}};
    const discovery = (() => {
      try { readFileSync(`/proc/self/task/${process.pid}/children`); return 'task-children'; }
      catch { return 'proc-scan'; }
    })();
    const shared = new SharedArrayBuffer(8 * (S.readings + 3 * S.readingCount));
    const s = new BigInt64Array(shared);
    const now = () => process.hrtime.bigint();
    const locked = action => {
      while (Atomics.compareExchange(s, S.lock, 0n, 1n) !== 0n) {}
      try { return action(); } finally { Atomics.store(s, S.lock, 0n); }
    };
    const sample = () => { try { commitSample(s, S, scanTree({readFileSync, readdirSync}, process.pid, now, discovery)); } catch { Atomics.add(s, S.errors, 1n); } };
    const startedNs = now();
    sample();
    const worker = new Worker(SAMPLER_SOURCE, {eval: true, stdout: true, stderr: true,
      workerData: {shared, S, rootPid: process.pid, intervalMs, discovery}});
    worker.unref();
    worker.on('error', error => runnerDiagnostic('sampler stopped: ' + error.message));
    process.env.SOLKEY_U01_RUNNER_RECORD = 'owned:' + workerId;
    const invocations = [], stack = [];
    runner = {s, sample, now, stack, invocations, locked};
    process.once('exit', code => {
      try {
        sample();
        Atomics.store(s, S.stop, 1n); Atomics.notify(s, S.stop);
        while (Atomics.compareExchange(s, S.lock, 0n, 1n) !== 0n) {}
        const n = i => Number(s[i]), readings = [];
        for (let i = 0; i < n(S.stored); i++)
          readings.push({pid: n(S.readings + 3 * i), startTicks: n(S.readings + 3 * i + 1), rssKiB: n(S.readings + 3 * i + 2)});
        const record = {kind: RUNNER_RECORD_KIND, schemaVersion: 1, accepted: false,
          scope: 'runner observation; not admission, a baseline or budget acceptance',
          runId: context.runId, selectionId: context.selectionId, mode: context.mode,
          parentSpanId: context.parentSpanId, workerId, clockId: 'node-hrtime', phaseStream: workerId + '.jsonl',
          identity, invocations, unfinishedInvocations: stack.length,
          exit: {code, recordedNs: String(now())},
          rss: {method: 'process-tree-sum', source: '/proc/<pid>/status VmRSS', discovery, units: 'KiB',
            rootPid: process.pid, intervalMs, startNs: String(startedNs),
            sampleCount: n(S.count), peakTotalKiB: n(S.peak), peakProcessCount: n(S.peakProcesses),
            peakWindow: {startNs: String(s[S.peakStart]), endNs: String(s[S.peakEnd])},
            peakReadings: readings, peakReadingsTruncated: n(S.peakProcesses) > readings.length,
            maxProcessCount: n(S.maxProcesses), maxGapNs: String(s[S.maxGap]), maxWindowNs: String(s[S.maxWindow]),
            firstStartNs: String(s[S.firstStart]), lastEndNs: String(s[S.lastEnd]), rootReadErrors: n(S.errors),
            limitations: ['polled every intervalMs: processes and maxima between samples are missed',
              'readings within one window are not atomic; the peak is an observed estimate, not a bound',
              'descendants reparented away from the runner (daemonized) are not counted',
              'the sampler thread runs inside the runner and its memory is included',
              'summed VmRSS counts pages shared between processes (libraries, copy-on-write) once per process',
              'a runner killed by a signal exits without writing its record',
              'Linux /proc only; other platforms write no runner record']}};
        Atomics.store(s, S.lock, 0n);
        const descriptor = openSync(join(context.directory, workerId + '.runner-v1.json'), 'wx', 0o600);
        try { writeSync(descriptor, JSON.stringify(record) + '\n'); } finally { closeSync(descriptor); }
      } catch (error) { runnerDiagnostic(error.message); }
    });
    return runner;
  } catch (error) { runnerDiagnostic(error.message); return null; }
}

/** Wrap one synchronous runner entry. Telemetry failure never changes its result. */
export function withRunnerRecord(name, describe, action) {
  const recorder = runnerRecorder();
  if (!recorder) return action();
  let entry, slot = -1;
  try {
    const depth = recorder.stack.length;
    let described;
    try { const d = describe(); described = {inputs: d.inputs ?? [], options: optionIdentity(d.options)}; }
    catch (e) { described = {inputs: [], options: null, describeError: e.message}; }
    entry = {runner: name, depth, ...described, startNs: String(recorder.now()), endNs: null, outcome: null,
      treePeakKiB: null, treeSampleCount: null};
    if (depth < S.slotCount) {
      slot = S.slots + 4 * depth;
      const s = recorder.s, opened = recorder.now();
      recorder.locked(() => { s[slot + 1] = 0n; s[slot + 2] = 0n; s[slot + 3] = opened; s[slot] = 1n; });
    }
    recorder.sample();
    recorder.stack.push(entry); recorder.invocations.push(entry);
  } catch (error) { runnerDiagnostic(error.message); entry = undefined; }
  let outcome = 'error';
  try { const result = action(); outcome = 'ok'; return result; }
  finally {
    if (entry) {
      try {
        recorder.sample();
        if (slot >= 0) {
          const s = recorder.s;
          recorder.locked(() => {
            s[slot] = 0n; entry.treePeakKiB = Number(s[slot + 1]); entry.treeSampleCount = Number(s[slot + 2]);
          });
        }
        entry.endNs = String(recorder.now()); entry.outcome = outcome;
        if (recorder.stack.at(-1) === entry) recorder.stack.pop();
      } catch (error) { runnerDiagnostic(error.message); }
    }
  }
}

/** Strict success: no pending/unsupported/excluded claims and at least one obligation. */
export function testsPassed(report, listing = false) {
  const active = listing ? "ready" : "proved";
  return report.errors.length === 0 && report.results.some(r => r.status === active)
    && report.results.every(r => [active, "skip", "skipped", "internal"].includes(r.status)
      && (r.preconditions === undefined || ['possible', 'notApplicable'].includes(r.preconditions)));
}

function main(args) {
  const options = {}, paths = [];
  for (let i = 0; i < args.length; i++) {
    const arg = args[i];
    if (arg === "--help") {
      writeFileSync(1, "usage: node scripts/test-solidity.mjs [--json] [--list] [--audit-preconditions] [--counterexamples] [--contract NAME] [--function NAME] [--timeout-ms N] [--solkey DIR] [--soljson DIR] [--self-address A] [--project-root DIR] [--include-path DIR] [--remapping PREFIX=TARGET] [--no-build] FILE_OR_DIR ...\n");
      return 0;
    } else if (arg === "--json") options.json = true;
    else if (arg === "--list") options.list = true;
    else if (arg === "--audit-preconditions") options.auditPreconditions = true;
    else if (arg === "--counterexamples") options.counterexamples = true;
    else if (arg === "--no-build") options.build = false;
    else if(['--include-path','--remapping'].includes(arg)){if(!args[i+1]||args[i+1].startsWith('--'))throw new Error(arg+' needs a value');(options[arg==='--include-path'?'includePaths':'remappings']??=[]).push(args[++i]);}
    else if (["--contract", "--function", "--timeout-ms", "--solkey", "--soljson", "--self-address", "--project-root"].includes(arg)) {
      if (!args[i + 1] || args[i + 1].startsWith("--")) throw new Error(`${arg} needs a value`);
      const key = arg === "--timeout-ms" ? "timeoutMs" : arg === "--self-address" ? "selfAddress" : arg === "--project-root" ? "projectRoot" : arg.slice(2);
      options[key] = arg === "--timeout-ms" ? Number(args[++i]) : args[++i];
    } else if (arg.startsWith("--")) throw new Error(`unknown option: ${arg}`);
    else paths.push(arg);
  }
  const report = runSolidityTests(paths, options);
  // The CLI is also an editor subprocess protocol: finish writing the report
  // before exiting, including when stdout is a pipe with asynchronous writes.
  if (options.json) writeFileSync(1, JSON.stringify(report, null, 2) + '\n');
  else {
    for (const r of report.results) {
      writeFileSync(1, `${r.source}:${r.contract}.${r.function}: ${r.status}${r.reason ? ` (${r.reason})` : ""}${r.preconditions ? `; preconditions: ${r.preconditions}` : ''}\n`);
      if (r.counterexample) {
        writeFileSync(1, '  Certified model prestate (constructor reachability is not established):\n');
        for (const line of r.counterexample.lines) writeFileSync(1, `    ${line}\n`);
      }
    }
    for (const e of report.errors) writeFileSync(2, `${e.source}${e.contract ? `:${e.contract}` : ""}: error: ${e.reason}\n`);
  }
  return testsPassed(report, options.list) ? 0 : 1;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try { process.exitCode = main(process.argv.slice(2)); }
  catch (e) { writeFileSync(2, `test-solidity: ${e.message}\n`); process.exitCode = 2; }
}
