/** Opt-in U01 JS phase events. Partial coverage only: not a baseline producer.
 * One fresh declaration/mode/repetition per process. No verdict is inferred.
 * Synchronous scopes only; child producers inherit the active parent span.
 */
import {openSync, writeSync, closeSync, readFileSync} from 'node:fs';
import {isAbsolute, join} from 'node:path';
import {isPromise} from 'node:util/types';

export const MAX_RECORD_BYTES = 65536;
export const COVERAGE_ID = 'u01-js-entrypoints-v1-partial';
const phases = new Set(['source-compile', 'import-elaborate', 'prepare', 'walk', 'close',
  'kernel', 'audit', 'native-prepare', 'native-check', 'overhead']);
const text = value => typeof value === 'string' && value.length > 0 && value.length <= 4096;

/** Injectable writer/clock for framing and loss controls; no filesystem policy. */
export function createTelemetry(context, {workerId, write, clock = process.hrtime.bigint}) {
  if (!context || context.schemaVersion !== 1 || !text(context.runId)
      || !text(context.selectionId) || !['fast','certified'].includes(context.mode)
      || !text(context.parentSpanId) || !text(workerId)) throw new Error('invalid U01 telemetry context');
  context = {...context}; // Freeze identity against caller mutation.
  let sequence = 0, count = 0, lastTime = -1n, finished = false, failed = false;
  const stack = [];
  const emit = fields => {
    if (failed || finished) throw new Error('closed U01 telemetry stream');
    try {
      const now = clock();
      if (typeof now !== 'bigint' || now < lastTime || now < 0n) throw new Error('invalid U01 monotonic clock');
      const record = {schemaVersion:1, runId:context.runId, workerId, sequence:++sequence,
        monoNs:String(now), clockId:'node-hrtime', selectionId:context.selectionId, mode:context.mode, ...fields};
      const bytes = Buffer.from(JSON.stringify(record)+'\n');
      if (bytes.length > MAX_RECORD_BYTES) throw new Error('oversized U01 telemetry record');
      write(bytes); lastTime = now;
    } catch (error) { failed = true; throw error; }
  };
  return {
    begin(phase) {
      if (!phases.has(phase)) { failed = true; throw new Error('unknown U01 phase'); }
      const span = {spanId:workerId+':'+(++count), parentSpanId:stack.at(-1)?.spanId ?? context.parentSpanId, phase};
      emit({event:'begin', ...span, outcome:null}); stack.push(span); return span.spanId;
    },
    end(spanId, outcome) {
      if (stack.at(-1)?.spanId !== spanId || !['ok','error','cancelled'].includes(outcome)) {
        failed = true; throw new Error('unbalanced U01 phase');
      }
      emit({event:'end', ...stack.at(-1), outcome}); stack.pop();
    },
    finish() {
      if (stack.length) { failed = true; throw new Error('unfinished U01 phase'); }
      emit({event:'finish', lastSequence:sequence, spanCount:count, coverageId:COVERAGE_ID});
      finished = true;
    },
  };
}

let active; // undefined: uninitialized, null: off or invalid; never silently restart.
let descriptor;
let invalid = false;
function invalidate(error) {
  invalid = true; active = null;
  // Missing finish and this diagnostic invalidate measurement, not logical output.
  try { writeSync(2, 'U01_TELEMETRY_ERROR: '+error.message+'\n'); } catch {}
  if (descriptor !== undefined) { try {closeSync(descriptor);} catch {} descriptor = undefined; }
}
function collector() {
  if (active !== undefined) return active;
  const raw = process.env.SOLKEY_U01_TELEMETRY;
  if (raw === undefined) { active = null; return null; }
  try {
    const context = JSON.parse(raw);
    if (!text(context.directory) || !isAbsolute(context.directory)) throw new Error('absolute telemetry directory required');
    // Linux start time disambiguates PID reuse. Never substitute PID alone.
    const rawStat = readFileSync('/proc/self/stat','utf8');
    const stat = rawStat.slice(rawStat.lastIndexOf(')')+1).trim().split(/\s+/);
    const started = stat[19];
    if (!/^[0-9]+$/.test(started ?? '')) throw new Error('worker start time unavailable');
    const workerId = process.pid+':'+started;
    // O_EXCL prevents overwrite, symlink following and writer/channel sharing.
    descriptor = openSync(join(context.directory, workerId+'.jsonl'), 'wx', 0o600);
    active = createTelemetry(context, {workerId, write: bytes => {
      let offset = 0;
      while (offset < bytes.length) {
        const n = writeSync(descriptor, bytes, offset, bytes.length-offset);
        if (n <= 0) throw new Error('incomplete U01 telemetry write');
        offset += n;
      }
    }});
    process.once('exit', () => {
      try { if (!invalid) active.finish(); } catch (error) { invalidate(error); }
      if (descriptor !== undefined) { try {closeSync(descriptor);} catch {} descriptor = undefined; }
    });
    return active;
  } catch (error) { invalidate(error); return null; }
}

export function withTelemetryPhase(phase, action) {
  const stream = collector();
  if (!stream) return action();
  let span;
  const inherited = process.env.SOLKEY_U01_TELEMETRY;
  try {
    span = stream.begin(phase);
    process.env.SOLKEY_U01_TELEMETRY = JSON.stringify({...JSON.parse(inherited), parentSpanId:span});
  } catch (error) { invalidate(error); }
  let outcome = 'error';
  try {
    const result = action();
    if (isPromise(result)) invalidate(new Error('async result in synchronous U01 phase'));
    outcome = 'ok'; return result;
  }
  finally {
    if (inherited === undefined) delete process.env.SOLKEY_U01_TELEMETRY;
    else process.env.SOLKEY_U01_TELEMETRY = inherited;
    if (span && !invalid) { try {stream.end(span, outcome);} catch (error) {invalidate(error);} }
  }
}

/** Command-stream completion only, never process-exit or full coverage proof.
 * Empty when disabled, preserving the existing generated source bytes. */
export function leanTelemetryFinish() {
  return process.env.SOLKEY_U01_TELEMETRY === undefined ? '' : '#u01_telemetry_finish\n';
}
