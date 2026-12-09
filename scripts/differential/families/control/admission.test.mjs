// Bounded admission smoke for the control-forms catalogue through the existing
// production route: run.mjs's evaluateFuzzBatch dispatches each record to the
// control family's adapter (pinned solc AST import, typed interpreter at the
// deployed self address, reference EVM). It checks only that no form is refused
// by production admission and that both sides produce a complete observation.
// Agreement or mismatch is printed as a diagnostic only: these runs earn no
// qualifying programs, are not campaign evidence and write no findings.
//
// Opt in after building Solidity.Tools.Upstream and installing
// scripts/evm-reference dependencies:
//   CONTROL_SOLC=/path/to/soljson-v0.8.38+commit.1835d247.js \
//     node --test scripts/differential/families/control/admission.test.mjs
// CONTROL_FORMS_SAMPLES (default 1, at most 4) sets the samples per form.
import test from 'node:test';
import assert from 'node:assert/strict';
import {FORM_NAMES, generateForms, renderForms} from './forms.mjs';
import {seeded} from '../../generate.mjs';

const SAMPLES = Number(process.env.CONTROL_FORMS_SAMPLES ?? 1);

/** One record per (form, sample): statements of a single form, rendered in the
 * control family's shape with the run() modifier cycling through 0..2. */
export function admissionRecords(samples = SAMPLES) {
  if (!Number.isSafeInteger(samples) || samples < 1 || samples > 4) throw Error('samples must be 1..4');
  const records = [];
  for (const [i, form] of FORM_NAMES.entries()) for (let s = 0; s < samples; s++) {
    const rng = seeded(1209000 + 16 * i + s);
    records.push(renderForms({family: 'control', seed: 1209000 + 16 * i + s, index: records.length,
      a: String(rng.int(17)), b: String(rng.int(17)), modifier: (i + s) % 3,
      ...generateForms(rng, 2, {only: [form]})}));
  }
  return records;
}

test('admission sample covers every form once per sample', () => {
  const records = admissionRecords(2);
  assert.equal(records.length, 2 * FORM_NAMES.length);
  for (const form of FORM_NAMES) assert.equal(records.filter(r => r.forms.every(f => f === form)).length, 2);
  assert.throws(() => admissionRecords(0)); assert.throws(() => admissionRecords(5));
});

test('production admission refuses no catalogue form', {skip: !process.env.CONTROL_SOLC, timeout: 1800000}, async () => {
  const {compiler} = await import('../../../evm-reference/generated.mjs');
  const {evaluateFuzzBatch} = await import('../../run.mjs');
  const {mkdtempSync, rmSync} = await import('node:fs');
  const {tmpdir} = await import('node:os');
  const {join} = await import('node:path');
  const records = admissionRecords();
  const work = mkdtempSync(join(tmpdir(), 'control-forms-admission-'));
  try {
    const results = await evaluateFuzzBatch(records, compiler(process.env.CONTROL_SOLC), work, 1500000);
    assert.equal(results.length, records.length, 'complete batch');
    const refused = [], diagnostics = {agree: 0, mismatch: 0};
    for (const [i, result] of results.entries()) {
      const form = records[i].forms[0];
      if (result.status === 'agree' || result.status === 'mismatch') diagnostics[result.status]++;
      else refused.push({form, status: result.status, reason: String(result.reason ?? result.lean?.reason ??
        result.reference?.reason ?? JSON.stringify(result.diagnostics ?? result)).slice(0, 2000)});
    }
    console.log(JSON.stringify({diagnosticOnly: true, records: records.length, ...diagnostics,
      outcomes: results.map((r, i) => ({form: records[i].forms[0], status: r.status,
        lean: r.lean && {failed: r.lean.failed, returnData: r.lean.returnData},
        reference: r.reference && {failed: r.reference.failed, returnData: r.reference.returnData}}))}));
    assert.deepEqual(refused, [], 'forms refused or not observed by the production route');
  } finally { rmSync(work, {recursive: true, force: true}); }
});
