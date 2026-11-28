import assert from 'node:assert/strict';
import {mkdtempSync, writeFileSync, copyFileSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {execFileSync} from 'node:child_process';
import {test} from 'node:test';
import {findings} from '../../../../scripts/check-trust.mjs';

const toolchain = new URL('../../../../lean-toolchain', import.meta.url);

// A module that injects a logical dependency from safe elaboration code: an
// `.axiomDecl` added through `addDecl`. The forbidden-token scan spells the
// keyword `axiom` with a word boundary on both sides, which `.axiomDecl` and
// `addDecl` do not present, so the scan finds nothing to report.
const fixture = [
  'import Lean',
  'open Lean Elab Command',
  'run_elab do',
  '  addDecl (.axiomDecl {',
  '    name := `injected, levelParams := [], type := mkConst ``False, isUnsafe := false })',
  'theorem reached : False := injected',
  '#print axioms reached',
].join('\n');

test('programmatic axiom injection passes the source trust lint', () => {
  // The lint reports nothing: the escape surface is outside its token list.
  assert.deepEqual(findings(fixture), []);
});

test('the injected dependency is real and only the axiom closure surfaces it', () => {
  const dir = mkdtempSync(join(tmpdir(), 'trust-inject-'));
  try {
    writeFileSync(join(dir, 'Witness.lean'), fixture);
    // Pin the toolchain so `lean` resolves it outside the project tree.
    copyFileSync(toolchain, join(dir, 'lean-toolchain'));
    // The module builds (the injected axiom is accepted) ...
    const out = execFileSync('lean', ['Witness.lean'], {cwd: dir, encoding: 'utf8'});
    // ... and `#print axioms` is what exposes the dependency the lint missed.
    assert.match(out, /'reached' depends on axioms: \[injected\]/);
  } finally {
    rmSync(dir, {recursive: true, force: true});
  }
});
