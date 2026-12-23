import test from 'node:test';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {copyFileSync, mkdirSync, mkdtempSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {dirname, join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {classify, timings, proofs, pinOf, taclets} from './check-automatic.mjs';
test('checked replay retains the original explicit 1024 budget', () => {
  assert.deepEqual(classify(['finish_memory_replay']), {kind:'budget', steps:1024});
  for (const body of [['finish_memory_replay','sol_close'], ['finish_memory_replay (steps := 2048)'], ['first | finish_memory_replay | omega']])
    assert.equal(classify(body).kind, 'manual');
});
test('stage timing includes nested modules and unchanged time threshold inputs', () => {
  assert.deepEqual(timings('✔ [1/2] Built Solidity.TestSuite.MemoryLoopReplay.Discover00 (2m 3s)'), [['Solidity.TestSuite.MemoryLoopReplay.Discover00',123]]);
});
test('moved theorem remains visible to command parsing', () => {
  const ps=proofs('theorem Solkey.TestSuite.returnLeavesNestedLoops.proved :\n    ⊢ Solkey.TestSuite.returnLeavesNestedLoops.problem := by\n  finish_memory_replay\n');
  assert.equal(ps.length,1); assert.deepEqual(ps[0].body,['finish_memory_replay']);
});

// `--taclets`, on small inline sources
const thm = (n, body = 'sol_prove') => `theorem Solkey.Taclets.${n}.proved : ⊢ Solkey.Taclets.${n}.problem := by\n  ${body}\n`;
const refutation = (n, body = 'sol_refute') => `theorem Solkey.Taclets.${n}.refuted :\n    ¬ (⊢ Solkey.Taclets.${n}.problem) := by\n  ${body}\n`;
const pin = (file, derived, {pending = [], other = []} = {}) => `import X

/-! Doc quoting a pin (\`/--
info: 99 functions: 98 derived, 0 pending, 1 other
internal quoted
pending:
-/
#guard_msgs in
#solkey_obligations\`). -/

/--
info: ${derived + pending.length + other.length} functions: ${derived} derived, ${pending.length} pending, ${other.length} other
${other.join('\n')}
pending:
${pending.join(' ')}${pending.length ? '\n' : ''}-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.${file}
`;
const run = (sources) => taclets(Object.entries(sources).map(([path, src]) => ({path, src})));

test('taclets: the same function name in two files is two obligations', () => {
  const r = run({
    'A/Derived.lean': thm('A.f'), 'A/Report.lean': pin('A', 1),
    'B/DerivedSlow.lean': thm('B.f', 'sol_prove (steps := 64)'), 'B/Report.lean': pin('B', 1),
  });
  assert.deepEqual(r, {bad: false, open: false, lines: [
    'check-automatic: A: 1 automatic, 0 with a step budget, 0 manual; 0 refuted; 0 pending',
    'check-automatic: B: 0 automatic, 1 with a step budget, 0 manual; 0 refuted; 0 pending',
    'check-automatic: 2 taclets files: 1 automatic, 1 with a step budget, 0 manual; 0 refuted; 0 pending']});
});
test('taclets: a theorem belongs to the file its full name says, not to its directory', () => {
  const r = run({
    'A/Derived.lean': 'namespace Solkey.Taclets.B\nsection S\ntheorem f.proved : ⊢ f.problem := by\n  sol_prove\nend S\nend Solkey.Taclets.B\n'
      + 'namespace Solidity.Taclets\ntheorem g.proved : True := by\n  trivial\ntheorem _root_.Solkey.Taclets.A.g.proved : ⊢ g.problem := by\n  sol_prove\nend Solidity.Taclets\n',
    'A/Report.lean': pin('A', 1), 'B/Report.lean': pin('B', 1),
  });
  assert.equal(r.bad, false);
  assert.match(r.lines[0], /^check-automatic: A: 1 automatic/);
  assert.match(r.lines[1], /^check-automatic: B: 1 automatic/);
  assert.deepEqual(run({'Remaining/C.lean': thm('C.f'), 'A/Report.lean': pin('A', 0)}).lines.at(-1),
    '  no Report.lean: Remaining/C.lean Solkey.Taclets.C.f.proved');
});
test('taclets: a refutation is automatic only as `sol_refute` in Refuted.lean', () => {
  const report = pin('A', 0, {other: ['refuted f', 'internal g']});
  const r = run({'A/Refuted.lean': refutation('A.f'), 'A/Report.lean': report});
  assert.deepEqual([r.bad, r.open], [false, false]);
  assert.match(r.lines[0], /0 manual; 1 refuted; 0 pending$/);
  for (const [path, body] of [['A/RefutedLong.lean', 'sol_refute'], ['A/Refuted.lean', 'intro h']]) {
    const m = run({[path]: refutation('A.f', body), 'A/Report.lean': report});
    assert.equal(m.bad, true);
    assert.match(m.lines[0], /1 refuted \(1 manual\)/);
    assert.equal(m.lines[1], `  manual: ${path} Solkey.Taclets.A.f.refuted: refuted by \`${body}\``);
  }
  // refutations are compared by name
  const w = run({'A/Refuted.lean': refutation('A.g'), 'A/Report.lean': pin('A', 0, {other: ['refuted f']})});
  assert.deepEqual(w.lines.slice(1, 3), ['  counts: f is refuted in the pin, not here', '  counts: g is refuted here, not in the pin']);
  assert.equal(w.bad, true);
});
test('taclets: a manual proof is listed by module and name', () => {
  const r = run({'A/Derived1.lean': thm('A.f', 'intro x\n  omega') + `set_option maxRecDepth 9 in\n${thm('A.g')}`,
    'A/Report.lean': pin('A', 2)});
  assert.equal(r.bad, true);
  assert.deepEqual(r.lines.slice(0, 3), [
    'check-automatic: A: 0 automatic, 0 with a step budget, 2 manual; 0 refuted; 0 pending',
    '  manual: A/Derived1.lean Solkey.Taclets.A.f.proved: starts with `intro x`',
    '  manual: A/Derived1.lean Solkey.Taclets.A.g.proved: `set_option maxRecDepth 9 in`']);
});
test('taclets: a pending pin is open, and a wrong or missing one is a finding', () => {
  const r = run({'A/Derived.lean': thm('A.f'), 'A/Report.lean': pin('A', 1, {pending: ['g', 'h']})});
  assert.deepEqual(r.lines.slice(0, 3), [
    'check-automatic: A: 1 automatic, 0 with a step budget, 0 manual; 0 refuted; 2 pending',
    '  pending: Solkey.Taclets.A.g', '  pending: Solkey.Taclets.A.h']);
  assert.deepEqual([r.bad, r.open], [false, true]);
  const off = run({'A/Derived.lean': thm('A.f'), 'A/Report.lean': pin('A', 2)});
  assert.equal(off.bad, true);
  assert.match(off.lines[1], /counts: 1 proved here, the pin has 2 derived/);
  assert.equal(run({'A/Report.lean': pin('B', 0)}).bad, true);
  assert.equal(pinOf(pin('A', 3), 'A').derived, 3); // not the pin its doc comment quotes
  assert.equal(run({}).bad, true);
});
test('taclets: a proof in Remaining of a pending obligation is reported, and counted pending alone', () => {
  const report = pin('A', 1, {pending: ['g', 'h'], other: ['specified s']});
  const r = run({'A/Derived.lean': thm('A.f') + thm('A.s'), 'A/Report.lean': report,
    'Remaining/G.lean': thm('A.g'), 'Remaining/Deep/H.lean': thm('A.h', 'exact h')});
  assert.deepEqual(r.lines.slice(0, 4), [
    'check-automatic: A: 1 automatic, 0 with a step budget, 0 manual; 0 refuted; 2 pending in the pin (2 settled outside it, 1 manual)',
    '  proved, automatic: A/Derived.lean Solkey.Taclets.A.s.proved (specified in the pin, not counted)',
    '  proved, automatic: Remaining/G.lean Solkey.Taclets.A.g.proved (pending in the pin)',
    '  manual: Remaining/Deep/H.lean Solkey.Taclets.A.h.proved: starts with `exact h` (pending in the pin)']);
  assert.deepEqual([r.bad, r.open], [true, true]);
  // once the pin derives it, a proof in Remaining counts as any other, and a second one does not
  const now = run({'A/Report.lean': pin('A', 1), 'Remaining/G.lean': thm('A.g')});
  assert.match(now.lines[0], /A: 1 automatic, .* 0 pending$/);
  assert.equal(now.bad, false);
  const twice = run({'Remaining/G.lean': thm('A.g', 'exact h'), 'A/Derived.lean': thm('A.g'), 'A/Report.lean': pin('A', 1)});
  assert.match(twice.lines[0], /A: 1 automatic, 0 with a step budget, 0 manual/);
  assert.equal(twice.lines.at(-1), '  proved twice: Solkey.Taclets.A.g.proved in A/Derived.lean and Remaining/G.lean, there manual: starts with `exact h`');
  assert.equal(twice.bad, true);
});
test('taclets: a proof the parser does not read is a finding, not a silent pending', () => {
  const report = pin('A', 0, {pending: ['g']});
  const n = 'Solkey.Taclets.A.g.proved';
  for (const src of [`theorem ${n}: P := by\n  exact h\n`, `@[simp] theorem ${n} : P := by\n  exact h\n`,
    `theorem ${n}.{u} : P := by\n  exact h\n`, `theorem\n    ${n} : P := by\n  exact h\n`, `/-- d -/ theorem ${n} : P := h\n`]) {
    const r = run({'Remaining/G.lean': src, 'A/Report.lean': report});
    assert.equal(r.bad, true, src);
    assert.match(r.lines.at(-1), /^  not read: Remaining\/G\.lean Solkey\.Taclets\.A\.g\.proved: /);
  }
  const quoted = run({'Remaining/G.lean': `/-! no theorem ${n}: here -/\n-- theorem ${n}: P\n#print axioms ${n}\n`, 'A/Report.lean': report});
  assert.equal(quoted.bad, false);
});

test('command line: the default mode reads TestSuite alone, and --taclets the taclets files', (t) => {
  const root = mkdtempSync(join(tmpdir(), 'check-automatic-'));
  t.after(() => rmSync(root, {recursive: true, force: true}));
  const put = (path, src) => { mkdirSync(dirname(join(root, path)), {recursive: true}); writeFileSync(join(root, path), src); };
  mkdirSync(join(root, 'scripts'));
  for (const f of ['check-automatic.mjs', 'check-memory-loop-timing.mjs'])
    copyFileSync(join(dirname(fileURLToPath(import.meta.url)), f), join(root, 'scripts', f));
  const cli = (...args) => {
    const r = spawnSync(process.execPath, [join(root, 'scripts/check-automatic.mjs'), ...args], {encoding: 'utf8'});
    return [r.status, r.stdout];
  };
  const suite = (s) => s.replaceAll('Solkey.Taclets.T.', 'Solkey.TestSuite.');
  const untimed = 'check-automatic: classification only; cumulative timing NOT checked\n';
  put('Solidity/TestSuite/Derived1.lean', suite(thm('T.f') + thm('T.g', 'sol_prove (steps := 64)')));
  put('Solidity/TestSuite/DerivedSlow.lean', suite(thm('T.unread')));
  put('Solidity/TestSuite/Refuted.lean', suite(refutation('T.r')));
  const report = (derived, pending) => `/--\ninfo: 9 functions: ${derived} derived, ${pending.length} pending, 1 other\nrefuted r\npending:\n${pending.map((p) => `${p}\n`).join('')}\n-/\n`;
  put('Solidity/TestSuite/Report.lean', report(2, []));
  put('Solidity/Taclets/A/Derived.lean', thm('A.f'));
  put('Solidity/Taclets/A/Report.lean', pin('A', 1, {pending: ['p']}));
  const clean = 'check-automatic: 1 automatic, 1 with a step budget, 0 manual; 1 refuted; 0 pending\n';
  assert.deepEqual(cli(), [0, untimed + clean]);
  assert.deepEqual(cli('--strict'), [0, untimed + clean]);
  // the 300 s budget, and the replay evidence a timed build needs
  put('build.log', '✔ [1/2] Built Solidity.TestSuite.Derived1 (5m 1s)\n✔ [2/2] Built Solidity.TestSuite.Refuted (300s)\n');
  assert.deepEqual(cli('--build-log', join(root, 'build.log')), [1,
    'check-automatic: 2 TestSuite modules timed, budget 300 s each\n' + clean +
    '  replay-group: missing complete fresh replay workload evidence (--replay-group-results)\n' +
    '  time: Solidity.TestSuite.Derived1 took 301 s, past its 300 s budget\n']);
  // pending fails only under --strict, a manual proof always
  put('Solidity/TestSuite/Report.lean', report(2, ['q']));
  const open = untimed + clean.replace('0 pending', '1 pending');
  assert.deepEqual(cli(), [0, open]);
  assert.deepEqual(cli('--strict'), [1, `${open}  pending: q\n`]);
  put('Solidity/TestSuite/Report.lean', report(3, []));
  put('Solidity/TestSuite/Derived2.lean', suite(thm('T.h', 'omega')));
  assert.deepEqual(cli(), [1, untimed + clean.replace('0 manual', '1 manual') + '  manual: Derived2.lean h: starts with `omega`\n']);

  const [status, out] = cli('--taclets');
  assert.equal(status, 0);
  assert.match(out, /^check-automatic: A: 1 automatic, .* 1 pending\n  pending: Solkey\.Taclets\.A\.p\ncheck-automatic: 1 taclets files/);
  assert.deepEqual(cli('--taclets', '--strict'), [1, out]);
  put('Solidity/Taclets/A/Report.lean', pin('A', 1));
  assert.equal(cli('--taclets', '--strict')[0], 0);
  put('Solidity/Taclets/A/Derived.lean', thm('A.f', 'omega'));
  assert.equal(cli('--taclets', '--strict')[0], 1);
  assert.equal(cli('--taclets', '--build-log', join(root, 'build.log'))[0], 2);
});
