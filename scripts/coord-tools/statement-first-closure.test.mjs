import test from 'node:test';
import assert from 'node:assert/strict';
import { copyFileSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { execFile, execFileSync, spawnSync } from 'node:child_process';

// Runs the real `closure` command in a small Lake project that holds the real goal attribute,
// one proved goal and one stub. Needs Lean; skipped without `lake`.
const root = fileURLToPath(new URL('../../', import.meta.url));
const skip = spawnSync('lake', ['--version']).status === 0 ? false : 'no lake on PATH';
const STUB = 'Solidity/Goals/Stubs/Step/A.lean', GOAL = 'Solidity/Goals/G.lean';
const stub = (proof, statement = 'n + 0 = n', name = 'a', binder = '(n : Nat)') =>
  `namespace S\n\ntheorem ${name} ${binder} : ${statement} := ${proof}\n\nend S\n`;
const goal = (proof, statement = '∀ n : Nat, n + 0 = n') => `import Solidity.Tools.Goal
import Solidity.Goals.Stubs.Step.A

@[goal gProof]
def g : Prop := ${statement}

theorem gProof : g := ${proof}
`;

function project(t, files) {
  const dir = mkdtempSync(join(tmpdir(), 'statement-first-test-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const put = (name, text) => {
    mkdirSync(dirname(join(dir, name)), { recursive: true });
    writeFileSync(join(dir, name), text);
  };
  put('lakefile.toml', 'name = "fixture"\n\n[[lean_lib]]\nname = "Solidity"\n');
  put('.gitignore', '.lake\nlake-manifest.json\n');
  put('Solidity/Goals.lean', 'import Solidity.Goals.G\nimport Solidity.Goals.Stubs.Step.A\n');
  put('Solidity/Tools/.keep', '');
  put('scripts/coord-tools/.keep', '');
  for (const f of ['lean-toolchain', 'Solidity/Tools/Goal.lean', 'scripts/check-trust.mjs',
    'scripts/coord-tools/statement-first.mjs', 'scripts/coord-tools/statement-first.lean'])
    copyFileSync(join(root, f), join(dir, f));
  for (const [f, text] of Object.entries(files)) put(f, text);
  const git = (...args) => execFileSync('git', ['-c', 'user.name=t', '-c', 'user.email=t@example.invalid',
    '-c', 'commit.gpgsign=false', '-c', 'core.hooksPath=/dev/null', ...args], { cwd: dir, stdio: 'pipe' });
  git('init', '-q'); git('add', '-A'); git('commit', '-qm', 'base');
  // Edits files on top of the base commit and runs the command.
  return edits => new Promise(resolve => {
    for (const [f, text] of Object.entries(edits)) put(f, text);
    execFile(process.execPath, ['scripts/coord-tools/statement-first.mjs', 'closure', 'HEAD'], { cwd: dir },
      (error, stdout, stderr) => resolve([error ? error.code : 0, stdout + stderr]));
  });
}

const viaLemma = goal('viaLemma').replace('theorem gProof', 'theorem viaLemma : g := S.a\n\ntheorem gProof');
const inStatement = goal('trivial', '(fun _ : 0 + 0 = 0 => True) (S.a 0)');
// A statement with a `match`, which a helper lemma above the theorem can share.
const M = '(match n with | 0 => 0 | k + 1 => k + 1) = n', byCases = 'by cases n <;> rfl';
const helped = stub(byCases, M).replace('theorem a', `theorem helper (n : Nat) : ${M} := ${byCases}\n\ntheorem a`);
// A top-level `open` that would make a name of the audit ambiguous.
const opened = proof => `import Solidity.Tools.Goal\nimport Solidity.Names\n\nopen Solidity\n\n${stub(proof)}`;
const names = { 'Solidity/Names.lean': 'namespace Solidity\nabbrev Name := Nat\nend Solidity\n' };
const slow = { 'SoliditySlowExamples.lean': 'import Solidity.Goals.Slow\n',
  'Solidity/Goals/Slow.lean': 'import Solidity.Goals.Stubs.Step.A\n#eval (throw (IO.userError "built") : IO Unit)\n' };
// Each case edits a base commit with the open stub:
// [name, exit status, output, edits, base files that differ].
const cases = [
  ['an unused stub lands', 0, /1 open stubs \[S\.a\]; 1 goal statements and 1 named proofs are free of sorryAx/, {}],
  ['a dependent uses a stub', 0, /free of sorryAx/, { [GOAL]: `${goal('fun _ => rfl')}\ntheorem user : 1 + 0 = 1 := S.a 1\n` }],
  ['a goal proof uses a stub', 1, /goal g: the axiom closure of gProof contains sorryAx, through \[S\.a\]/, { [GOAL]: goal('S.a') }],
  ['a goal proof uses a stub through a lemma', 1, /goal g: the axiom closure of gProof contains sorryAx/, { [GOAL]: viaLemma }],
  ['a goal statement uses a stub', 1, /goal g: the axiom closure of g contains sorryAx/, { [GOAL]: inStatement }],
  ['a goal proof uses the proved stub', 0, /0 open stubs/, { [STUB]: stub('rfl'), [GOAL]: goal('S.a') }],
  ['the statement changes', 1, /the statement of S\.a changed/, { [STUB]: stub('Nat.zero_add n', '0 + n = n') }],
  ['the theorem is renamed', 1, /the stub S\.a is gone/, { [STUB]: stub('rfl', 'n + 0 = n', 'b') }],
  ['a proof hides its hole', 1, /uses sorryAx but its source shows no stub/, { [STUB]: stub('by\n  stop\n  rfl') }],
  ['a binder becomes implicit', 1, /the statement of S\.a changed/, { [STUB]: stub('rfl', 'n + 0 = n', 'a', '{n : Nat}') }],
  ['a binder is renamed', 1, /the statement of S\.a changed/, { [STUB]: stub('rfl', 'm + 0 = m', 'a', '(m : Nat)') }],
  ['a helper shares the matcher', 0, /0 open stubs/, { [STUB]: helped }, { [STUB]: stub('by sorry', M) }],
  ['a stub opens a namespace', 0, /0 open stubs/, { [STUB]: opened('rfl') }, { [STUB]: opened('by sorry'), ...names }],
  ['a slow example is not built', 0, /slow examples not audited here: Solidity\.Goals\.Slow/, {}, slow],
];

test('closure audit on an open stub', { skip, concurrency: 3 }, async t => {
  await Promise.all(cases.map(([name, expected, message, edits, base]) => t.test(name, async t => {
    const [status, output] = await project(t, { [STUB]: stub('by sorry'), [GOAL]: goal('fun _ => rfl'), ...base })(edits);
    assert.equal(status, expected, output);
    assert.match(output, message);
  })));
});

test('without open or edited stubs nothing is built', { skip }, async t => {
  const closure = project(t, { [STUB]: stub('rfl'), [GOAL]: goal('S.a') });
  assert.deepEqual(await closure({}), [0, 'statement-first closure: no open or edited stub\n']);
});
