import { test } from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync, mkdirSync, copyFileSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { spawnSync } from 'node:child_process';
import { audit, findings } from './check-trust.mjs';

test('comments and strings cannot manufacture or hide proof escapes', () => {
  assert.deepEqual(findings('/- sorry /- axiom -/ native_decide -/\n-- admit\n#eval r#"sorry \\""#'), []);
  for (const code of ['by sorry', 'by admit', 'by native_decide', 'by decide +native', 'axiom bad : False', 'exact sorryAx _ true'])
    assert.ok(findings(code).some(x => x.kind === 'forbidden'), code);
  assert.ok(findings('"/-"\naxiom bad : False').some(x => x.kind === 'forbidden'));
  assert.ok(findings('by decide\n  +native').some(x => x.kind === 'forbidden'));
  assert.ok(findings('s!"{(by sorry : Nat)}"').some(x => x.kind === 'forbidden'));
  assert.ok(findings('m!"{s!"{(by sorry : Nat)}"}"').some(x => x.kind === 'forbidden'));
  assert.ok(findings('def s := r#"a" /- "#\naxiom bad : False').some(x => x.kind === 'forbidden'));
  assert.equal(findings('opaque\nα : Nat')[0]?.kind, 'opaque');
  assert.deepEqual(findings('def s := r###"sorry " /- axiom"###'), []);
  for (const id of ['«/-»', '«x"»', '«--»', '«x}»'])
    assert.ok(findings(`def ${id} := 1\naxiom bad : False`).some(x => x.kind === 'forbidden'));
  assert.ok(findings('exact Lean.«ofReduceBool» x').some(x => x.kind === 'forbidden'));
  for (const prefix of ['s! ', 's!\n ', 'm! /- formatting -/ ', 'dbg_trace ', 'throwErrorAt stx '])
    assert.ok(findings(prefix + '"{(by sorry : Nat)}"').some(x => x.kind === 'forbidden'), prefix);
  assert.ok(findings('def s := "{"\naxiom bad : False').some(x => x.kind === 'forbidden'));
  // Ordinary brace text is deliberately conservative; raw snippets are literal.
  assert.ok(findings('def s := "{sorry}"').some(x => x.kind === 'forbidden'));
  assert.deepEqual(findings('def s := r#"{sorry}"#'), []);
  assert.ok(findings('s!"{(let q := "{"; (by sorry : Nat))}"').some(x => x.kind === 'forbidden'));
  assert.ok(findings('"/- sorry -/"').some(x => x.kind === 'forbidden'));
});

test('implementation and recovery sites require exact counted inventory', () => {
  const files = [['X.lean', '@[implemented_by fast]\ndef f := 1\n g.admit']];
  const result = audit(files, []);
  assert.equal(result.errors.length, 2);
  assert.deepEqual(audit(files, result.actual).errors, []);
  assert.ok(audit([['X.lean', files[0][1] + '\n g.admit']], result.actual).errors.length);
  assert.ok(audit([['X.lean', files[0][1].replace('fast', 'other')]], result.actual).errors.length);
  assert.ok(audit([], result.actual).errors.length);
});

// Exercise the real CLI and wrapper in an isolated repository, with no private
// evidence or production inventory changes.
function cliFixture(t) {
  const root = mkdtempSync(join(tmpdir(), 'trust-cli-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  for (const dir of ['scripts', 'tests', 'Solidity', 'vendor/LeanTeX', 'ignored'])
    mkdirSync(join(root, dir), { recursive: true });
  for (const name of ['check-trust.sh', 'check-trust.mjs'])
    copyFileSync(new URL(name, import.meta.url), join(root, 'scripts', name));
  const put = (name, text) => {
    mkdirSync(dirname(join(root, name)), { recursive: true });
    writeFileSync(join(root, name), text);
  };
  put('Solidity.lean', '-- root\n');
  put('tests/trust-inventory.json', '[]');
  const run = (command, args, input) => {
    const result = spawnSync(command, args, { cwd: root, input, encoding: 'utf8', timeout: 10000 });
    assert.ifError(result.error);
    assert.equal(result.signal, null, result.stderr);
    return result;
  };
  assert.equal(run('git', ['init', '-q']).status, 0);
  return { put, run };
}

test('wrapper discovers tracked and untracked NUL-delimited paths and enforces scope', t => {
  const { put, run } = cliFixture(t);
  put('Solidity/tracked space.lean', 'by sorry');
  assert.equal(run('git', ['add', 'Solidity.lean', 'Solidity/tracked space.lean']).status, 0);
  put('Solidity/untracked\nname.lean', 'by native_decide');
  put('vendor/LeanTeX/escape.lean', 'by admit');
  put('Extra.lean', 'axiom bad : False');
  put('ignored/outside.lean', 'by sorry');
  put('Solidity/not-lean.txt', 'by sorry');
  const result = run('bash', ['scripts/check-trust.sh']);
  assert.equal(result.status, 1);
  assert.match(result.stderr, /tracked space\.lean:1: forbidden sorry/);
  assert.match(result.stderr, /untracked\nname\.lean:1: forbidden native_decide/);
  assert.match(result.stderr, /vendor\/LeanTeX\/escape\.lean:1: forbidden admit/);
  assert.match(result.stderr, /Extra\.lean:1: forbidden axiom/);
  assert.doesNotMatch(result.stderr, /outside|not-lean/);
  assert.match(result.stdout, /trust: 5 sources, 0 inventoried implementation\/recovery sites, 4 findings/);
});

test('CLI requires the root and a NUL-delimited file list', t => {
  const { run } = cliFixture(t);
  for (const input of ['', 'Solidity/X.lean\0', 'Solidity.lean\nSolidity/X.lean\n']) {
    const result = run(process.execPath, ['scripts/check-trust.mjs'], input);
    assert.notEqual(result.status, 0);
    assert.match(result.stderr, /expected a NUL-delimited repository file list/);
  }
  assert.equal(run(process.execPath, ['scripts/check-trust.mjs'], 'Solidity.lean\0').status, 0);
});

test('CLI preserves exact counted inventory and refuses inventoried forbidden proofs', t => {
  const { put, run } = cliFixture(t);
  put('Solidity/Sites.lean', 'g.admit\ng.admit');
  const site = { file: 'Solidity/Sites.lean', kind: 'recovery', code: 'g.admit' };
  const check = () => run(process.execPath, ['scripts/check-trust.mjs'],
    'Solidity.lean\0Solidity/Sites.lean\0Solidity/Sites.lean\0');
  for (const inventory of [[site], [site, site, site], [{ ...site, code: 'h.admit' }, site]]) {
    put('tests/trust-inventory.json', JSON.stringify(inventory));
    const result = check();
    assert.equal(result.status, 1);
    assert.match(result.stderr, /inventory drift/);
  }
  put('tests/trust-inventory.json', JSON.stringify([site, site]));
  assert.equal(check().status, 0);
  put('Solidity/Sites.lean', 'by sorry');
  put('tests/trust-inventory.json', JSON.stringify([
    { file: 'Solidity/Sites.lean', kind: 'forbidden', code: 'sorry' },
  ]));
  const result = check();
  assert.equal(result.status, 1);
  assert.match(result.stderr, /forbidden sorry/);
});


test('CLI fails closed on a missing selected source or malformed inventory', t => {
  const { put, run } = cliFixture(t);
  const missing = run(process.execPath, ['scripts/check-trust.mjs'],
    'Solidity.lean\0Solidity/Missing.lean\0');
  assert.notEqual(missing.status, 0);
  assert.match(missing.stderr, /ENOENT/);
  assert.doesNotMatch(missing.stdout, /0 findings/);
  put('tests/trust-inventory.json', '{');
  const malformed = run(process.execPath, ['scripts/check-trust.mjs'], 'Solidity.lean\0');
  assert.notEqual(malformed.status, 0);
  assert.match(malformed.stderr, /SyntaxError/);
  assert.doesNotMatch(malformed.stdout, /0 findings/);
});

test('wrapper excludes ignored untracked files but checks force-tracked files', t => {
  const { put, run } = cliFixture(t);
  put('.gitignore', 'Solidity/Ignored*.lean\n');
  put('Solidity/IgnoredUntracked.lean', 'by sorry');
  put('Solidity/IgnoredTracked.lean', 'by native_decide');
  const before = run('bash', ['scripts/check-trust.sh']);
  assert.equal(before.status, 0);
  assert.match(before.stdout, /trust: 1 sources, 0 inventoried implementation\/recovery sites, 0 findings/);
  assert.equal(run('git', ['add', '-f', 'Solidity/IgnoredTracked.lean']).status, 0);
  const after = run('bash', ['scripts/check-trust.sh']);
  assert.equal(after.status, 1);
  assert.match(after.stderr, /IgnoredTracked\.lean:1: forbidden native_decide/);
  assert.doesNotMatch(after.stderr, /IgnoredUntracked/);
  assert.match(after.stdout, /trust: 2 sources, 0 inventoried implementation\/recovery sites, 1 findings/);
});

test('sorry passes only as the whole proof of a statement-first stub', t => {
  const { put, run } = cliFixture(t);
  const valid = 'import Solidity.X\n\ntheorem a : True := by sorry\n', stub = 'Solidity/Goals/Stubs/Step/A.lean';
  const check = (file, src) => {
    put(file, src);
    const result = run(process.execPath, ['scripts/check-trust.mjs'], `Solidity.lean\0${file}\0`);
    return [result.status, result.stderr];
  };
  assert.deepEqual(check(stub, valid), [0, '']);
  for (const src of ['theorem a : True := by\n  have := (sorry : True)\n  exact this', 'def a : Nat := sorry',
    'theorem a : (sorry : Prop) := by sorry', 'theorem a : True := by sorry\ntheorem b : True := by sorry',
    'def P := True\ntheorem a : P := by sorry', 'def P := True theorem a : P := by sorry',
    'theorem b : True := trivial theorem a : True := by sorry', 'open Nat def P := True\ntheorem a : P := by sorry',
    'my_command P\ntheorem a : P := by sorry', 'axiom p : False\ntheorem a : True := by sorry',
    'theorem a : True := sorryAx _ true', 'theorem a : True := by admit', 'theorem a : True := by native_decide']) {
    const [status, stderr] = check(stub, src);
    assert.equal(status, 1, src);
    assert.match(stderr, /forbidden/, src);
  }
  for (const file of ['Solidity/Goals/A.lean', 'Solidity/Goals/Stubs.lean', 'Solidity/Goals/StubsX/A.lean',
    'Solidity/Examples/Goals/Stubs/A.lean', 'vendor/LeanTeX/Solidity/Goals/Stubs/A.lean'])
    assert.match(check(file, valid)[1], /forbidden sorry/, file);
});
