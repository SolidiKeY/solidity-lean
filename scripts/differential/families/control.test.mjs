import test from 'node:test';
import assert from 'node:assert/strict';
import {generate, render, controlOptions, outputDirectory, evaluateBatch, main} from './control.mjs';
import {seeded} from '../generate.mjs';
import {minimize} from '../generate.mjs';
test('control generation is deterministic, bounded and covers control forms', () => {
  const a = seeded(1204), b = seeded(1204), seen = [];
  for (let i=0; i<500; i++) {
    const record = generate(a, 8);
    assert.deepEqual(record, generate(b, 8));
    assert.equal(record.statements.length, 8);
    assert.equal(record.function, 'run()');
    seen.push(...record.statements);
  }
  for (const form of ['if (', 'for (', 'while (', 'do {', 'continue;', 'break;', 'helper(', 'require(', ', Control(a));', 'revert();', 'assert(', 'revert(', 'revert Control(', 'return a + ticks;', 'try this.probe'])
    assert.ok(seen.some(s => s.includes(form)), form);
  assert.ok(seen.some(s => /^require\([^,;]+\);$/.test(s)), 'bare require');
  for (const size of [0,33,1.5,NaN]) assert.throws(() => generate(a,size));
});
test('control renderer retains helpers and modifier under statement deletion', async () => {
  const record=generate(seeded(8),4);
  const reduced=await minimize(record, async () => ({status:'mismatch'}), render);
  assert.equal(reduced.record.statements.length,0);
  assert.match(reduced.record.program,/function probe/);
  assert.equal(reduced.record.modifier,record.modifier);
});

test('family-local CLI accepts control and rejects wrong or duplicate families', async () => {
  const args=['--fuzz','1204','20000','--family','control','--compiler','/tmp/compiler.js','--out','/tmp/campaign'];
  const opts=await controlOptions(args);
  assert.equal(opts.family,'control'); assert.equal(opts.count,20000);
  await assert.rejects(controlOptions(args.map(x => x === 'control' ? 'storage' : x)));
  await assert.rejects(controlOptions([...args,'--family','control']));
});


test('campaign output rejects symlink routes into the checkout', async () => {
  const {mkdtempSync, mkdirSync, symlinkSync, rmSync, realpathSync} = await import('node:fs');
  const {tmpdir} = await import('node:os');
  const {join} = await import('node:path');
  const temp = mkdtempSync(join(tmpdir(), 'control-output-'));
  try {
    const root = join(temp, 'checkout');
    mkdirSync(root);
    symlinkSync(root, join(temp, 'alias'), 'dir');
    assert.throws(() => outputDirectory(join(root, 'logs'), root), /outside checkout/);
    assert.throws(() => outputDirectory(join(temp, 'alias', 'logs'), root), /outside checkout/);
    assert.throws(() => outputDirectory(root, root), /outside checkout/);
    assert.equal(outputDirectory(join(temp, 'checkout-logs'), root),
      join(realpathSync(temp), 'checkout-logs'));
  } finally { rmSync(temp, {recursive:true, force:true}); }
});


test('scoped loop bounds remain shrinkable while a loop is retained', async () => {
  const rng = seeded(1206001);
  const loops = new Map();
  for (let i=0; i<100 && loops.size<3; i++) {
    for (const statement of generate(rng, 8).statements) {
      const kind = statement.includes('for (') ? 'for' : statement.includes('do {') ? 'do' :
        statement.includes('while (') ? 'while' : null;
      if (kind) loops.set(kind, statement);
    }
  }
  assert.equal(loops.size, 3);
  for (const statement of loops.values()) {
    const record = render({family:'control', a:'0', b:'0', modifier:0, statements:[statement]});
    const reduced = await minimize(record, async candidate =>
      ({status:candidate.statements.length ? 'mismatch' : 'agree'}), render);
    assert.equal(reduced.complete, true);
    assert.equal(reduced.record.statements.length, 1);
    assert.match(reduced.record.statements[0], /uint256 bound = uint256\(0\)/);
  }
});

// Opt in to the real, pinned compiler + typed interpreter + EVM route after
// building Solidity.Tools.Upstream. These checks are executable evidence only.
test('real control outcomes cover branches, loops, modifiers and halt/catch payloads',
  {skip: !process.env.CONTROL_SOLC, timeout: 300000}, async t => {
    const {compiler} = await import('../../evm-reference/generated.mjs');
    const {mkdtempSync, rmSync} = await import('node:fs');
    const {tmpdir} = await import('node:os');
    const {join} = await import('node:path');
    const word = n => BigInt(n).toString(16).padStart(64, '0');
    const errorString = text => '0x08c379a0' + word(32) + word(Buffer.byteLength(text)) +
      Buffer.from(text).toString('hex').padEnd(64, '0');
    // Use the generator's evaluated local bounds: the importer deliberately
    // refuses unannotated literal-bounded loops as symbolic proof obligations.
    const cases = [
      ['if true', 'if (a == 0) { a = 3; } else { a = 7; }', 3],
      ['if false', 'if (a != 0) { a = 3; } else { a = 7; }', 7],
      ['for continue and break', 'uint256 bound = uint256(5); for (uint256 i = 0; i < bound; i++) { if (i == 1) continue; if (i == 4) break; a += i; }', 5],
      ['while continue and break', 'uint256 bound = uint256(5); uint256 i = 0; while (i < bound) { i++; if (i == 1) continue; if (i == 4) break; a += i; }', 5],
      ['do executes once', 'uint256 bound = uint256(0); do { a++; } while (a < bound);', 1],
      ['do continue and break', 'uint256 bound = uint256(5); uint256 i = 0; do { i++; if (i == 1) continue; if (i == 4) break; a += i; } while (i < bound);', 5],
      ['internal early return', 'a = helper(a, 9);', 9],
      ['internal fallthrough', 'a = helper(9, a);', 9],
      ['early return skips tail', 'return 7; a = 99;', 7],
      ['guard success', '', 0, 1],
      ['guard failure', '', errorString('guard'), 1, '16'],
      ['modifier continuation', 'a++;', 3, 2],
      ['modifier early return', 'return ticks;', 2, 2],
      ['require success', 'require(a == 0, "control require");', 0],
      ['bare require success', 'require(a == 0);', 0],
      ['bare require failure', 'require(a != 0);', '0x'],
      ['custom require success', 'require(a == 0, Control(a));', 0],
      ['custom require failure', 'require(a != 0, Control(a));', '0x0a196c64' + word(0)],
      ['bare revert', 'revert();', '0x'],
      ['require failure', 'require(a != 0, "control require");', errorString('control require')],
      ['revert message', 'revert("control revert");', errorString('control revert')],
      ['custom revert payload', 'revert Control(7);', '0x0a196c64' + word(7)],
      ['assert success', 'assert(a == 0);', 0],
      ['assert panic', 'assert(a != 0);', '0x4e487b71' + word(1)],
      ['try success', 'try this.probe(5, 1) returns (uint256 value) { a = value; } catch { a = 99; }', 5],
      ['catch Error', 'try this.probe(0, 1) returns (uint256 value) { a = value; } catch Error(string memory) { a = 11; } catch { a = 99; }', 11],
      ['catch Panic', 'try this.probe(16, 1) returns (uint256 value) { a = value; } catch Panic(uint256) { a = 12; } catch { a = 99; }', 12],
      ['catch custom bytes', 'try this.probe(0, 0) returns (uint256 value) { a = value; } catch Error(string memory) { a = 98; } catch Panic(uint256) { a = 99; } catch (bytes memory) { a = 13; }', 13],
    ];
    const records = cases.map(([, statement, , modifier = 0, a = '0']) => render({
      family: 'control', a, b: '0', modifier, statements: statement ? [statement] : []
    }));
    const work = mkdtempSync(join(tmpdir(), 'control-real-'));
    try {
      const results = await evaluateBatch(records, compiler(process.env.CONTROL_SOLC), work);
      assert.equal(results.length, cases.length, 'complete bilateral batch');
      for (const [i, actual] of results.entries()) {
        const [name, , expected] = cases[i];
        await t.test(name, () => {
          assert.equal(actual.status, 'agree', JSON.stringify(actual));
          const failed = typeof expected === 'string';
          assert.deepEqual(actual.lean, {status: 'observed', failed,
            returnData: failed ? expected : '0x' + word(expected)});
        });
      }
    } finally { rmSync(work, {recursive: true, force: true}); }
  });

test('local campaign rejects wrong family before touching campaign output', async () => {
  await assert.rejects(main(['--fuzz', '7', '1', '--family', 'storage',
    '--compiler', '/missing/compiler.js', '--out', '/missing/output']), /expected --family control/);
});
