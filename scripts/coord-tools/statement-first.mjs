#!/usr/bin/env node
// Statement-first plan steps: a step lands its formal statements as stubs, one theorem per file
//   Solidity/Goals/Stubs/<Step>/<Name>.lean      theorem name binders : statement := by sorry
// Dependents import the stub module and use the theorem. A proof lane replaces the `sorry` in
// that one file, so the module, name and statement stay put and proof lanes share no file.
// Shared definitions go in stub-free modules. Register new modules with register.sh.
//
//   statement-first.mjs layout [BASE]    Lean-free: an open stub file holds one theorem whose whole
//       proof is `sorry` and no other declaration; a stub open at the merge base with BASE
//       (default GATE_BASE, else origin/master) is not moved to another file. Deleting one is allowed.
//   statement-first.mjs closure [BASE]   with Lean (statement-first.lean): a stub open at the merge
//       base and edited since still declares its theorem with the same elaborated type; and no
//       @[goal] statement and no proof a goal names reaches a sorry through an open or edited stub
//       module, whatever status is pinned. Without such stubs there is nothing to build. The slow
//       examples (H109) are left out, and named, unless STUB_SLOW=1 (gate.sh full).
// Limit: the old statement is elaborated against the current tree, so editing a definition it uses
// in another module is not seen.
// scripts/check-trust.mjs still refuses every `sorry` under Solidity/, stubs included: until it
// accepts files that pass `stubErrors`, this gate is ready but no open stub can land.
// Exit 0: passed; 1: refused; 2: usage or setup error. `gate.sh` runs both.
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { blankLean, findings } from '../check-trust.mjs';

export const STUBS = 'Solidity/Goals/Stubs/';
const SLOW = 'SoliditySlowExamples.lean';
const AUDIT = 'scripts/coord-tools/statement-first.lean';
const NAME = /(?:^|\s)theorem\s+([^\s:({[]+)/u;

// Commands that declare something or run code, anywhere in a line: Lean needs no line break
// between commands. A string holding such a word is refused too; name it in another module.
const DECLARATION = /(?<![\p{L}\p{N}_.'!?«])(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|coinductive|example|opaque|axiom|alias|macro|macro_rules|syntax|declare_syntax_cat|notation|infix[lr]?|prefix|postfix|elab|elab_rules|simproc|dsimproc|simproc_decl|initialize|builtin_initialize|mutual|where|let\s+rec|private|deriving|attribute|run_cmd|run_elab|run_meta|set_option|#\w+)(?![\p{L}\p{N}_.'!?])/gu;
// What a line in column 0 may start with before the theorem.
const PREAMBLE = /^(?:@\[|\]|(?:import|public|meta|open|namespace|section|noncomputable|end|variable|universe|include|omit|protected)(?![\p{L}\p{N}_.]))/u;
export const isStub = file => file.startsWith(STUBS) && file.endsWith('.lean');

// Why an open stub file is not in stub form; [] when it is.
export function stubErrors(src) {
  const errors = [], text = blankLean(src);
  const keywords = text.replace(/@\[[^\]]*\]/gu, ' ').match(DECLARATION) ?? [];
  // `private`: no dependent can use it. `where`, `let rec`: a second constant would hold the hole.
  const before = text.slice(0, text.search(/\btheorem\b/u)).split('\n');
  if (keywords.join() !== 'theorem' || before.some(l => /^\S/u.test(l) && !PREAMBLE.test(l)))
    errors.push('an open stub file holds exactly one public `theorem` without `where` and no other declaration');
  if (findings(src).length !== 1 || !/:=\s*(?:by\s+)?sorry\s*(?:\n\s*end\b[^\n]*\s*)*$/u.test(text))
    errors.push('the whole proof of an open stub is one `sorry` or `by sorry`, followed by `end` lines only');
  return errors;
}

export const isOpen = src => findings(src).some(f => ['sorry', 'sorryAx', 'admit'].includes(f.code));

// `base` and `head` map stub files to sources; `changed` maps the other changed Lean files.
export function layoutErrors(base, head, changed = new Map()) {
  const errors = [];
  for (const [file, src] of head) if (isOpen(src)) for (const e of stubErrors(src)) errors.push(`${file}: ${e}`);
  for (const [file, src] of base) {
    if (head.has(file) || !isOpen(src)) continue;
    const name = NAME.exec(blankLean(src))?.[1].split('.').at(-1);
    for (const [other, text] of [...head, ...changed]) {
      if (base.get(other) !== text && blankLean(text).split('\n').some(l => NAME.exec(l)?.[1].split('.').at(-1) === name))
        errors.push(`${other}: declares ${name}, the open stub of the deleted ${file}; prove it in its own file`);
    }
  }
  return errors;
}

// Modules reaching one of `targets`, those included; `imports` maps modules to import lists.
export function reaching(imports, targets) {
  const users = new Map(), out = new Set(targets), stack = [...targets];
  for (const [m, deps] of imports) for (const d of deps) users.set(d, [...(users.get(d) ?? []), m]);
  while (stack.length) for (const m of users.get(stack.pop()) ?? []) if (!out.has(m)) { out.add(m); stack.push(m); }
  return [...out].sort();
}

const IMPORT = /^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)/u;
export const importsOf = src => blankLean(src).split('\n').flatMap(l => IMPORT.exec(l)?.[1] ?? []);
export function withoutImports(src) {
  const code = blankLean(src).split('\n');
  return src.split('\n').map((l, i) => IMPORT.test(code[i]) ? '' : l).join('\n');
}
const moduleOf = file => file.slice(0, -'.lean'.length).replaceAll('/', '.');
const git = (...args) => execFileSync('git', args, { encoding: 'utf8', maxBuffer: 1 << 28 });
const lines = s => s.split('\0').filter(Boolean);
const read = files => new Map(files.filter(f => existsSync(f)).map(f => [f, readFileSync(f, 'utf8')]));
const treeFiles = path => [...new Set(lines(git('ls-files', '-zco', '--exclude-standard', '--', path)))]
  .filter(f => f.endsWith('.lean'));

// The stub files of the merge base and of the tree. The tree is asked one level up: git warns
// about a pathspec directory that does not exist.
function stubs(ref) {
  const commit = git('merge-base', ref, 'HEAD').trim();
  const base = new Map(lines(git('ls-tree', '-rz', '--name-only', commit, '--', STUBS)).filter(isStub)
    .map(f => [f, git('show', `${commit}:${f}`)]));
  return { commit, base, head: read(treeFiles('Solidity/Goals').filter(isStub)) };
}

function layout(ref) {
  const { commit, base, head } = stubs(ref);
  const changed = [...lines(git('diff', '-z', '--name-only', '--no-renames', commit, '--', '*.lean')),
    ...lines(git('ls-files', '-zo', '--exclude-standard', '--', '*.lean'))].filter(f => !isStub(f));
  const errors = layoutErrors(base, head, base.size ? read(changed) : new Map());
  for (const e of errors) console.error(e);
  const open = [...head.values()].filter(isOpen).length;
  console.log(`statement-first layout: ${head.size} stub modules, ${open} open, ${errors.length} refused`);
  return errors.length ? 1 : 0;
}

// `lake lean` builds the imports first and finds them in Lake's artifact cache.
function lean(directory, name, imports, source) {
  const file = join(directory, name);
  writeFileSync(file, imports.map(m => `import ${m}\n`).join('') + source);
  const run = spawnSync('lake', ['lean', file, '--', '--tstack=131072'],
    { encoding: 'utf8', maxBuffer: 1 << 28, env: { ...process.env, LEAN_NUM_THREADS: '1' } });
  if (run.error) throw run.error;
  const output = run.stdout + run.stderr;
  process.stdout.write(output.split('\n').filter(l => !/^✔ .* (?:Fetched|Replayed) /u.test(l)).join('\n'));
  return { ok: run.status === 0, output };
}

function closure(ref) {
  const { base, head } = stubs(ref);
  const open = [...head].filter(([, src]) => isOpen(src)).map(([f]) => f);
  const edited = [...head].filter(([f, src]) => base.get(f) !== src).map(([f]) => f);
  const watched = [...new Set([...open, ...edited])].map(moduleOf);
  if (!watched.length) { console.log('statement-first closure: no open or edited stub'); return 0; }
  const audit = readFileSync(AUDIT, 'utf8');
  const directory = mkdtempSync(join(tmpdir(), 'statement-first-'));
  try {
    const types = [];
    for (const [i, f] of edited.filter(f => base.has(f) && isOpen(base.get(f))).entries()) {
      // The old file after its imports and the audit's commands, whose `open`s end with their
      // namespace; the edited module is not in sight.
      const { ok, output } = lean(directory, `Base${i}.lean`, ['Lean', ...importsOf(base.get(f))],
        `${tools(audit)}\nend StatementFirst\n${withoutImports(base.get(f))}\n#stub_type\n`);
      const seen = [...output.matchAll(/stub-type (\S+) (\d+)/gu)];
      if (!ok || seen.length !== 1) {
        console.error(`${f}: the stub of the merge base no longer elaborates to one theorem on this tree`); return 1;
      }
      types.push(`#stub_fixed ${moduleOf(f)} ${seen[0][1]} ${seen[0][2]}\n`);
    }
    // The generated roots outside Solidity/ only import; Solidity/Scratch/ belongs to no library.
    const sources = read(treeFiles('Solidity').filter(f => !f.startsWith('Solidity/Scratch/')));
    const all = reaching([...sources].map(([f, src]) => [moduleOf(f), importsOf(src)]), watched);
    const slow = new Set(process.env.STUB_SLOW !== '1' && existsSync(SLOW) ? importsOf(readFileSync(SLOW, 'utf8')) : []);
    const modules = all.filter(m => !slow.has(m)), left = all.filter(m => slow.has(m));
    if (left.length) console.log(`statement-first closure: slow examples not audited here: ${left.join(' ')}`);
    console.log(`statement-first closure: ${open.length} open and ${edited.length} edited stub modules, reached by ${modules.length} modules`);
    const run = lean(directory, 'StubAudit.lean', modules,
      `${audit}\n${types.join('')}#stub_audit ${open.map(moduleOf).join(' ')}\n`);
    return run.ok ? 0 : 1;
  } finally { rmSync(directory, { recursive: true, force: true }); }
}

// What `#stub_type` needs of the audit file: it must work without Solidity.Goals.
const tools = audit => audit.slice(audit.indexOf('\nnamespace StatementFirst'), audit.indexOf('\nelab "#stub_fixed'));

if (process.argv[1] && fileURLToPath(import.meta.url) === realpathSync(process.argv[1])) {
  const [command, ref = process.env.GATE_BASE || 'origin/master', ...rest] = process.argv.slice(2);
  const run = { layout, closure }[command];
  try {
    process.chdir(git('rev-parse', '--show-toplevel').trim());
    if (run && !rest.length) process.exitCode = run(ref);
    else { console.error('usage: statement-first.mjs layout [BASE] | closure [BASE]'); process.exitCode = 2; }
  } catch (error) { console.error(`statement-first: ${error.message}`); process.exitCode = 2; }
}
