#!/usr/bin/env node
// Statement-first plan steps: a step lands its formal statements as stubs, one theorem per file
//   Solidity/Goals/Stubs/<Step>/<Name>.lean      theorem name binders : statement := by sorry
// Dependents import the stub module and use the theorem. A proof lane replaces the `sorry` in
// that one file, so the module, name and signature stay put and proof lanes share no file.
// Shared definitions go in stub-free modules. Register new modules with register.sh.
//
//   statement-first.mjs layout [BASE]   Lean-free: every open stub file holds one theorem whose
//       whole proof is `sorry` and no other declaration; a stub open at the merge base with BASE
//       (default GATE_BASE, else origin/master) keeps its file, name, context and signature, and
//       no changed file declares a stub's theorem again. Deleting an unused stub is allowed.
//   statement-first.mjs closure         builds what imports an open stub and audits it with
//       statement-first.lean: no @[goal] statement and no proof a goal names may reach a sorry,
//       whatever status is pinned. Without open stubs there is nothing to build.
// Signatures are compared as text (comments and spacing aside), not after elaboration.
// Exit 0: passed; 1: refused; 2: usage or setup error. `gate.sh` runs both.
import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { findings } from '../check-trust.mjs';

const STUBS = 'Solidity/Goals/Stubs/';
const AUDIT = 'scripts/coord-tools/statement-first.lean';
const MODIFIERS = '(?:@\\[[^\\]]*\\]\\s*|(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local|public|meta)\\s+)*';
const DECLARATION = new RegExp(`^\\s*${MODIFIERS}(theorem|lemma|def|abbrev|instance|structure|class|inductive|coinductive|example|opaque|axiom|alias|macro|macro_rules|syntax|notation|infix[lr]?|prefix|postfix|elab|elab_rules|initialize|mutual|deriving|attribute|run_cmd|run_elab|run_meta|set_option|#\\w+)(?![\\w.])`, 'u');
const CONTEXT = /^\s*(namespace|section|end|open|variable|universe|include|omit|export)(?![\w.])/u;

export const isStub = file => file.startsWith(STUBS) && file.endsWith('.lean');
export const isOpen = src => findings(src).some(f => f.code === 'sorry' || f.code === 'sorryAx');
const squash = s => s.trim().replace(/\s+/gu, ' ');

// Comments become spaces; literals stay, since blankLean drops raw strings and characters
// and a changed literal in a statement is a changed statement.
function uncomment(src) {
  const token = /\/-|--[^\n]*|r(#*)"[^]*?"\1|"(?:\\[^]|[^\\"])*"|'(?:\\.|[^\\'\n])'|«[^»]*»/gu;
  let out = '', from = 0;
  for (let m; (m = token.exec(src));) {
    out += src.slice(from, m.index);
    let end = token.lastIndex;
    if (m[0] === '/-') {
      const edge = /\/-|-\//gu;
      edge.lastIndex = end;
      for (let depth = 1; depth;) {
        const e = edge.exec(src);
        depth += e ? (e[0] === '/-' ? 1 : -1) : -depth;
        end = e ? edge.lastIndex : src.length;
      }
    } else if (!m[0].startsWith('--')) out += m[0];
    if (/^(?:\/-|--)/u.test(m[0])) out += src.slice(m.index, end).replace(/[^\n]/gu, ' ');
    token.lastIndex = from = end;
  }
  return out + src.slice(from);
}

// Top-level commands: a line in column 0 starts one, every indented line continues it.
export function commands(src) {
  const out = [];
  for (const line of uncomment(src).split('\n')) {
    if (!line.trim()) continue;
    if (out.length && /^\s/u.test(line)) out[out.length - 1] += '\n' + line;
    else if (out.length && /^\s*(?:@\[[^\]]*\]\s*)+$/u.test(out.at(-1))) out[out.length - 1] += '\n' + line;
    else if (out.length && /(?:^|\s)in\s*$/u.test(out.at(-1))) out[out.length - 1] += '\n' + line;
    else out.push(line);
  }
  return out;
}

// The statement: the text before the first `:=` outside brackets (`|` and `where` cannot
// start a stub's proof). `let x := v` and `have x := v` in the statement keep their `:=`.
export function splitProof(command) {
  let depth = 0, bound = 0;
  for (const m of command.matchAll(/\b(?:let|have|letI|haveI)\b|:=|[([{⟨⦃)\]}⟩⦄]/gu)) {
    if ('([{⟨⦃'.includes(m[0])) depth++;
    else if (')]}⟩⦄'.includes(m[0])) depth--;
    else if (depth) continue;
    else if (m[0] !== ':=') bound++;
    else if (bound) bound--;
    else return [squash(command.slice(0, m.index)), squash(command.slice(m.index + 2))];
  }
  return [squash(command), ''];
}

// Every theorem with its full name, the scope commands in force and its signature.
// A closed `namespace … end` or `section … end` before it leaves no trace.
export function theorems(src) {
  const scopes = [[]], out = [];
  for (const command of commands(src)) {
    const context = !/\bin(?:\s*\n|\s+(?:theorem|lemma)\b)/u.test(command) && CONTEXT.exec(command)?.[1];
    if (context === 'end') { if (scopes.length > 1) scopes.pop(); continue; }
    if (context === 'namespace' || /^\s*(?:noncomputable\s+)?section\b/u.test(command)) { scopes.push([squash(command)]); continue; }
    if (context) { scopes.at(-1).push(squash(command)); continue; }
    const m = /(?:^|\s)(?:theorem|lemma)\s+([^\s:({\[]+)/u.exec(command);
    if (!m) continue;
    const [signature, proof] = splitProof(command);
    const spaces = scopes.flat().filter(c => c.startsWith('namespace ')).map(c => c.slice(10));
    const name = m[1].startsWith('_root_.') ? m[1].slice(7) : [...spaces, m[1]].join('.');
    out.push({ name, context: scopes.flat(), signature, proof });
  }
  return out;
}

// Why an open stub file is not in stub form; [] when it is.
export function stubErrors(src) {
  const errors = [], declared = commands(src).filter(c => !/^\s*import\b/u.test(c) && !CONTEXT.test(c));
  const proofs = theorems(src);
  // Line by line too: an indented declaration would hide in the command above it.
  const keywords = uncomment(src).split('\n').flatMap(l => DECLARATION.exec(l)?.[1] ?? []);
  if (declared.length !== 1 || proofs.length !== 1 || keywords.join() !== 'theorem')
    errors.push('an open stub file holds exactly one plain `theorem` and no other declaration');
  else if (!/^(?:by )?sorry$/u.test(proofs[0].proof))
    errors.push('the whole proof of an open stub is `sorry` or `by sorry`');
  else if (/\bsorry(?:Ax)?\b/u.test(proofs[0].signature) || findings(src).length !== 1)
    errors.push('`sorry` is allowed as the proof only, once');
  return errors;
}

// `base` and `head` map stub files to sources; `changed` maps the other changed Lean files.
export function layoutErrors(base, head, changed = new Map()) {
  const errors = [];
  for (const [file, src] of head) if (isOpen(src)) for (const e of stubErrors(src)) errors.push(`${file}: ${e}`);
  const declared = [...head, ...changed].flatMap(([file, src]) => theorems(src).map(t => ({ file, ...t })));
  for (const [file, src] of base) {
    if (!isOpen(src)) continue;
    const [old] = theorems(src);
    if (!old) continue;
    const now = declared.filter(t => t.name === old.name);
    for (const t of now) if (t.file !== file) errors.push(`${t.file}: declares ${old.name}, the stub of ${file}; prove it there`);
    const here = now.find(t => t.file === file);
    if (!here) {
      if (head.has(file)) errors.push(`${file}: the stub ${old.name} is gone; keep it, or delete the file if nothing uses it`);
    } else if (here.signature !== old.signature || here.context.join('\n') !== old.context.join('\n'))
      errors.push(`${file}: the signature of ${old.name} changed; dependents rely on it, so state the new form in a new stub`);
  }
  return errors;
}

// Modules reaching an open stub, the stubs included; `imports` maps modules to import lists.
export function reaching(imports, open) {
  const users = new Map(), out = new Set(open), stack = [...open];
  for (const [m, deps] of imports) for (const d of deps) users.set(d, [...(users.get(d) ?? []), m]);
  while (stack.length) for (const m of users.get(stack.pop()) ?? []) if (!out.has(m)) { out.add(m); stack.push(m); }
  return [...out].sort();
}

export const importsOf = src => commands(src).flatMap(c =>
  /^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)/u.exec(c)?.[1] ?? []);
const moduleOf = file => file.slice(0, -'.lean'.length).replaceAll('/', '.');
const git = (...args) => execFileSync('git', args, { encoding: 'utf8', maxBuffer: 1 << 28 });
const lines = s => s.split('\0').filter(Boolean);
const read = files => new Map(files.filter(f => existsSync(f)).map(f => [f, readFileSync(f, 'utf8')]));
const treeFiles = (...paths) => [...new Set(lines(git('ls-files', '-zco', '--exclude-standard', '--', ...paths)))]
  .filter(f => f.endsWith('.lean'));
// Asked one level up: git warns about a pathspec directory that does not exist.
const stubFiles = () => treeFiles('Solidity/Goals').filter(isStub);

function layout(ref) {
  const base = git('merge-base', ref, 'HEAD').trim();
  const old = new Map(lines(git('ls-tree', '-rz', '--name-only', base, '--', STUBS)).filter(isStub)
    .map(f => [f, git('show', `${base}:${f}`)]));
  const head = read(stubFiles());
  const changed = [...lines(git('diff', '-z', '--name-only', '--no-renames', base, '--', '*.lean')),
    ...lines(git('ls-files', '-zo', '--exclude-standard', '--', '*.lean'))].filter(f => !isStub(f));
  const errors = layoutErrors(old, head, old.size ? read(changed) : new Map());
  for (const e of errors) console.error(e);
  const open = [...head.values()].filter(isOpen).length;
  console.log(`statement-first layout: ${head.size} stub modules, ${open} open, ${errors.length} refused`);
  return errors.length ? 1 : 0;
}

function closure() {
  const open = [...read(stubFiles())].filter(([, src]) => isOpen(src)).map(([f]) => moduleOf(f));
  if (!open.length) { console.log('statement-first closure: no open stub'); return 0; }
  // The generated roots outside Solidity/ only import; Solidity/Scratch/ belongs to no library.
  const sources = read(treeFiles('Solidity').filter(f => !f.startsWith('Solidity/Scratch/')));
  const modules = reaching([...sources].map(([f, src]) => [moduleOf(f), importsOf(src)]), open);
  console.log(`statement-first closure: ${open.length} open stubs reach ${modules.length} modules`);
  const directory = mkdtempSync(join(tmpdir(), 'statement-first-'));
  try {
    const driver = join(directory, 'StubAudit.lean');
    writeFileSync(driver, modules.map(m => `import ${m}\n`).join('') + readFileSync(AUDIT, 'utf8') +
      `\n#stub_audit ${open.join(' ')}\n`);
    // `lake lean` builds the imports first and finds them in Lake's artifact cache.
    const run = spawnSync('lake', ['lean', driver, '--', '--tstack=131072'],
      { stdio: 'inherit', env: { ...process.env, LEAN_NUM_THREADS: '1' } });
    if (run.error) throw run.error;
    return run.status === 0 ? 0 : 1;
  } finally { rmSync(directory, { recursive: true, force: true }); }
}

if (process.argv[1] && fileURLToPath(import.meta.url) === realpathSync(process.argv[1])) {
  const [command, ref, ...rest] = process.argv.slice(2);
  try {
    process.chdir(git('rev-parse', '--show-toplevel').trim());
    if (command === 'layout' && !rest.length) process.exitCode = layout(ref ?? (process.env.GATE_BASE || 'origin/master'));
    else if (command === 'closure' && ref === undefined) process.exitCode = closure();
    else { console.error('usage: statement-first.mjs layout [BASE] | closure'); process.exitCode = 2; }
  } catch (error) { console.error(`statement-first: ${error.message}`); process.exitCode = 2; }
}
