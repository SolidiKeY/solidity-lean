#!/usr/bin/env node
/**
 * The automation gate: every derived TestSuite obligation closes by the
 * automatic prover, and none is pending.  No Lean is run.
 *
 * A proof is automatic when it is a `sol_auto_theorem` (`Calculus/Closers.lean`),
 * or its body is `sol_prove` (a step budget
 * `(steps := n)` allowed), followed only by the replay `sol_prove?`
 * suggests for the leaves the walk leaves: per leaf, `sol_leaf` and one of
 * `Derive.leafTacs`' closers (`Calculus/Derive.lean`), under `case leafN =>`
 * bare for a single leaf, or under `all_goals` for every leaf alike.  Anything else in the body (a rewrite, an
 * `intro`, an `omega`), and any `set_option` on the theorem, is manual.
 * The single `finish_memory_replay` body is the same 1024-step walk,
 * decomposed into kernel-checked equations (Calculus/MemoryLoopReplay.lean);
 * no extra closer or changed bound is accepted. Its stage modules are timed
 * cumulatively by the original 300-second workload gate. A timed build
 * requires --replay-group-results from the fresh 24-module runner; cached
 * partial stage logs cannot establish the original effective timing bound.
 * A refutation (`N.f.refuted : ¬ (⊢ N.f.problem)`) is automatic when it
 * is in `Refuted.lean` and is `sol_refute` alone, which proves it from
 * `¬ ⊨ᶠ N.f.problem` (a certified counterexample).  The counts read here
 * must be the pin's.
 * Pending obligations are read off the `#solkey_obligations` pin in
 * `Solidity/TestSuite/Report.lean`.
 *
 * Usage: node scripts/check-automatic.mjs [--strict] [--build-log <file>] [--budget-s <n>] [--replay-group-results <file>]
 *        node scripts/check-automatic.mjs --taclets [--strict]
 *   --strict     exit 1 on a manual proof or a pending obligation (the
 *                gate); without it only manual proofs fail.  A step budget
 *                is the stage `sol_prove` found by itself (`Seq.prove`'s
 *                stages), written so the replay does not search again:
 *                automatic.
 *   --build-log  the output of `lake build SolkeyTestSuite`: every TestSuite
 *                module it built must have taken at most `--budget-s`
 *                seconds (default 300; the slowest takes about 100 s on a
 *                laptop).  A module the cache replayed is not timed.
 *   --taclets    classify the proofs of `Solidity/Taclets` instead, one line
 *                per `Solidity/Taclets/<File>/Report.lean` (`taclets` below),
 *                by the same rules and exit codes.  Nothing is timed, so the
 *                timing options are refused.
 */
import { existsSync, readdirSync, readFileSync } from "node:fs";
import {readTiming} from "./check-memory-loop-timing.mjs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const DIR = join(ROOT, "Solidity/TestSuite");
const TACLETS = join(ROOT, "Solidity/Taclets");
const strict = process.argv.includes("--strict");
const optionOf = (name, dflt) => {
  const i = process.argv.indexOf(name);
  return i < 0 ? dflt : process.argv[i + 1];
};
const buildLog = optionOf("--build-log", null);
const budget = Number(optionOf("--budget-s", "300"));
const replayResults = optionOf("--replay-group-results", null);

/** Lake's duration, `476ms`, `8.8s`, `2m 3s` or `1.5m`, in seconds. */
export function seconds(d) {
  let total = 0;
  for (const [, n, u] of d.matchAll(/([\d.]+)\s*(ms|s|m|h)/g))
    total += Number(n) * { ms: 0.001, s: 1, m: 60, h: 3600 }[u];
  return total;
}

/** The TestSuite modules a build log shows built, with their seconds. */
export function timings(log) {
  return [...log.matchAll(/Built (Solidity\.TestSuite\.\S+) \(([^)]*)\)/g)]
    .map(([, m, d]) => [m, seconds(d)]);
}

const closers = new Set(["sol_decide", "sol_close", "sol_spec_close"]);
const proveLine = /^sol_prove(?: \(steps := (\d+)\))?$/;

/** Classify one proof body (its lines, trimmed, comments dropped). */
export function classify(lines) {
  const [head, ...rest] = lines;
  if (head === "sol_auto" && rest.length === 0) return { kind: "auto", steps: null };
  if (head === "finish_memory_replay" && rest.length === 0)
    return { kind: "budget", steps: 1024 };
  const m = head?.match(proveLine);
  if (!m) return { kind: "manual", why: `starts with \`${head ?? ""}\`` };
  const leaf = (ls) => ls.length === 2 && ["sol_leaf", "sol_leaf_keep"].includes(ls[0]) &&
    closers.has(ls[1]);
  const every = (ls) => ls.length === 2 && ls[0] === "all_goals sol_leaf" &&
    ls[1].startsWith("all_goals ") && closers.has(ls[1].slice(10));
  if (every(rest)) {
    // the same replay for every leaf at once
  } else if (rest.length > 0 && !rest[0].startsWith("case ")) {
    if (!leaf(rest)) return { kind: "manual", why: `leaf by \`${rest.join("; ")}\`` };
  } else {
    for (let i = 0; i < rest.length; i += 3) {
      if (!/^case leaf\d+ =>$/.test(rest[i]) || !leaf(rest.slice(i + 1, i + 3)))
        return { kind: "manual", why: `leaf by \`${rest.slice(i, i + 3).join("; ")}\`` };
    }
  }
  return { kind: m[1] ? "budget" : "auto", steps: m[1] ? Number(m[1]) : null };
}

/**
 * Classify one theorem of `proofs`: `classify` on its body, except that a
 * `set_option` makes it manual, and a refutation is automatic only when it
 * is `sol_refute` alone, in `Refuted.lean` (`inRefuted`).
 */
export function judge(p, inRefuted) {
  if (p.kind === "refuted")
    return !inRefuted || p.opts || p.body.join("; ") !== "sol_refute"
      ? { kind: "manual", why: `refuted by \`${p.body.join("; ")}\`` } : { kind: "auto", steps: null };
  return p.opts ? { kind: "manual", why: `\`${p.opts}\`` } : classify(p.body);
}

/**
 * The module's commands: each starts at a column-0 line outside a comment
 * and runs to the next one, so a statement or a body is never cut short or
 * run on into the next declaration.
 */
export function commands(src) {
  const out = [];
  let depth = 0;
  for (const line of src.split("\n")) {
    const start = depth === 0 && /^\S/.test(line) && !line.startsWith("--");
    if (start) out.push([line]);
    else if (out.length > 0) out[out.length - 1].push(line);
    for (let k = 0; k < line.length; k++) {
      if (line.startsWith("/-", k)) { depth++; k++; }
      else if (depth > 0 && line.startsWith("-/", k)) { depth--; k++; }
      else if (depth === 0 && line.startsWith("--", k)) break;
    }
  }
  return out;
}

/**
 * Every `theorem … := by` and `sol_auto_theorem` of a module: its name (the
 * last component), its full name (in the namespaces open there), its
 * body's lines (trimmed, line comments dropped; a block comment in a body
 * makes it manual), and the `set_option … in` that precedes it, if any.
 */
export function proofs(src) {
  const out = [];
  let opts = null;
  // the open scopes, one per name component; a section's names nothing
  const scopes = [];
  const full = (n) => n.startsWith("_root_.") ? n.slice(7) : [...scopes.filter(Boolean), n].join(".");
  for (const cmd of commands(src)) {
    const head = cmd[0];
    const scope = head.match(/^(?:(?:@\[[^\]]*\]|noncomputable|public|meta) )*(namespace|section|mutual|end)(?: +([^\s-]\S*))?(?=\s|$)/);
    if (scope) {
      const parts = scope[2]?.split(".") ?? [""];
      if (scope[1] === "end") scopes.splice(Math.max(0, scopes.length - parts.length));
      else scopes.push(...parts.map((c) => (scope[1] === "namespace" ? c : "")));
    }
    if (head.startsWith("/-")) continue;
    if (head.startsWith("set_option ")) { opts = head; continue; }
    const name = (n) => n.replace(/\.(proved|refuted)$/, "").split(".").pop();
    const kind = (n) => (n.endsWith(".refuted") ? "refuted" : "proved");
    const a = head.match(/^sol_auto_theorem (\S+)/);
    const t = head.match(/^theorem (\S+)/);
    if (a) {
      const rest = cmd.slice(1).map((l) => l.replace(/--.*$/, "").trim()).filter(Boolean);
      const body = rest.length === 0 && !/:=/.test(head) ? ["sol_auto"] : ["sol_auto_theorem with a proof"];
      out.push({ name: name(a[1]), full: full(a[1]), kind: kind(a[1]), body, opts });
    } else if (t) {
      const text = cmd.join("\n");
      const k = text.indexOf(":= by");
      const after = k < 0 ? "" : text.slice(k + 5);
      const body = k < 0 ? ["(no tactic proof)"] : after.includes("/-") ? ["(a comment in the proof)"]
        : after.split("\n").map((l) => l.replace(/--.*$/, "").trim()).filter(Boolean);
      out.push({ name: name(t[1]), full: full(t[1]), kind: kind(t[1]), body, opts });
    }
    opts = null;
  }
  return out;
}

/**
 * The `#solkey_obligations Solkey.Taclets.<file>` pin of a `Report.lean`: its
 * counts, its pending names, and the kind of each other name (`refuted`,
 * `internal`, …).  It is the doc comment two commands before, `#guard_msgs in`
 * between them; `null` when there is none.
 */
export function pinOf(report, file) {
  const cmds = commands(report);
  const i = cmds.findIndex((c) => c[0].trim() === `#solkey_obligations Solkey.Taclets.${file}`);
  if (i < 2 || !cmds[i - 1][0].startsWith("#guard_msgs")) return null;
  const text = cmds[i - 2].join("\n");
  const m = text.match(/^info: \d+ functions: (\d+) derived, (\d+) pending, (\d+) other\n([\s\S]*?)^pending:\n([\s\S]*?)^-\/$/m);
  if (!m) return null;
  const other = new Map(m[4].split("\n").filter(Boolean).map((l) => l.split(" ").reverse()));
  return { derived: Number(m[1]), pendingCount: Number(m[2]), otherCount: Number(m[3]),
    other, pending: m[5].split(/\s+/).filter(Boolean) };
}

/**
 * The `.proved` and `.refuted` declarations `proofs` does not read, by name: one
 * after an attribute, a modifier or a comment on its line, or with no space
 * after its name.
 */
export function unread(src) {
  const out = [];
  for (const cmd of commands(src)) {
    const text = cmd.join("\n").replace(/\/-[\s\S]*?-\//g, " ").replace(/--.*$/gm, "");
    const m = text.match(/\b(?:theorem|lemma|def|abbrev|instance)\s+(?:_root_\.)?([^\s:({\[]+\.(?:proved|refuted))(?![\w'!?])/);
    if (m && !proofs(cmd.join("\n")).some((p) => p.full === m[1])) out.push(m[1]);
  }
  return out;
}

/**
 * Classify the proofs of `Solidity/Taclets` file by file.  `modules` is every
 * module there, `{ path, src }` with `path` relative to that directory; a file
 * is a `<File>/Report.lean`.  A theorem belongs to the file its full name says,
 * `Solkey.Taclets.<File>.<f>.proved` or `.refuted`, wherever it is proved.
 *
 * What the pin derives is counted automatic, with a step budget or manual, and
 * must be as many as the pin says; what the pin refutes is counted refuted, by
 * name.  What the pin has pending is counted pending alone, even when it is
 * proved (in `Remaining/`, which no pin imports); the proof is then named, and
 * a manual one is a manual proof all the same.  A proof of a function the pin
 * lists as other (`specified`) is in none of its counts, and is named too.
 *
 * Returns the lines to print, and whether anything is manual or miscounted
 * (`bad`) or pending (`open`).
 */
export function taclets(modules) {
  const lines = [];
  let bad = false, open = false;
  const files = new Map(modules.filter((m) => /^[^/]+\/Report\.lean$/.test(m.path))
    .map((m) => [m.path.split("/")[0], { report: m.src, proofs: new Map() }]));
  const fault = (l) => { bad = true; return l; };
  const stray = [];
  const clip = (w) => (w.length > 100 ? `${w.slice(0, 98)}…\`` : w);
  for (const m of modules) for (const n of unread(m.src))
    stray.push(fault(`not read: ${m.path} ${n}: write it \`theorem ${n} : …\` at the line's start`));
  // a file's own modules first, so a second proof elsewhere is the one set aside
  const own = (m, file) => m.path.startsWith(`${file}/`);
  const all = modules.flatMap((m) => proofs(m.src).map((p) => ({ ...p, module: m.path,
    id: p.full.match(/^Solkey\.Taclets\.([^.]+)\.(.+)\.(?:proved|refuted)$/), m }))).filter((p) => p.id);
  all.sort((p, q) => own(q.m, q.id[1]) - own(p.m, p.id[1]));
  for (const p of all) {
    const at = files.get(p.id[1])?.proofs;
    if (!at) stray.push(fault(`no Report.lean: ${p.module} ${p.full}`));
    else {
      const c = judge(p, p.module === `${p.id[1]}/Refuted.lean`);
      if (!at.has(p.full)) at.set(p.full, { ...p, f: p.id[2], ...c, theorem: p.kind });
      else stray.push(fault(`proved twice: ${p.full} in ${at.get(p.full).module} and ${p.module}` +
        (c.kind === "manual" ? `, there manual: ${clip(c.why)}` : "")));
    }
  }
  const zero = { auto: 0, budget: 0, manual: 0, refuted: 0, refutedManual: 0, pending: 0, settled: 0, settledManual: 0 };
  const total = { ...zero };
  const show = (n) => `${n.auto} automatic, ${n.budget} with a step budget, ${n.manual} manual; ` +
    `${n.refuted} refuted${n.refutedManual ? ` (${n.refutedManual} manual)` : ""}; ` +
    `${n.pending} pending${n.settled ? ` in the pin (${n.settled} settled outside it, ${n.settledManual} manual)` : ""}`;
  for (const [file, { report, proofs: ps }] of [...files].sort(([a], [b]) => (a < b ? -1 : 1))) {
    const pin = pinOf(report, file);
    const pending = new Map((pin?.pending ?? []).map((f) => [f, null]));
    const n = { ...zero, pending: pending.size };
    const found = [];
    const refuted = new Set();
    for (const p of ps.values()) {
      const manual = p.kind === "manual";
      let note = "";
      if (pending.has(p.f)) {
        if (!pending.get(p.f)) {
          n.settled++;
          if (manual) n.settledManual++;
        }
        pending.set(p.f, p);
        note = "pending in the pin";
      } else if (p.theorem === "refuted") {
        refuted.add(p.f);
        n.refuted++;
        if (manual) n.refutedManual++;
      } else if (pin?.other.has(p.f)) {
        note = `${pin.other.get(p.f)} in the pin, not counted`;
      } else n[p.kind]++;
      if (manual) bad = true;
      if (manual || note)
        found.push(`${manual ? "manual" : `${p.theorem}, automatic`}: ${p.module} ${p.full}` +
          `${manual ? `: ${clip(p.why)}` : ""}${note ? ` (${note})` : ""}`);
    }
    for (const [f, p] of pending) if (!p) found.push(`pending: Solkey.Taclets.${file}.${f}`);
    if (pending.size > 0) open = true;
    const derived = n.auto + n.budget + n.manual;
    if (!pin) found.push(fault(`counts: no #solkey_obligations Solkey.Taclets.${file} pin read in ${file}/Report.lean`));
    else {
      const pinned = [...pin.other].filter(([, k]) => k === "refuted").map(([f]) => f);
      if (derived !== pin.derived || pin.pendingCount !== pending.size || pin.otherCount !== pin.other.size)
        found.push(fault(`counts: ${derived} proved here, the pin has ${pin.derived} derived, ` +
          `${pin.pendingCount} pending (${pending.size} listed), ${pin.otherCount} other (${pin.other.size} listed)`));
      for (const f of pinned) if (!refuted.has(f)) found.push(fault(`counts: ${f} is refuted in the pin, not here`));
      for (const f of refuted) if (!pinned.includes(f)) found.push(fault(`counts: ${f} is refuted here, not in the pin`));
    }
    for (const k of Object.keys(total)) total[k] += n[k];
    lines.push(`check-automatic: ${file}: ${show(n)}`, ...found.map((l) => `  ${l}`));
  }
  if (files.size === 0) stray.push(fault("no <File>/Report.lean to read"));
  lines.push(`check-automatic: ${files.size} taclets files: ${show(total)}`, ...stray.map((l) => `  ${l}`));
  return { lines, bad, open };
}

function mainTaclets() {
  const timed = ["--build-log", "--budget-s", "--replay-group-results"].filter((o) => process.argv.includes(o));
  if (timed.length > 0) {
    console.error(`check-automatic: --taclets times nothing, so it takes no ${timed.join(", ")}`);
    process.exit(2);
  }
  const paths = existsSync(TACLETS) ? readdirSync(TACLETS, { recursive: true }) : [];
  const { lines, bad, open } = taclets(paths.map((p) => p.replaceAll("\\", "/"))
    .filter((p) => p.endsWith(".lean")).sort()
    .map((path) => ({ path, src: readFileSync(join(TACLETS, path), "utf8") })));
  for (const l of lines) console.log(l);
  process.exitCode = bad || (strict && open) ? 1 : 0;
}

function main() {
  const counts = { auto: 0, budget: 0, manual: 0 };
  const findings = [];
  let refuted = 0;
  const modules = readdirSync(DIR).filter((f) => /^(Derived\d+|Derived17MemoryLoop|Refuted)\.lean$/.test(f)).sort();
  for (const f of modules) {
    for (const p of proofs(readFileSync(join(DIR, f), "utf8"))) {
      const c = judge(p, f === "Refuted.lean");
      if (p.kind === "refuted") refuted++;
      if (p.kind !== "refuted" || c.kind === "manual") counts[c.kind]++;
      if (c.kind === "manual") findings.push(`manual: ${f} ${p.name}: ${c.why}`);
    }
  }
  const report = readFileSync(join(DIR, "Report.lean"), "utf8");
  const pin = report.match(/(\d+) derived, (\d+) pending/);
  const pendingBlock = report.match(/^pending:\n([\s\S]*?)\n-\/$/m);
  const pending = pendingBlock ? pendingBlock[1].split(/\s+/).filter(Boolean) : [];
  const pinRefuted = (report.match(/^refuted \S+$/gm) ?? []).length;
  // the counts read here are the pin's, so no theorem is missed or counted twice
  if (!pin || counts.auto + counts.budget + counts.manual !== Number(pin[1]) ||
      Number(pin[2]) !== pending.length || refuted !== pinRefuted) {
    findings.push(`counts: ${counts.auto + counts.budget + counts.manual} proved and ${refuted} ` +
      `refuted read here, the pin has ${pin?.[1] ?? "?"} derived, ${pinRefuted} refuted, ` +
      `${pin?.[2] ?? "?"} pending (${pending.length} listed)`);
    counts.manual++;
  }
  let over = 0;
  if (!buildLog && !replayResults) console.log("check-automatic: classification only; cumulative timing NOT checked");
  if (buildLog || replayResults) {
    const errors = replayResults ? readTiming(replayResults) : ["missing complete fresh replay workload evidence (--replay-group-results)"];
    for (const e of errors) findings.push(`replay-group: ${e}`);
    over += errors.length;
  }
  if (buildLog) {
    const ts = timings(readFileSync(buildLog, "utf8"));
    for (const [m, t] of ts) {
      if (t > budget) {
        findings.push(`time: ${m} took ${t.toFixed(0)} s, past its ${budget} s budget`);
        over++;
      }
    }
    console.log(`check-automatic: ${ts.length} TestSuite modules timed, budget ${budget} s each`);
  }
  if (strict) for (const p of pending) findings.push(`pending: ${p}`);
  console.log(`check-automatic: ${counts.auto} automatic, ${counts.budget} with a step budget, ` +
    `${counts.manual} manual; ${refuted} refuted; ${pin ? pin[2] : "?"} pending`);
  for (const f of findings) console.log(`  ${f}`);
  const fail = counts.manual > 0 || over > 0 || (strict && findings.length > 0);
  process.exit(fail ? 1 : 0);
}

if (import.meta.url === `file://${process.argv[1]}`) (process.argv.includes("--taclets") ? mainTaclets : main)();
