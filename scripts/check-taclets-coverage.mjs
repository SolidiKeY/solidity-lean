#!/usr/bin/env node
/**
 * check-taclets-coverage — which derived or refuted functions of solkey's old `TestSuite.sol`
 * have a counterpart in its `taclets/`, and with what status there.  No Lean is run and no
 * tracked file is written.
 *
 * Inputs: the `taclets` rows of `tests/solkey/expected.tsv` (TestSuite's and the taclets files'),
 * `tests/solc/TestSuite.ast.json`, and the fixtures `tests/migration/solkey-taclets/ast/`, which
 * `ensureFixture` generates when absent (`scripts/ci/taclets-fixtures.mjs`).
 *
 * A match has the same name and parameter types.  It is an *unchanged* match when it also has the
 * same `@custom:key` tags and the same code: parameter names, returns, modifiers and the body,
 * with source positions, node ids and compiler metadata removed (`codeOf`).  The class of a match:
 *
 *   same-status       unchanged, and the status is TestSuite's
 *   different-status  unchanged, but derived here and refuted there or the other way round
 *   pending           unchanged, pending in taclets
 *   not-stated        unsupported, excluded, internal or skipped in taclets, changed or not
 *   changed           the code or a tag differs: no counterpart of the old theorem, whatever
 *                     its status
 *   absent            no function of that name and parameter types
 *
 * A function with several matches is in the first of these classes that one of them has; every
 * match is listed with its own.  A rename is never guessed.  Two notes qualify a line: another
 * function of the same name with other parameter types, and declarations the code uses (helpers,
 * modifiers, state variables, types; transitively) that differ although the code is unchanged.
 *
 * Usage: node scripts/check-taclets-coverage.mjs [--strict]
 *   --strict  exit 1 when a function derived in TestSuite survives (has a match) but is not
 *             derived in taclets: an unchanged match has to be derived; a changed one counts
 *             only where there is no unchanged match.  Absent functions do not fail.
 */
import { readFileSync } from "node:fs";
import { join, dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "..");

export const CLASSES = {
  "same-status": "same body with the same status",
  "different-status": "same body with a different status",
  pending: "pending in taclets",
  "not-stated": "unsupported, internal or skipped in taclets",
  changed: "same name with a changed body or tag",
  absent: "absent upstream",
};
const ORDER = Object.keys(CLASSES);
const NOT_STATED = ["unsupported", "excluded", "internal", "skip"];

/** Fields that hold positions, ids, or metadata only one of the two fixture formats records. */
const DROPPED = new Set(["src", "line", "id", "referencedDeclaration", "typeIdentifier", "commonType",
  "tryCall", "functionSelector", "keyName", "implemented",
  "nativeSrc", "declaration"]);

const docText = (n) => (typeof n.documentation === "string" ? n.documentation : n.documentation?.text) ?? "";
/** The `@custom:key` clauses of a doc comment, each with its continuation lines. */
const keyClauses = (n) => docText(n).split(/^\s*(?=@)/m).filter((c) => /^@custom:key\b/.test(c))
  .map((c) => c.replace(/^@custom:key\s*/, "").replace(/\s+/g, " ").trim());

/** A contract of a fixture: its functions, and every declaration of the file by id. */
export function contractOf(fixture, name) {
  const found = fixture.ast.nodes.filter((n) => n.nodeType === "ContractDefinition" && n.name === name);
  if (found.length !== 1) throw new Error(`${name}: the fixture must declare exactly one contract ${name}`);
  const [node] = found;
  const byId = new Map();
  const index = (n) => {
    if (!n || typeof n !== "object") return;
    if (!Array.isArray(n) && n.id !== undefined && n.nodeType) byId.set(n.id, n);
    for (const v of Object.values(n)) index(v);
  };
  index(fixture.ast.nodes);
  const contract = { name, id: node.id, byId, spec: keyClauses(node) };
  const decls = node.nodes.filter((n) => n.nodeType === "FunctionDefinition" && n.kind === "function");
  const uses = new Map();
  for (const d of decls) uses.set(d.name, (uses.get(d.name) ?? 0) + 1);
  contract.functions = decls.map((n) => {
    // an overloaded name is the import's `name__solc<id>` (scripts/solkey-port.mjs)
    const lean = uses.get(n.name) > 1 ? `${n.name}__solc${n.id}` : n.name;
    const types = n.parameters.parameters.map((p) => clean(p.typeDescriptions.typeString, contract, "typeString"));
    return { name: n.name, lean, node: n, contract, signature: `${n.name}(${types.join(",")})`,
      internal: !["public", "external"].includes(n.visibility),
      tags: JSON.stringify([keyClauses(n), contract.spec]), code: codeOf(n, contract) };
  });
  return contract;
}

/** `v` without `DROPPED`, prose comments, and the name of its own contract. */
function clean(v, contract, key, owner) {
  if (typeof v === "string") {
    const own = contract.name;
    if (key === "typeString") return v.replace(new RegExp(`(?<![\\w$.])${own}(?=\\.)|(?<=\\bcontract )${own}\\b`, "g"), "<self>");
    if (key === "canonicalName") return v.startsWith(`${own}.`) ? `<self>${v.slice(own.length)}` : v;
    if (key === "name" && owner?.referencedDeclaration !== undefined) {
      if (v === own && owner.referencedDeclaration === contract.id) return "<self>";
      if (owner.nodeType === "IdentifierPath" && v.startsWith(`${own}.`)) return `<self>${v.slice(own.length)}`;
    }
    return v;
  }
  if (Array.isArray(v)) return v.map((x) => clean(x, contract));
  if (!v || typeof v !== "object") return v;
  const out = {};
  for (const k of Object.keys(v).sort()) {
    if (DROPPED.has(k)) continue;
    // the legacy format omits a string's; a literal that is not UTF-8 has no `value`, and keeps it
    if (k === "hexValue" && v.value !== undefined && v.value !== null) continue;
    if (k === "documentation") {
      const clauses = keyClauses(v);
      if (clauses.length) out[k] = clauses;
    } else out[k] = clean(v[k], contract, k, v);
  }
  return out;
}

/** What a function (or a modifier) runs, as comparable text. */
function codeOf(n, contract) {
  return JSON.stringify(clean({ parameters: n.parameters, returnParameters: n.returnParameters ?? null,
    payable: n.stateMutability === "payable", modifiers: n.modifiers ?? [], body: n.body ?? null }, contract));
}

/**
 * The declarations outside `fn` that its code uses, transitively: name to their texts
 * (one each: a state variable and a struct's member may share a name).
 * Not errors and events: the legacy format has no ids for them, and a use's type shows their parameters.
 */
function usedDeclarations(fn) {
  const { contract } = fn;
  const inside = new Set();
  const own = (n) => {
    if (!n || typeof n !== "object") return;
    if (!Array.isArray(n) && n.id !== undefined) inside.add(n.id);
    Object.values(n).forEach(own);
  };
  const used = new Map();
  const seen = new Set([contract.id]);
  const visit = (n) => {
    if (!n || typeof n !== "object") return;
    const d = Array.isArray(n) ? undefined : contract.byId.get(n.referencedDeclaration);
    if (d && !["ErrorDefinition", "EventDefinition"].includes(d.nodeType) && !inside.has(d.id) && !seen.has(d.id)) {
      seen.add(d.id);
      // a library called by name: the functions used are referenced on their own
      if (d.nodeType === "ContractDefinition" && d.contractKind === "library") return Object.values(n).forEach(visit);
      own(d);
      const code = ["FunctionDefinition", "ModifierDefinition"].includes(d.nodeType);
      const types = code ? `(${d.parameters.parameters.map((p) =>
        clean(p.typeDescriptions.typeString, contract, "typeString")).join(",")})` : "";
      const key = `${d.name}${types}`;
      used.set(key, [...used.get(key) ?? [], code ? codeOf(d, contract) : JSON.stringify(clean(d, contract))].sort());
      visit(d);
    }
    Object.values(n).forEach(visit);
  };
  own(fn.node);
  visit(fn.node);
  return used;
}

/** The names of used declarations that differ between two functions of the same code. */
function changedDeclarations(a, b) {
  const [x, y] = [usedDeclarations(a), usedDeclarations(b)];
  return [...new Set([...x.keys(), ...y.keys()])].filter((k) => JSON.stringify(x.get(k)) !== JSON.stringify(y.get(k))).sort();
}

/** `contract` to a map from Lean name to status, of the `taclets` rows of expected.tsv. */
export function statusesOf(tsv) {
  const out = new Map();
  for (const line of tsv.split("\n")) {
    const [suite, contract, name, status] = line.split("\t");
    if (suite !== "taclets") continue;
    if (!out.has(contract)) out.set(contract, new Map());
    out.get(contract).set(name, status);
  }
  return out;
}

function classify(status, match) {
  if (NOT_STATED.includes(match.status)) return "not-stated";
  if (match.changes.length) return "changed";
  if (match.status === "pending") return "pending";
  if (!["derived", "refuted"].includes(match.status)) throw new Error(`${match.file}: unknown status ${match.status}`);
  return match.status === status ? "same-status" : "different-status";
}

/**
 * One result per TestSuite function that is derived or refuted, in the order of the source.
 * `fixtures` maps `TestSuite` and each taclets file to its parsed fixture; `tsv` is expected.tsv.
 */
export function coverage(fixtures, tsv) {
  const { TestSuite: suiteFixture, ...files } = fixtures;
  const statuses = statusesOf(tsv);
  const statusOf = (fn) => {
    if (fn.internal) return "internal";
    const status = statuses.get(fn.contract.name)?.get(fn.lean);
    if (!status) throw new Error(`${fn.contract.name}.${fn.lean} has no row in expected.tsv`);
    return status;
  };
  const suite = contractOf(suiteFixture, "TestSuite");
  const upstream = Object.entries(files).flatMap(([file, fixture]) => contractOf(fixture, file).functions);
  // a row without a function would otherwise be left out of the report unseen
  for (const [contract, fns] of [["TestSuite", suite.functions],
    ...Object.keys(files).map((f) => [f, upstream.filter((u) => u.contract.name === f)])]) {
    const names = new Set(fns.filter((f) => !f.internal).map((f) => f.lean));
    for (const name of statuses.get(contract)?.keys() ?? [])
      if (!names.has(name)) throw new Error(`${contract}.${name} is in expected.tsv but not in the fixture`);
  }
  return suite.functions.flatMap((fn) => {
    const status = statusOf(fn);
    if (!["derived", "refuted"].includes(status)) return [];
    const named = upstream.filter((u) => u.name === fn.name);
    const matches = named.filter((u) => u.signature === fn.signature).map((u) => {
      const changes = [];
      if (u.tags !== fn.tags) changes.push("tag");
      if (u.code !== fn.code) changes.push("body");
      const match = { file: u.contract.name, lean: u.lean, status: statusOf(u), changes,
        uses: changes.length ? [] : changedDeclarations(fn, u) };
      return { ...match, class: classify(status, match) };
    });
    const best = ORDER.find((c) => matches.some((m) => m.class === c)) ?? "absent";
    const unchanged = matches.filter((m) => !m.changes.length);
    const candidates = unchanged.length ? unchanged : matches;
    return [{ name: fn.lean, signature: fn.signature, status, class: best, matches,
      overloads: named.filter((u) => u.signature !== fn.signature).map((u) => `${u.contract.name}.${u.signature}`),
      lost: status === "derived" && matches.length > 0 && !candidates.some((m) => m.status === "derived") }];
  });
}

export function render(results) {
  const out = [];
  for (const c of ORDER) {
    const mine = results.filter((r) => r.class === c);
    if (!mine.length) continue;
    out.push(`## ${CLASSES[c]}`);
    for (const r of mine) {
      const matches = r.matches.map((m) => `${m.file}.${m.lean} ${m.status}` +
        (m.changes.length ? ` [changed ${m.changes.join(" and ")}]` : "") +
        (m.uses.length ? ` [uses changed ${m.uses.join(", ")}]` : ""));
      const others = r.overloads.length ? [`other parameter types: ${r.overloads.join(", ")}`] : [];
      out.push(`${r.signature}: TestSuite ${r.status}; ${[...matches, ...others].join("; ") || "no match"}`);
    }
    out.push("");
  }
  out.push("## count per class");
  for (const c of ORDER) {
    const mine = results.filter((r) => r.class === c);
    const derived = mine.filter((r) => r.status === "derived").length;
    out.push(`${CLASSES[c]}: ${mine.length} (${derived} derived, ${mine.length - derived} refuted in TestSuite)`);
  }
  out.push(`total: ${results.length}`);
  out.push(`derived in TestSuite, surviving, not derived in taclets: ${results.filter((r) => r.lost).length}`);
  return out.join("\n");
}

export const exitCode = (results, strict) => (strict && results.some((r) => r.lost) ? 1 : 0);

async function main(args) {
  const unknown = args.filter((a) => a !== "--strict");
  if (unknown.length) throw new Error(`unknown argument ${unknown[0]} (usage: [--strict])`);
  const { ensureFixture } = await import("./ci/taclets-fixtures.mjs");
  const { verifySnapshot } = await import("./solkey-migration.mjs");
  const read = (path) => readFileSync(join(ROOT, path), "utf8");
  const fixtures = { TestSuite: JSON.parse(read("tests/solc/TestSuite.ast.json")) };
  const files = verifySnapshot(join(ROOT, "tests/migration/solkey-taclets/solkey")).files
    .map((f) => f.path.match(/taclets\/(\w+)\.sol$/)?.[1]).filter(Boolean);
  for (const file of files) {
    ensureFixture(file);
    fixtures[file] = JSON.parse(read(`tests/migration/solkey-taclets/ast/${file}.ast.json`));
  }
  const results = coverage(fixtures, read("tests/solkey/expected.tsv"));
  console.log(render(results));
  return exitCode(results, args.includes("--strict"));
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main(process.argv.slice(2)).then((code) => { process.exitCode = code; }, (e) => {
    console.error(`check-taclets-coverage: ${e.message}`);
    process.exitCode = 2;
  });
}
