// node --test scripts/verifier-package-imports.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import {
  classify, loadRepository, moduleOf, parseClassification, parseImports, registeredModules, under,
} from "./verifier-package-imports.mjs";

const compilerRoots = ["Solidity.Backend"];
const requiredSeeds = ["Solidity.Finish.Verifier", "Solidity.Calculus"];
const graph = (edges) => new Map(Object.entries(edges));
// A clean tree: the finish proof and the calculus over a shared base, a compiler on top.
const clean = () => graph({
  "Solidity.Syntax": [],
  "Solidity.Calculus.Rules": ["Solidity.Syntax", "Lean"],
  "Solidity.Finish.Verifier": ["Solidity.Calculus.Rules"],
  "Solidity.Backend.Emit": ["Solidity.Syntax"],
  "Solidity.Backend.EmitControls": ["Solidity.Backend.Emit"],
  "Solidity.Examples.Proof": ["Solidity.Calculus.Rules"],
  "Solidity.Examples.Bytecode": ["Solidity.Backend.Emit", "Solidity.Calculus.Rules"],
  "Solidity.Calculus.RulesControls": ["Solidity.Calculus.Rules"],
  "Solidity.Site": ["Solidity.Syntax"],
});
const run = (modules, extra = {}) => classify({ modules, compilerRoots, requiredSeeds, ...extra });

test("a clean tree is partitioned without findings", () => {
  const result = run(clean());
  assert.deepEqual(result.findings, []);
  assert.deepEqual(result.verifier, ["Solidity.Calculus.Rules", "Solidity.Calculus.RulesControls",
    "Solidity.Examples.Proof", "Solidity.Finish.Verifier", "Solidity.Syntax"]);
  // Not every module is a member: the compiler, its dependents and unrelated modules stay outside.
  assert.deepEqual(result.outside, ["Solidity.Backend.Emit", "Solidity.Backend.EmitControls",
    "Solidity.Examples.Bytecode", "Solidity.Site"]);
  assert.equal(result.verifier.length + result.outside.length, result.names.length);
});

test("an omitted member is a boundary edge with its import path", () => {
  const modules = clean();
  const members = run(modules).verifier.filter((name) => name !== "Solidity.Syntax");
  const { findings, boundary } = run(modules, { members });
  assert.deepEqual(boundary, [["Solidity.Calculus.Rules", "Solidity.Syntax"]]);
  assert.ok(findings.includes("boundary: Solidity.Calculus.Rules -> Solidity.Syntax"));
});

test("an omitted required seed is reported", () => {
  const modules = clean();
  const members = run(modules).verifier.filter((name) => name !== "Solidity.Finish.Verifier");
  assert.deepEqual(run(modules, { members }).findings, ["required: Solidity.Finish.Verifier is not a member"]);
  const examples = run(modules).verifier.filter((name) => name !== "Solidity.Examples.Proof");
  assert.deepEqual(run(modules, { members: examples }).findings,
    ["required: Solidity.Examples.Proof is not a member"]);
});

test("a verifier-to-compiler edge is a crossing with its import path", () => {
  const modules = clean();
  modules.get("Solidity.Calculus.Rules").push("Solidity.Backend.Emit");
  const { findings, crossings, verifier } = run(modules);
  assert.deepEqual(findings,
    ["crossing: Solidity.Calculus.Rules -> Solidity.Backend.Emit"]);
  assert.deepEqual(crossings, [{ module: "Solidity.Backend.Emit",
    path: ["Solidity.Calculus.Rules", "Solidity.Backend.Emit"] }]);
  // The crossing is kept as a member, not excluded: the boundary still closes.
  assert.ok(verifier.includes("Solidity.Backend.Emit"));
  // Dropping the compiler module from the library instead turns it into a boundary edge.
  const members = verifier.filter((name) => name !== "Solidity.Backend.Emit");
  assert.ok(run(modules, { members }).findings
    .includes("boundary: Solidity.Calculus.Rules -> Solidity.Backend.Emit"));
});

test("a transitive crossing reports the path from the seed", () => {
  const modules = clean();
  modules.set("Solidity.Goals.Statement", ["Solidity.Backend.Emit"]);
  modules.get("Solidity.Finish.Verifier").push("Solidity.Goals.Statement");
  assert.deepEqual(run(modules).findings,
    ["crossing: Solidity.Finish.Verifier -> Solidity.Goals.Statement -> Solidity.Backend.Emit"]);
});

test("required seeds cannot be dropped or classified away", () => {
  const modules = clean();
  modules.delete("Solidity.Finish.Verifier");
  assert.deepEqual(run(modules).findings, ["required: seed Solidity.Finish.Verifier matches no module"]);
  const result = classify({ modules: clean(), requiredSeeds, compilerRoots: ["Solidity.Backend", "Solidity.Calculus"] });
  assert.ok(result.findings.includes("crossing: required seed Solidity.Calculus.Rules is compiler-classified"));
});

test("inventory completeness against the registered roots", () => {
  const modules = clean();
  modules.get("Solidity.Site").push("Solidity.Missing");
  const registered = new Set([...modules.keys()].filter((name) => name !== "Solidity.Site"));
  registered.add("Solidity.Gone");
  assert.deepEqual(run(modules, { registered }).findings, [
    "inventory: Solidity.Site imports Solidity.Missing, which has no module file",
    "inventory: Solidity.Site is in no library root",
    "inventory: registered module Solidity.Gone has no module file",
  ]);
});

test("registered modules come from the listed roots and the closure roots", () => {
  const modules = graph({
    Solidity: ["Solidity.A"], SolidityExamples: ["Solidity.Examples.B"],
    SolidityCorpus: ["Solidity.Corpus.C"], "Solidity.Corpus.C": ["Solidity.Corpus.D", "Solidity.A"],
    "Solidity.A": [], "Solidity.Examples.B": [], "Solidity.Corpus.D": [], "Solidity.Loose": [],
  });
  assert.deepEqual([...registeredModules(modules)].sort(),
    ["Solidity.A", "Solidity.Corpus.C", "Solidity.Corpus.D", "Solidity.Examples.B"]);
});

test("import headers: comments, modifiers and prose", () => {
  assert.deepEqual(parseImports("-- import No\n/- import No /- nested -/ import No -/\nimport A.B\n" +
    "public meta import all C\nimport D -- import No\n\n/-! doc -/\nnamespace X\nimport Late\n"), ["A.B", "C", "D"]);
  assert.deepEqual(parseImports("module\nprelude\npublic import A\nimport B"), ["A", "B"]);
  assert.deepEqual(parseImports("def x := 1\n"), []);
});

test("module names and prefixes", () => {
  assert.equal(moduleOf("Solidity/Calculus/Rules.lean"), "Solidity.Calculus.Rules");
  assert.equal(moduleOf("SolkeyTestSuite.lean"), "SolkeyTestSuite");
  assert.equal(moduleOf("vendor/LeanTeX/LeanTeX/Basic.lean"), "LeanTeX.Basic");
  assert.equal(moduleOf("Solidity/Scratch/Try.lean"), null);
  assert.equal(moduleOf("tests/h62/Witness.lean"), null);
  assert.equal(moduleOf("Solidity/README.md"), null);
  assert.ok(under("Solidity.Finish.Verifier", "Solidity.Finish.Verifier"));
  assert.ok(!under("Solidity.Finish.VerifierAssembly", "Solidity.Finish.Verifier"));
});

test("the classification lists are read from the Lean module", () => {
  const text = 'def compilerRoots : List String :=\n  ["A.B", "C"]\n\ndef requiredSeeds : List String := ["D"]\n';
  assert.deepEqual(parseClassification(text), { compilerRoots: ["A.B", "C"], requiredSeeds: ["D"] });
  assert.throws(() => parseClassification("def compilerRoots : List String := []"), /requiredSeeds/);
});

test("this repository: the candidate library is closed and every crossing has a path", () => {
  const repository = loadRepository(fileURLToPath(new URL("..", import.meta.url)));
  const result = classify({ ...repository, registered: registeredModules(repository.modules) });
  assert.ok(repository.requiredSeeds.length > 0 && repository.compilerRoots.length > 0);
  assert.deepEqual(result.boundary, []);
  assert.deepEqual(result.findings.filter((finding) => !finding.startsWith("crossing: ")), []);
  assert.ok(result.verifier.length > 0 && result.outside.length > 0);
  for (const seed of repository.requiredSeeds) {
    assert.ok(result.verifier.some((name) => under(name, seed)), `no member under ${seed}`);
  }
  const compiler = new Set(result.compiler);
  for (const { module, path } of result.crossings) {
    assert.equal(path.at(-1), module);
    assert.ok(!compiler.has(path[0]), `crossing path starts inside the classification: ${path[0]}`);
    for (let i = 1; i < path.length; i++) assert.ok(repository.modules.get(path[i - 1]).includes(path[i]));
  }
  // Omitting any one imported member from the computed library is detected.
  const imported = result.verifier.find((name) =>
    result.verifier.some((other) => repository.modules.get(other).includes(name)));
  const omitted = classify({ ...repository, members: result.verifier.filter((name) => name !== imported) });
  assert.ok(omitted.boundary.some(([, child]) => child === imported));
});

test("CLI JSON exposes the ordered compiler inventory and preserves finding status", () => {
  const script = fileURLToPath(new URL("./verifier-package-imports.mjs", import.meta.url));
  const runCli = (...args) => spawnSync(process.execPath, [script, ...args],
    { encoding: "utf8", maxBuffer: 16 * 1024 * 1024 });
  const json = runCli("--json");
  const list = runCli("--list", "compiler");
  assert.ifError(json.error);
  assert.ifError(list.error);
  const result = JSON.parse(json.stdout);
  const modules = list.stdout.trim() ? list.stdout.trim().split("\n") : [];
  assert.deepEqual(result.compilerModules, modules);
  assert.deepEqual(result.compilerModules, [...result.compilerModules].sort());
  assert.equal(result.compilerModules.length, result.compiler);
  assert.equal(json.status, result.findings.length ? 1 : 0);
  assert.equal(list.status, json.status);
});

/** The three sets in the `#guard_msgs` dump of the goal's examples module. */
function parseLeanDump(text) {
  const start = text.indexOf("info: verifier ");
  const end = text.indexOf("-/", start);
  assert.ok(start >= 0 && end > start, "no inventory dump in the Lean examples module");
  const sets = { verifier: [], compiler: [], crossings: [] };
  const counts = {};
  let current = null;
  for (const raw of text.slice(start + "info: ".length, end).split("\n")) {
    const line = raw.trim();
    if (!line) continue;
    const header = /^(verifier|compiler|crossings) (\d+)$/.exec(line);
    if (header) { current = header[1]; counts[current] = Number(header[2]); continue; }
    if (current === "crossings") { sets.crossings.push(line); continue; }
    const colon = line.indexOf(": ");
    const parent = line.slice(0, colon);
    for (const leaf of line.slice(colon + 2).split(" ")) {
      sets[current].push(parent === "(top)" ? leaf : `${parent}.${leaf}`);
    }
  }
  for (const key of Object.keys(sets)) assert.equal(sets[key].length, counts[key], `${key} count header`);
  return sets;
}

/**
 * The differences between the Lean dump and the checker's sets: each module only on one side,
 * and each crossing edge only on one side with an import path from a seed (`pathOf(parent)`).
 */
function compareInventories(lean, script, pathOf) {
  const edgePath = (edge) => {
    const [parent, child] = edge.split(" -> ");
    return [...pathOf(parent), child].join(" -> ");
  };
  const problems = [];
  for (const key of ["verifier", "compiler", "crossings"]) {
    const a = new Set(lean[key]); const b = new Set(script[key]);
    assert.equal(a.size, lean[key].length, `duplicate ${key} entries in the Lean dump`);
    assert.equal(b.size, script[key].length, `duplicate ${key} entries in the checker output`);
    const show = (x) => (key === "crossings" ? edgePath(x) : x);
    for (const x of [...a].sort()) if (!b.has(x)) problems.push(`${key}: only in Lean: ${show(x)}`);
    for (const x of [...b].sort()) if (!a.has(x)) problems.push(`${key}: only in the checker: ${show(x)}`);
  }
  return problems;
}

test("the Lean dump, the checker's --json sets and the in-process classification agree", () => {
  const root = fileURLToPath(new URL("..", import.meta.url));
  const lean = parseLeanDump(readFileSync(`${root}Solidity/Examples/Goals/VerifierPackageIndependent.lean`, "utf8"));
  const json = spawnSync(process.execPath, [fileURLToPath(new URL("./verifier-package-imports.mjs", import.meta.url)),
    "--json"], { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  assert.ifError(json.error);
  const result = JSON.parse(json.stdout);
  const script = { verifier: result.verifier, compiler: result.compilerModules,
    crossings: result.crossingEdges.map(([from, to]) => `${from} -> ${to}`) };
  // The third inventory: the classification computed in-process from the same tree.
  const repository = loadRepository(root);
  const inProcess = classify({ ...repository, registered: registeredModules(repository.modules) });
  const { pathOf } = inProcess;
  const local = { verifier: inProcess.verifier, compiler: inProcess.compiler,
    crossings: inProcess.crossingEdges.map(([from, to]) => `${from} -> ${to}`) };
  assert.deepEqual(compareInventories(lean, script, pathOf), []);
  assert.deepEqual(compareInventories(lean, local, pathOf), []);
  assert.deepEqual(compareInventories(script, local, pathOf), []);
});

test("the comparison reports each differing module and a path for each differing crossing", () => {
  const result = run(graph({
    "Solidity.Calculus.Rules": ["Solidity.Backend.Emit"],
    "Solidity.Backend.Emit": [],
  }));
  assert.deepEqual(result.crossingEdges, [["Solidity.Calculus.Rules", "Solidity.Backend.Emit"]]);
  const script = { verifier: result.verifier, compiler: result.compiler,
    crossings: result.crossingEdges.map(([from, to]) => `${from} -> ${to}`) };
  assert.deepEqual(compareInventories(script, script, result.pathOf), []);
  const lean = { verifier: ["Solidity.Calculus.Rules", "Solidity.Other"], compiler: [],
    crossings: ["Solidity.Other -> Solidity.Backend.Emit"] };
  assert.deepEqual(compareInventories(lean, script, result.pathOf), [
    "verifier: only in Lean: Solidity.Other",
    "verifier: only in the checker: Solidity.Backend.Emit",
    "compiler: only in the checker: Solidity.Backend.Emit",
    "crossings: only in Lean: Solidity.Other -> Solidity.Backend.Emit",
    "crossings: only in the checker: Solidity.Calculus.Rules -> Solidity.Backend.Emit",
  ]);
  assert.throws(() => compareInventories({ ...lean, compiler: ["X", "X"] }, script, result.pathOf),
    /duplicate compiler/);
});

test("the dump parser reads groups, top-level names and edges", () => {
  const text = "/--\ninfo: verifier 3\n(top): Top\nA.B: C D\ncompiler 1\nE: F\ncrossings 1\nA.B.C -> E.F\n-/\n";
  assert.deepEqual(parseLeanDump(text),
    { verifier: ["Top", "A.B.C", "A.B.D"], compiler: ["E.F"], crossings: ["A.B.C -> E.F"] });
  assert.throws(() => parseLeanDump("info: verifier 2\nA: B\ncompiler 0\ncrossings 0\n-/"), /verifier count/);
});

test("the merge resolver stages every file register.sh generates", () => {
  const read = (name) => readFileSync(new URL(`coord-tools/${name}`, import.meta.url), "utf8");
  const register = read("register.sh");
  const generated = new Set([
    ...[...register.matchAll(/\(\s*"([\w/]+\.lean)",/g)].map((m) => m[1]),
    ...[...register.matchAll(/^\s*(?:INVENTORY|fingerprint) = "([\w/]+\.lean)"/gm)].map((m) => m[1]),
  ]);
  const roots = /^ROOTS = \[([^\]]*)\]/m.exec(read("fragments.py"));
  const staged = new Set([...roots[1].matchAll(/"([^"]+)"/g)].map((m) => m[1]));
  assert.ok(generated.size >= 14, [...generated].join(" "));
  assert.deepEqual([...staged].sort(), [...generated].sort());
});
