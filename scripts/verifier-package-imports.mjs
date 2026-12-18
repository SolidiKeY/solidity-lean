#!/usr/bin/env node
// The verifier import boundary (plan step pk1-verifier-import-boundary): a
// candidate verifier library is import-closed when no member imports a
// repository module outside it. This checker reads the actual import headers
// and the committed registration data (the generated library roots) and
// reports, for the classification in
// `Solidity/Controls/VerifierPackageImports.lean`:
//
//   inventory   every module file is registered in a library root, every
//               registered module and every repository import has a file
//   required    every required seed group is present and inside the library
//   boundary    no member imports a repository module outside the library
//   disjoint    no member is compiler-classified; each edge on which the library
//               enters the compiler classification is printed with one import
//               path from a seed (`--list crossings`: every such member)
//
// The library is the import closure of the required seeds, plus the examples
// and `*Controls` modules that reach no compiler-classified module. Nothing
// is excluded: a crossing is reported, never dropped.
//
// Usage: node scripts/verifier-package-imports.mjs [--json] [--list verifier|compiler|crossings]
//                                                  [--members FILE]
//   --members FILE  check FILE's module names (one per line) as the library
//                   instead of the computed closure: an omitted member shows
//                   up as a boundary edge or a missing required seed
// Exit 0 = every check passes, 1 = at least one finding, 2 = usage error.
import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";

export const CLASSIFICATION = "Solidity/Controls/VerifierPackageImports.lean";
// Generated roots whose imports are the registered modules, and the roots of
// the two hand-rooted libraries, registered through their import closure.
export const LISTED_ROOTS = ["Solidity", "SolidityControls", "SolidityExamples", "SoliditySlowExamples"];
export const CLOSURE_ROOTS = ["SolidityCorpus", "SolkeyTestSuite"];

export const under = (name, prefix) => name === prefix || name.startsWith(prefix + ".");
export const isControls = (name) => name.slice(name.lastIndexOf(".") + 1).endsWith("Controls");
export const isExample = (name) => under(name, "Solidity.Examples");

/** The module a repository path names, or null when it is not an inventory module. */
export function moduleOf(path) {
  if (!path.endsWith(".lean")) return null;
  const stem = path.slice(0, -5);
  if (stem.startsWith("vendor/LeanTeX/")) return stem.slice("vendor/LeanTeX/".length).replaceAll("/", ".");
  if (stem.startsWith("Solidity/Scratch/")) return null;
  if (!stem.includes("/") || stem.startsWith("Solidity/") || stem.startsWith("Tools/")) return stem.replaceAll("/", ".");
  return null;
}

/** The imports of a Lean header: comments skipped, reading stops at the first other command. */
export function parseImports(text) {
  const imports = [];
  let pos = 0;
  const skip = () => {
    for (;;) {
      while (pos < text.length && /\s/.test(text[pos])) pos++;
      if (text.startsWith("--", pos)) {
        const end = text.indexOf("\n", pos);
        pos = end < 0 ? text.length : end;
      } else if (text.startsWith("/-", pos)) {
        let depth = 1;
        pos += 2;
        while (pos < text.length && depth > 0) {
          if (text.startsWith("/-", pos)) { depth++; pos += 2; }
          else if (text.startsWith("-/", pos)) { depth--; pos += 2; }
          else pos++;
        }
      } else return;
    }
  };
  const word = () => {
    skip();
    const match = /^[^\s]+/.exec(text.slice(pos, pos + 512));
    return match ? match[0] : "";
  };
  for (;;) {
    let token = word();
    if (token === "module" || token === "prelude") { pos += token.length; continue; }
    const start = pos;
    while (token === "public" || token === "meta" || token === "private") { pos += token.length; token = word(); }
    if (token !== "import") { pos = start; break; }
    pos += token.length;
    token = word();
    if (token === "all") { pos += token.length; token = word(); }
    pos += token.length;
    imports.push(token);
  }
  return imports;
}

/** `def NAME : List String := [ ... ]` of the classification module. */
export function parseStringList(text, name) {
  const match = new RegExp(`def ${name} : List String :=\\s*\\[([^\\]]*)\\]`).exec(text);
  if (!match) throw new Error(`classification list not found: ${name}`);
  return [...match[1].matchAll(/"([^"]*)"/g)].map((m) => m[1]);
}

export function parseClassification(text) {
  return {
    compilerRoots: parseStringList(text, "compilerRoots"),
    requiredSeeds: parseStringList(text, "requiredSeeds"),
  };
}

/** The repository under `root`: module → imports, read from tracked and unignored files. */
export function loadRepository(root = ".") {
  const files = execFileSync("git", ["-C", root, "ls-files", "-co", "--exclude-standard"],
    { encoding: "utf8", maxBuffer: 1 << 28 }).split("\n");
  const modules = new Map();
  for (const path of files) {
    const name = moduleOf(path);
    if (name === null) continue;
    let text;
    try { text = readFileSync(`${root}/${path}`, "utf8"); } catch { continue; }
    modules.set(name, parseImports(text));
  }
  const classification = parseClassification(readFileSync(`${root}/${CLASSIFICATION}`, "utf8"));
  return { modules, ...classification };
}

function closure(modules, seeds, edges = (m) => modules.get(m) ?? []) {
  const parent = new Map();
  const queue = [];
  for (const seed of seeds) if (modules.has(seed) && !parent.has(seed)) { parent.set(seed, null); queue.push(seed); }
  for (let i = 0; i < queue.length; i++) {
    for (const next of edges(queue[i])) {
      if (modules.has(next) && !parent.has(next)) { parent.set(next, queue[i]); queue.push(next); }
    }
  }
  return parent;
}

const pathTo = (parent, name) => {
  const path = [];
  for (let at = name; at !== null && at !== undefined; at = parent.get(at)) path.unshift(at);
  return path;
};

/**
 * Classifies `modules` (name → imports) and checks the boundary.
 * `members`, when given, replaces the computed library (the omission checks).
 * Returns the classes and `findings`, one string per failed check.
 */
export function classify({ modules, compilerRoots, requiredSeeds, members = null, registered = null }) {
  const names = [...modules.keys()].sort();
  const repositoryPrefixes = new Set(names.map((n) => n.split(".")[0]));
  const findings = [];

  // Inventory: every repository import resolves, every module is registered.
  for (const name of names) {
    for (const imported of modules.get(name)) {
      if (repositoryPrefixes.has(imported.split(".")[0]) && !modules.has(imported)) {
        findings.push(`inventory: ${name} imports ${imported}, which has no module file`);
      }
    }
  }
  if (registered !== null) {
    for (const name of names) {
      if (under(name, "Solidity") && name !== "Solidity" && !registered.has(name)) {
        findings.push(`inventory: ${name} is in no library root`);
      }
    }
    for (const name of [...registered].sort()) {
      if (!modules.has(name)) findings.push(`inventory: registered module ${name} has no module file`);
    }
  }

  // The compiler classification and everything that imports it.
  const compiler = names.filter((n) => compilerRoots.some((root) => under(n, root)));
  const importers = new Map(names.map((n) => [n, []]));
  for (const name of names) for (const imported of modules.get(name)) importers.get(imported)?.push(name);
  const dependent = closure(modules, compiler, (m) => importers.get(m));

  // Required membership.
  const required = [];
  for (const seed of requiredSeeds) {
    const group = names.filter((n) => under(n, seed));
    if (group.length === 0) findings.push(`required: seed ${seed} matches no module`);
    required.push(...group);
  }
  const optional = names.filter((n) => (isExample(n) || isControls(n)) && !dependent.has(n));
  const reach = closure(modules, [...required, ...optional]);
  const library = members === null ? new Set(reach.keys()) : new Set(members);
  for (const name of [...library].sort()) {
    if (!modules.has(name)) findings.push(`inventory: member ${name} has no module file`);
  }
  for (const name of [...required, ...optional]) {
    if (!library.has(name)) findings.push(`required: ${name} is not a member`);
  }

  // Boundary edges, with the path that makes the parent a member.
  const boundary = [];
  for (const name of names) {
    if (!library.has(name)) continue;
    for (const imported of modules.get(name)) {
      if (modules.has(imported) && !library.has(imported)) {
        boundary.push([name, imported]);
        findings.push(`boundary: ${[...pathTo(reach, name), imported].join(" -> ")}`);
      }
    }
  }

  // Disjoint classification: a compiler-classified member is a crossing. The finding is
  // the edge on which a member outside the classification first imports into it.
  const classified = new Set(compiler);
  const crossings = compiler.filter((n) => library.has(n)).map((n) => ({ module: n, path: pathTo(reach, n) }));
  const crossingEdges = [];
  for (const name of names) {
    if (!library.has(name)) continue;
    if (classified.has(name)) {
      if (required.includes(name)) findings.push(`crossing: required seed ${name} is compiler-classified`);
      continue;
    }
    for (const imported of modules.get(name)) {
      if (classified.has(imported) && library.has(imported)) {
        crossingEdges.push([name, imported]);
        findings.push(`crossing: ${[...pathTo(reach, name), imported].join(" -> ")}`);
      }
    }
  }

  const verifier = names.filter((n) => library.has(n));
  return { names, verifier, compiler, required, boundary, crossings, crossingEdges, findings,
    outside: names.filter((n) => !library.has(n)),
    // One import path from a seed to `name` (just `[name]` when no seed reaches it).
    pathOf: (name) => (reach.has(name) ? pathTo(reach, name) : [name]) };
}

/** The modules the committed library roots register. */
export function registeredModules(modules) {
  const registered = new Set();
  for (const root of LISTED_ROOTS) for (const name of modules.get(root) ?? []) if (under(name, "Solidity")) registered.add(name);
  for (const name of closure(modules, CLOSURE_ROOTS).keys()) if (under(name, "Solidity")) registered.add(name);
  return registered;
}

function main(args) {
  const options = { json: false, list: null, members: null };
  for (let i = 0; i < args.length; i++) {
    if (args[i] === "--json") options.json = true;
    else if (args[i] === "--list" && i + 1 < args.length) options.list = args[++i];
    else if (args[i] === "--members" && i + 1 < args.length) options.members = args[++i];
    else { console.error("usage: verifier-package-imports.mjs [--json] [--list CLASS] [--members FILE]"); return 2; }
  }
  const root = fileURLToPath(new URL("..", import.meta.url));
  const repository = loadRepository(root);
  const members = options.members === null ? null
    : readFileSync(options.members, "utf8").split(/\s+/).filter(Boolean);
  const result = classify({ ...repository, members, registered: registeredModules(repository.modules) });
  if (options.list !== null) {
    const rows = { verifier: result.verifier, compiler: result.compiler,
      crossings: result.crossings.map((c) => c.path.join(" -> ")) }[options.list];
    if (!rows) { console.error(`unknown class: ${options.list}`); return 2; }
    console.log(rows.join("\n"));
  } else if (options.json) {
    console.log(JSON.stringify({ modules: result.names.length, verifier: result.verifier,
      compiler: result.compiler.length, compilerModules: result.compiler, crossings: result.crossings,
      crossingEdges: result.crossingEdges, findings: result.findings }));
  } else {
    for (const finding of result.findings) console.log(finding);
    console.log(`${result.names.length} modules, ${result.verifier.length} verifier members, ` +
      `${result.compiler.length} compiler-classified, ${result.crossings.length} crossings, ` +
      `${result.boundary.length} boundary edges, ${result.findings.length} findings`);
  }
  return result.findings.length ? 1 : 0;
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) process.exitCode = main(process.argv.slice(2));
