#!/usr/bin/env bash
# Audit what is derived of solkey's `TestSuite.sol`. The generator also checks
# named taclet specifications with Lean using Lake cache isolation:
#
#   1. trust: no `native_decide`, `decide +native`, `sorry`, `admit`,
#      `maxHeartbeats` or `skipKernelTC` in the code (not the comments or
#      strings) of Solidity/TestSuite/ and Solidity/Solkey/;
#   2. axioms: `#solkey_obligations` (Frontend/Problems.lean, pinned in
#      Solidity/TestSuite/Report.lean) already counts a theorem derived only
#      when it uses no axiom but propext, Classical.choice and Quot.sound, and
#      lists any other "unsound"; this checks that the pin lists none, nor a
#      "mismatched" theorem;
#   3. parity: the TestSuite rows of tests/solkey/expected.tsv are solkey's
#      `testSuiteFunctions` (every public or external function of
#      TestSuite.sol not tagged `@custom:key skip`; an internal helper has no
#      obligation) plus the skipped ones, and the table is what
#      scripts/solkey-port.mjs writes from the pins today;
#   4. taclets/: for each file of solkey's `taclets/` (snapshot
#      tests/migration/solkey-taclets/solkey, imported in Solidity/Solkey/Taclets/),
#      its rows of expected.tsv are the contract's public and external
#      functions (name and box/diamond/skip/specified, from the `@custom:key`
#      tags), one each, as solkey-port.mjs writes them; trust (1) also scans
#      Solidity/Taclets/, and axioms (2) every Solidity/Taclets/*/Report.lean.
#
# Usage: scripts/check-testsuite.sh [--complete] [--solkey <keyext.solidity.examples>]
#   --solkey    the checkout TestSuite was imported from (default:
#               $SOLKEY_EXAMPLES, else ../solkey/keyext.solidity.examples)
#   --complete  also fail while a function is pending: the goal is
#               testSuiteFunctions = derived + refuted + excluded + divergent.
#   --taclets   also fail while a taclets/ row is pending (the goal
#               `Solidity.Goals.solkeyTacletsDerived`).
# Exit 0 = clean, 1 = a finding.
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"

complete=0
taclets=0
args=()
for a in "$@"; do
  if [ "$a" = "--complete" ]; then complete=1
  elif [ "$a" = "--taclets" ]; then taclets=1
  else args+=("$a"); fi
done
solkey="${SOLKEY_EXAMPLES:-$repo_root/../solkey/keyext.solidity.examples}"
for ((i = 0; i < ${#args[@]}; i++)); do
  if [ "${args[$i]}" = "--solkey" ]; then solkey="${args[$((i + 1))]}"; fi
done

scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
node scripts/solkey-port.mjs --solkey "$solkey" --out "$scratch" >/dev/null

node --input-type=module - "$solkey" "$scratch" "$complete" "$taclets" <<'EOF'
import { readFileSync, readdirSync, statSync, existsSync } from "node:fs";
import { join } from "node:path";

const [solkey, scratch, complete, tacletsComplete] = process.argv.slice(2);
let ok = true;
const fail = (msg) => { console.log(`check-testsuite: ${msg}`); ok = false; };

// 1. trust: tokens in the code, with comments and strings blanked
const strip = (src) => {
  let out = "";
  let depth = 0;
  for (let i = 0; i < src.length; i++) {
    if (src.startsWith("/-", i)) { depth++; i++; out += "  "; continue; }
    if (depth > 0 && src.startsWith("-/", i)) { depth--; i++; out += "  "; continue; }
    if (depth > 0) { out += src[i] === "\n" ? "\n" : " "; continue; }
    if (src.startsWith("--", i)) { while (i < src.length && src[i] !== "\n") i++; out += "\n"; continue; }
    // a char literal ('"', '\n') is kept, so that its quote opens no string
    const ch = src[i] === "'" && src.slice(i, i + 4).match(/^'(\\.|[^\\'\n])'/);
    if (ch) { out += ch[0]; i += ch[0].length - 1; continue; }
    if (src[i] === '"') {
      // a string is blanked, but for its newlines, so line numbers stay
      const blank = (c) => (c === "\n" ? "\n" : " ");
      out += " ";
      for (i++; i < src.length && src[i] !== '"'; i++) {
        if (src[i] === "\\") { out += " "; i++; }
        out += blank(src[i]);
      }
      out += " ";
      continue;
    }
    out += src[i];
  }
  return out;
};
const files = (dir) => readdirSync(dir).flatMap((f) => {
  const p = join(dir, f);
  return statSync(p).isDirectory() ? files(p) : p.endsWith(".lean") ? [p] : [];
});
let scanned = 0;
for (const file of [...files("Solidity/TestSuite"), ...files("Solidity/Solkey"), ...files("Solidity/Taclets")]) {
  scanned++;
  strip(readFileSync(file, "utf8")).split("\n").forEach((line, k) => {
    const m = line.match(/\b(native_decide|sorry|admit|maxHeartbeats|skipKernelTC)\b|\bdecide\s*\+native\b/);
    if (m) fail(`${file}:${k + 1}: \`${m[0]}\``);
  });
}
console.log(`trust: ${scanned} modules: ` +
  (ok ? "no native_decide, decide +native, sorry, admit, maxHeartbeats or skipKernelTC in code"
    : "FAILED"));

// 2. axioms: the pin lists no unsound or mismatched theorem
const tacletReports = readdirSync("Solidity/Taclets")
  .map((d) => join("Solidity/Taclets", d, "Report.lean")).filter((p) => existsSync(p));
let axOk = true;
for (const path of ["Solidity/TestSuite/Report.lean", ...tacletReports]) {
  const report = readFileSync(path, "utf8");
  for (const m of report.matchAll(/^(unsound|mismatched|unstated) (\w+)$/gm)) {
    fail(`${path} pins \`${m[1]} ${m[2]}\``);
    axOk = false;
  }
}
console.log("axioms: " + (axOk
  ? "#solkey_obligations counts a theorem derived only with propext, " +
    "Classical.choice and Quot.sound; Report.lean pins no unsound or mismatched theorem"
  : "FAILED"));

// 3. parity with solkey's testSuiteFunctions
// Read only the imported contract's declarations; file-level and library
// helpers are separate roots. solkey-port above checks the source hash.
const fixture = JSON.parse(readFileSync("tests/solc/TestSuite.ast.json", "utf8"));
const contracts = fixture.ast.nodes.filter(n =>
  n.nodeType === "ContractDefinition" && n.name === "TestSuite");
if (contracts.length !== 1) throw new Error("expected exactly one TestSuite contract");
const provable = new Set();
const skipped = new Set();
for (const f of contracts[0].nodes) {
  if (f.nodeType !== "FunctionDefinition" || f.kind !== "function" ||
      !["public", "external"].includes(f.visibility)) continue;
  const doc = typeof f.documentation === "string" ? f.documentation : f.documentation?.text ?? "";
  (/^\s*@custom:key\s+skip\s*$/m.test(doc) ? skipped : provable).add(f.name);
}
const tsvRows = (path) => readFileSync(path, "utf8").split("\n")
  .map((l) => l.split("\t")).filter((r) => r[1] === "TestSuite");
const rows = tsvRows("tests/solkey/expected.tsv");
const by = (st) => new Set(rows.filter((r) => st.includes(r[3])).map((r) => r[2]));
const stated = by(["derived", "refuted", "pending", "divergent", "excluded", "unsupported"]);
const skip = by(["skip"]);
const same = (a, b) => a.size === b.size && [...a].every((x) => b.has(x));
if (!same(stated, provable)) {
  fail(`the stated rows are not testSuiteFunctions: missing ${[...provable].filter((f) => !stated.has(f)).join(" ") || "-"}, ` +
    `extra ${[...stated].filter((f) => !provable.has(f)).join(" ") || "-"}`);
}
if (!same(skip, skipped)) fail("the skip rows are not the functions tagged skip");
if (rows.length !== provable.size + skipped.size) fail("a function has more than one row");
const fresh = tsvRows(join(scratch, "tests/solkey/expected.tsv"));
if (JSON.stringify(fresh) !== JSON.stringify(rows)) {
  fail("the TestSuite rows are not what scripts/solkey-port.mjs writes (re-run it)");
}
const n = (st) => by([st]).size;
const closed = n("derived") + n("refuted") + n("excluded") + n("divergent");
console.log(`parity: ${provable.size} testSuiteFunctions = ${n("derived")} derived + ${n("refuted")} refuted + ` +
  `${n("pending")} pending + ${n("divergent")} divergent + ${n("excluded")} excluded` +
  `${n("unsupported") ? ` + ${n("unsupported")} unsupported` : ""}; ${skip.size} skip`);
if (complete === "1" && closed !== provable.size) {
  fail(`${provable.size - closed} of ${provable.size} not derived, refuted, excluded or divergent`);
}

// 4. taclets/: per file, the rows are the contract's public functions with their tags
const snapshot = JSON.parse(readFileSync("tests/migration/solkey-taclets/solkey/snapshot.json", "utf8"));
const tacletFiles = snapshot.files.map((f) => f.path.match(/^keyext\.solidity\.examples\/taclets\/(\w+)\.sol$/)?.[1])
  .filter(Boolean).sort();
const allRows = readFileSync("tests/solkey/expected.tsv", "utf8").split("\n").map((l) => l.split("\t"));
const freshRows = readFileSync(join(scratch, "tests/solkey/expected.tsv"), "utf8").split("\n").map((l) => l.split("\t"));
const tally = {};
for (const file of tacletFiles) {
  const fx = JSON.parse(readFileSync(`tests/migration/solkey-taclets/ast/${file}.ast.json`, "utf8"));
  const cs = fx.ast.nodes.filter((n) => n.nodeType === "ContractDefinition" && n.name === file);
  if (cs.length !== 1) { fail(`${file}.sol: not one contract named after the file`); continue; }
  const cdoc = cs[0].documentation;
  const cspec = /^\s*@custom:key\s+(invariant|requires|ensures)\b/m.test(typeof cdoc === "string" ? cdoc : cdoc?.text ?? "");
  const want = cs[0].nodes.filter((f) => f.nodeType === "FunctionDefinition" && f.kind === "function" &&
    ["public", "external"].includes(f.visibility)).map((f) => {
    const doc = typeof f.documentation === "string" ? f.documentation : f.documentation?.text ?? "";
    const tags = [...doc.matchAll(/^\s*@custom:key\s+(\w+)/gm)].map((m) => m[1]);
    const kind = tags.includes("skip") ? "skip"
      : cspec || tags.some((t) => ["requires", "ensures", "invariant"].includes(t)) ? "specified"
      : tags.includes("box") ? "box" : "diamond";
    return `${f.name} ${kind}`;
  }).sort();
  const mine = (rs) => rs.filter((r) => r[0] === "taclets" && r[1] === file);
  const rows4 = mine(allRows);
  const have = rows4.map((r) => `${r[2].replace(/__solc\d+$/, "")} ${r[4].split(";")[0]}`).sort();
  if (JSON.stringify(have) !== JSON.stringify(want)) {
    fail(`${file}.sol: the rows are not its functions: missing ${want.filter((x) => !have.includes(x)).join(", ") || "-"}; ` +
      `extra ${have.filter((x) => !want.includes(x)).join(", ") || "-"}`);
  }
  for (const r of rows4) if ((r[4].split(";")[0] === "skip") !== (r[3] === "skip")) fail(`${file}.${r[2]}: skip row and skip tag disagree`);
  if (JSON.stringify(mine(freshRows)) !== JSON.stringify(rows4)) {
    fail(`${file}.sol: the rows are not what scripts/solkey-port.mjs writes (re-run it)`);
  }
  // the modalities by Lean's own reading of the tags (`tagOf`), the import's pinned summary
  const lean = readFileSync(`Solidity/Solkey/Taclets/${file}.lean`, "utf8")
    .match(/^info: (\d+) functions \(([^)]*)\)/m);
  if (!lean) fail(`${file}: no pinned import summary`);
  else {
    const counts = Object.fromEntries(lean[2].split(", ").map((x) => x.split(" ").reverse()));
    for (const k of ["diamond", "box", "skip", "specified"]) {
      const n = rows4.filter((r) => r[4].split(";")[0] === k).length;
      if (n !== Number(counts[k] ?? 0)) fail(`${file}.sol: ${n} ${k} rows, the import ${counts[k] ?? 0}`);
    }
  }
  for (const r of rows4) tally[r[3]] = (tally[r[3]] ?? 0) + 1;
  if (tacletsComplete === "1") {
    const open = rows4.filter((r) => r[3] === "pending").length;
    if (open) fail(`${file}.sol: ${open} pending`);
  }
}
console.log(`taclets: ${tacletFiles.length} files, ${Object.values(tally).reduce((a, b) => a + b, 0)} public functions: ` +
  Object.entries(tally).map(([k, n]) => `${n} ${k}`).join(", "));
process.exit(ok ? 0 : 1);
EOF
echo "check-testsuite: ok"
