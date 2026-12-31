#!/usr/bin/env node
/**
 * solkey-port — translate solkey's `.sol` example suites into Lean
 * obligations over the typed syntax, and pin what Lean says of each.
 *
 * Source of truth: `keyext.solidity.examples` in a solkey checkout (by
 * default `../solkey`, beside this repository). There are no `.key` problem
 * files for the `.sol` suites: KeY's `SolidityProblemSynthesizer` makes one
 * obligation per function, `\<{ f(…)@C; }\>(true)`, and the whole
 * specification is the `require` and `assert` statements in the body.
 *
 * ## TestSuite is imported, not translated
 *
 * `TestSuite.sol` reaches Lean through solc's AST (`solc_import`,
 * `Solidity/Solkey/TestSuite.lean`), with its obligations stated as solkey
 * states them and derived by `⊢` (`Solidity/TestSuite/`).  This script
 * reads its rows off two pins, with no Lean run: `Report.lean`'s
 * `#solkey_obligations` (derived, pending, and what the import made of the
 * rest) and the import's own summary (why one has no program).  The
 * statuses are `derived` (the theorem `Solkey.TestSuite.f.proved` exists),
 * `refuted` (false in the model, with a theorem `N.f.refuted`), `pending`,
 * `divergent` (pending and false in the model, `DIVERGENT`),
 * `excluded` and `skip`.  `Corpus/TestSuite.lean` states each derived
 * obligation with no parameters at the initial storage, as a corollary.
 * The script fails when the pins disagree with the source or each other.
 * `Corpus/Taclets.lean`, the `taclets/` rows at the initial state, is hand-written;
 * the script only imports it in `SolidityCorpus.lean`.
 *
 * ## The obligation
 *
 * Each function becomes `Corpus.Diamond (State.init C) sol[C]{ body }`
 * — the body resolved to the scoped syntax and `⟨ body ⟩ true` read over its
 * typed run from the typed state the ported contract `C` starts in
 * (`Solidity/Corpus/Basic.lean`). That is solkey's diamond read in the
 * contract's initial state, and it is the one reading that is both faithful
 * and decidable here:
 *
 *   - `⊨ dl[C]{ ⟨ body ⟩ true }` quantifies over every state, including
 *     those whose storage is not one the contract can be in, which solkey's
 *     obligation excludes by `wt(storage)`;
 *   - `⊨ dl[C]{ [ body ] true }` says that no `assert` fails, from any
 *     state: a failed `assert` panics, which the box does not accept, while
 *     a failed `require` reverts, which it does (solkey's `assertSimple`):
 *     it does not say that the body runs to its end, which the diamond asks;
 *   - `⊨ dl[C]{ pre → ⟨ body ⟩ true }` with `pre` describing the store
 *     would be the faithful validity, but the closer does not close a
 *     storage write under the diamond, so it would leave nearly every
 *     obligation open while proving nothing more.
 *
 * The diamond at the store is a closed term, and the kernel decides it
 * (`corpus_decide`, i.e. `decide +kernel` on the typed run, `Corpus.runOk`).
 * Where the kernel does not decide it, the typed run is instead pinned by
 * `#eval` of `Corpus.outcome` under `#guard_msgs`.
 *
 * ## Verdicts
 *
 * One row per obligation in `tests/solkey/expected.tsv`, six tab-separated
 * columns: suite, contract, function, status, note, reason. The *note* says
 * what the translation did; the *reason* says why the status is what it is.
 * The status is one of
 *
 *   - `proved`: a theorem, kernel-checked;
 *   - `evaluated`: the typed run ends normally, pinned by `#eval` (reason:
 *     the kernel does not decide it);
 *   - `open`: the typed run reverts, panics (a failed `assert`), diverges
 *     or is exhausted — solkey proves it, the kernel does not (reason: how
 *     the run ends), pinned by `#eval`.  An exhausted run still satisfies
 *     `Corpus.Diamond` (decision 15), but `corpus_decide` proves only a run
 *     that ends normally, so it is `open` too;
 *   - `unsupported`: no obligation is emitted; the reason is the
 *     translator's (a construct the typed syntax lacks) or Lean's (the
 *     elaboration error, verbatim);
 *   - `unported` (the `.key` suites only): hand-written in the removed
 *     untyped layer, not yet re-derived over the typed syntax.
 *
 * The statuses are Lean's, not this script's: `--probe` elaborates every
 * translated obligation (in `.lake/corpus-probe/`), tries the kernel, runs
 * the interpreter, and re-pins `expected.tsv`; without `--probe` the script
 * reads the pins back and emits each obligation in the form its status
 * calls for, so the build fails if a pinned verdict stops being true.
 * `scripts/check-corpus.sh` does both and diffs. `docs/corpus-parity.md`,
 * the scoreboard, is generated from the same rows.
 *
 * ## Translation rules
 *
 * 1. **Modality.** Every port is a diamond. solkey tags a function
 *    `/// @custom:key box` when its `require`s must be read as assumptions
 *    about unconstrained parameters; here the assumptions are made true
 *    (rules 2, 3) and the diamond also proves no-revert. A tagged function
 *    whose point is that it *does* revert (`assert(false)` after the
 *    reverting statement) has no diamond reading: `unsupported`.
 *
 * 2. **Parameters are concretized.** `require(x == 5 && y == 7)` on
 *    parameters becomes `uint x = 5; uint y = 7;` and the conjuncts are
 *    dropped (`x > N` and `x >= N` pick the least witness, `x < a.length`
 *    picks 0). Strictly weaker than KeY, which proves the asserts for all
 *    `x`, `y`: the note says `concretized` and gives the witness.
 *
 * 3. **Storage bounds are established.** `require(1 < values.length)`
 *    becomes the pushes that make it true, since each store starts with
 *    every array empty. A value element is pushed as its default spelt out
 *    (`values.push(0)`, `boolFlags.push(false)`): the same value, but
 *    `push()` needs `defaultForTy`, which the kernel does not unfold even at
 *    `uint`. Only top-level `require`s are discharged; one inside a branch
 *    is kept as written.
 *
 * 4. **Renames.** Some state variables are renamed in the ported contracts
 *    (`Syntax.lean`), because a name means different things in different
 *    contracts; `RENAMES` is the map. It applies to state variables only,
 *    not to a local of the same name. A local named like a Lean keyword or
 *    like a state variable of the contract gets a trailing `_`.
 *
 * 5. **Syntax.** Statements are Solidity as written, re-emitted one per
 *    `;` with braced branches; `uint r = x++;` is `uint r; r = x++;`; a
 *    decrement `x--` is spelled `x−−` (two U+2212: `--` opens a Lean
 *    comment); a nested ternary in a branch is parenthesized; `2e3` is
 *    spelt out.  `++`/`−−` inside an expression, `.length`, `new T[](n)`,
 *    a conditional of references, a negative literal, `**` and fixed-size
 *    arrays `T[n]` are the elaborator's (`Syntax.lean`).  A call of a
 *    function the Lean contract declares (`contract!{ function … }`) is
 *    emitted as written where the grammar has one: a statement `f(a, b);`,
 *    the whole right-hand side of `x = f(a);` or of `uint y = f(a);`; the
 *    elaborator inlines it (`Stmt.call`).
 *
 * 6. **Anything else** is `unsupported` with the reason: a state variable
 *    the Lean contract does not declare, loops (the translator emits no
 *    `/// @custom:key` clauses: the solc front end imports them), a call of a function it does
 *    not declare or a call inside an expression, `return` (which ends only a
 *    declared function's body), a type outside `uint`/`int`/`bool`/
 *    `address`/structs/arrays/mappings. What the translator lets through and
 *    Lean rejects is recorded with Lean's message.
 *
 * Usage: node scripts/solkey-port.mjs [--probe] [--solkey <dir>] [--out <repo>]
 *   --solkey  solkey's `keyext.solidity.examples` (default: $SOLKEY_EXAMPLES,
 *             else ../solkey/keyext.solidity.examples); its `TestSuite.sol`
 *             must be the one `tests/solc/TestSuite.ast.json` was imported from
 *   --probe   elaborate everything and re-pin expected.tsv (needs the
 *             `Solidity.Corpus.Basic` olean: `lake build Solidity.Corpus.Basic`)
 *   --out     where to write (default: this repository); pins are always
 *             read from this repository's `tests/solkey/expected.tsv`
 */

import { copyFileSync, readFileSync, readdirSync, writeFileSync, mkdirSync, existsSync, rmSync, mkdtempSync } from "node:fs";
import { join, basename, dirname, relative, resolve } from "node:path";
import { tmpdir } from "node:os";
import { createHash } from "node:crypto";
import { spawn, execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { verifySnapshot } from "./solkey-migration.mjs";
import { ensureFixture } from "./ci/taclets-fixtures.mjs";

const args = process.argv.slice(2);
const optionOf = (flag, fallback) => {
  const i = args.indexOf(flag);
  return i >= 0 && args[i + 1] ? args[i + 1] : fallback;
};

const ROOT = join(dirname(fileURLToPath(import.meta.url)), "..");
const SOLKEY = optionOf(
  "--solkey",
  process.env.SOLKEY_EXAMPLES || join(ROOT, "../solkey/keyext.solidity.examples"),
);
const OUT = optionOf("--out", ROOT);
const PROBE = args.includes("--probe");

/**
 * The contracts to port, in report order: the `.sol` file, whose name is
 * the ported `Contract` constant's (`Syntax.lean`).
 */
const CONTRACTS = [
  { file: "solc/SolcExpressions.sol", suite: "solc" },
  { file: "solc/SolcStructs.sol", suite: "solc" },
  { file: "solc/SolcArrays.sol", suite: "solc" },
  { file: "solc/SolcMemory.sol", suite: "solc" },
  { file: "solc/SolcMappings.sol", suite: "solc" },
  { file: "solc/SolcControlFlow.sol", suite: "solc" },
];

/**
 * State-variable renames, keyed by contract: the ported contracts' names
 * for solkey's (`Syntax.lean`, `Semantics.lean`'s stores say why).
 */
const RENAMES = {
  SolcExpressions: { v: "counter" },
  SolcMappings: { s: "sBox", m: "sMap" },
  SolcMemory: { x: "outerX", inner: "innerS", data: "inners" },
};

/** Struct renames, keyed by contract (none since TestSuite is imported). */
const STRUCT_RENAMES = {};

/**
 * `TestSuite.sol` is not translated: `solc_import` reads it from solc's AST
 * (`Solidity/Solkey/TestSuite.lean`), `solc_scoped_problems` states each obligation
 * as solkey does, and `Solidity/TestSuite/Report.lean` pins which are derived
 * by `⊢`.  Its rows are read off those pins (`readImported`), so re-running
 * this script after a new theorem lands re-pins the table with no hand edit.
 */
const IMPORTED = {
  file: "TestSuite.sol", suite: "taclets", contract: "TestSuite", ns: "Solkey.TestSuite",
};

/** Pending obligations listed apart from the pending ones, with the reason
(none since W10.4: `storagePushReadBack` is derived). */
const DIVERGENT = {};

/** Why a pending obligation is pending (none since W10.4). */
const PENDING = {};

/** The statuses of an imported row, in report order. */
const IMPORTED_STATUSES = ["derived", "refuted", "pending", "divergent", "excluded", "unsupported", "skip"];

/**
 * Functions that cannot be expressed, with the reason, where the reason is
 * a fact about the Lean model rather than about a line of the source.
 */
const UNSUPPORTED = {
  "SolcStructs.recursiveStructThroughAliases":
    "field-name overloading: Depth0.recursive and Depth1.recursive have " +
    "different types, and Semantics.structDef is one global name->fields table",
  "SolcStructs.nestedRecursiveStructSetAndCheck":
    "field-name overloading: as recursiveStructThroughAliases, plus " +
    "Flagged.y (bool) vs Sub.y/Triple.y (uint)",
};

/**
 * The `.key` suites. They are KeY problem files, not annotated Solidity, so
 * there is nothing to translate; the table accounts for every problem in
 * `expected.tsv`. `ported` maps a problem to the typed example that states
 * it; `unported` lists those the removed untyped layer had hand-written
 * (its Corpus/Wp/Rules module), still to be re-derived (`docs/kernel-port.md`).
 */
const KEY_SUITES = [
  {
    contract: "Net",
    suite: "net",
    dir: "net",
    ported: {
      "net-transfer-simple": ["net_transfer_simple", "Net.netTransferSimple"],
      "net-transfer-capture-argument":
        ["net_transfer_capture_argument", "Net.netTransferCapturedAmount"],
      "net-transfer-capture-receiver":
        ["net_transfer_capture_receiver", "Net.netTransferStorageReceiver"],
      "net-send-simple": ["net_send_simple", "Net.netSendSimple"],
    },
    unported: {},
    reason: (name) =>
      name === "net-call-withcallback-simple"
        ? "`(bool ok, ) = a.call{value: v}(\"\")` is a send with all the gas (solkey lowers it to " +
          "`bool ok = a.send(v)`), and its callback reading is ported (`Calculus/Callback.lean`, `ProvesC.send`), " +
          "but the problem's invariant `CInv` reads the ledger `net`, which no term reads"
      : name.includes("withcallback")
        ? "the callback semantics is ported (`Semantics/Callback.lean`, `ExecS.transferResume`), " +
          "but the problem's invariant `CInv` reads the ledger `net`, which no term reads"
        : name === "net-msg-value"
          ? "`msg.value` is not a program expression"
          : "assumes an uninterpreted CInv over a symbolic ledger and books " +
            "msg.value/msg.sender before the call; the fragment has no msg.*",
  },
  {
    contract: "Rules",
    suite: "rules",
    dir: "../keyext.solidity.core/src/test/resources/org/key_project/solidity/examples",
    ported: {},
    unported: Object.fromEntries(
      [
        "assignRuleExample", "contextAssignTest", "fieldAccessTest", "programRulesTest",
        "revert", "schemaVarExample", "simpleExpressionTest", "mainExamples", "problem1",
        "problem2", "simpleExample1", "simpleExample2", "simpleExample3", "simpleExample4",
        "simpleExample5", "simpleExample6", "simpleExample7", "simpleExample8",
        "simpleExample9", "simpleExample10", "storageExample1", "storageExample1-2",
        "storageExample2", "storageExample2-2", "storageExample3", "storageExample4",
        "storageExample4-2", "storageExample5", "memoryExample1", "memoryExample2",
        "memoryExample2-2", "memoryExample3", "memoryExample4", "memoryExample5",
      ].map((n) => [n, n.replace(/-/g, "_")]),
    ),
    reason: () =>
      "KeY loader/taclet smoke fixture with a trivial active problem; " +
      "its custom-rule parsing and matching checks are outside the Lean program corpus",
  },
  {
    contract: "Rules", suite: "core-open",
    dir: "../keyext.solidity.core/src/test/resources/org/key_project/solidity/examples/open",
    ported: {}, unported: {}, defaultStatus: "unported",
    reason: () => "upstream expected-open KeY obligation; its exact Lean statement is not ported, with no counterexample claim",
  },
  {
    contract: "Proofs", suite: "proofs", dir: "proofs",
    ported: {}, unported: {}, defaultStatus: "unported",
    reason: () => "pinned KeY proof obligation; its exact scoped Lean derivation is not ported",
  },
  // The old storage/copyKeepsMapping.key suite was removed at 048a74de51.
];

const UNPORTED_REASON =
  "hand-written in the removed untyped layer (its Corpus/Wp/Rules module); " +
  "not yet re-derived over the typed syntax (docs/kernel-port.md, Port later)";

/** The typed run ends normally, but `corpus_decide` fails; the run is `#eval`-pinned. */
const EVALUATED_REASON =
  "the typed run ends normally, but the kernel does not decide it; pinned by `#eval`";

/** The program does not resolve to the scoped syntax: no typed run. */
const UNRESOLVED_REASON = "the program does not resolve to the scoped syntax";

/** Lean keywords a Solidity local may be named. */
const LEAN_KEYWORDS = new Set([
  "at", "by", "do", "else", "end", "for", "from", "fun", "have", "if", "import",
  "in", "let", "match", "mut", "namespace", "open", "return", "show", "then",
  "where", "with", "deriving", "instance", "structure", "class", "section",
  "variable", "universe", "example", "theorem", "def", "axiom", "calc",
  "suffices", "obtain", "local", "private", "protected", "partial", "unsafe",
  "try", "catch", "finally", "break", "continue", "unless", "nomatch", "nofun",
  "Type", "Sort", "Prop", "λ", "fun", "this", "true", "false",
]);

/** Solidity value types, and their spelling in the Lean grammar. */
const VALUE_TYPES = { uint: "uint", uint256: "uint", int: "int", int256: "int",
                      bool: "bool", address: "address" };

// ─────────────────────────── the Lean side ─────────────────────────────

/**
 * The state variables of each ported `Contract`, read off `Syntax/Contract.lean`, as a
 * set; its `functions` are the names of the functions it declares
 * (`function f(…) … { … }`), which a ported body may call.
 */
function leanContracts() {
  const src = readFileSync(join(ROOT, "Solidity/Syntax/Contract.lean"), "utf8");
  const out = {};
  for (const m of src.matchAll(/def (\w+) : Contract := contract!\{/g)) {
    const start = m.index + m[0].length;
    let depth = 1;
    let end = start;
    while (end < src.length && depth > 0) {
      if (src[end] === "{") depth++;
      else if (src[end] === "}") depth--;
      end++;
    }
    let body = src.slice(start, end - 1);
    const functions = new Set();
    // a function member: its header, then its braced body
    for (;;) {
      const f = body.match(/function\s+(\w+)\s*\(/);
      if (!f) break;
      functions.add(f[1]);
      const open = body.indexOf("{", f.index);
      let d = 1;
      let k = open + 1;
      while (k < body.length && d > 0) {
        if (body[k] === "{") d++;
        else if (body[k] === "}") d--;
        k++;
      }
      body = body.slice(0, f.index) + body.slice(k);
    }
    out[m[1]] = Object.assign(
      new Set(body.split(";").map((d) => d.trim()).filter(Boolean).map((d) => d.split(/\s+/).pop())),
      { functions },
    );
  }
  return out;
}

// ─────────────────────────── parsing the .sol ───────────────────────────

/**
 * Split a contract source into its state variables (name → type) and
 * functions: name, parameters, the `@custom:key box` tag, the doc comment,
 * the body text.
 */
function parseContract(source) {
  const lines = source.split("\n");
  const functions = [];
  const stateVars = new Map();
  let doc = [];
  let boxed = false;
  let skipped = false;
  let depth = 0;

  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    const trimmed = line.trim();

    if (depth === 1 && !/^(struct|function|event|modifier|constructor)\b/.test(trimmed)) {
      // `uint x;`, or `uint x = 5;` with an initializer (the constructor's)
      const sv = trimmed.match(/^(.+?)\s+(\w+)\s*(?:=[^;]*)?;$/);
      if (sv && !trimmed.startsWith("//")) stateVars.set(sv[2], sv[1].trim());
    }

    if (trimmed.startsWith("///")) {
      const text = trimmed.slice(3).trim();
      if (text === "@custom:key box") boxed = true;
      else if (text === "@custom:key skip") skipped = true;
      else doc.push(text);
      continue;
    }

    // `public` or `external`, then any mutability and a `returns (…)`
    const header = trimmed.match(
      /^function\s+(\w+)\s*\(([^)]*)\)\s*(?:public|external)\b(?:\s+(?:pure|view|payable))?(?:\s+returns\s*\([^)]*\))?\s*\{/,
    );
    if (!header) {
      const code = line.replace(/\/\/.*$/, "");
      depth += (code.match(/\{/g) || []).length - (code.match(/\}/g) || []).length;
      if (trimmed !== "") {
        doc = [];
        boxed = false;
        skipped = false;
      }
      continue;
    }

    const body = [];
    let level = 1;
    for (let j = i + 1; j < lines.length && level > 0; j++) {
      const code = lines[j].replace(/\/\/.*$/, "");
      level += (code.match(/\{/g) || []).length;
      level -= (code.match(/\}/g) || []).length;
      if (level > 0) body.push(lines[j]);
      i = j;
    }

    functions.push({
      name: header[1],
      params: header[2].split(",").map((p) => p.trim()).filter(Boolean).map((p) => {
        const parts = p.split(/\s+/);
        return { ty: parts[0], name: parts[parts.length - 1] };
      }),
      boxed,
      skipped,
      doc: doc.slice(),
      body: body.map((l) => l.replace(/\/\/.*$/, "")).join("\n")
        .replace(/\/\*[\s\S]*?\*\//g, ""),
    });
    doc = [];
    boxed = false;
    skipped = false;
  }
  const structs = new Map();
  for (const m of source.matchAll(/struct\s+(\w+)\s*\{([^}]*)\}/g)) {
    structs.set(m[1], new Map(
      m[2].split(";").map((f) => f.trim()).filter(Boolean)
        .map((f) => { const i = f.lastIndexOf(" "); return [f.slice(i + 1), f.slice(0, i).trim()]; }),
    ));
  }
  // a function that is neither public nor external (a header may span lines):
  // Report.lean counts it, and it has no obligation
  const internalCount = [...source.matchAll(/^\s*function\s+\w+\s*\([^)]*\)([^{;]*)[{;]/gm)]
    .filter((m) => !/\b(public|external)\b/.test(m[1])).length;
  return { functions, stateVars, structs, internalCount };
}

/**
 * The Solidity type of a storage path `root.f[i]…`, or null: what the
 * push a `require` on its length discharges into appends.
 */
function pathType(path, stateVars, structs) {
  const root = path.match(/^\w+/);
  let ty = root && stateVars.get(root[0]);
  let rest = path.slice(root ? root[0].length : 0);
  while (ty && rest.length > 0) {
    if (rest[0] === "[") {
      rest = rest.slice(matching(rest, 0));
      const map = ty.match(/^mapping\s*\(\s*\w+\s*=>\s*(.*)\)$/);
      ty = map ? map[1].trim() : ty.endsWith("[]") ? ty.slice(0, -2) : null;
    } else {
      const f = rest.match(/^\.(\w+)/);
      if (!f) return null;
      rest = rest.slice(f[0].length);
      ty = structs.get(ty)?.get(f[1]) ?? null;
    }
  }
  return ty;
}

/**
 * The push that grows the array at `path` by one element: `push(0)` or
 * `push(false)` for a value element, which is the default `push()` would
 * append spelt out — `push()` needs `defaultForTy`, which the kernel does not
 * unfold even at `uint` — and `push()` otherwise.
 */
function growBy1(path, stateVars, structs) {
  const ty = pathType(path, stateVars, structs);
  const elem = ty && ty.endsWith("[]") ? ty.slice(0, -2) : null;
  if (elem && /^(u?int\d*|address)$/.test(elem)) return `${path}.push(0)`;
  if (elem === "bool") return `${path}.push(false)`;
  return `${path}.push()`;
}

// ─────────────────────────── statements ────────────────────────────────

class Unsupported extends Error {}

/** The index just past the bracket matching the one at `i`. */
function matching(src, i) {
  const open = src[i];
  const close = { "(": ")", "{": "}", "[": "]" }[open];
  let depth = 0;
  for (let k = i; k < src.length; k++) {
    if (src[k] === open) depth++;
    else if (src[k] === close && --depth === 0) return k + 1;
  }
  throw new Unsupported(`unbalanced \`${open}\``);
}

const skipWs = (src, i) => {
  while (i < src.length && /\s/.test(src[i])) i++;
  return i;
};

const keywordAt = (src, i, kw) =>
  src.startsWith(kw, i) && !/[\w$]/.test(src[i + kw.length] || "");

/**
 * Parse a block into statements: `{ kind: "if", cond, thn, els }`,
 * `{ kind: "loop", text }`, `{ kind: "block", body }` or
 * `{ kind: "simple", text }` (without its `;`).
 */
function parseBlock(src) {
  const out = [];
  let i = skipWs(src, 0);
  while (i < src.length) {
    const [stmt, next] = parseStmt(src, i);
    out.push(stmt);
    i = skipWs(src, next);
  }
  return out;
}

function parseStmt(src, i) {
  if (keywordAt(src, i, "if")) {
    const open = skipWs(src, i + 2);
    const close = matching(src, open);
    const cond = src.slice(open + 1, close - 1).trim();
    const [thn, afterThen] = parseBody(src, skipWs(src, close));
    let j = skipWs(src, afterThen);
    let els = null;
    if (keywordAt(src, j, "else")) {
      const [e, afterElse] = parseBody(src, skipWs(src, j + 4));
      els = e;
      j = afterElse;
    }
    return [{ kind: "if", cond, thn, els }, j];
  }
  for (const kw of ["for", "while"]) {
    if (keywordAt(src, i, kw)) {
      const close = matching(src, skipWs(src, i + kw.length));
      const [, end] = parseBody(src, skipWs(src, close));
      return [{ kind: "loop", text: kw }, end];
    }
  }
  if (keywordAt(src, i, "do")) {
    const [, afterBody] = parseBody(src, skipWs(src, i + 2));
    const semi = src.indexOf(";", afterBody);
    return [{ kind: "loop", text: "do" }, semi + 1];
  }
  if (src[i] === "{") {
    const end = matching(src, i);
    return [{ kind: "block", body: parseBlock(src.slice(i + 1, end - 1)) }, end];
  }
  let depth = 0;
  for (let k = i; k < src.length; k++) {
    const c = src[k];
    if ("([{".includes(c)) depth++;
    else if (")]}".includes(c)) depth--;
    else if (c === ";" && depth === 0) {
      return [{ kind: "simple", text: src.slice(i, k).trim() }, k + 1];
    }
  }
  throw new Unsupported(`statement does not end in ';': ${src.slice(i).trim()}`);
}

/** A branch: a braced block, or one statement. */
function parseBody(src, i) {
  if (src[i] === "{") {
    const end = matching(src, i);
    return [parseBlock(src.slice(i + 1, end - 1)), end];
  }
  const [stmt, end] = parseStmt(src, i);
  return [[stmt], end];
}

// ─────────────────────────── expressions ───────────────────────────────

/**
 * Split an expression on a top-level binary operator (not inside brackets),
 * returning the operands, or null when it does not occur at the top level.
 */
function splitTopLevel(expr, op) {
  let depth = 0;
  const parts = [];
  let start = 0;
  for (let i = 0; i < expr.length; i++) {
    const c = expr[i];
    if (c === "(" || c === "[") depth++;
    else if (c === ")" || c === "]") depth--;
    else if (depth === 0 && expr.startsWith(op, i)) {
      parts.push(expr.slice(start, i));
      i += op.length - 1;
      start = i + 1;
    }
  }
  if (parts.length === 0) return null;
  parts.push(expr.slice(start));
  return parts.map((p) => p.trim());
}

/** `c ? t : e` split at the first top-level `?` and its matching `:`. */
function splitTernary(expr) {
  let depth = 0;
  let question = -1;
  let pending = 0;
  for (let i = 0; i < expr.length; i++) {
    const c = expr[i];
    if (c === "(" || c === "[") depth++;
    else if (c === ")" || c === "]") depth--;
    else if (depth === 0 && c === "?") {
      if (question < 0) question = i;
      else pending++;
    } else if (depth === 0 && c === ":" && question >= 0) {
      if (pending === 0) {
        return {
          cond: expr.slice(0, question).trim(),
          thn: expr.slice(question + 1, i).trim(),
          els: expr.slice(i + 1).trim(),
        };
      }
      pending--;
    }
  }
  return null;
}

/**
 * The grammar gives `c ? t : e` precedence 20 with the `then` branch at
 * 21, so a ternary nested in a branch needs its own parentheses.
 */
function fixTernary(expr) {
  const t = splitTernary(expr);
  if (!t) return expr;
  const branch = (b) => (splitTernary(b) ? `(${fixTernary(b)})` : b);
  return `${t.cond} ? ${branch(t.thn)} : ${branch(t.els)}`;
}

/**
 * Why an expression cannot be written, or null.  `funs` are the functions
 * the Lean contract declares; `whole` says the expression stands where a
 * call may (a statement, the whole right-hand side of `=` or of a
 * declaration).
 */
function exprGap(e, funs = new Set(), whole = false) {
  if (/\b\d+\s*(wei|gwei|ether|seconds|minutes|hours|days|weeks)\b/.test(e)) {
    return "ether and time units (`1 gwei`, `2 days`) are not in the grammar";
  }
  if (/\b(msg|block|tx)\.\w+|\bthis\b/.test(e)) return "`msg`/`block`/`this` are not expressions";
  if (/(^|[^&|])[&|](?![&|=])|\^|~|<<|>>/.test(e)) return "bitwise operators are not in the grammar";
  const calls = [...e.matchAll(/\b([A-Za-z_]\w*)\s*\(/g)].map((m) => m[1])
    .filter((f) => !["push", "pop", "transfer"].includes(f));
  for (const f of calls) {
    if (VALUE_TYPES[f] || /^u?int\d+$/.test(f) || f === "payable") {
      return `type conversion \`${f}(…)\` is not an expression`;
    }
    if (!funs.has(f)) {
      return `a call of \`${f}\`: the Lean contract does not declare it (\`contract!{ function … }\`)`;
    }
  }
  if (calls.length > 0 && (!whole || calls.length > 1 ||
      !/^[A-Za-z_]\w*\s*\([\s\S]*\)$/.test(e.trim()))) {
    return `a call of \`${calls[0]}\` inside an expression: a call is a statement or a whole ` +
      "right-hand side";
  }
  return null;
}

// ─────────────────────── require discharge ─────────────────────────────

/**
 * A top-level `require` that pins a parameter becomes its declaration; one
 * on an array length becomes the pushes that establish it. Returns the
 * statements to emit and the conjuncts to keep as a `require`.
 */
function dischargeRequire(condition, params, declared, pushes, grow) {
  const conjuncts = splitTopLevel(condition, "&&") || [condition.trim()];
  const emitted = [];
  const kept = [];
  const pin = (name, value) => {
    declared.add(name);
    emitted.push({ stmt: `${params.get(name)} ${name} = ${value}`, witness: `${name} = ${value}` });
  };
  const free = (name) => params.has(name) && !declared.has(name);

  for (const raw of conjuncts) {
    const conjunct = raw.replace(/^\((.*)\)$/, "$1").trim();
    const equality = conjunct.match(/^(\w+)\s*==\s*(-?\d+)$/);
    if (equality && free(equality[1])) {
      pin(equality[1], equality[2]);
      continue;
    }
    const lengthEq = conjunct.match(/^([\w.[\]]+)\.length\s*==\s*(\d+)$/);
    const lengthGt = conjunct.match(/^(\d+)\s*<\s*([\w.[\]]+)\.length$/);
    const target = lengthEq ? lengthEq[1] : lengthGt ? lengthGt[2] : null;
    if (target) {
      const need = lengthEq ? Number(lengthEq[2]) : Number(lengthGt[1]) + 1;
      const have = pushes.get(target) || 0;
      for (let k = have; k < need; k++) emitted.push({ stmt: grow(target) });
      pushes.set(target, Math.max(have, need));
      continue;
    }
    const paramBound = conjunct.match(/^(\w+)\s*<\s*([\w.[\]]+)\.length$/);
    if (paramBound && free(paramBound[1])) {
      pin(paramBound[1], 0);
      if ((pushes.get(paramBound[2]) || 0) < 1) {
        emitted.push({ stmt: grow(paramBound[2]) });
        pushes.set(paramBound[2], 1);
      }
      continue;
    }
    // `require(b == minusTwo)`: a local already in scope pins the parameter.
    const aliasEq = conjunct.match(/^(\w+)\s*==\s*([A-Za-z_]\w*)$/);
    if (aliasEq && free(aliasEq[1]) && declared.has(aliasEq[2])) {
      pin(aliasEq[1], aliasEq[2]);
      continue;
    }
    const lower = conjunct.match(/^(\w+)\s*(>=|>)\s*(\d+)$/);
    if (lower && free(lower[1])) {
      pin(lower[1], Number(lower[3]) + (lower[2] === ">" ? 1 : 0));
      continue;
    }
    kept.push(conjunct);
  }
  return { emitted, kept };
}

// ─────────────────────────── translation ───────────────────────────────

/**
 * An assertion no state satisfies: solkey writes one only after a statement
 * it expects to revert, in a `@custom:key box` function.
 */
function assertsUnsatisfiable(body) {
  return /\bassert\s*\(\s*false\s*\)/.test(body) ||
    /\bassert\s*\(\s*([A-Za-z_]\w*)\s*!=\s*\1\s*\)/.test(body);
}

/** A declaration `T [location] name [= init]`, or null. */
function parseDecl(text) {
  const m = text.match(
    /^([A-Za-z_]\w*(?:\s*\[\s*\d*\s*\])*|mapping\s*\(.*\))\s+(?:(memory|storage|calldata)\s+)?([A-Za-z_]\w*)\s*(?:=\s*([\s\S]*))?$/,
  );
  if (!m) return null;
  const [, ty, location, name, init] = m;
  const base = ty.match(/^[A-Za-z_]\w*/)[0];
  if (!(base in VALUE_TYPES) && !/^[A-Z]/.test(base) && !ty.startsWith("mapping")) return null;
  if (["delete", "return", "emit"].includes(base)) return null;
  return { ty: ty.replace(/\s+/g, ""), location, name, init: init?.trim() };
}

/** A Solidity type as the Lean grammar spells it, or throw. */
function leanType(ty) {
  if (ty.startsWith("mapping")) return ty;
  const base = ty.match(/^[A-Za-z_]\w*/)[0];
  if (base in VALUE_TYPES) return VALUE_TYPES[base] + ty.slice(base.length);
  if (/^(u?int\d+|bytes\d*|string)$/.test(base)) {
    throw new Unsupported(`type \`${base}\` is not in the fragment`);
  }
  return ty;
}

/** Spell out `2e3` and `1_000`: Lean's `num` has neither. */
const expandScientific = (e) =>
  e.replace(/\b(\d+)e(\d+)\b/g, (_, m, x) => (BigInt(m) * 10n ** BigInt(x)).toString())
    .replace(/\b(\d+(?:_\d+)+)\b/g, (n) => n.replace(/_/g, ""));

function translateFunction(fn, contract, sol, leanVars, unportedVars) {
  if (fn.boxed && assertsUnsatisfiable(fn.body)) {
    throw new Unsupported(
      "the function asserts that the program reverts (a box-only obligation): " +
        "the obligation is a diamond, which proves the opposite",
    );
  }
  const renames = RENAMES[contract] || {};
  const structRenames = STRUCT_RENAMES[contract] || {};
  const structName = (ty) => ty.replace(/^[A-Za-z_]\w*/, (b) => structRenames[b] ?? b);
  const params = new Map(fn.params.map((p) => [p.name, structName(leanType(p.ty))]));
  const declared = new Set();
  const pushes = new Map();
  const witnesses = [];
  const notes = new Set();

  const statements = parseBlock(fn.body);

  // Every name the function declares: a local shadows a state variable of
  // the same name, and is never renamed as one.
  const locals = new Set(fn.params.map((p) => p.name));
  (function collect(ss) {
    for (const s of ss) {
      if (s.kind === "simple") {
        const d = parseDecl(s.text);
        if (d) locals.add(d.name);
      } else if (s.kind === "if") {
        collect(s.thn);
        if (s.els) collect(s.els);
      } else if (s.kind === "block") collect(s.body);
    }
  })(statements);

  for (const name of locals) {
    if (leanVars.has(name) || LEAN_KEYWORDS.has(name) ||
        Object.values(renames).includes(name)) {
      notes.add(`local \`${name}\` renamed \`${name}_\``);
    }
  }
  const localName = (name) =>
    leanVars.has(name) || LEAN_KEYWORDS.has(name) || Object.values(renames).includes(name)
      ? `${name}_` : name;

  /** Names in `e` rewritten: locals first, then renamed state variables. */
  const names = (e) =>
    e.replace(/(?<![.\w])([A-Za-z_]\w*)\b/g, (whole, id) => {
      if (locals.has(id)) return localName(id);
      if (unportedVars.has(id)) {
        throw new Unsupported(
          `state variable \`${id}\` (\`${unportedVars.get(id)}\`) is not in the Lean contract ` +
            `\`${contract}\` (Syntax.lean)`,
        );
      }
      return Object.hasOwn(renames, id) ? renames[id] : id;
    });

  const expr = (e, whole = false) => {
    const gap = exprGap(e, leanVars.functions, whole);
    if (gap) throw new Unsupported(gap);
    // `--` opens a Lean comment: a decrement is spelled `−−` (two U+2212)
    return fixTernary(names(expandScientific(e.trim()))).replace(/--/g, "−−");
  };

  const out = [];
  for (const s of statements) {
    if (s.kind === "simple") {
      const req = s.text.match(/^require\s*\(([\s\S]*)\)$/);
      if (req) {
        const cond = splitTopLevel(req[1], ",")?.[0] ?? req[1];
        const { emitted, kept } = dischargeRequire(cond.trim(), params, declared, pushes,
          (path) => growBy1(path, sol.stateVars, sol.structs));
        for (const e of emitted) {
          out.push(e.witness ? names(e.stmt) : expr(e.stmt));
          if (e.witness) witnesses.push(e.witness);
        }
        if (kept.length > 0) out.push(`require(${expr(kept.join(" && "))})`);
        continue;
      }
    }
    out.push(...translate(s));
    if (s.kind === "simple") {
      const d = parseDecl(s.text);
      if (d) declared.add(d.name);
    }
  }

  /** One statement, as the list of Lean statements it becomes. */
  function translate(s) {
    switch (s.kind) {
      case "loop":
        throw new Unsupported("a loop: the translator emits no `/// @custom:key` clauses (the solc front end, `solc_import`, reads them)");
      case "block":
        throw new Unsupported("a bare block `{ … }` is not a statement of the grammar");
      case "if": {
        const block = (ss) => ss.flatMap(translate).map((t) => `${t}; `).join("");
        const thn = `{ ${block(s.thn)}}`;
        return [s.els === null
          ? `if (${expr(s.cond)}) ${thn}`
          : `if (${expr(s.cond)}) ${thn} else { ${block(s.els)}}`];
      }
    }
    const text = s.text;
    if (/\.push\(\)\s*=(?!=)/.test(text)) {
      throw new Unsupported("`b.push() = v` (a push used as a target): the grammar has it, the port does not translate it yet");
    }
    if (/^return\b/.test(text)) {
      throw new Unsupported("`return` ends only a declared function's body (`contract!{ function … }`)");
    }
    if (/^(emit|unchecked)\b/.test(text)) throw new Unsupported(`\`${text.split(/\s/)[0]}\` is not in the fragment`);
    const guard = text.match(/^(require|assert)\s*\(([\s\S]*)\)$/);
    if (guard) {
      const cond = splitTopLevel(guard[2], ",")?.[0] ?? guard[2];
      return [`${guard[1]}(${expr(cond)})`];
    }
    if (/^revert\s*\(/.test(text)) return ["revert()"];
    const del = text.match(/^delete\s+([\s\S]*)$/);
    if (del) return [`delete ${expr(del[1])}`];

    const decl = parseDecl(text);
    if (decl) {
      const ty = structName(leanType(decl.ty));
      const name = localName(decl.name);
      const loc = decl.location === "calldata" ? "memory" : decl.location;
      const head = loc ? `${ty} ${loc} ${name}` : `${ty} ${name}`;
      if (decl.init === undefined) return [head];
      const inc = decl.init.match(/^(\+\+)?\s*([^+]+?)\s*(\+\+)?$/);
      if (inc && (inc[1] || inc[3]) && !(inc[1] && inc[3])) {
        notes.add("`T r = x++;` split into `T r; r = x++;`");
        const target = expr(inc[2]);
        return [head, inc[1] ? `${name} = ++${target}` : `${name} = ${target}++`];
      }
      return [`${head} = ${expr(decl.init, true)}`];
    }

    // An expression statement: `l = r`, `l += r`, `x++`, `b.push(v)`, ….
    const incDec = text.match(/^(?:([\s\S]+?)\s*=\s*)?(\+\+)?\s*([^=+]+?)\s*(\+\+)?$/);
    if (incDec && (incDec[2] || incDec[4]) && !(incDec[2] && incDec[4])) {
      const lhs = incDec[1] ? `${expr(incDec[1])} = ` : "";
      const target = expr(incDec[3]);
      return [incDec[2] ? `${lhs}++${target}` : `${lhs}${target}++`];
    }
    const assign = text.match(/^([^=!<>+\-*/%]+?)\s*([+\-*/%]?=)(?!=)\s*([\s\S]+)$/);
    if (assign) return [`${expr(assign[1])} ${assign[2]} ${expr(assign[3], assign[2] === "=")}`];
    return [expr(text, true)];
  }

  const unconstrained = [...params.keys()].filter((p) => !declared.has(p));
  if (unconstrained.length > 0) {
    throw new Unsupported(
      `parameter(s) ${unconstrained.join(", ")} are not pinned by any require, ` +
        "so no concrete witness is derivable",
    );
  }
  if (witnesses.length > 0) {
    notes.add(`concretized: solkey proves this for all parameters; ported at ${witnesses.join(", ")}`);
  }
  return { statements: out, note: [...notes].join("; ") };
}

// ─────────────────────────── pins and probe ────────────────────────────

const TSV = join(ROOT, "tests/solkey/expected.tsv");

/** The pinned verdicts: `Contract.function` → { status, reason }. */
function readPins() {
  const pins = new Map();
  if (!existsSync(TSV)) return pins;
  for (const line of readFileSync(TSV, "utf8").split("\n")) {
    const [suite, contract, fn, status, , reason] = line.split("\t");
    if (fn) pins.set(`${suite}.${contract}.${fn}`, { status, reason: reason ?? "" });
  }
  return pins;
}

const leanString = (s) => s.replace(/\n/g, " ");

/** `sol[C]{ … }`, one statement per line under `indent`. */
function program(contract, statements, indent) {
  return `sol[${contract}]{\n` +
    statements.map((s) => `${indent}  ${s};`).join("\n") + `\n${indent}}`;
}

/** Lean's name for a function: its own, escaped if it is a keyword. */
const declName = (fn) => (LEAN_KEYWORDS.has(fn) ? `«${fn}»` : fn);

/**
 * Elaborate every obligation of `jobs` (one probe file per contract), and
 * return `Contract.function` → { status, reason }.
 */
async function probe(jobs) {
  const dir = join(ROOT, ".lake/corpus-probe");
  rmSync(dir, { recursive: true, force: true });
  mkdirSync(dir, { recursive: true });
  const results = new Map();

  await Promise.all(jobs.map(({ contract, obligations }) => {
    const lines = [
      "import Solidity.Corpus.Basic",
      "open Solidity Solidity.Corpus Semantics",
      "",
    ];
    const ranges = [];
    let count = lines.length;
    for (const { fn, statements } of obligations) {
      const prog = program(contract, statements, "  ");
      const text = [
        `example : Diamond (State.init ${contract})`, `    ${prog} := by`, `  corpus_decide`,
        `#eval IO.println ("@@PROBE ${fn} " ++ outcome (State.init ${contract})`, `  ${prog})`, "",
      ].join("\n");
      const height = text.split("\n").length;
      ranges.push({ fn, start: count + 1, end: count + 1 + height });
      count += height;
      lines.push(text);
    }
    const file = join(dir, `${contract}.lean`);
    writeFileSync(file, lines.join("\n"));

    return new Promise((resolve, reject) => {
      const child = spawn("lake", ["--quiet", "--no-build", "lean", file,
        "--", "--tstack=131072"], { cwd: ROOT });
      let output = "";
      child.stdout.on("data", (d) => (output += d));
      child.stderr.on("data", (d) => (output += d));
      child.on("error", reject);
      child.on("close", () => {
        const outcomes = new Map();
        for (const m of output.matchAll(/^@@PROBE (\S+) (.+)$/gm)) outcomes.set(m[1], m[2]);
        const errors = new Map();
        let current = null;
        for (const line of output.split("\n")) {
          if (line.startsWith(`${file}:`) || line.startsWith("@@PROBE")) {
            current = null;
            const m = line.slice(file.length + 1).match(/^(\d+):\d+: error(?:\([^)]*\))?: (.*)$/);
            if (!m) continue;
            const at = Number(m[1]);
            const r = ranges.find((x) => x.start <= at && at < x.end);
            if (!r) {
              reject(new Error(`probe ${contract}: an error outside any obligation:\n${line}`));
              return;
            }
            if (!errors.has(r.fn)) errors.set(r.fn, []);
            current = { text: m[2] };
            errors.get(r.fn).push(current);
          } else if (current) {
            current.text += `\n${line}`;
          }
        }
        for (const { fn } of ranges) {
          const errs = (errors.get(fn) || []).map((e) => e.text.trim());
          const outcome = outcomes.get(fn);
          const key = `${contract}.${fn}`;
          const elab = errs.find((e) => !/^Tactic `decide`/.test(e));
          if (elab) {
            results.set(key, { status: "unsupported", reason: leanString(elab.split("\n")[0]) });
          } else if (outcome !== undefined && outcome.startsWith("unresolved")) {
            results.set(key, { status: "unsupported", reason: UNRESOLVED_REASON });
          } else if (outcome === undefined) {
            reject(new Error(`probe ${contract}: no outcome for ${fn}:\n${errs.join("\n")}`));
            return;
          } else if (errs.length === 0 && outcome === "ok") {
            results.set(key, { status: "proved", reason: "" });
          } else if (outcome === "ok") {
            results.set(key, { status: "evaluated", reason: EVALUATED_REASON });
          } else {
            results.set(key, { status: "open", reason: `the typed run from the initial state ends in \`${outcome}\`` });
          }
        }
        resolve();
      });
    });
  }));
  return results;
}

// ─────────────────────────── the imported TestSuite ─────────────────────

/**
 * `TestSuite.sol` of the solkey checkout, which must be the source Lean
 * imported: the sha256 that `tests/solc/TestSuite.ast.json` records.
 * Read the named contract's compiler declarations so file-level/library
 * helpers, multiline headers and modifiers do not distort the row count.
 */
function importedSource() {
  const path = join(SOLKEY, IMPORTED.file);
  const source = readFileSync(path, "utf8");
  const fixture = readFileSync(join(ROOT, "tests/solc/TestSuite.ast.json"), "utf8");
  const pinned = fixture.match(/"sourceSha256":\s*"([0-9a-f]{64})"/)?.[1];
  const actual = createHash("sha256").update(source, "utf8").digest("hex");
  if (actual !== pinned) {
    throw new Error(`${path} has sha256 ${actual}, but tests/solc/TestSuite.ast.json ` +
      `was imported from ${pinned}: point --solkey (or SOLKEY_EXAMPLES) at that ` +
      "checkout, or re-import it with scripts/solc-ast.mjs");
  }
  const contracts = JSON.parse(fixture).ast.nodes.filter(n =>
    n.nodeType === 'ContractDefinition' && n.name === IMPORTED.contract);
  if (contracts.length !== 1) throw new Error('fixture must contain exactly one imported contract');
  const declarations = contracts[0].nodes.filter(n =>
    n.nodeType === 'FunctionDefinition' && n.kind === 'function');
  const functions = declarations.filter(n => ['public', 'external'].includes(n.visibility)).map(n => {
    const doc = typeof n.documentation === 'string' ? n.documentation : n.documentation?.text ?? '';
    return {name:n.name, params:n.parameters.parameters.map(p =>
      ({name:p.name, ty:p.typeDescriptions?.typeString})),
      boxed:/^\s*@custom:key\s+box\s*$/m.test(doc),
      skipped:/^\s*@custom:key\s+skip\s*$/m.test(doc),
      doc:doc.split('\n').filter(l => l.trim() && !/^\s*@custom:key\s+(box|skip)\s*$/.test(l))};
  });
  if (new Set(functions.map(f => f.name)).size !== functions.length)
    throw new Error('imported corpus rows require distinct public function names');
  return {functions, internalCount:declarations.length - functions.length};
}

/** The text of the `info:` pin in `file` whose `#guard_msgs` checks `command`. */
function pinnedInfo(file, command) {
  const src = readFileSync(join(ROOT, file), "utf8");
  const at = src.indexOf(`#guard_msgs in\n${command}`);
  const open = src.lastIndexOf("/--\ninfo: ", at);
  if (at < 0 || open < 0) throw new Error(`${file}: no pinned \`${command}\``);
  return src.slice(open + "/--\ninfo: ".length, src.lastIndexOf("\n-/", at));
}

/**
 * What Lean says of each imported function: `Report.lean`'s pin of
 * `#solkey_obligations` (derived, pending, other), the import's pin of its
 * own report (why a function has no program), and the theorems
 * `Solkey.TestSuite.f.proved` of `Solidity/TestSuite/`, by module.
 */
function readImported() {
  const [head, ...rest] = pinnedInfo("Solidity/TestSuite/Report.lean",
    `#solkey_obligations ${IMPORTED.ns}`).split("\n");
  const counts = head.match(/^(\d+) functions: (\d+) derived, (\d+) pending, (\d+) other$/);
  if (!counts) throw new Error(`Report.lean: unexpected pin \`${head}\``);
  const cut = rest.indexOf("pending:");
  const other = new Map(rest.slice(0, cut).filter(Boolean).map((l) => {
    const [status, name] = l.split(" ");
    return [name, status];
  }));
  const pending = new Set(rest.slice(cut + 1).join(" ").split(/\s+/).filter(Boolean));
  const why = new Map();
  const summary = pinnedInfo("Solidity/Solkey/TestSuite.lean",
    `#eval IO.println (Solidity.Frontend.ImportRow.summary ${IMPORTED.ns}.report)`);
  for (const m of summary.matchAll(/^(\w+) (\w+): (.*)$/gm)) why.set(m[2], m[3]);
  const proved = new Map();
  const refuted = new Map();
  const dir = join(ROOT, "Solidity/TestSuite");
  for (const f of readdirSync(dir).filter((f) => f.endsWith(".lean")).sort()) {
    if (["Problems.lean", "Report.lean", "Suggestions.lean"].includes(f)) continue;
    const src = readFileSync(join(dir, f), "utf8");
    for (const m of src.matchAll(/^(?:theorem|sol_auto_theorem) (?:_root_\.)?Solkey\.TestSuite\.(\S+)\.proved\b/gm)) {
      proved.set(m[1].replace(/^«(.*)»$/, "$1"), `Solidity/TestSuite/${f}`);
    }
    for (const m of src.matchAll(/^theorem Solkey\.TestSuite\.(\S+)\.refuted\b/gm)) {
      refuted.set(m[1].replace(/^«(.*)»$/, "$1"), `Solidity/TestSuite/${f}`);
    }
  }
  return {
    total: Number(counts[1]), derived: Number(counts[2]), pendingCount: Number(counts[3]),
    otherCount: Number(counts[4]), other, pending, why, proved, refuted,
  };
}

/**
 * The rows of the imported `TestSuite`, in the order of the source, with
 * the functions whose corollary `Corpus/TestSuite.lean` states.  Fails when
 * the pins disagree with the source or with each other: a stale pin is
 * re-pinned in Lean (`#guard_msgs`) first, then this script is re-run.
 */
function importedRows({ functions, internalCount: internal }, lean) {
  const where = `${IMPORTED.file} (${functions.length} functions)`;
  // `parseContract` reads the public and external functions; an internal
  // helper is counted by Report.lean, as `internal f` or with the status of
  // an import that failed, so it is counted in the source, not off the pin
  if (functions.length + internal !== lean.total) {
    throw new Error(`${where}: Report.lean counts ${lean.total} functions, ` +
      `${internal} of them internal ` +
      "(is --solkey/SOLKEY_EXAMPLES the checkout TestSuite was imported from?)");
  }
  const rows = [];
  const corollaries = [];
  for (const fn of functions) {
    const modality = fn.skipped ? "skip" : fn.boxed ? "box" : "diamond";
    const note = fn.params.length > 0
      ? `${modality}; for all ${fn.params.map((p) => p.name).join(", ")}`
      : modality;
    const status = lean.other.get(fn.name);
    let row;
    if (status === "skipped") {
      if (!fn.skipped) throw new Error(`${fn.name}: skipped by the import, not tagged skip`);
      row = ["skip", lean.why.get(fn.name) ?? "tagged `@custom:key skip`"];
    } else if (fn.skipped) {
      throw new Error(`${fn.name}: tagged skip, but the import did not skip it`);
    } else if (status === "excluded" || status === "unsupported") {
      if (!lean.why.has(fn.name)) throw new Error(`${fn.name}: ${status}, but the import's pin gives no reason`);
      row = [status, lean.why.get(fn.name)];
    } else if (status === "refuted") {
      const module = lean.refuted.get(fn.name);
      if (!module) throw new Error(`${fn.name}: refuted by Report.lean's pin, but no theorem`);
      row = ["refuted", `\`${IMPORTED.ns}.${fn.name}.refuted\` (\`${module}\`)`];
    } else if (status !== undefined) {
      throw new Error(`Report.lean lists \`${status} ${fn.name}\`: fix it in Lean first`);
    } else if (lean.pending.has(fn.name)) {
      row = DIVERGENT[fn.name] ? ["divergent", DIVERGENT[fn.name]]
        : ["pending", PENDING[fn.name] ?? "not derived yet"];
    } else {
      const module = lean.proved.get(fn.name);
      if (!module) throw new Error(`${fn.name}: derived by Report.lean's pin, but no theorem`);
      row = ["derived", `\`${IMPORTED.ns}.${fn.name}.proved\` (\`${module}\`)`];
      if (fn.params.length === 0) corollaries.push({ fn, modality });
    }
    rows.push([IMPORTED.suite, IMPORTED.contract, fn.name, row[0], note, row[1]]);
  }
  for (const k of [...Object.keys(DIVERGENT), ...Object.keys(PENDING)]) {
    if (!lean.pending.has(k)) {
      throw new Error(`${k}: listed divergent or pending in solkey-port.mjs, ` +
        "but Report.lean does not list it pending");
    }
  }
  const derived = rows.filter((r) => r[3] === "derived").length;
  const pending = rows.filter((r) => ["pending", "divergent"].includes(r[3])).length;
  if (derived !== lean.derived || pending !== lean.pendingCount) {
    throw new Error(`${where}: ${derived} derived and ${pending} pending, ` +
      `Report.lean ${lean.derived} and ${lean.pendingCount}`);
  }
  return { rows, corollaries, internal };
}

/** `Corpus/TestSuite.lean`: each derived obligation with no parameters, at the initial storage. */
function importedModule(corollaries, rows, internal, commit) {
  const scopedCount = rows.filter((r) => ["derived", "refuted", "pending", "divergent"].includes(r[3])).length;
  // Final-corollary checks needed depth 513 for 501 entries and 514 for 502.
  // Retain that observed margin above the table length, with the ordinary default as
  // a floor; this does not change any heartbeat/search budget.
  const lookupDepth = Math.max(512, scopedCount + 12);
  const tally = IMPORTED_STATUSES.map((k) => [k, rows.filter((r) => r[3] === k).length])
    .filter(([, n]) => n > 0).map(([k, n]) => `${n} ${k}`).join(", ");
  const blocks = corollaries.map(({ fn, modality }) => {
    const doc = [
      `solkey \`TestSuite.${fn.name}\` (\`${IMPORTED.file}\`).`,
      ...(fn.doc.length > 0
        ? ["", ...fn.doc.map((l) => l.replace(/-\//g, "- /").replace(/\/-/g, "/ -"))] : []),
    ];
    const [Form, lemma] = modality === "box" ? ["Box", "box_of_proved"] : ["Diamond", "diamond_of_proved"];
    const f = `${IMPORTED.ns}.${declName(fn.name)}`;
    return `/-- ${doc.join("\n")} -/\ntheorem ${declName(fn.name)} :\n` +
      `    Obligation.${Form} (State.init ${IMPORTED.ns}) ${f}.problem :=\n` +
      `  ${lemma} ${f}.proved ${IMPORTED.ns}.initState_wt (by rfl)`;
  });
  // One corollary's axioms, so that `initState_wt`'s are pinned too
  // (`Corpus/Imported.lean` pins the two lemmas', `Report.lean` each theorem's).
  const first = corollaries[0] && declName(corollaries[0].fn.name);
  const axiomsPin = first ? [
    "/-! One corollary's axioms, for those of `initState_wt`: with the pins of",
    "`Corpus/Imported.lean` and `TestSuite/Report.lean`, every corollary here",
    "uses no axiom but Lean's three. -/",
    "",
    "/--",
    `info: 'Solidity.Corpus.TestSuite.${first.replace(/^«(.*)»$/, "$1")}' depends on axioms: ` +
      "[propext, Classical.choice, Quot.sound]",
    "-/",
    "#guard_msgs in",
    `#print axioms ${first}`,
    "",
  ] : [];
  return [
    "import Solidity.Corpus.Imported",
    "import Solidity.TestSuite.Report",
    "",
    "/-!",
    `# solkey \`${IMPORTED.file}\`, derived`,
    "",
    `solkey \`${commit}\`: ${rows.length} obligations (${rows.length + internal} functions, ` +
      `${internal} internal) — ${tally}.`,
    "",
    "Generated by `scripts/solkey-port.mjs`; do not edit by hand.  The",
    "obligations are the imported contract's (`Solidity/Solkey/TestSuite.lean`),",
    "derived by `⊢` in `Solidity/TestSuite/`; each one with no parameters is",
    "stated here at the contract's initial state, over its typed run, the",
    "corpus's form, as a corollary of its theorem (`Corpus/Imported.lean`",
    "says why that state).",
    "The other functions, and why, are the `TestSuite` rows of",
    "`tests/solkey/expected.tsv`; `docs/corpus-parity.md` is the scoreboard.",
    "-/",
    "",
    "namespace Solidity.Corpus.TestSuite",
    "",
    `-- Indexed obligations at the end of the ${scopedCount}-entry table require this lookup depth.`,
    `set_option maxRecDepth ${lookupDepth}`,
    "",
    blocks.join("\n\n"),
    "",
    ...axiomsPin,
    "end Solidity.Corpus.TestSuite",
    "",
  ].join("\n");
}

// ───────────────────────────── emission ─────────────────────────────────

function solkeyCommit() {
  const snapshotRoot = dirname(SOLKEY);
  if (existsSync(join(snapshotRoot, "snapshot.json")))
    return verifySnapshot(snapshotRoot).commit.slice(0, 10);
  try {
    return execFileSync("git", ["-C", SOLKEY, "rev-parse", "--short=10", "HEAD"]).toString().trim();
  } catch {
    return "unknown";
  }
}

/** A reason with its particulars dropped, for counting. */
function reasonClass(reason) {
  if (/^state variable/.test(reason)) {
    return "a state variable the Lean contract does not declare (`Syntax.lean`)";
  }
  if (/^parameter\(s\)/.test(reason)) {
    return "a parameter no `require` pins: solkey proves it for every value";
  }
  return reason;
}

const STATUSES = ["proved", "evaluated", "open", "unsupported", "unported"];

/**
 * Why an `open` run halts, where it has been traced to a statement: what the
 * interpreter does there that solc and solkey do not. For the scoreboard
 * only; the verdict itself is re-derived by `--probe`.
 */
const OPEN_CAUSES = {
  // None since solkey `f2eb3d98eb`: the five rows traced here (a write through
  // a reference to a popped element, `delete` of an array keeping its
  // elements' mapping entries) now run to the end (docs/solc-alignment.md,
  // "Arrays past their end").
};

/** `docs/corpus-parity.md`: the scoreboard, generated from the rows. */
function parityDoc(allRows, internal, commit, tacletRowList = []) {
  const importedRows = allRows.filter((r) => r[1] === IMPORTED.contract);
  const tacletSet = new Set(tacletRowList);
  const rows = allRows.filter((r) => r[1] !== IMPORTED.contract && !tacletSet.has(r));
  const tacletStatuses = IMPORTED_STATUSES.filter((st) => tacletRowList.some((r) => r[3] === st));
  const tacletTable = [
    `| File | ${tacletStatuses.join(" | ")} | total |`,
    `|---|${tacletStatuses.map(() => "---:").join("|")}|---:|`,
    ...TACLETS.files.map((f) => {
      const fr = tacletRowList.filter((r) => r[1] === f);
      return `| \`${f}.sol\` | ${tacletStatuses.map((st) => fr.filter((r) => r[3] === st).length).join(" | ")} | ${fr.length} |`;
    }),
    `| **all** | ${tacletStatuses.map((st) => `**${tacletRowList.filter((r) => r[3] === st).length}**`).join(" | ")} | **${tacletRowList.length}** |`,
  ];
  const byContract = new Map();
  for (const [, contract, , status] of rows) {
    if (!byContract.has(contract)) byContract.set(contract, {});
    const t = byContract.get(contract);
    t[status] = (t[status] || 0) + 1;
  }
  const total = {};
  for (const t of byContract.values()) for (const k of STATUSES) total[k] = (total[k] || 0) + (t[k] || 0);
  const cell = (t, k) => String(t[k] || 0);
  const table = [
    `| Contract | ${STATUSES.join(" | ")} |`,
    `|---|${STATUSES.map(() => "---:").join("|")}|`,
    ...[...byContract].map(([c, t]) => `| ${c} | ${STATUSES.map((k) => cell(t, k)).join(" | ")} |`),
    `| **all** | ${STATUSES.map((k) => `**${total[k]}**`).join(" | ")} |`,
  ];

  const reasons = new Map();
  for (const [, contract, , status, , reason] of rows) {
    if (status !== "unsupported") continue;
    const r = reasonClass(reason);
    if (!reasons.has(r)) reasons.set(r, new Map());
    const m = reasons.get(r);
    m.set(contract, (m.get(contract) || 0) + 1);
  }
  const reasonTable = [
    "| Unsupported because | # | where |",
    "|---|---:|---|",
    ...[...reasons]
      .map(([r, m]) => [r, [...m.values()].reduce((a, b) => a + b, 0), m])
      .sort((a, b) => b[1] - a[1])
      .map(([r, n, m]) =>
        `| ${r.replace(/\|/g, "\\|")} | ${n} | ${[...m].map(([c, k]) => `${c} ${k}`).join(", ")} |`),
  ];

  const open = rows.filter((r) => r[3] === "open")
    .map(([, c, f, , , reason]) =>
      `- \`${c}.${f}\`: ${OPEN_CAUSES[`${c}.${f}`] ?? reason}.`);

  // TestSuite: status by modality, and why the rest is not derived
  const modalityOf = (note) => note.split(";")[0];
  const modalities = ["diamond", "box", "skip"];
  const count = (st, mo) => importedRows.filter((r) => r[3] === st && (!mo || modalityOf(r[4]) === mo)).length;
  const importedTable = [
    `| | ${modalities.join(" | ")} | total |`,
    `|---|${modalities.map(() => "---:").join("|")}|---:|`,
    ...IMPORTED_STATUSES.filter((st) => count(st) > 0).map((st) =>
      `| ${st} | ${modalities.map((mo) => count(st, mo)).join(" | ")} | ${count(st)} |`),
    `| **all** | ${modalities.map((mo) => `**${importedRows.filter((r) => modalityOf(r[4]) === mo).length}**`).join(" | ")} | **${importedRows.length}** |`,
  ];
  const notDerived = new Map();
  for (const [, , f, status, , reason] of importedRows) {
    if (status === "derived") continue;
    const key = `${status}\t${reason.replace(/^[\w.]+\.sol:\d+: /, "")}`;
    if (!notDerived.has(key)) notDerived.set(key, []);
    notDerived.get(key).push(f);
  }
  const notDerivedTable = [
    "| Status | Because | # | functions |",
    "|---|---|---:|---|",
    ...[...notDerived].sort((a, b) => b[1].length - a[1].length).map(([key, fs]) => {
      const [status, reason] = key.split("\t");
      const names = fs.length > 6 ? `${fs.slice(0, 3).map((f) => `\`${f}\``).join(", ")}, …` : fs.map((f) => `\`${f}\``).join(", ");
      return `| ${status} | ${reason.replace(/\|/g, "\\|")} | ${fs.length} | ${names} |`;
    }),
  ];

  return [
    "# solkey corpus parity",
    "",
    `Generated by \`scripts/solkey-port.mjs\` from solkey \`${commit}\`; do not edit by`,
    "hand. One row per solkey obligation is in `tests/solkey/expected.tsv`;",
    "`scripts/check-corpus.sh` diffs it, the corpus modules and this page against",
    "what the generator writes.",
    "",
    "## TestSuite, by `⊢`",
    "",
    "`TestSuite.sol` is imported from solc's AST (`Solidity/Solkey/TestSuite.lean`),",
    "its obligations are stated as solkey states them, under `wt(storage)`",
    "(`Calculus/Problem.lean`), and derived by `⊢` in `Solidity/TestSuite/`; the",
    "statuses are read off `Solidity/TestSuite/Report.lean`'s pin, and",
    "`scripts/check-testsuite.sh` checks the parity with solkey's",
    "`testSuiteFunctions` (every public or external function not tagged skip;",
    "an internal helper has no obligation, so the table's",
    `${importedRows.length} rows are the ${importedRows.length + internal} functions but the ${internal} internal ones):`,
    "",
    "- **derived**: `Solkey.TestSuite.f.proved : ⊢ Solkey.TestSuite.f.problem`, with no",
    "  axiom but Lean's three; with no parameters, also stated at the initial",
    "  storage in `Solidity/Corpus/TestSuite.lean`;",
    "- **refuted**: stated, and false in the model: a certified counterexample",
    "  refutes it (`sol_refute`), a theorem `¬ (⊢ problem)`;",
    "- **pending**: stated, not derived yet;",
    "- **divergent**: stated, and false in the model, for the reason below;",
    "- **excluded**: no program: the model cannot hold its contract;",
    "- **unsupported**: no program: the import's printer or grammar lacks the form;",
    "- **skip**: tagged `@custom:key skip`, as solkey skips it.",
    "",
    ...importedTable,
    "",
    "Not derived, by reason:",
    "",
    ...notDerivedTable,
    "",
    "## taclets/, by `⊢`",
    "",
    "solkey's `taclets/` directory (one contract per theme file) is imported the same",
    "way from the snapshot `tests/migration/solkey-taclets/solkey`, each file as",
    "`Solkey.Taclets.<File>` (`Solidity/Solkey/Taclets/`).  The statuses are those",
    "above, read off `Solidity/Taclets/<File>/Report.lean` where a step has derived",
    "the file, else `pending`; the goal is `Solidity.Goals.solkeyTacletsDerived`",
    "(`Solidity/Goals/SolkeyTaclets.lean`). The two settled `Storage` specifications",
    "are checked by Lean through the Lake cache-isolation wrapper against their",
    "named theorems in `Solidity/Taclets/Storage/Settled.lean` and `DerivedSpec.lean`.",
    "Other specified rows remain pending when their evidence is not resolved here.",
    "`scripts/check-testsuite.sh` invokes this generator, so its audit requires Lean",
    "and runs these checks through the same Lake cache-isolation wrapper.",
    "",
    ...tacletTable,
    "",
    "## The other suites",
    "",
    "Handwritten `.key` problems listed as proved cite their typed theorem. The generated",
    "`SolidityCorpus.lean` imports each evidence module and checks every theorem reference.",
    "These are kernel proofs of the stated abstract problem, not source-runner or EVM results.",
    "",
    "The obligation form of the translated suites (solkey's `⟨ f() ⟩ true` at",
    "the contract's initial store) and their statuses are explained in",
    "`Solidity/Corpus/Basic.lean` and the script's header; `--probe` re-derives",
    "their verdicts:",
    "",
    "- **proved**: a theorem, checked by the kernel;",
    "- **evaluated**: the typed run ends normally, but the kernel does not",
    "  decide it, so it is pinned by `#eval`;",
    "- **open**: solkey proves it, the typed run from the initial state does",
    "  not end normally (pinned by `#eval`);",
    "- **unsupported**: no obligation, for the reason below;",
    "- **unported**: a `.key` problem the removed untyped layer had",
    "  hand-written, not yet re-derived.",
    "",
    "### By contract",
    "",
    ...table,
    "",
    "### Open",
    "",
    ...(open.length > 0 ? open : ["None."]),
    "",
    "### Unsupported, by reason",
    "",
    ...reasonTable,
    "",
  ].join("\n");
}

async function main() {
  const lean = leanContracts();
  const commit = solkeyCommit();
  const pins = readPins();
  const rows = [];
  const perContract = [];

  // TestSuite: read off Lean's pins, not translated; checked first, as it is cheap.
  const imported = importedRows(importedSource(), readImported());
  const taclets = TACLETS.files.flatMap(tacletRows);

  for (const { file, suite } of CONTRACTS) {
    const contract = basename(file, ".sol");
    const sol = parseContract(readFileSync(join(SOLKEY, file), "utf8"));
    const { functions, stateVars } = sol;
    const leanVars = lean[contract];
    if (!leanVars) throw new Error(`no contract ${contract} in Syntax/Contract.lean`);
    const renames = RENAMES[contract] || {};
    const unportedVars = new Map(
      [...stateVars].filter(([n]) => !leanVars.has(Object.hasOwn(renames, n) ? renames[n] : n)),
    );

    const entries = [];
    for (const fn of functions) {
      const key = `${contract}.${fn.name}`;
      if (UNSUPPORTED[key]) {
        entries.push({ fn, status: "unsupported", note: "", reason: UNSUPPORTED[key] });
        continue;
      }
      try {
        const { statements, note } = translateFunction(fn, contract, sol, leanVars, unportedVars);
        entries.push({ fn, statements, note });
      } catch (error) {
        if (!(error instanceof Unsupported)) throw error;
        entries.push({ fn, status: "unsupported", note: "", reason: error.message });
      }
    }
    perContract.push({ file, suite, contract, entries });
  }

  let verdicts;
  if (PROBE) {
    verdicts = await probe(perContract.map(({ contract, entries }) => ({
      contract,
      obligations: entries.filter((e) => e.statements).map((e) => ({
        fn: e.fn.name, statements: e.statements,
      })),
    })));
  }

  const corpusDir = join(OUT, "Solidity/Corpus");
  mkdirSync(corpusDir, { recursive: true });
  const modules = ["Solidity.Corpus.Basic", "Solidity.Corpus.Imported", "Solidity.Corpus.TestSuite",
    "Solidity.Corpus.Taclets"];
  // hand-written, so carried over to a scratch `--out`, which check-corpus.sh compares
  if (resolve(OUT) !== resolve(ROOT))
    copyFileSync(join(ROOT, "Solidity/Corpus/Taclets.lean"), join(corpusDir, "Taclets.lean"));

  rows.push(...imported.rows, ...taclets);
  writeFileSync(join(corpusDir, `${IMPORTED.contract}.lean`),
    importedModule(imported.corollaries, imported.rows, imported.internal, commit));

  for (const { file, suite, contract, entries } of perContract) {
    const blocks = [];
    const tally = {};
    for (const e of entries) {
      if (e.statements) {
        const v = PROBE
          ? verdicts.get(`${contract}.${e.fn.name}`)
          : pins.get(`${suite}.${contract}.${e.fn.name}`) ?? { status: "pending", reason: "" };
        e.status = v.status === "unsupported" && !PROBE && !v.reason ? "pending" : v.status;
        e.reason = v.reason || (e.status === "proved" ? "kernel-checked concrete run" : "");
      }
      tally[e.status] = (tally[e.status] || 0) + 1;
      rows.push([suite, contract, e.fn.name, e.status, e.note, e.reason]);
      if (!e.statements || !["proved", "evaluated", "open"].includes(e.status)) continue;

      const doc = [
        `solkey \`${contract}.${e.fn.name}\` (\`${file}\`).`,
        ...(e.fn.doc.length > 0 ? ["", ...e.fn.doc.map((l) => l.replace(/-\//g, "- /").replace(/\/-/g, "/ -"))] : []),
        ...(e.note ? ["", `${e.note}.`] : []),
        ...(e.fn.boxed
          ? ["", "solkey tags this `@custom:key box`; the port makes its assumptions true",
             "instead, so the diamond also proves that it does not revert."]
          : []),
      ];
      const prog = program(contract, e.statements, "    ");
      if (e.status === "proved") {
        blocks.push(
          `/-- ${doc.join("\n")} -/\ntheorem ${declName(e.fn.name)} :\n` +
            `    Diamond (State.init ${contract})\n    ${prog} := by\n  corpus_decide`,
        );
      } else {
        const why = e.status === "evaluated"
          ? "The typed run ends normally, but the kernel does not decide it; the run is pinned instead."
          : "solkey proves this; the typed run from the initial state does not end normally.";
        blocks.push(
          `/-! ${doc.join("\n")}\n\n${why} -/\n\n` +
            `/-- info: "${e.status === "evaluated" ? "ok" : e.reason.match(/`(\w+)`/)[1]}" -/\n` +
            `#guard_msgs in\n#eval outcome (State.init ${contract})\n  ${program(contract, e.statements, "  ")}`,
        );
      }
    }

    const summary = Object.entries(tally).map(([k, n]) => `${n} ${k}`).join(", ");
    const moduleName = `Solidity.Corpus.${contract}`;
    modules.push(moduleName);
    writeFileSync(
      join(corpusDir, `${contract}.lean`),
      [
        "import Solidity.Corpus.Basic",
        "",
        "/-!",
        `# solkey \`${file}\`, ported`,
        "",
        `solkey \`${commit}\`: ${entries.length} functions — ${summary}.`,
        "",
        "Generated by `scripts/solkey-port.mjs`; do not edit by hand. Each",
        "function is `Diamond (State.init C) sol[C]{ body }`, solkey's",
        "`⟨ f() ⟩ true` over the typed run from the contract's initial state",
        "(`Corpus/Basic.lean` says why this form):",
        "a theorem where the kernel decides it, an `#eval` pin where it does",
        "not or the typed run does not end normally.  The",
        "functions with no obligation, and why, are the `unsupported` rows of",
        "`tests/solkey/expected.tsv`; `docs/corpus-parity.md` is the scoreboard.",
        "-/",
        "",
        `namespace Solidity.Corpus.${contract}`,
        "",
        "open Semantics",
        "",
        blocks.join("\n\n"),
        "",
        `end Solidity.Corpus.${contract}`,
        "",
      ].join("\n"),
    );
  }

  // Every problem-bearing `.key` input is inventoried; a row need not be proved.
  const problemFiles = new Set();
  const keyProofs = [];
  for (const { contract, suite, dir, ported, unported, reason, defaultStatus } of KEY_SUITES) {
    const problems = readdirSync(join(SOLKEY, dir))
      .filter((f) => f.endsWith(".key"))
      .map((f) => basename(f, ".key"))
      .filter((name) => readFileSync(join(SOLKEY, dir, `${name}.key`), "utf8").includes("\\problem"))
      .sort();
    for (const name of problems) {
      problemFiles.add(relative(dirname(SOLKEY), join(SOLKEY, dir, `${name}.key`)));
      if (ported[name]) {
        const [fn, example, proofPath = "Examples/Tactics/Net.lean"] = ported[name];
        const proofModule = "Solidity." + proofPath.replace(/\.lean$/, "").replaceAll("/", ".");
        if (!modules.includes(proofModule)) modules.push(proofModule);
        keyProofs.push(`Solidity.Examples.Tactics.${example}`);
        rows.push([suite, contract, fn, "proved", `solkey ${name}.key`,
                   `\`${proofPath}\` \`${example}\``]);
      } else if (unported[name]) {
        rows.push([suite, contract, unported[name], "unported", `solkey ${name}.key`, UNPORTED_REASON]);
      } else {
        rows.push([suite, contract, name.replace(/-/g, "_"), defaultStatus ?? "unsupported",
          `solkey ${dir}/${name}.key`, reason(name)]);
      }
    }
  }
  const snapshotRoot = dirname(SOLKEY);
  if (existsSync(join(snapshotRoot, "snapshot.json"))) {
    const expected = verifySnapshot(snapshotRoot).files.filter(f => f.path.endsWith('.key') &&
      (f.path.startsWith('keyext.solidity.examples/') ||
       f.path.startsWith('keyext.solidity.core/src/test/resources/org/key_project/solidity/examples/')) &&
      readFileSync(join(snapshotRoot, f.path), 'utf8').includes('\\problem')).map(f => f.path);
    const missing = expected.filter(p => !problemFiles.has(p));
    const extra = [...problemFiles].filter(p => !expected.includes(p));
    if (missing.length || extra.length)
      throw new Error(`KeY problem inventory drift: missing ${missing.join(', ') || '-'}; extra ${extra.join(', ') || '-'}`);
  }

  writeFileSync(join(OUT, "SolidityCorpus.lean"),
    "-- The root of the `SolidityCorpus` library: solkey's example suites, ported\n" +
    "-- by `scripts/solkey-port.mjs` (generated; do not edit).\n" +
    modules.map((m) => `import ${m}`).join("\n") + "\n\n" +
    "-- Handwritten .key proof mappings are checked by this library too.\n" +
    keyProofs.map((n) => `#check ${n}`).join("\n") + "\n");

  mkdirSync(join(OUT, "tests/solkey"), { recursive: true });
  writeFileSync(join(OUT, "tests/solkey/expected.tsv"),
    rows.map((row) => row.join("\t")).join("\n") + "\n");

  mkdirSync(join(OUT, "docs"), { recursive: true });
  writeFileSync(join(OUT, "docs/corpus-parity.md"), parityDoc(rows, imported.internal, commit, taclets));

  const tally = rows.reduce((acc, [, , , status]) => {
    acc[status] = (acc[status] || 0) + 1;
    return acc;
  }, {});
  console.log(`solkey ${commit}: ${rows.length} obligations:`, tally);
}

// ─────────────────────────── the imported taclets/ ──────────────────────

/**
 * solkey's `keyext.solidity.examples/taclets/` (one contract per theme file,
 * named after it), imported like `TestSuite.sol` (`Solidity/Solkey/Taclets/<File>.lean`)
 * from the snapshot `tests/migration/solkey-taclets/solkey` (`taclets-snapshot`
 * below), never from the checkout. A file's rows are read off three pins:
 * the fixture's functions (each source must be the snapshot's), the
 * import's summary (`unsupported`, `excluded`, `skipped`, with the reason), and,
 * once a step derives the file, `Solidity/Taclets/<File>/Report.lean`'s
 * `#solkey_obligations` with the theorems of `Solidity/Taclets/<File>/` and
 * `Solidity/Taclets/Remaining/`.  A file
 * with no report yet has every stated obligation `pending`. Named settled Storage
 * specifications are checked by Lean after rebuilding their evidence modules.
 */
const TACLETS = {
  snapshot: "tests/migration/solkey-taclets/solkey", ast: "tests/migration/solkey-taclets/ast",
  suite: "taclets",
  files: ["Calls", "EvaluationOrder", "Expressions", "Loops", "Memory", "Modifiers",
    "NestedArrays", "Payments", "RequireAssert", "Storage", "StorageArrays"],
};

/** Specified functions whose obligation `spec[N]{f}` does not elaborate: no goal conjunct. */
const TACLET_GAPS = {
  "Calls.specQuantifierOverEnumRange": "an empty body: no function of the imported contract, so `spec[N]{f}` does not elaborate",
  "Calls.specQuantifierOverTypeRange": "an empty body: no function of the imported contract, so `spec[N]{f}` does not elaborate",
};

/** Settled specification obligations use names outside the generated problem namespace. */
const TACLET_SPECS = new Set([
  "Storage.specArrayOfMappingsElement",
  "Storage.specExistsWitnessBoundedByLength",
]);

/** Run the evidence check through the Lake cache-isolation wrapper. */
let tacletSpecsChecked = false;
function checkTacletSpecs() {
  if (tacletSpecsChecked) return;
  execFileSync("python3", ["-B", "scripts/coord-tools/lake-cache-isolate.py", "step",
    "--target", "Solidity.Taclets.Storage.Settled", "--", process.execPath,
    fileURLToPath(import.meta.url), "__check-taclet-specs"],
    { cwd: ROOT, stdio: "pipe", maxBuffer: 64 * 1024 * 1024 });
  tacletSpecsChecked = true;
}

/** Build the evidence and check both types and their axiom dependencies. */
function checkTacletSpecsLean() {
  const names = [...TACLET_SPECS].map((key) => key.split(".")[1]);
  // Settled imports DerivedSpec; Lake checks the source and dependency freshness first.
  execFileSync("lake", ["--quiet", "build", "Solidity.Taclets.Storage.Settled"],
    { cwd: ROOT, stdio: "pipe", maxBuffer: 64 * 1024 * 1024 });
  const dir = mkdtempSync(join(tmpdir(), "solkey-spec-check-"));
  try {
    const path = join(dir, "SpecCheck.lean");
    const prefix = "Solidity.Taclets.Storage.";
    const checks = names.flatMap((name) => [
      `example : ⊢ spec[Solkey.Taclets.Storage]{${name}} := ${prefix}${name}`,
      `#print axioms ${prefix}${name}`,
    ]);
    writeFileSync(path, ["import Solidity.Taclets.Storage.Settled", "open Solidity", "open scoped Scoped", ...checks, ""].join("\n"));
    const output = execFileSync("lake", ["env", "lean", path],
      { cwd: ROOT, encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
    const allowed = new Set(["propext", "Classical.choice", "Quot.sound"]);
    for (const name of names) {
      const full = prefix + name;
      const line = output.split("\n").find((l) => l.startsWith(`'${full}' `));
      const match = line?.match(/ depends on axioms: \[([^\]]*)\]$/);
      if (!line || (!match && !line.endsWith("does not depend on any axioms")) ||
          (match && match[1].split(",").map((a) => a.trim()).filter(Boolean).some((a) => !allowed.has(a))))
        throw new Error(`${full}: missing or untrusted axiom report from Lean`);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/** The public functions of `taclets/<file>.sol`, from its fixture, with their Lean names and tags. */
function tacletFunctions(file) {
  const manifest = verifySnapshot(join(ROOT, TACLETS.snapshot));
  const path = `keyext.solidity.examples/taclets/${file}.sol`;
  const entry = manifest.files.find((f) => f.path === path);
  if (!entry) throw new Error(`${path} is not in the taclets snapshot`);
  ensureFixture(file); // generated, not committed (scripts/ci/taclets-fixtures.mjs)
  const fixture = JSON.parse(readFileSync(join(ROOT, TACLETS.ast, `${file}.ast.json`), "utf8"));
  if (fixture.header.sourceSha256 !== entry.sha256 || fixture.header.solkeyCommit !== manifest.commit)
    throw new Error(`${TACLETS.ast}/${file}.ast.json was not imported from the snapshot's ${path}: re-run scripts/solc-ast.mjs`);
  const contracts = fixture.ast.nodes.filter((n) => n.nodeType === "ContractDefinition" && n.name === file);
  if (contracts.length !== 1) throw new Error(`${file}.sol must declare exactly one contract ${file}`);
  const decls = contracts[0].nodes.filter((n) => n.nodeType === "FunctionDefinition" && n.kind === "function");
  const cdoc = contracts[0].documentation;
  const cspec = /^\s*@custom:key\s+(invariant|requires|ensures)\b/m.test(typeof cdoc === "string" ? cdoc : cdoc?.text ?? "");
  const uses = new Map();
  for (const d of decls) uses.set(d.name, (uses.get(d.name) ?? 0) + 1);
  const functions = decls.filter((n) => ["public", "external"].includes(n.visibility)).map((n) => {
    const doc = typeof n.documentation === "string" ? n.documentation : n.documentation?.text ?? "";
    const tags = [...doc.matchAll(/^\s*@custom:key\s+(\w+)/gm)].map((m) => m[1]);
    const modality = tags.includes("skip") ? "skip"
      : cspec || tags.some((t) => ["requires", "ensures", "invariant"].includes(t)) ? "specified"
      : tags.includes("box") ? "box" : "diamond";
    // an overloaded name is the import's `name__solc<id>`
    const lean = uses.get(n.name) > 1 ? `${n.name}__solc${n.id}` : n.name;
    return { name: n.name, lean, modality, params: n.parameters.parameters.map((p) => p.name) };
  });
  return { functions, internal: decls.length - functions.length, commit: manifest.commit };
}

/** The rows of `taclets/<file>.sol`, checked against the import's summary pin and the report's. */
function tacletRows(file) {
  const { functions, internal } = tacletFunctions(file);
  const ns = `Solkey.Taclets.${file}`;
  const summary = pinnedInfo(`Solidity/Solkey/Taclets/${file}.lean`,
    `#eval IO.println (Solidity.Frontend.ImportRow.summary ${ns}.report)`);
  const head = summary.split("\n")[0].match(/^(\d+) functions \(([^)]*)\)/);
  if (!head) throw new Error(`${file}: unexpected import summary \`${summary.split("\n")[0]}\``);
  const tally = Object.fromEntries(head[2].split(", ").map((x) => x.split(" ").reverse()));
  const mine = (k) => functions.filter((f) => f.modality === k).length;
  for (const k of ["diamond", "box", "skip", "specified"]) {
    if (Number(tally[k] ?? 0) !== mine(k))
      throw new Error(`${file}: the import counts ${tally[k] ?? 0} ${k}, the fixture's tags ${mine(k)}`);
  }
  if (Number(head[1]) !== functions.length + internal || Number(tally.internal ?? 0) !== internal)
    throw new Error(`${file}: the import counts ${head[1]} functions, ${tally.internal ?? 0} internal`);
  const why = new Map();
  for (const m of summary.matchAll(/^(\w+) (\w+): (.*)$/gm)) why.set(m[2], [m[1], m[3]]);
  const reportPath = `Solidity/Taclets/${file}/Report.lean`;
  let lean = null;
  if (existsSync(join(ROOT, reportPath))) {
    const [first, ...rest] = pinnedInfo(reportPath, `#solkey_obligations ${ns}`).split("\n");
    const counts = first.match(/^(\d+) functions: (\d+) derived, (\d+) pending, (\d+) other$/);
    if (!counts) throw new Error(`${reportPath}: unexpected pin \`${first}\``);
    const cut = rest.indexOf("pending:");
    const other = new Map(rest.slice(0, cut).filter(Boolean).map((l) => l.split(" ").reverse()));
    const pending = new Set(rest.slice(cut + 1).join(" ").split(/\s+/).filter(Boolean));
    const proved = new Map();
    const refuted = new Map();
    // a file's later proofs are under `Remaining/`, which its report imports
    const sources = [file, "Remaining"].flatMap((d) =>
      readdirSync(join(ROOT, "Solidity/Taclets", d), { recursive: true })
        .filter((f) => f.endsWith(".lean")).sort().map((f) => `Solidity/Taclets/${d}/${f}`));
    for (const f of sources) {
      const src = readFileSync(join(ROOT, f), "utf8");
      for (const m of src.matchAll(new RegExp(`^(?:sol_auto_)?theorem (?:_root_\\.)?${ns.replace(/\./g, "\\.")}\\.(\\S+)\\.(proved|refuted)\\b`, "gm")))
        (m[2] === "proved" ? proved : refuted).set(m[1].replace(/^«(.*)»$/, "$1"), f);
    }
    lean = { total: Number(counts[1]), derived: Number(counts[2]), pendingCount: Number(counts[3]),
      other, pending, proved, refuted };
    if (lean.total !== functions.length + internal)
      throw new Error(`${reportPath} counts ${lean.total} functions, the fixture ${functions.length + internal}`);
  }
  const rows = [];
  for (const fn of functions) {
    const note = fn.params.length ? `${fn.modality}; for all ${fn.params.join(", ")}` : fn.modality;
    const imported = why.get(fn.lean);
    let row;
    if (fn.modality === "skip") {
      if (imported?.[0] !== "skipped") throw new Error(`${file}.${fn.name}: tagged skip, but the import did not skip it`);
      row = ["skip", imported[1]];
    } else if (imported) {
      if (!["unsupported", "excluded"].includes(imported[0]))
        throw new Error(`${file}.${fn.name}: the import ${imported[0]} it`);
      row = [imported[0], imported[1]];
    } else if (TACLET_GAPS[`${file}.${fn.lean}`]) {
      row = ["unsupported", TACLET_GAPS[`${file}.${fn.lean}`]];
    } else if (!lean) {
      row = ["pending", `no \`Solidity/Taclets/${file}/Report.lean\` yet`];
    } else if (lean.other.get(fn.lean) === "specified" && TACLET_SPECS.has(`${file}.${fn.lean}`)) {
      checkTacletSpecs();
      row = ["derived", ""];
    } else if (lean.pending.has(fn.lean) || lean.other.get(fn.lean) === "specified") {
      row = ["pending", lean.pending.has(fn.lean) ? "not derived yet" : "specified: `spec[N]{f}` not derived yet"];
    } else if (lean.other.get(fn.lean) === "refuted") {
      const module = lean.refuted.get(fn.lean);
      if (!module) throw new Error(`${file}.${fn.name}: refuted by the report's pin, but no theorem`);
      row = ["refuted", `\`${ns}.${fn.lean}.refuted\` (\`${module}\`)`];
    } else if (lean.other.has(fn.lean)) {
      throw new Error(`${reportPath} lists \`${lean.other.get(fn.lean)} ${fn.lean}\`: fix it in Lean first`);
    } else {
      const module = lean.proved.get(fn.lean);
      if (!module) throw new Error(`${file}.${fn.name}: derived by the report's pin, but no theorem`);
      row = ["derived", `\`${ns}.${fn.lean}.proved\` (\`${module}\`)`];
    }
    // The checked theorem name is omitted from derived and refuted rows to keep
    // the table under the hygiene size limit as files are derived.
    rows.push([TACLETS.suite, file, fn.lean, row[0], note,
      ["skip", "unsupported", "excluded"].includes(row[0]) ? row[1] : ""]);
  }
  if (lean) {
    const n = (st) => rows.filter((r) => r[3] === st).length;
    const specifiedDerived = rows.filter (r => r[3] === "derived" && lean.other.get(r[2]) === "specified").length;
    if (n("derived") - specifiedDerived !== lean.derived)
      throw new Error(`${file}: ${n("derived") - specifiedDerived} report-derived, ${reportPath} ${lean.derived}`);
    const pinnedRefuted = [...lean.other.values()].filter(status => status === "refuted").length;
    if (n("refuted") !== pinnedRefuted)
      throw new Error(`${file}: ${n("refuted")} refuted, ${reportPath} ${pinnedRefuted}`);
  }
  return rows;
}

// ─────────────────────────── the taclets/ snapshot ─────────────────────

/**
 * `taclets-snapshot <repo> <revision> <out>`: freeze solkey's
 * `keyext.solidity.examples/taclets/` (its `.sol` files and `README.md`) and
 * the compiler's Gradle pin at `revision`, in the format of
 * `solkey-migration.mjs snapshot` (`snapshot.json` with each file's SHA-256,
 * `<out>.pin.json` with the manifest's), so `solkey-migration.mjs verify <out>`
 * checks it.  The scope is narrower than the inventory snapshot's
 * (`tests/migration/solkey`), which it neither reads nor re-pins.  Immutable as
 * that one: the same revision verifies and is reused; another is refused.
 */
function tacletsSnapshot(repo, revision, destination) {
  const git = (a) => execFileSync("git", ["-C", repo, ...a], { maxBuffer: 64 * 1024 * 1024 });
  const commit = git(["rev-parse", "--verify", `${revision}^{commit}`]).toString().trim();
  const files = git(["ls-tree", "-r", "--name-only", commit]).toString().trim().split("\n").filter((p) =>
    /^keyext\.solidity\.examples\/taclets\/[^/]+\.sol$/.test(p) ||
    p === "keyext.solidity.examples/taclets/README.md" || p === "keyext.solidity.core/build.gradle");
  if (existsSync(join(destination, "snapshot.json"))) {
    const existing = verifySnapshot(destination);
    if (existing.commit !== commit) throw new Error("taclets snapshot already pins another revision");
    if (JSON.stringify(existing.files.map((f) => f.path)) !== JSON.stringify(files))
      throw new Error("taclets snapshot file scope changed");
    return existing;
  }
  if (existsSync(destination) && readdirSync(destination).length) throw new Error("snapshot destination must be empty");
  const sha = (b) => createHash("sha256").update(b).digest("hex");
  const entries = [];
  for (const path of files) {
    const bytes = git(["show", `${commit}:${path}`]);
    mkdirSync(dirname(join(destination, path)), { recursive: true });
    writeFileSync(join(destination, path), bytes);
    entries.push({ path, sha256: sha(bytes), bytes: bytes.length });
  }
  writeFileSync(join(destination, "snapshot.json"),
    JSON.stringify({ version: 1, commit, files: entries }, null, 2) + "\n");
  writeFileSync(destination + ".pin.json", JSON.stringify({ commit,
    manifestSha256: sha(readFileSync(join(destination, "snapshot.json"))) }, null, 2) + "\n");
  return verifySnapshot(destination);
}

if (args[0] === "__check-taclet-specs") {
  try { checkTacletSpecsLean(); }
  catch (error) { console.error(error.message); process.exitCode = 1; }
} else if (args[0] === "taclets-snapshot") {
  const [repo = join(ROOT, "../solkey"), revision = "HEAD",
    out = join(ROOT, "tests/migration/solkey-taclets/solkey")] = args.slice(1);
  try {
    const m = tacletsSnapshot(repo, revision, out);
    console.log(`${m.commit}: ${m.files.length} files`);
  } catch (error) {
    console.error(error.message);
    process.exit(2);
  }
} else main().catch((error) => {
  console.error(error.message);
  process.exit(1);
});
