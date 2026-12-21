#!/usr/bin/env node
/**
 * taclets-fixtures — the solc AST fixtures of solkey's `taclets/`, generated, never committed.
 *
 * `Solidity/Solkey/Taclets/<File>.lean` imports `tests/migration/solkey-taclets/ast/<File>.ast.json`
 * (`solc_import … hash 0x…`); the fixtures are over the hygiene size limit, so they stay out of
 * Git (`ast/.gitignore`) and come from this generator, which each importing module runs while it
 * elaborates (`run_cmd`), so a plain `lake build` (and CI's) makes them with no manual step.
 *
 * For each file whose fixture is missing, or whose FNV-1a 64 hash is not the literal its module
 * names, it:
 *   1. verifies the committed snapshot `tests/migration/solkey-taclets/solkey` (SHA-256 per file,
 *      `solkey.pin.json`; `scripts/solkey-migration.mjs verify`);
 *   2. fetches the pinned soljson 0.8.34 into a cache (`$SOLJSON_CACHE`, else
 *      `.lake/soljson`) from binaries.soliditylang.org, and checks its SHA-256;
 *   3. runs `scripts/solc-ast.mjs` on the snapshot's source (which checks the SHA-256 again and
 *      leaves the module's hash literal alone), writes the fixture atomically, and fails unless
 *      its hash is the module's literal: a different fixture is refused, never pinned.
 * soljson 0.8.34 is the compiler the other solkey fixtures use; solkey `664dd69818` pins 0.8.39,
 * which `solc-ast.mjs` does not admit (`docs/solkey-migration.md`, "The taclets/ snapshot").
 *
 * Usage: node scripts/ci/taclets-fixtures.mjs [File...]   (default: every snapshot file)
 */
import { readFileSync, existsSync, mkdirSync, renameSync, rmSync } from "node:fs";
import { join, dirname, resolve } from "node:path";
import { createHash } from "node:crypto";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { verifySnapshot } from "../solkey-migration.mjs";
import { compileFixture } from "../solc-ast.mjs";

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "../..");
const SNAPSHOT = join(ROOT, "tests/migration/solkey-taclets/solkey");
const AST = join(ROOT, "tests/migration/solkey-taclets/ast");
const SOLJSON = "soljson-v0.8.34+commit.80d5c536.js";
const SOLJSON_SHA = "c8649f8d57f81b3244c7d2dd662efc0620d1ae296f623b347a2c616a6cfd11d8";
const sha256 = (b) => createHash("sha256").update(b).digest("hex");

function fnv(data) {
  let h = 0xcbf29ce484222325n;
  for (const b of data) h = ((h ^ BigInt(b)) * 0x100000001b3n) & 0xffffffffffffffffn;
  return h;
}

/** The hash literal of `file`'s import. */
function pinned(file) {
  const src = readFileSync(join(ROOT, "Solidity/Solkey/Taclets", `${file}.lean`), "utf8");
  const m = src.match(new RegExp(`solc_import "[^"]*/${file}\\.ast\\.json" hash (0x[0-9a-fA-F_]+)`));
  if (!m) throw new Error(`Solidity/Solkey/Taclets/${file}.lean names no fixture hash`);
  return BigInt(m[1].replaceAll("_", ""));
}

function soljson() {
  const dir = resolve(process.env.SOLJSON_CACHE || join(ROOT, ".lake/soljson"));
  const path = join(dir, SOLJSON);
  if (existsSync(path) && sha256(readFileSync(path)) === SOLJSON_SHA) return path;
  mkdirSync(dir, { recursive: true });
  const tmp = `${path}.${process.pid}.tmp`;
  execFileSync("curl", ["-fsSL", "--retry", "3", "-o", tmp, `https://binaries.soliditylang.org/bin/${SOLJSON}`]);
  if (sha256(readFileSync(tmp)) !== SOLJSON_SHA) {
    rmSync(tmp, { force: true });
    throw new Error(`${SOLJSON} does not have the pinned sha256 ${SOLJSON_SHA}`);
  }
  renameSync(tmp, path);
  return path;
}

export function ensureFixture(file) {
  const out = join(AST, `${file}.ast.json`);
  const want = pinned(file);
  if (existsSync(out) && fnv(readFileSync(out)) === want) return false;
  const manifest = verifySnapshot(SNAPSHOT);
  const source = `keyext.solidity.examples/taclets/${file}.sol`;
  if (!manifest.files.some((f) => f.path === source)) throw new Error(`${source} is not in the taclets snapshot`);
  const tmp = `${out}.${process.pid}.tmp`;
  mkdirSync(AST, { recursive: true });
  const cwd = process.cwd();
  process.chdir(ROOT); // solc-ast records the source path relative to the repository
  try {
    compileFixture({ args: ["--solkey", SNAPSHOT, "--compiler-file", soljson(), "--compiler-sha256", SOLJSON_SHA,
      "--source", join("tests/migration/solkey-taclets/solkey", source), "--out", tmp, "--no-wrapper"] });
  } finally { process.chdir(cwd); }
  const got = fnv(readFileSync(tmp));
  if (got !== want) {
    rmSync(tmp, { force: true });
    throw new Error(`${file}.ast.json would have the hash 0x${got.toString(16).padStart(16, "0")}, ` +
      `not the 0x${want.toString(16).padStart(16, "0")} its module names`);
  }
  renameSync(tmp, out);
  return true;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const files = process.argv.slice(2).length ? process.argv.slice(2)
      : verifySnapshot(SNAPSHOT).files.map((f) => f.path.match(/taclets\/(\w+)\.sol$/)?.[1]).filter(Boolean);
    for (const f of files) if (ensureFixture(f)) console.error(`taclets-fixtures: generated ${f}.ast.json`);
  } catch (e) {
    console.error(`taclets-fixtures: ${e.message}`);
    process.exit(1);
  }
}
