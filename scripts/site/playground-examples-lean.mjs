#!/usr/bin/env node
// Generates Solidity/Site/Playground/Examples.lean from the `playground` list of
// site/examples.json: every shipped picker example, in picker order, with its
// title and its exact source text. The Lean file is generated output only:
// never edit it by hand; rerun this script after changing site/examples.json.
//
// Usage: node scripts/site/playground-examples-lean.mjs [--check]
//   --check  write nothing; exit 1 when the committed module is out of date.
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const repo = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const input = resolve(repo, 'site/examples.json');
const output = resolve(repo, 'Solidity/Site/Playground/Examples.lean');

/** A Lean string literal denoting exactly `s` (code points, not UTF-16 units). */
export function leanString(s) {
  let out = '"';
  for (const ch of s) {
    const c = ch.codePointAt(0);
    if (ch === '"') out += '\\"';
    else if (ch === '\\') out += '\\\\';
    else if (ch === '\n') out += '\\n';
    else if (ch === '\t') out += '\\t';
    else if (ch === '\r') out += '\\r';
    else if (c < 0x20 || c === 0x7f) out += '\\x' + c.toString(16).padStart(2, '0');
    else out += ch;
  }
  return out + '"';
}

export function render(config) {
  const list = config.playground;
  if (!Array.isArray(list) || list.length === 0) throw Error('site/examples.json: empty playground list');
  const rows = list.map((e, i) => {
    if (typeof e.title !== 'string' || typeof e.source !== 'string')
      throw Error(`site/examples.json: playground[${i}] needs string title and source`);
    return `  { title := ${leanString(e.title)}\n    source := ${leanString(e.source)} }`;
  });
  return [
    '',
    '',
    '',
    '',
    '',
    'namespace Solidity.Site.Playground',
    '',
    '',
    'structure Example where',
    '  title : String',
    '  source : String',
    '  deriving DecidableEq, Repr',
    '',
    '',
    'def examples : List Example := [',
    rows.join(',\n') + ']',
    '',
    'end Solidity.Site.Playground',
    '',
  ].join('\n');
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const text = render(JSON.parse(readFileSync(input, 'utf8')));
  if (process.argv.includes('--check')) {
    let old = null; try { old = readFileSync(output, 'utf8'); } catch {}
    if (old !== text) { console.error(`${output} is out of date; rerun this script`); process.exit(1); }
  } else {
    mkdirSync(dirname(output), { recursive: true });
    writeFileSync(output, text);
  }
}
