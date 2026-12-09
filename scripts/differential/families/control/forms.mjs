/** Deeper control-flow statement catalogue for the control differential family.
 *
 * `generateForms(rng, size)` is pure and deterministic in the framework rng
 * (`seeded` from ../../generate.mjs). It returns `size` statements over the
 * run() locals `a` and `b`, the names of the forms used, and the contract-level
 * declarations those statements need (errors, state, modifiers, internal and
 * external helpers). Declarations depend only on which forms were drawn, never
 * on statement text, and are carried in the record next to `statements`: the
 * framework minimizer deletes statements and rewrites `(digits)` literals but
 * keeps every other record field, so a reduced program keeps its declarations
 * and every remaining statement stays closed over them.
 *
 * Every statement keeps `a` and `b` reduced modulo 257 (or adds bounded
 * values), every loop runs under a literal bound of at most 5 held in a local
 * (literal reductions only shrink it), and there is no recursion: internal
 * chains are distinct functions of depth at most 3, and the only external calls
 * are `try this.<helper>(...)` self-calls into non-recursive targets.
 *
 * `renderForms(spec)` renders the record in the control family's run() shape
 * (`run()` returning `a + ticks`, the Control error and the run() modifiers
 * of families/control.mjs, without its helper/probe functions) plus
 * `spec.declarations`. control.mjs's render can adopt the catalogue by also
 * emitting `spec.declarations`; until it does, the shared minimizeFamily
 * re-renders `family: 'control'` records without them, so catalogue records
 * must not enter control campaigns before that integration.
 */

/** Contract-level declarations by key, with the keys each one needs. */
const DECLARATIONS = {
  errors: [[], `error FormNone(); error FormOne(uint256 x); error FormTwo(uint256 x, uint256 y);`],
  trace: [[], `uint256 formTrace;`],
  raise: [['errors'], `function formRaise(uint256 x, uint256 y) internal pure returns (uint256) {
      if (x == y) revert FormTwo(x, y);
      if (x == y + 1) revert FormOne(x);
      if (x == y + 2) revert FormNone();
      return x % 257;
    }`],
  target: [['raise'], `function formTarget(uint256 mode, uint256 x) external pure returns (uint256) {
      if (mode == 1) revert("form target");
      if (mode == 2) assert(mode != 2);
      if (mode == 3) revert FormNone();
      if (mode == 4) revert FormOne(x);
      if (mode == 5) revert FormTwo(x, mode);
      if (mode == 6) return formRaise(x, x);
      if (mode == 7) require(mode != 7);
      if (mode == 8) revert();
      if (mode == 9) require(mode != 9, "form require");
      return x % 257;
    }`],
  twin: [['raise'], `function formTwin(uint256 mode, uint256 x) external pure returns (uint256, uint256) {
      if (mode == 1) revert("form twin");
      if (mode == 2) assert(x != x);
      if (mode == 4) revert FormOne(x);
      if (mode == 6) formRaise(x, x);
      return (x % 257, (x + mode) % 257);
    }`],
  chain1: [[], `function formChain1(uint256 x, uint256 y) internal pure returns (uint256) {
      if (x < y) return y % 257;
      return (x + 1) % 257;
    }`],
  chain2: [['chain1'], `function formChain2(uint256 x, uint256 y) internal pure returns (uint256) {
      if (x == y) return 0;
      return formChain1((x + 3) % 257, y);
    }`],
  chain3: [['chain2'], `function formChain3(uint256 x, uint256 y) internal pure returns (uint256) {
      uint256 z = formChain2(x, y);
      return formChain2(z, (y + 1) % 257);
    }`],
  pair: [[], `function formPair(uint256 x, uint256 y) internal pure returns (uint256, uint256) {
      if (x == y) return (x % 257, 0);
      if (x < y) return (y % 257, x % 257);
      return ((x - y) % 257, y % 257);
    }`],
  scan: [[], `function formScan(uint256 x, uint256 limit) internal pure returns (uint256) {
      uint256 bound = limit % 6;
      for (uint256 i = 0; i < bound; i++) {
        if (i == x % 4) return i + 1;
      }
      uint256 j = 0;
      while (j < bound) {
        j++;
        if (j == x % 5) return j + 10;
      }
      return 0;
    }`],
  branch: [[], `function formBranch(uint256 x, uint256 y) internal pure returns (uint256) {
      if (x < y) {
        return y - x;
      } else if (x == y) {
        return 0;
      } else {
        if (x > y + 100) return 1;
      }
      return (x - y) % 257;
    }`],
  guarded: [['target'], `function formGuarded(uint256 mode, uint256 x) internal view returns (uint256) {
      try this.formTarget(mode, x) returns (uint256 v) {
        if (v == 0) return 1;
        return (v + 2) % 257;
      } catch Error(string memory) {
        return 3;
      } catch {
        return 4;
      }
    }`],
  tag: [['trace'], `modifier formTag(uint256 t) {
      formTrace = (formTrace * 10 + t % 10) % 1000003;
      _;
      formTrace = (formTrace * 10 + (t + 5) % 10) % 1000003;
    }`],
  stacked: [['tag'], `function formStacked(uint256 x) internal formTag(1) formTag(2) formTag(3) returns (uint256) {
      formTrace = (formTrace * 10 + 9) % 1000003;
      return x % 257;
    }`],
  marked: [['tag'], `function formMarked(uint256 x) internal formTag(x % 7 + 1) formTag(formTrace + 2) returns (uint256) {
      formTrace = (formTrace * 10 + 8) % 1000003;
      return (x + formTrace) % 257;
    }`],
  when: [['trace'], `modifier formWhen(bool c) {
      if (c) {
        _;
      }
      formTrace = formTrace + 1;
    }`],
  maybe: [['when'], `function formMaybe(uint256 x) internal formWhen(x % 2 == 0) returns (uint256) {
      formTrace = formTrace + 20;
      return x % 257 + 1;
    }`],
  stops: [['trace'], `modifier formStopPre(uint256 x) {
      if (x == 0) return;
      _;
    }
    modifier formStopPost(uint256 x) {
      _;
      if (x > 3) return;
      formTrace = formTrace + 7;
    }`],
  stopped: [['stops'], `function formStopped(uint256 x) internal formStopPre(x % 3) formStopPost(x % 6) returns (uint256 r) {
      r = x % 257 + 1;
      formTrace = formTrace + 30;
    }`],
  guards: [['trace', 'errors'], `modifier formRevertPre(uint256 x) {
      if (x == 3) revert FormOne(x);
      _;
    }
    modifier formRevertPost(uint256 x) {
      _;
      if (formTrace > x) revert("form post");
    }`],
  fenced: [['guards'], `function formFenced(uint256 x) internal formRevertPre(x % 5) formRevertPost(x % 64 + 56) returns (uint256) {
      formTrace = formTrace + 40;
      return x % 257;
    }`],
  twice: [['trace'], `modifier formTwice() {
      _;
      _;
    }`],
  doubled: [['twice'], `function formDoubled(uint256 x) internal formTwice returns (uint256) {
      formTrace = formTrace * 2 + 1;
      return (x + formTrace) % 257;
    }`]
};
const ORDER = Object.keys(DECLARATIONS);

/** Statement builders by form: `[needed declaration keys, build(rng)]`. `k(n)`
 * is a literal below n written as `uint256(k)` so the minimizer may shrink it. */
const k = (rng, n) => `uint256(${rng.int(n)})`;
const cond = (rng, pick) => `a ${pick(['<', '<=', '==', '!=', '>', '>='])} ${k(rng, 17)}`;
const tryTarget = (rng, modes, pick) => `this.formTarget(uint256(${pick(modes)}), a)`;
const ALL_MODES = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
const CATCH_BYTES = `catch (bytes memory data) { if (data.length < 4) { b = (a + 7) % 257; } ` +
  `else if (bytes4(data) == FormNone.selector) { a = (a + 31) % 257; } ` +
  `else if (bytes4(data) == FormOne.selector) { a = (a + 32) % 257; } ` +
  `else if (bytes4(data) == FormTwo.selector) { a = (a + 33) % 257; } ` +
  `else { a = (a + data.length) % 257; } }`;
const FORMS = {
  'error-none': [['errors'], (rng, pick) => `if (${cond(rng, pick)}) revert FormNone();`],
  'error-one': [['errors'], (rng, pick) => `if (${cond(rng, pick)}) revert FormOne(a);`],
  'error-two': [['errors'], (rng, pick) => `if (${cond(rng, pick)}) revert FormTwo(a, ${k(rng, 17)});`],
  'error-helper': [['raise'], rng => `a = formRaise(a, ${k(rng, 17)});`],
  'require-message': [[], (rng, pick) => `require(${cond(rng, pick)}, "form require");`],
  'require-bare': [[], (rng, pick) => `require(${cond(rng, pick)});`],
  'revert-message': [[], (rng, pick) => `if (${cond(rng, pick)}) revert("form revert");`],
  'revert-bare': [[], (rng, pick) => `if (${cond(rng, pick)}) revert();`],
  'try-returns-one': [['target'], (rng, pick) =>
    `try ${tryTarget(rng, ALL_MODES, pick)} returns (uint256 v) { a = (v + 1) % 257; } catch { b = (a + 2) % 257; }`],
  'try-returns-two': [['twin'], (rng, pick) =>
    `try this.formTwin(uint256(${pick([0, 1, 2, 4, 6])}), a) returns (uint256 v, uint256 w) { a = (v + w) % 257; } catch { b = (a + 3) % 257; }`],
  'catch-error-reason': [['target'], (rng, pick) =>
    `try ${tryTarget(rng, [0, 1, 9, 4], pick)} returns (uint256 v) { a = v; } catch Error(string memory reason) { a = (a + bytes(reason).length) % 257; } catch { b = (a + 5) % 257; }`],
  'catch-panic-code': [['target'], (rng, pick) =>
    `try ${tryTarget(rng, [0, 2, 1], pick)} returns (uint256 v) { a = v; } catch Panic(uint256 code) { a = (a + code) % 257; } catch { b = (a + 6) % 257; }`],
  'catch-custom-bytes': [['target'], (rng, pick) =>
    `try ${tryTarget(rng, [3, 4, 5, 6, 7, 8, 0], pick)} returns (uint256 v) { a = v; } ${CATCH_BYTES}`],
  'catch-all-clauses': [['target'], (rng, pick) =>
    `try ${tryTarget(rng, ALL_MODES, pick)} returns (uint256 v) { a = v; } catch Error(string memory reason) { a = (a + bytes(reason).length) % 257; } catch Panic(uint256 code) { a = (a + code + 64) % 257; } ${CATCH_BYTES}`],
  'catch-propagates': [['target'], (rng, pick) =>
    `try ${tryTarget(rng, [0, 1, 2, 3, 4, 5, 6, 7, 8], pick)} returns (uint256 v) { a = v; } catch Error(string memory) { a = (a + 9) % 257; }`],
  'assert-panic': [['target'], rng =>
    `try this.formTarget(uint256(2), a + ${k(rng, 17)}) returns (uint256 v) { a = v; } catch Panic(uint256 code) { a = (a + code) % 257; }`],
  'chain': [['chain3'], (rng, pick) => `a = formChain${pick([1, 2, 3])}(a, ${k(rng, 17)});`],
  'multi-return': [['pair'], rng =>
    `{ (uint256 p, uint256 q) = formPair(a, ${k(rng, 17)}); a = (p + q) % 257; b = q; }`],
  'return-in-loop': [['scan'], rng => `a = (a + formScan(${k(rng, 17)}, ${k(rng, 6)})) % 257;`],
  'return-in-if-else': [['branch'], rng => `a = formBranch(a, ${k(rng, 17)});`],
  'return-in-try': [['guarded'], (rng, pick) => `a = formGuarded(uint256(${pick(ALL_MODES)}), a);`],
  'nested-for-for': [[], rng => `{ uint256 outer = ${k(rng, 4)}; uint256 inner = ${k(rng, 4)}; ` +
    `for (uint256 i = 0; i < outer; i++) { for (uint256 j = 0; j < inner; j++) { ` +
    `if (j == ${k(rng, 4)}) continue; if (i + j == ${k(rng, 6)}) break; a = (a + i + j) % 257; } ` +
    `if (a == ${k(rng, 17)}) break; } }`],
  'nested-while-do': [[], rng => `{ uint256 outer = ${k(rng, 4)}; uint256 inner = ${k(rng, 4)}; uint256 i = 0; ` +
    `while (i < outer) { i++; uint256 j = 0; do { j++; if (j == ${k(rng, 4)}) continue; ` +
    `if (j > inner) break; b = (b + j) % 257; } while (j < inner); if (i == ${k(rng, 4)}) continue; a = (a + i) % 257; } }`],
  'modifier-stacked': [['stacked'], rng =>
    `{ formTrace = 0; uint256 r = formStacked(a + ${k(rng, 17)}); a = (a + r + formTrace) % 257; }`],
  'modifier-arguments': [['marked'], rng =>
    `{ formTrace = ${k(rng, 4)}; uint256 r = formMarked(a + ${k(rng, 17)}); a = (a + r + formTrace) % 257; }`],
  'modifier-skip': [['maybe'], rng =>
    `{ formTrace = 0; uint256 r = formMaybe(a + ${k(rng, 17)}); a = (a + r + formTrace) % 257; }`],
  'modifier-early-return': [['stopped'], rng =>
    `{ formTrace = 0; uint256 r = formStopped(a + ${k(rng, 17)}); a = (a + r + formTrace) % 257; }`],
  'modifier-revert': [['fenced'], rng =>
    `{ formTrace = ${k(rng, 33)}; uint256 r = formFenced(a + ${k(rng, 17)}); a = (a + r + formTrace) % 257; }`],
  'modifier-twice': [['doubled'], rng =>
    `{ formTrace = ${k(rng, 4)}; uint256 r = formDoubled(a + ${k(rng, 17)}); a = (a + r + formTrace) % 257; }`]
};
export const FORM_NAMES = Object.freeze(Object.keys(FORMS));
export const MAX_SIZE = 32;

/** Declarations needed by `forms`, closed under dependencies, in catalogue order. */
export function declarationsFor(forms) {
  const keys = new Set();
  const add = key => {
    if (!Object.hasOwn(DECLARATIONS, key)) throw Error(`unknown declaration: ${key}`);
    if (keys.has(key)) return;
    keys.add(key); for (const dep of DECLARATIONS[key][0]) add(dep);
  };
  for (const form of forms) {
    if (!Object.hasOwn(FORMS, form)) throw Error(`unknown control form: ${form}`);
    for (const key of FORMS[form][0]) add(key);
  }
  return ORDER.filter(key => keys.has(key)).map(key => DECLARATIONS[key][1]);
}

/** One statement of the named form. */
export function buildForm(rng, form) {
  if (!Object.hasOwn(FORMS, form)) throw Error(`unknown control form: ${form}`);
  const pick = xs => xs[rng.int(xs.length)];
  return FORMS[form][1](rng, pick);
}

/** `size` statements (1..MAX_SIZE) drawn uniformly from the catalogue, or
 * from `only` when given, plus the declarations they need. */
export function generateForms(rng, size, {only = FORM_NAMES} = {}) {
  if (!Number.isSafeInteger(size) || size < 1 || size > MAX_SIZE) throw Error(`size must be 1..${MAX_SIZE}`);
  if (!Array.isArray(only) || !only.length) throw Error('form selection must be non-empty');
  const forms = [], statements = [];
  for (let i = 0; i < size; i++) {
    const form = only[rng.int(only.length)];
    forms.push(form); statements.push(buildForm(rng, form));
  }
  return {forms, statements, declarations:declarationsFor(forms)};
}

/** A control-family record (`family`, `a`, `b`, `modifier`, `statements`)
 * extended with the catalogue's `forms` and `declarations`. */
export function generate(rng, size) {
  const {forms, statements, declarations} = generateForms(rng, size);
  return renderForms({family:'control', a:String(rng.int(17)), b:String(rng.int(17)),
    modifier:rng.int(3), statements, forms, declarations});
}

/** The control family's program shape with the catalogue declarations added. */
export function renderForms(spec) {
  const {a, b, statements, declarations = []} = spec;
  const modifier = ['', ` guarded(uint256(${a}))`, ' twice'][spec.modifier];
  if (modifier === undefined) throw Error('modifier must be 0..2');
  const program = `pragma solidity 0.8.38; contract Generated {
    error Control(uint256 value);
    uint256 ticks;
    modifier guarded(uint256 x) { require(x != 16, "guard"); _; }
    modifier twice() { ticks++; _; ticks++; _; }
    ${declarations.join('\n    ')}
    function run() external${modifier} returns (uint256) {
      uint256 a = uint256(${a}); uint256 b = uint256(${b});
      ${statements.join(' ')} return a + ticks;
    }
  }`;
  return {...spec, program, function:'run()', args:[]};
}
