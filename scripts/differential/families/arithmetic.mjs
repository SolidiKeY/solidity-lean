/** Closed, scalar arithmetic contracts. Solidity performs the typing; the
 * differential runner must independently admit each program before comparison. */
export const operators = ['+', '-', '*', '**', '/', '%', '<<', '>>', '&', '|', '^',
  '==', '!=', '<', '<=', '>', '>='];
const comparisons = new Set(['==', '!=', '<', '<=', '>', '>=']);
export function generate(rng, size) {
  if (!Number.isSafeInteger(size) || size < 1 || size > 32) throw Error('size must be 1..32');
  const width = 8 * (1 + rng.int(32)), signed = rng.int(2) === 1;
  const type = `${signed ? 'int' : 'uint'}${width}`, other = `${signed ? 'uint' : 'int'}${width}`;
  const bits = BigInt(width), min = signed ? -(1n << (bits - 1n)) : 0n;
  const max = (1n << (bits - BigInt(signed))) - 1n;
  const pick = xs => xs[rng.int(xs.length)];
  const literal = () => {
    const edges = [min, max, 0n, 1n, signed ? -1n : 2n];
    if (rng.int(2) === 0) return pick(edges).toString();
    let word = 0n;
    for (let i = 0; i < width; i += 32) word = (word << 32n) | BigInt(rng.uint32());
    return (min + word % (max - min + 1n)).toString();
  };
  const a = literal(), b = literal(), unchecked = rng.int(2) === 1;
  // Operands are the two locals or a typed constant; every statement assigns
  // one local, so any subset of the statements is still well typed.
  const operand = () => { const k = rng.int(8); return k < 3 ? 'a' : k < 6 ? 'b' : `${type}(${literal()})`; };
  const unsignedLocal = () => signed ? `${other}(${pick(['a', 'b'])})` : pick(['a', 'b']);
  const amount = () => [() => `uint256(${width})`, () => `uint256(${rng.int(257)})`,
    () => `uint8(${rng.int(256)})`, unsignedLocal][rng.int(4)]();
  const exponent = () => rng.int(3) ? `uint8(${rng.int(9)})` : `uint8(${unsignedLocal()})`;
  const sign = signed ? 'int' : 'uint', flip = signed ? 'uint' : 'int';
  const statement = () => {
    const target = rng.int(4) ? 'a' : 'b', kind = rng.int(20);
    if (kind === 0) return rng.int(2) ? `${pick(['++', '--'])}${target};` : `${target}${pick(['++', '--'])};`;
    if (kind === 1) return `${target} = ~${operand()};`;
    if (kind === 2 && signed) return `${target} = -${operand()};`;
    if (kind === 3) return `${target} = ${type}(${other}(${operand()}));`;
    if (kind === 4) return `${target} = ${type}(${sign}${8 * (1 + rng.int(32))}(${operand()}));`;
    if (kind === 5) {
      // Resize, change sign at the new width, then return through the other sign.
      const middle = 8 * (1 + rng.int(32));
      return `${target} = ${type}(${other}(${flip}${middle}(${sign}${middle}(${operand()}))));`;
    }
    const op = pick(operators);
    if (comparisons.has(op)) {
      const x = operand(), y = operand();
      return `${target} = (${x} ${op} ${y}) ? ${rng.int(2) ? `${type}(1) : ${type}(0)` : `${x} : ${y}`};`;
    }
    const rhs = op === '**' ? exponent() : ['<<', '>>'].includes(op) ? amount() : operand();
    if (op !== '**' && rng.int(4) === 0) return `${target} ${op}= ${rhs};`;
    return `${target} = ${operand()} ${op} ${rhs};`;
  };
  const statements = [];
  for (let i = 0; i < size; i++) {
    const s = statement();
    // A checked body may switch single statements to wrapping arithmetic.
    statements.push(!unchecked && rng.int(6) === 0 ? `unchecked { ${s} }` : s);
  }
  return render({family:'arithmetic', type, width, signed, unchecked, a, b, statements});
}
export function render(spec) {
  const {type, a, b, statements, unchecked} = spec;
  const body = statements.join(' ');
  const program = `pragma solidity 0.8.38; contract Generated { function run() external pure returns (${type}) { ${type} a = ${type}(${a}); ${type} b = ${type}(${b}); ${unchecked ? `unchecked { ${body} }` : body} return a; } }`;
  return {...spec, program, function:'run()', args:[]};
}
/** Shrinking candidates: the same program over each narrower operand type,
 * smallest first. Constant shift and exponent operands keep their own types; an
 * initializer that no longer fits is rejected by solc, never by this module. */
export function narrowings(spec) {
  const own = new RegExp(`(?<!(?:<<|>>|\\*\\*)=? (?=u?int\\d+\\(\\d))\\b(u?int)${spec.width}\\b`, 'g');
  const out = [];
  for (let width = 8; width < spec.width; width += 8) out.push({...spec, width,
    type:`${spec.signed ? 'int' : 'uint'}${width}`,
    statements:spec.statements.map(s => s.replace(own, `$1${width}`))});
  return out;
}
