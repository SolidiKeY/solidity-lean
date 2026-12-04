/** Closed, scalar arithmetic contracts. Solidity performs the typing; the
 * differential runner must independently admit each program before comparison. */
export const operators = ['+', '-', '*', '**', '/', '%', '<<', '>>', '&', '|', '^',
  '==', '!=', '<', '<=', '>', '>='];
const comparisons = new Set(['==', '!=', '<', '<=', '>', '>=']);
export function generate(rng, size) {
  if (!Number.isSafeInteger(size) || size < 1 || size > 32) throw Error('size must be 1..32');
  const width = 8 * (1 + rng.int(32)), signed = rng.int(2) === 1;
  const type = `${signed ? 'int' : 'uint'}${width}`;
  const bits = BigInt(width), min = signed ? -(1n << (bits - 1n)) : 0n;
  const max = (1n << (bits - BigInt(signed))) - 1n;
  const literal = () => {
    const edges = [min, max, 0n, 1n, signed ? -1n : 2n];
    if (rng.int(2) === 0) return edges[rng.int(edges.length)].toString();
    let word = 0n;
    for (let i = 0; i < width; i += 32) word = (word << 32n) | BigInt(rng.uint32());
    return (min + word % (max - min + 1n)).toString();
  };
  const a = literal(), b = literal(), unchecked = rng.int(2) === 1;
  const statements = [];
  for (let i = 0; i < size; i++) {
    const op = operators[rng.int(operators.length)];
    const rhs = op === '**' ? `uint8(${rng.int(9)})` : ['<<', '>>'].includes(op) ? `uint256(${rng.int(2) ? width : rng.int(257)})` : 'b';
    if (comparisons.has(op)) statements.push(`a = (a ${op} ${rhs}) ? ${type}(1) : ${type}(0);`);
    else statements.push(`a = a ${op} ${rhs};`);
    if (rng.int(8) === 0) statements.push('a = ~a;');
    if (signed && rng.int(8) === 0) statements.push('a = -a;');
    if (rng.int(8) === 0) statements.push(`a = ${type}(${signed ? 'uint' : 'int'}${width}(a));`);
    // Explicit narrowing and widening conversions, preserving signedness.
    if (rng.int(4) === 0) {
      const castWidth = 8 * (1 + rng.int(32));
      statements.push(`a = ${type}(${signed ? 'int' : 'uint'}${castWidth}(a));`);
    }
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
 * smallest first. Shift and exponent operand casts keep their own types; an
 * initializer that no longer fits is rejected by solc, never by this module. */
export function narrowings(spec) {
  const own = new RegExp(`(?<!(?:<<|>>|\\*\\*) )\\b(u?int)${spec.width}\\b`, 'g');
  const out = [];
  for (let width = 8; width < spec.width; width += 8) out.push({...spec, width,
    type:`${spec.signed ? 'int' : 'uint'}${width}`,
    statements:spec.statements.map(s => s.replace(own, `$1${width}`))});
  return out;
}
