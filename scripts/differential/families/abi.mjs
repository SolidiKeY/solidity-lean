/** ABI programs with a closed scalar observation. Hashing the encoded output
 * exposes every byte to the existing differential oracle; no expected value is
 * computed here. Logs/topics and raw call dispatch are outside FeatureInfo's
 * admitted fragment. Event signature selectors are ordinary admitted data.
 */
export const kinds = Object.freeze(['encode', 'packed', 'decode', 'self',
  'tuple', 'rawDecode', 'selector', 'signature', 'call', 'event']);
const lengths = [0, 1, 2, 31, 32, 33, 63, 64, 65];

export function generate(rng, size) {
  if (!Number.isSafeInteger(size) || size < 1 || size > 32) throw Error('size must be 1..32');
  const pick = xs => xs[rng.int(xs.length)];
  const word = () => {
    let n = 0n;
    for (let i = 0; i < 8; i++) n = (n << 32n) | BigInt(rng.uint32());
    return n;
  };
  const uint = bits => {
    const max = (1n << BigInt(bits)) - 1n;
    return pick([0n, 1n, max, word() & max]).toString();
  };
  const bytes = n => Array.from({length:n}, () => rng.int(256).toString(16).padStart(2,'0')).join('');
  const width = 8 * (1 + rng.int(32)), fixed = 1 + rng.int(32);
  const scalar = () => pick([
    {type:`uint${width}`, value:`uint${width}(${uint(width)})`},
    {type:`int${width}`, value:`int${width}(${pick([0n, -1n, -(1n << BigInt(width-1)), (1n << BigInt(width-1))-1n])})`},
    {type:'bool', value:pick(['true','false'])},
    {type:'address', value:`address(uint160(${uint(160)}))`},
    {type:`bytes${fixed}`, value:`bytes${fixed}(hex"${bytes(fixed)}")`}
  ]);
  const kind = pick(kinds), shape = rng.int(9), declarations = [], setup = [];
  let value;
  if (shape === 0) value = scalar();
  else if (shape === 1 || shape === 2) {
    const n = pick(lengths);
    value = shape === 1 ? {type:'bytes', value:`hex"${bytes(n)}"`, reference:true} :
      {type:'string', value:JSON.stringify(Array.from({length:n},()=>pick(['a','Z','0',' ','\\','"'])).join('')), reference:true};
  } else if (shape === 3 || shape === 4) {
    const n = shape === 3 ? 1 + rng.int(Math.min(size,4)) : rng.int(Math.min(size,4)+1);
    const type = shape === 3 ? `uint${width}[${n}]` : `uint${width}[]`;
    setup.push(`${type} memory xs${shape === 4 ? ` = new uint${width}[](${n})` : ''};`);
    for (let i=0;i<n;i++) setup.push(`xs[${i}] = uint${width}(${uint(width)});`);
    value = {type,value:'xs',reference:true, packed:true};
  } else if (shape === 5) {
    const n = rng.int(Math.min(size,3)+1);
    setup.push('bytes[] memory xs = new bytes[]('+n+');');
    for (let i=0;i<n;i++) setup.push(`xs[${i}] = hex"${bytes(pick(lengths))}";`);
    value = {type:'bytes[]',value:'xs',reference:true};
  } else if (shape === 6) {
    declarations.push('struct S { uint256 n; bytes data; string text; }');
    value = {type:'S',value:`S(uint256(${uint(256)}), hex"${bytes(pick(lengths))}", "abi")`,reference:true};
  } else if (shape === 7) {
    setup.push(`uint256[][] memory xs = new uint256[][](2);`, 'xs[0] = new uint256[](0);',
      'xs[1] = new uint256[](1);', `xs[1][0] = uint256(${uint(256)});`);
    value = {type:'uint256[][]',value:'xs',reference:true};
  } else {
    declarations.push('struct S { uint256 n; bytes data; }');
    setup.push('S[] memory xs = new S[](1);', `xs[0] = S(uint256(${uint(256)}), hex"${bytes(pick(lengths))}");`);
    value = {type:'S[]',value:'xs',reference:true};
  }
  // Packed encoding forbids structs and nested/dynamic-element arrays in solc.
  if (kind === 'packed' && value.reference && !value.packed && !['bytes','string'].includes(value.type)) value = scalar();
  const location = value.reference ? ' memory' : '';
  setup.push(`${value.type}${location} v = ${value.value};`);
  const parameter = `${value.type}${location} x`;
  let expression;
  if (kind === 'encode') expression = 'keccak256(abi.encode(v))';
  if (kind === 'packed') expression = 'keccak256(abi.encodePacked(v))';
  if (kind === 'decode') {
    setup.push(`${value.type}${location} decoded = abi.decode(abi.encode(v), (${value.type}));`);
    expression = 'keccak256(abi.encode(decoded))';
  }
  if (kind === 'rawDecode') {
    // Bounded hostile data: empty/truncated heads, bad bools/padding, and
    // unaligned/overlapping dynamic offsets. Failures are real observations.
    const raw = pick(['', '00'.repeat(31), '00'.repeat(31)+'02',
      '00'.repeat(31)+'20', 'ff'.repeat(32), '00'.repeat(64),
      '00'.repeat(31)+'21'+'00'.repeat(33)]);
    const target = pick(['uint256', 'bool', 'bytes4', 'bytes', 'string', 'uint256[]']);
    const memory = ['bytes','string','uint256[]'].includes(target) ? ' memory' : '';
    setup.push(`${target}${memory} decoded = abi.decode(hex"${raw}", (${target}));`);
    expression = 'keccak256(abi.encode(decoded))';
  }
  if (kind === 'self') {
    declarations.push(`function echo(${parameter}) external pure returns (uint256) { return uint256(keccak256(abi.encode(x))); }`);
    expression = 'this.echo(v)';
  }
  if (kind === 'tuple') {
    setup.push(`(${value.type}${location} decoded, uint256 tag) = abi.decode(abi.encode(v, uint256(${uint(256)})), (${value.type}, uint256));`);
    expression = 'keccak256(abi.encode(decoded, tag))';
  }
  if (['selector','signature','call'].includes(kind)) {
    declarations.push(`function echo(${parameter}) external pure returns (uint256) { return uint256(keccak256(abi.encode(x))); }`);
    // Struct selectors need the canonical tuple signature, not the source name.
    const signatureType = value.type.replace(/S/g, shape === 6 ? '(uint256,bytes,string)' : '(uint256,bytes)');
    expression = kind === 'selector' ? 'keccak256(abi.encodeWithSelector(this.echo.selector, v))' :
      kind === 'signature' ? `keccak256(abi.encodeWithSignature("echo(${signatureType})", v))` :
      'keccak256(abi.encodeCall(this.echo, (v)))';
  }
  if (kind === 'event') {
    declarations.push(`event Seen(${value.type} indexed value, uint256 tag);`);
    expression = 'keccak256(abi.encode(Seen.selector, v))';
  }
  return render({family:'abi',kind,shape, declarations, statements:setup, expression});
}

/** A pure renderer also used by shrinking; no compiler or oracle side effects. */
export function render(spec) {
  return {...spec, program:`pragma solidity 0.8.38; contract Generated { ${spec.declarations.join(' ')} function run() external view returns (uint256) { ${spec.statements.join(' ')} return uint256(${spec.expression}); } }`, function:'run()', args:[]};
}
