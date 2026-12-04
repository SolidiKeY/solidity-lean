/** Logical storage observations; physical slot introspection is excluded. */
export function generate(rng, size) {
  if (!Number.isSafeInteger(size) || size < 1 || size > 32) throw Error('size must be 1..32');
  const width = [8, 16, 32, 64, 128][rng.int(5)];
  const type = `uint${width}`;
  const value = () => `${type}(${rng.int(256)})`;
  const key = () => `uint256(${rng.int(4)})`;
  const statements = [];
  for (let i = 0; i < size; i++) {
    const k = key(), j = key(), v = value();
    // Each block is independently deletable during minimization. Array
    // operations establish their own bounds even after preceding deletions.
    statements.push([
      () => `a = ${v};`,
      () => `b = ${v};`,
      () => `map[${k}] = ${v};`,
      () => `nested[${k}][${j}] = ${v};`,
      () => `pair.x = ${v}; pair.y = ${value()};`,
      () => `fixedValues[${k}] = ${v};`,
      () => `values.push(${v});`,
      () => `values.push(${v}); values.pop();`,
      () => `values.push(${v}); values[values.length - 1] = ${value()};`,
      () => `delete a;`,
      () => `delete map[${k}];`,
      () => `delete nested[${k}][${j}];`,
      () => `delete pair;`,
      () => `delete fixedValues;`,
      () => `delete values;`,
      () => `values.push(${v}); delete values[values.length - 1];`,
      () => `pair.x = map[${k}]; b = pair.x;`,
      () => `map[${k}] = ${v}; nested[${k}][${j}] = map[${k}];`
    ][rng.int(18)]());
  }
  return render({family:'storage', type, width, statements});
}
export function render(spec) {
  const {type, statements} = spec;
  // Adjacent small fields (and struct members) share physical slots in solc.
  // Read every logical location independently through a scalar checksum.
  const reads = ['a', 'b', 'pair.x', 'pair.y', 'values.length'];
  for (let i = 0; i < 4; i++) {
    reads.push(`map[${i}]`, `fixedValues[${i}]`);
    for (let j = 0; j < 4; j++) reads.push(`nested[${i}][${j}]`);
  }
  const observe = reads.map(x => `h = (h * 257) ^ uint256(${x});`).join(' ');
  const program = `pragma solidity 0.8.38; contract Generated {
    ${type} a; ${type} b;
    struct Pair { ${type} x; ${type} y; } Pair pair;
    mapping(uint256 => ${type}) map;
    mapping(uint256 => mapping(uint256 => ${type})) nested;
    ${type}[4] fixedValues; ${type}[] values;
    function run() external returns (uint256) {
      ${statements.join(' ')}
      uint256 h = 0;
      unchecked { ${observe}
        for (uint256 i = 0; i < values.length; i++) { h = (h * 257) ^ uint256(values[i]); }
      }
      return h;
    }
  }`;
  return {...spec, program, function:'run()', args:[]};
}

/** Family-local CLI because the frozen shared runner admits only arithmetic.
 * Usage: node scripts/differential/families/storage.mjs --fuzz SEED COUNT
 * --family storage --compiler PATH --out DIRECTORY [--size N]. */
export async function main(args) {
  const {resolve, dirname} = await import('node:path');
  const {fileURLToPath} = await import('node:url');
  const {mkdirSync, appendFileSync, writeFileSync, existsSync, readFileSync} = await import('node:fs');
  const {seeded, minimize} = await import('../generate.mjs');
  const {evaluateFuzzBatch, finding} = await import('../run.mjs');
  const {compiler} = await import('../../evm-reference/generated.mjs');
  if (args[0] !== '--fuzz' || !/^\d+$/.test(args[1]) || !/^\d+$/.test(args[2])) throw Error('expected --fuzz SEED COUNT');
  const seed = Number(args[1]), count = Number(args[2]), opts = {};
  for (let i = 3; i < args.length; i += 2) {
    if (!['--family','--compiler','--out','--size'].includes(args[i]) || args[i+1] === undefined || args[i] in opts) throw Error('invalid option');
    opts[args[i]] = args[i+1];
  }
  if (opts['--family'] !== 'storage' || !opts['--compiler'] || !opts['--out']) throw Error('required --family storage --compiler PATH --out DIRECTORY');
  if (!Number.isSafeInteger(count) || count < 1) throw Error('count must be positive');
  const rng = seeded(seed), size = Number(opts['--size'] ?? 8);
  if (!Number.isSafeInteger(size) || size < 1 || size > 32) throw Error('size must be 1..32');
  const root = resolve(dirname(fileURLToPath(import.meta.url)), '../../..'), out = resolve(opts['--out']);
  if (out === root || out.startsWith(root + '/')) throw Error('observations must be outside checkout');
  mkdirSync(out); // Fresh output only; never overwrite a campaign.
  const compile = compiler(resolve(opts['--compiler']));
  const summary = {seed, requested:count, generated:0, agree:0, mismatch:0, blocked:0, invalid:0, findings:[]};
  const start = performance.now();
  for (let index = 0; index < count;) {
    const records = Array.from({length:Math.min(16,count-index)}, (_,j) => ({seed,index:index+j,...generate(rng,size)}));
    const results = await evaluateFuzzBatch(records,compile,out);
    for (const [j,result] of results.entries()) {
      const record = records[j];
      summary.generated++; summary[result.status]++;
      appendFileSync(resolve(out,'observations.jsonl'),JSON.stringify({record,result})+'\n');
      if (result.status === 'mismatch') {
        const evaluate = async candidate => (await evaluateFuzzBatch([candidate],compile,out))[0];
        const reduced = await minimize(record,evaluate,render);
        appendFileSync(resolve(out,'shrinks.jsonl'),JSON.stringify(reduced)+'\n');
        if (!reduced.complete) throw Error('unresolved minimization');
        const fixture = finding(reduced.record,reduced.observation,reduced.minimality);
        const dir = resolve(root,'scripts/differential/findings'); mkdirSync(dir,{recursive:true});
        const path = resolve(dir,fixture.name), text = JSON.stringify(fixture.data,null,2)+'\n';
        if (existsSync(path)) {
          const old = JSON.parse(readFileSync(path,'utf8'));
          if (JSON.stringify(old.lean) !== JSON.stringify(fixture.data.lean) || JSON.stringify(old.reference) !== JSON.stringify(fixture.data.reference)) throw Error('finding observation changed');
        } else writeFileSync(path,text,{flag:'wx'});
        if (!summary.findings.includes(fixture.name)) summary.findings.push(fixture.name);
      }
    }
    index += records.length;
    summary.seconds = (performance.now()-start)/1000;
    writeFileSync(resolve(out,'summary.json'),JSON.stringify(summary,null,2)+'\n');
    console.log(JSON.stringify(summary));
  }
  return summary.blocked || summary.invalid ? 2 : summary.mismatch ? 1 : 0;
}
import {fileURLToPath} from 'node:url';
import {resolve} from 'node:path';
if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url))
  main(process.argv.slice(2)).then(code => {process.exitCode=code;}).catch(error => {console.error(error);process.exitCode=2;});
