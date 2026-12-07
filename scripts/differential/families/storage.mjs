/** Logical storage observations; physical slot introspection is excluded. */
export function generate(rng, size) {
  if (!Number.isSafeInteger(size) || size < 1 || size > 32) throw Error('size must be 1..32');
  const width = [8, 16, 32, 64, 128][rng.int(5)];
  const type = `uint${width}`;
  const value = () => {
    const max = (1n << BigInt(width)) - 1n;
    let word = 0n;
    for (let i = 0; i < width; i += 32) word = (word << 32n) | BigInt(rng.uint32());
    const n = [0n, 1n, max, max - 1n, word & max][rng.int(5)];
    return `${type}(${n})`;
  };
  const key = () => `uint256(${rng.int(4)})`;
  const statements = [];
  for (let i = 0; i < size; i++) {
    const k = key(), j = key(), v = value();
    // Each block is independently deletable during minimization. Array
    // indexed operations establish their own bounds after preceding deletions.
    // Bare pop intentionally exercises empty-array failure and rollback.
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
      () => `map[${k}] = ${v}; nested[${k}][${j}] = map[${k}];`,
      () => `values.push();`,
      () => `values.pop();`,
      () => `values.push(${v}); values.pop(); values.push();`,
      () => `values.push(${v}); delete values; values.push();`,
      () => `delete fixedValues[${k}];`
    ][rng.int(23)]());
  }
  // A compound generated unit is one Solidity block statement.
  for (let i = 0; i < statements.length; i++) statements[i] = `{ ${statements[i]} }`;
  return render({family:'storage', type, width, statements});
}
/** Fixed logical observation domain. A generated block adds at most one element;
 * size <= 32 therefore bounds every reachable reference array. No slot layout,
 * storage offsets or physical packing are asserted by these typed reads. */
export const storageObserverSource = `function storageObserve(uint256 i) external view returns (uint256) {
      if (i == 0) return uint256(a);
      if (i == 1) return uint256(b);
      if (i == 2) return uint256(pair.x);
      if (i == 3) return uint256(pair.y);
      if (i == 4) return values.length;
      if (i < 9) return uint256(fixedValues[i - 5]);
      if (i < 13) return uint256(map[i - 9]);
      if (i < 29) return uint256(nested[(i - 13) / 4][(i - 13) % 4]);
      if (i < 61) {
        uint256 j = i - 29;
        if (j < values.length) return uint256(values[j]);
        return 0;
      }
      revert();
    }`;

export function render(spec) {
  const {type, statements} = spec;
  // Observe both packed scalar/struct neighbours and every fixed-array cell.
  // The legacy return digest is retained as a return-value observation.
  // The separate observer below supplies exact state comparisons.
  // Mapping paths in this digest are limited to keys mentioned by this program plus fixed
  // sentinels. Expanding sixteen unused nested cells bloats importer work
  // without adding a generated storage operation.
  const reads = ['a', 'b', 'pair.x', 'pair.y', 'values.length'];
  for (let i = 0; i < 4; i++) reads.push(`fixedValues[${i}]`);
  const paths = new Set(['map[uint256(0)]', 'nested[uint256(0)][uint256(0)]']);
  const keys = /\b(?:map\[uint256\(-?\d+\)\]|nested\[uint256\(-?\d+\)\]\[uint256\(-?\d+\)\])/g;
  for (const statement of statements) for (const match of statement.matchAll(keys)) paths.add(match[0]);
  reads.push(...paths);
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
    ${storageObserverSource}
  }`;
  return {...spec, program, function:'run()', args:[]};
}

/** Canonical vectors are derived from the source protocol, not generator-only
 * metadata: canonical minimized findings retain program/function/args alone. */
export function storageVectors(record) {
  if (record.family !== 'storage' || record.function !== 'run()' ||
      !Array.isArray(record.args) || record.args.length || typeof record.program !== 'string' ||
      /\/\*|\/\//.test(record.program) ||
      record.program.split(storageObserverSource).length !== 2 ||
      !record.program.endsWith(`    ${storageObserverSource}\n  }`))
    throw Error('missing or ambiguous exact storage observer');
  return [{signature:'run()',args:[]}, ...Array.from({length:61},(_,i) =>
    ({signature:'storageObserve(uint256)',args:[String(i)]}))];
}
const storageRequire = (condition, reason) => {if (!condition) throw Error(reason);};
const canonicalWord = value => typeof value === 'string' && /^(0|[1-9][0-9]*)$/.test(value) && BigInt(value) < 2n**256n;

/** Validate an actual interpreter prefix; expected fields never supply values. */
export function storageLeanCalls(row, vectors) {
  storageRequire(Array.isArray(row?.observed) && row.observed.length <= vectors.length, 'incomplete storage Lean observation');
  return row.observed.map((actual,i) => {
    storageRequire(actual?.signature === vectors[i].signature && typeof actual.failed === 'boolean', 'storage Lean vector identity mismatch');
    storageRequire(Array.isArray(actual.revertBytes) && actual.revertBytes.every(n => Number.isInteger(n) && n >= 0 && n < 256), 'invalid storage Lean revert bytes');
    storageRequire(Array.isArray(actual.values) && (actual.failed ? actual.values.length === 0 :
      actual.values.length === 1 && canonicalWord(actual.values[0])), 'invalid storage Lean scalar value');
    storageRequire(actual.failed || actual.revertBytes.length === 0, 'storage Lean success carries revert bytes');
    storageRequire(Array.isArray(actual.returnBytes) && actual.returnBytes.length === 0, 'unexpected storage Lean raw ABI output');
    const returnData = actual.failed ? '0x'+Buffer.from(actual.revertBytes).toString('hex') :
      '0x'+BigInt(actual.values[0]).toString(16).padStart(64,'0');
    return {...vectors[i],failed:actual.failed,returnData};
  });
}

/** `returnData` is a lossless, versioned COMPARISON ENVELOPE here, not a single
 * Solidity return. Exact ABI return/revert bytes remain in `calls`. Existing
 * canonical finding/replay code compares this entire envelope, including every
 * state cell and every failure flag; no hash or truncated digest is used. */
export function storageObservation(calls, vectors) {
  storageRequire(Array.isArray(calls) && calls.length === vectors.length && calls.length === 62, 'incomplete storage call sequence');
  for (const [i,call] of calls.entries()) {
    storageRequire(call?.signature === vectors[i].signature && JSON.stringify(call.args) === JSON.stringify(vectors[i].args), 'storage call identity mismatch');
    storageRequire(typeof call.failed === 'boolean' && typeof call.returnData === 'string' && /^0x(?:[0-9a-f]{2})*$/.test(call.returnData), 'invalid storage call bytes');
    storageRequire(call.failed || /^0x[0-9a-f]{64}$/.test(call.returnData), 'invalid storage scalar ABI output');
    storageRequire(i === 0 || !call.failed, 'storage observer failed: state comparison incomplete');
  }
  storageRequire(BigInt(calls[5].returnData) <= 32n, 'storage length exceeds observation domain');
  const encoded = ['storage-observation-v1',calls.map(c => [c.signature,c.args,c.failed,c.returnData])];
  return {status:'observed',failed:calls[0].failed,
    returnData:'0x'+Buffer.from(JSON.stringify(encoded),'utf8').toString('hex'),
    encoding:'storage-observation-v1',calls};
}

/** Reconcile one actual importer prefix before scheduling a replay. This
 * validates progress only; it never replaces actual observations with expected
 * values and never declares a partial sequence a bilateral comparison. */
export function storageReplayProgress(row, vectors, prefix = []) {
  const mismatch = row?.status === 'broken' && typeof row.reason === 'string' &&
    row.reason.startsWith('runtime expectation mismatch: ');
  storageRequire(row?.status === 'working' || mismatch, row?.reason ?? 'missing storage Lean result');
  const calls = storageLeanCalls(row,vectors);
  storageRequire(JSON.stringify(calls.slice(0,prefix.length)) === JSON.stringify(prefix),
    'storage Lean replay changed an observed prefix');
  if (mismatch) storageRequire(calls.length > prefix.length &&
    row.reason === `runtime expectation mismatch: ${calls.at(-1).signature}`,
    'storage Lean replay made no progress');
  else storageRequire(calls.length === vectors.length, 'storage Lean omitted observations');
  return calls;
}

function storageExpectation(call) {
  return {signature:call.signature,args:call.args,failure:call.failed,
    expected:call.failed ? [] : [BigInt(call.returnData).toString()],
    revertBytes:call.failed ? [...Buffer.from(call.returnData.slice(2),'hex')] : []};
}

/** Real production importer/interpreter and reference EVM, on identical source.
 * Upstream stops after the first expectation mismatch. EVM outcomes initially
 * supply only those stopping gates: Upstream computes each actual outcome before
 * reading expected values (Upstream.lean's replay). On disagreement we restart
 * from deployment with the actual Lean prefix as its own expectations. Every
 * previously observed prefix must recur exactly; incomplete runs are blocked.
 * At most one restart per vector is needed, never a weakened comparison. */
export async function evaluateBatch(records, compile, work, timeout = 300000) {
  const {prepareFuzz,compareFuzz} = await import('../run.mjs');
  const {machine,observation,creationObservation} = await import('../../evm-reference/replay.mjs');
  const {mkdtempSync,writeFileSync,readFileSync,rmSync} = await import('node:fs');
  const {execFileSync} = await import('node:child_process');
  const {createHash} = await import('node:crypto');
  const root = resolve(import.meta.dirname,'../../..');
  const deadline = performance.now() + timeout;
  const remaining = () => {
    const ms = Math.floor(deadline-performance.now());
    storageRequire(ms > 0, 'storage batch deadline');
    return ms;
  };
  const sha = bytes => createHash('sha256').update(bytes).digest('hex');
  const bytes = hex => Uint8Array.from(Buffer.from(hex,'hex'));
  const results = new Array(records.length), pending = [];
  for (const [index,record] of records.entries()) {
    try {
      remaining();
      const vectors = storageVectors(record), prepared = prepareFuzz(record,compile);
      remaining();
      if (prepared.status !== 'ready') {results[index] = prepared;continue;}
      const vm = await machine(); remaining();
      const deployed = await vm.call({data:bytes(prepared.artifact.bytecode.object)}); remaining();
      const created = creationObservation(deployed.result.execResult,'constructor',deployed.metrics);
      const address = deployed.result.createdAddress;
      storageRequire(!created.failed && address, 'storage reference deployment failed');
      storageRequire(created.runtimeCodeSha256 === sha(bytes(prepared.artifact.deployedBytecode.object)), 'storage deployed runtime hash differs');
      const calls = [];
      for (const vector of vectors) {
        remaining();
        const selector = prepared.artifact.methodIdentifiers[vector.signature];
        storageRequire(typeof selector === 'string' && /^[0-9a-f]{8}$/.test(selector), 'missing storage canonical selector');
        const payload = selector+vector.args.map(n => BigInt(n).toString(16).padStart(64,'0')).join('');
        const run = await vm.call({to:address,data:bytes(payload)}); remaining();
        const actual = observation(run.result.execResult,vector.signature,run.metrics);
        storageRequire(!actual.failed || actual.exception === 'revert', 'storage reference resource failure');
        storageRequire(actual.failed || actual.values.length === 1, 'storage reference return arity');
        calls.push({...vector,failed:actual.failed,returnData:actual.returnData});
      }
      const reference = storageObservation(calls,vectors);
      pending.push({index,prepared,vectors,reference,expectations:calls.map(storageExpectation),prefix:[]});
    } catch (error) {results[index] = {status:'blocked',reason:String(error)};}
  }
  if (!pending.length) return results;
  const dir = mkdtempSync(resolve(work,'storage-lean-'));
  try {
    for (const entry of pending) {
      entry.fixture = resolve(dir,`${entry.index}.json`);
      writeFileSync(entry.fixture,JSON.stringify(entry.prepared.fixture));
    }
    let active = pending;
    for (let attempt=0; active.length && attempt<62; attempt++) {
      const jobs = active.map(entry => ({path:String(entry.index),fixture:entry.fixture,contract:'Generated',pipeline:'legacy',vectors:entry.expectations}));
      const input = resolve(dir,'jobs.json'), output = resolve(dir,'results.json'), wrapper = resolve(dir,'Replay.lean');
      writeFileSync(input,JSON.stringify(jobs));
      rmSync(output,{force:true});
      writeFileSync(wrapper,`import Solidity.Tools.Upstream\n#upstream_batch ${JSON.stringify(input)} to ${JSON.stringify(output)}\n`);
      execFileSync('lake',['env','lean','--tstack=131072','-j1',wrapper],
        {cwd:root,env:{...process.env,LEAN_NUM_THREADS:'1'},encoding:'utf8',timeout:remaining(),maxBuffer:16*1024*1024});
      remaining();
      const rows = JSON.parse(readFileSync(output,'utf8'));
      storageRequire(Array.isArray(rows) && rows.length === active.length && rows.every((r,i) => r.path === String(active[i].index)), 'storage Lean batch identity mismatch');
      const retry = [];
      for (const [i,entry] of active.entries()) {
        const row = rows[i];
        try {
          const calls = storageReplayProgress(row,entry.vectors,entry.prefix);
          if (calls.length === entry.vectors.length) {
            results[entry.index] = compareFuzz(storageObservation(calls,entry.vectors),entry.reference);
          } else {
            // Expectations are replaced only by independently recorded model
            // observations. They control progress, never the comparison oracle.
            for (const [j,call] of calls.entries()) entry.expectations[j] = storageExpectation(call);
            entry.prefix = calls;
            retry.push(entry);
          }
        } catch (error) {
          results[entry.index] = {status:'blocked',reason:String(error),reference:entry.reference,diagnostic:row};
        }
      }
      active = retry;
    }
    for (const entry of active) results[entry.index] = {status:'blocked',reason:'storage Lean replay restart bound',reference:entry.reference};
  } catch (error) {
    for (const entry of pending) if (!results[entry.index])
      results[entry.index] = {status:'blocked',reason:String(error),reference:entry.reference,
        diagnostic:{stdout:String(error.stdout ?? ''),stderr:String(error.stderr ?? '')}};
  } finally {rmSync(dir,{recursive:true,force:true});}
  return results;
}

/** Retained compatibility CLI for campaigns started before shared registration.
 * New campaigns can use ../run.mjs with --family storage.
 * Usage: node scripts/differential/families/storage.mjs --fuzz SEED COUNT
 * --family storage --compiler PATH --out DIRECTORY [--size N]. */
export async function main(args) {
  const {resolve, dirname} = await import('node:path');
  const {fileURLToPath} = await import('node:url');
  const {mkdirSync, appendFileSync, writeFileSync, existsSync, readFileSync} = await import('node:fs');
  const {seeded, minimize} = await import('../generate.mjs');
  const {evaluateFuzzBatch, finding, validateExistingFinding} = await import('../run.mjs');
  const {compiler} = await import('../../evm-reference/generated.mjs');
  const {outputDirectory} = await import('./control.mjs');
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
  const root = resolve(dirname(fileURLToPath(import.meta.url)), '../../..'), out = outputDirectory(opts['--out'], root);
  mkdirSync(out); // Fresh output only; never overwrite a campaign.
  const {execFileSync} = await import('node:child_process');
  const {createHash} = await import('node:crypto');
  const {readdirSync, lstatSync} = await import('node:fs');
  const sha = bytes => createHash('sha256').update(bytes).digest('hex');
  const call = (cmd, argv) => execFileSync(cmd,argv,{cwd:root,encoding:'utf8'}).trim();
  const identity = () => {
    const files = {};
    for (const path of call('git',['ls-files']).split('\n')) {
      if (path.startsWith('scripts/differential/findings/')) continue;
      files[path] = sha(readFileSync(resolve(root,path)));
    }
    const walk = path => {
      if (lstatSync(path).isDirectory()) for (const name of readdirSync(path).sort()) walk(resolve(path,name));
      else files[path] = sha(readFileSync(path));
    };
    walk(resolve(root,'scripts/evm-reference/node_modules'));
    return {head:call('git',['rev-parse','HEAD']), files,
      compiler:sha(readFileSync(resolve(opts['--compiler']))),
      lean:call('lean',['--version']),lake:call('lake',['--version']),node:process.version};
  };
  const before = identity();
  writeFileSync(resolve(out,'inputs-before.json'),JSON.stringify(before)+'\n');
  const compile = compiler(resolve(opts['--compiler']));
  const summary = {seed, requested:count, generated:0, agree:0, mismatch:0, blocked:0, invalid:0, findings:[]};
  const start = performance.now();
  for (let index = 0; index < count;) {
    const records = Array.from({length:Math.min(64,count-index)}, (_,j) => ({seed,index:index+j,...generate(rng,size)}));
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
          validateExistingFinding(path,fixture.data);
        } else writeFileSync(path,text,{flag:'wx'});
        if (!summary.findings.includes(fixture.name)) summary.findings.push(fixture.name);
      }
    }
    index += records.length;
    summary.seconds = (performance.now()-start)/1000;
    writeFileSync(resolve(out,'summary.json'),JSON.stringify(summary,null,2)+'\n');
    console.log(JSON.stringify(summary));
  }
  const after = identity();
  writeFileSync(resolve(out,'inputs-after.json'),JSON.stringify(after)+'\n');
  if (JSON.stringify(before) !== JSON.stringify(after)) throw Error('execution inputs changed during campaign');
  return summary.blocked || summary.invalid ? 2 : summary.mismatch ? 1 : 0;
}
import {fileURLToPath} from 'node:url';
import {resolve} from 'node:path';
if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url))
  main(process.argv.slice(2)).then(code => {process.exitCode=code;}).catch(error => {console.error(error);process.exitCode=2;});
