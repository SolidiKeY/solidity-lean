#!/usr/bin/env node
/** Continuous semantic observations using the existing EVM engine, never a proof. */
import {execFileSync} from 'node:child_process';
import {readFileSync, mkdirSync, writeFileSync, appendFileSync, readdirSync, lstatSync, realpathSync, readlinkSync} from 'node:fs';
import {resolve, dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {compiler, execute, variants} from '../evm-reference/generated.mjs';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const sha = b => createHash('sha256').update(b).digest('hex');
const require = (p, m) => {if (!p) throw Error(m);};
const mode = v => `${v.viaIR ? 'viaIR' : 'legacy'}-${v.optimizer ? 'on' : 'off'}`;

const sourceFiles=['scripts/differential/Driver.lean','scripts/differential/run.mjs',
  'scripts/differential/bounded.mjs','scripts/differential/generate.mjs',
  'scripts/differential/families/arithmetic.mjs',
  'scripts/differential/families/storage.mjs','scripts/differential/families/control.mjs',
  'scripts/differential/families/abi.mjs','scripts/self-try-adapter.mjs','scripts/solc-unit.mjs','Solidity/Tools/Upstream.lean','Solidity/Tools/SolCases.lean',
  'scripts/evm-reference/generated.mjs','scripts/evm-reference/replay.mjs',
  'scripts/evm-reference/package.json','scripts/evm-reference/package-lock.json',
  'lean-toolchain','lakefile.toml'];

function identity() {
  const files={};
  function walk(path) {
    const st=lstatSync(path);
    if (st.isSymbolicLink()) {
      const target=realpathSync(path);
      require(target.startsWith(ROOT+'/scripts/evm-reference/node_modules/'),'external dependency link');
      files[path.slice(ROOT.length+1)]={link:readlinkSync(path),sha256:sha(readFileSync(target))};
    } else if (st.isDirectory()) {
      for (const name of readdirSync(path).sort()) walk(resolve(path,name));
    } else files[path.slice(ROOT.length+1)]=sha(readFileSync(path));
  }
  for (const file of sourceFiles) walk(resolve(ROOT,file));
  walk(resolve(ROOT,'scripts/evm-reference/node_modules'));
  const lock=JSON.parse(readFileSync(resolve(ROOT,'scripts/evm-reference/package-lock.json')));
  for (const [name,pkg] of Object.entries(lock.packages)) if (name) {
    const installed=JSON.parse(readFileSync(resolve(ROOT,'scripts/evm-reference',name,'package.json')));
    require(installed.version===pkg.version,'installed package differs from lock: '+name);
  }
  const call=(cmd,args)=>execFileSync(cmd,args,{cwd:ROOT,encoding:'utf8'}).trim();
  return {revision:call('git',['rev-parse','HEAD']),
    trackedDiffSha256:sha(execFileSync('git',['diff','--binary','HEAD'],{cwd:ROOT})),
    status:call('git',['status','--porcelain','--untracked-files=all']),
    lean:call('lean',['--version']),lake:call('lake',['--version']),
    node:{version:process.version,path:realpathSync(process.execPath),sha256:sha(readFileSync(process.execPath))},
    files};
}

export function coverage(records) {
  const boundary=new Set(['0','1','2',(2n**256n-1n).toString()]);
  const families=Object.fromEntries(Array.from({length:10},(_,i)=>[i,{total:0,success:0,failure:0,aBoundary:0,bBoundary:0}]));
  for (const r of records) if (!r.refusal) {
    const f=families[r.kind];f.total++;f[r.expected.failed?'failure':'success']++;
    if (boundary.has(r.a)) f.aBoundary++;
    if (boundary.has(r.b)) f.bBoundary++;
  }
  return families;
}

export function validateRecords(records, count, seed) {
  require(records.length === count && count > 0, 'incomplete/empty generator output');
  for (const [i,r] of records.entries()) {
    require(r.index === i && r.seed === seed, 'generator identity/order mismatch');
    if (typeof r.refusal === 'string' && r.refusal.length) continue;
    require(r.schema === 1 && Number.isInteger(r.kind) && r.kind >= 0 && r.kind < 10,
      'unhandled generator grammar');
    require(typeof r.source === 'string' && r.source.includes('contract Generated'), 'missing source');
    require([r.a,r.b].every(x => typeof x === 'string' && /^(0|[1-9][0-9]*)$/.test(x) && BigInt(x)<2n**256n), 'invalid operands');
    require(typeof r.expected?.failed === 'boolean', 'missing Lean observation');
  }
}

export function summarize(rows, requested) {
  const result = {requested, admitted:0, refused:0, modes:Object.fromEntries(variants.map(v=>
    [mode(v), {agree:0,mismatch:0,blocked:0}]))};
  require(rows.length === requested && requested > 0, 'incomplete/empty report');
  for (const [i,row] of rows.entries()) {
    require(row.record.index === i, 'missing/duplicate case');
    if (row.record.refusal) {require(row.variants.length===0,'executed refusal');result.refused++;continue;}
    result.admitted++;
    require(row.variants.length===4,'incomplete compiler matrix');
    for (const [j,actual] of row.variants.entries()) {
      require(JSON.stringify(actual.variant)===JSON.stringify(variants[j]),'wrong/duplicate compiler mode');
      require(['agree','mismatch','blocked'].includes(actual.status),'unknown verdict');
      result.modes[mode(actual.variant)][actual.status]++;
    }
  }
  return result;
}

function driver(args) {
  const raw = execFileSync('lake',['env','lean','--tstack=131072','-j1','--run',
    'scripts/differential/Driver.lean',...args.map(String)],
    {cwd:ROOT,encoding:'utf8',timeout:300000,maxBuffer:64*1024*1024});
  return raw.trim().split('\n').map(JSON.parse);
}

/** Greedy operand reduction. Every candidate's expected result is recomputed by
 * Prog.run. Preserve family and mode; blocked candidates never count as shrinks.
 * This establishes a local reduction, not global or cause-preserving minimality. */
export async function shrink(record, variant, compile, generate = driver) {
  let best = record;
  const attempts = [];
  for (const field of ['a','b']) {
    const candidates = [...new Set(['0','1','2',(BigInt(best[field])/2n).toString()])];
    for (const value of candidates) {
      if (BigInt(value)>=BigInt(best[field])) continue;
      const args = ['case',best.seed,best.index,field==='a'?value:best.a,
        field==='b'?value:best.b,best.kind];
      const [candidate] = generate(args);
      require(candidate && candidate.kind===best.kind && candidate.index===best.index,
        'shrink driver identity mismatch');
      const actual = await execute(candidate,variant,compile);
      attempts.push({field,value,status:actual.status});
      if (actual.status==='mismatch') best=candidate;
    }
  }
  return {record:best,attempts,scope:'one greedy pass over operands; same family and mode; any mismatch cause'};
}

export async function main(args) {
  if (args[0] === '--fuzz') return fuzzMain(args);
  const overallStart=performance.now();
  const opts = {};
  require(args.length%2===0,'options require values');
  for (let i=0;i<args.length;i+=2) {
    require(['--compiler','--out','--count','--seed','--budget-seconds'].includes(args[i]) && !(args[i] in opts),'unknown/duplicate option');
    opts[args[i]]=args[i+1];
  }
  require(opts['--compiler'] && opts['--out'],'required: --compiler PATH --out DIRECTORY');
  const count=Number(opts['--count']??20), seed=Number(opts['--seed']??1108), budget=Number(opts['--budget-seconds']??840);
  require(Number.isSafeInteger(count)&&count>0&&count<=10000,'count must be 1..10000');
  require(Number.isSafeInteger(seed)&&seed>=0&&seed<2**32,'seed must be uint32');
  require(Number.isSafeInteger(budget)&&budget>0,'invalid budget');
  const out=resolve(opts['--out']);
  require(out!==ROOT && !out.startsWith(ROOT+'/'),'observations must be outside checkout');
  mkdirSync(out); // Never overwrite previous observations.
  const before=identity();
  before.compilerSha256=sha(readFileSync(resolve(opts['--compiler'])));
  writeFileSync(resolve(out,'inputs-before.json'),JSON.stringify(before)+'\n');
  const compile=compiler(resolve(opts['--compiler']));
  const known = await replayFindings(compile,out);
  for (const row of known) console.log(JSON.stringify({finding:row.path,status:row.status}));
  const records=driver(['sample',seed,count]);
  validateRecords(records,count,seed);
  const start=performance.now(), rows=[];
  for (const record of records) {
    const row={record,variants:[]};
    if (!record.refusal) for (const variant of variants) {
      const actual = performance.now()-start >= budget*1000 ?
        {variant,status:'blocked',reason:'overall time budget exhausted'} : await execute(record,variant,compile);
      // Persist observations before potentially failing/long shrinking or another mode.
      delete actual.creationCode; delete actual.runtimeCode;
      appendFileSync(resolve(out,'observations.jsonl'),JSON.stringify({record,actual})+'\n');
      if (actual.status==='mismatch' && performance.now()-start < budget*1000) {
        try { actual.shrink=await shrink(record,variant,compile); }
        catch(e) { actual.shrink={incomplete:true,reason:String(e)}; }
        appendFileSync(resolve(out,'shrinks.jsonl'),JSON.stringify({index:record.index,variant,shrink:actual.shrink})+'\n');
      }
      row.variants.push(actual);
    }
    if (record.refusal) appendFileSync(resolve(out,'observations.jsonl'),JSON.stringify({record,refused:true})+'\n');
    rows.push(row);
    writeFileSync(resolve(out,'progress.json'),JSON.stringify({completed:rows.length,requested:count})+'\n');
  }
  const summary=summarize(rows,count);
  const after=identity();
  after.compilerSha256=sha(readFileSync(resolve(opts['--compiler'])));
  writeFileSync(resolve(out,'inputs-after.json'),JSON.stringify(after)+'\n');
  require(JSON.stringify(before)===JSON.stringify(after),'execution inputs changed during run');
  const report={schema:1,summary,seed,known,coverage:coverage(records),
    executionLoopSeconds:(performance.now()-start)/1000,
    endToEndSeconds:(performance.now()-overallStart)/1000,softLoopBudgetSeconds:budget,
    inputs:before,
    boundary:'executable observations; not a kernel theorem; no logs in admitted grammar',rows};
  writeFileSync(resolve(out,'report.json'),JSON.stringify(report)+'\n');
  console.log(JSON.stringify(summary));
  return known.some(r => ['blocked','changed-mismatch'].includes(r.status)) || summary.refused || Object.values(summary.modes).some(m=>m.blocked||m.mismatch) ? 1 : 0;
}
if (process.argv[1] && resolve(process.argv[1])===fileURLToPath(import.meta.url))
  main(process.argv.slice(2)).then(c=>{process.exitCode=c;}).catch(e=>{console.error(e);process.exitCode=2;});

// The production importer validates an AST-only compilation, separately from
// bytecode generation. Both use the same pinned compiler and source bytes.
import {compilationUnitFixture, COMPILERS} from '../solc-unit.mjs';
import {machine, observation, creationObservation} from '../evm-reference/replay.mjs';
import {mkdtempSync, rmSync} from 'node:fs';

export function prepareFuzz(record, compile, variant = variants[0]) {
  const sources = {'generated.sol':{content:record.program}, 'Empty.sol':{content:'pragma solidity 0.8.38;'}};
  const settings = {viaIR:variant.viaIR, optimizer:{enabled:variant.optimizer,runs:200},
    evmVersion:'osaka', libraries:{}, remappings:[], outputSelection:{'*':{'':['ast']}}};
  const output = compile({language:'Solidity', sources, settings});
  if ((output.errors ?? []).some(e => e.severity === 'error'))
    return {status:'invalid', reason:'solc rejected generated source', diagnostics:output.errors};
  const fixture = compilationUnitFixture({output,sources,mainSource:'generated.sol',settings,pin:COMPILERS[1]});
  const code = compile({language:'Solidity',sources,settings:{...settings,
    metadata:{appendCBOR:false}, outputSelection:{'*':{'*':['evm.bytecode.object','evm.deployedBytecode.object','evm.methodIdentifiers']}}}});
  if ((code.errors ?? []).some(e => e.severity === 'error'))
    return {status:'blocked',reason:'reference code generation failed',diagnostics:code.errors};
  const artifact = code.contracts?.['generated.sol']?.Generated?.evm;
  require(artifact, 'missing Generated bytecode');
  return {status:'ready',record,fixture,artifact,variant};
}

export async function referenceFuzz(prepared) {
  try {
    const {artifact,record} = prepared;
    require(record.function === 'run()' && record.args.length === 0, 'unsupported fuzz ABI');
    const vm = await machine();
    const bytes = hex => Uint8Array.from(Buffer.from(hex, 'hex'));
    const deployment = await vm.call({data:bytes(artifact.bytecode.object)});
    const created = creationObservation(deployment.result.execResult, 'constructor', deployment.metrics);
    const address = deployment.result.createdAddress;
    require(!created.failed && address, 'reference deployment failed');
    require(created.runtimeCodeSha256 === sha(bytes(artifact.deployedBytecode.object)), 'deployed runtime hash differs');
    const selector = artifact.methodIdentifiers[record.function];
    require(/^[0-9a-f]{8}$/.test(selector), 'missing canonical selector');
    const run = await vm.call({to:address,data:bytes(selector)});
    const actual = observation(run.result.execResult, record.function, run.metrics);
    require(!actual.failed || actual.exception === 'revert', 'reference resource failure');
    require(actual.failed || actual.values.length === 1, 'unexpected return arity');
    return {status:'observed',failed:actual.failed,returnData:actual.returnData};
  } catch (error) { return {status:'blocked',reason:String(error)}; }
}

export function leanFuzzObservation(row) {
  if (!(row?.status === 'working' || (row?.status === 'broken' && row.reason === 'runtime expectation mismatch: run()')))
    return {status:'blocked',reason:row?.reason ?? 'missing Lean result',diagnostic:row};
  const [actual] = row.observed ?? [];
  if (row.observed?.length !== 1 || actual?.signature !== 'run()' || typeof actual.failed !== 'boolean')
    return {status:'blocked',reason:'incomplete Lean observation'};
  const bytes = actual.revertBytes;
  if (!Array.isArray(bytes) || bytes.some(n => !Number.isInteger(n) || n < 0 || n > 255))
    return {status:'blocked',reason:'invalid Lean revert bytes'};
  if (actual.failed) {
    if (!Array.isArray(actual.values) || actual.values.length) return {status:'blocked',reason:'values on failed Lean call'};
    return {status:'observed',failed:true,returnData:'0x'+Buffer.from(bytes).toString('hex')};
  }
  if (bytes.length || !Array.isArray(actual.values) || actual.values.length !== 1 ||
      !/^(0|[1-9][0-9]*)$/.test(actual.values[0]) || BigInt(actual.values[0]) >= 2n**256n)
    return {status:'blocked',reason:'invalid Lean scalar return'};
  return {status:'observed',failed:false,returnData:'0x'+BigInt(actual.values[0]).toString(16).padStart(64,'0')};
}

export function compareFuzz(lean, reference) {
  if (lean.status !== 'observed' || reference.status !== 'observed') return {status:'blocked',lean,reference};
  return {status:lean.failed === reference.failed && lean.returnData === reference.returnData ? 'agree' : 'mismatch',lean,reference};
}

/** One production importer process per batch; placeholder expectations never
 * supply the observed values. Only complete interpreter outcomes are compared. */
export function leanFuzzBatch(prepared, work, timeout = 300000) {
  const dir = mkdtempSync(resolve(work, 'lean-'));
  try {
    const jobs = prepared.map((p,i) => {
      const fixture = resolve(dir, `${i}.json`);
      writeFileSync(fixture,JSON.stringify(p.fixture));
      return {path:String(i),fixture,contract:'Generated',pipeline:'legacy',
        vectors:[{signature:'run()',args:[],failure:false,expected:['0'],revertBytes:[]}]};
    });
    const input = resolve(dir,'jobs.json'), output = resolve(dir,'results.json'), wrapper = resolve(dir,'Replay.lean');
    writeFileSync(input,JSON.stringify(jobs));
    writeFileSync(wrapper,`import Solidity.Tools.Upstream\n#upstream_batch ${JSON.stringify(input)} to ${JSON.stringify(output)}\n`);
    execFileSync('lake',['env','lean','--tstack=131072','-j1',wrapper],
      {cwd:ROOT,env:{...process.env,LEAN_NUM_THREADS:'1'},encoding:'utf8',timeout:Math.max(1,Math.floor(timeout)),maxBuffer:16*1024*1024});
    const rows = JSON.parse(readFileSync(output,'utf8'));
    require(Array.isArray(rows) && rows.length === prepared.length && rows.every((r,i) => r.path === String(i)), 'Lean batch identity mismatch');
    return rows.map(leanFuzzObservation);
  } catch (error) {
    return prepared.map(() => ({status:'blocked',reason:String(error)}));
  } finally { rmSync(dir,{recursive:true,force:true}); }
}

import {generate, families, familyExports, minimizeFamily} from './generate.mjs';

/** Dispatch serially to the existing production adapters, preserving input order.
 * Control and ABI require their verified deployed self context. */
export async function evaluateFuzzBatch(records, compile, work, timeout = 300000) {
  const results = new Array(records.length), groups = new Map();
  const deadline = performance.now() + timeout;
  for (const [i, record] of records.entries()) {
    try {
      familyExports(record.family);
      require(record.function === 'run()' && Array.isArray(record.args) && record.args.length === 0 &&
        typeof record.program === 'string', 'unsupported fuzz entry');
      if (!groups.has(record.family)) groups.set(record.family, []);
      groups.get(record.family).push([i, record]);
    } catch (error) { results[i] = {status:'blocked',reason:String(error)}; }
  }
  for (const [name, entries] of groups) {
    const remaining = Math.min(300000, Math.floor(deadline - performance.now()));
    const evaluate = familyExports(name).evaluateBatch ?? evaluateScalarBatch;
    const observed = remaining <= 0 ? entries.map(() => ({status:'blocked',reason:'batch deadline'})) :
      await evaluate(entries.map(([, record]) => record), compile, work, remaining);
    require(observed.length === entries.length, 'incomplete family batch');
    for (const [j, [i]] of entries.entries()) results[i] = observed[j];
  }
  return results;
}

async function evaluateScalarBatch(records, compile, work, timeout) {
  const results = new Array(records.length), prepared = [], indices = [];
  for (const [i,record] of records.entries()) {
    try {
      const p = prepareFuzz(record, compile);
      if (p.status !== 'ready') results[i] = p;
      else { prepared.push(p); indices.push(i); }
    } catch (error) { results[i] = {status:'blocked',reason:String(error)}; }
  }
  if (prepared.length) {
    const lean = leanFuzzBatch(prepared, work, timeout);
    for (const [j,p] of prepared.entries()) results[indices[j]] = compareFuzz(lean[j], await referenceFuzz(p));
  }
  return results;
}

export function finding(record, result, minimality) {
  require(result.status === 'mismatch', 'only bilateral mismatches are findings');
  const data = {program:record.program,function:record.function,args:record.args,
    lean:result.lean,reference:result.reference,
    note:'Untriaged semantic disagreement; '+minimality,
    family:record.family,variant:variants[0]};
  const hash = sha(JSON.stringify([data.program,data.function,data.args,data.variant])).slice(0,24);
  return {name:`${record.family}-${hash}.json`,data};
}

export function findingVerdict(saved, actual) {
  if (actual.status === 'agree') return 'fixed';
  if (actual.status !== 'mismatch') return 'blocked';
  const same = (a,b) => a?.status === b?.status && a?.failed === b?.failed && a?.returnData === b?.returnData;
  return same(saved.lean,actual.lean) && same(saved.reference,actual.reference) ? 'known-mismatch' : 'changed-mismatch';
}

export function validateFinding(saved) {
  require(saved && Object.hasOwn(families, saved.family) && saved.function === 'run()' &&
    Array.isArray(saved.args) && saved.args.length === 0 && typeof saved.program === 'string' &&
    saved.variant?.viaIR === false && saved.variant?.optimizer === false, 'unsupported finding schema');
  for (const observation of [saved.lean, saved.reference])
    require(observation?.status === 'observed' && typeof observation.failed === 'boolean' &&
      typeof observation.returnData === 'string' && /^0x(?:[0-9a-f]{2})*$/.test(observation.returnData),
      'incomplete finding observation');
  require(compareFuzz(saved.lean, saved.reference).status === 'mismatch', 'finding is not a mismatch');
  return saved;
}

export async function replayFindings(compile, work, {family, timeout = 300000} = {}) {
  if (family !== undefined) familyExports(family);
  const deadline = performance.now() + timeout;
  const paths = execFileSync('git',['ls-tree','-r','-z','--name-only','HEAD','--','scripts/differential/findings/'],
    {cwd:ROOT,encoding:'utf8'}).split('\0').filter(p => p.endsWith('.json'));
  const rows = [];
  for (const path of paths) {
    const saved = JSON.parse(execFileSync('git',['show',`HEAD:${path}`],{cwd:ROOT,encoding:'utf8'}));
    validateFinding(saved);
    if (family !== undefined && saved.family !== family) continue;
    const [actual] = await evaluateFuzzBatch([saved],compile,work,Math.max(0,deadline-performance.now()));
    rows.push({path,status:findingVerdict(saved,actual),actual,saved});
  }
  return rows;
}

export function fuzzOptions(args) {
  require(args[0] === '--fuzz' && args.length >= 3, 'usage: --fuzz SEED COUNT [--family F] --compiler PATH --out DIRECTORY');
  const seed = Number(args[1]), count = Number(args[2]);
  require(/^\d+$/.test(args[1]) && Number.isSafeInteger(seed) && seed >= 0 && seed < 2**32, 'seed must be uint32');
  require(/^\d+$/.test(args[2]) && Number.isSafeInteger(count) && count > 0, 'count must be positive');
  const opts = {};
  for (let i=3; i<args.length; i+=2) {
    require(['--family','--compiler','--out','--budget-seconds','--size'].includes(args[i]) && args[i+1] !== undefined && !(args[i] in opts), 'unknown, duplicate or missing fuzz option');
    opts[args[i]] = args[i+1];
  }
  require(opts['--compiler'] && opts['--out'], 'required: --compiler PATH --out DIRECTORY');
  const family = opts['--family'] ?? 'arithmetic', size = Number(opts['--size'] ?? 3), budget = Number(opts['--budget-seconds'] ?? 840);
  require(Object.hasOwn(families, family), 'unknown family');
  require(Number.isSafeInteger(size) && size >= 1 && size <= 32, 'size must be 1..32');
  require(Number.isSafeInteger(budget) && budget > 0, 'invalid budget');
  return {seed,count,family,size,budget,compiler:resolve(opts['--compiler']),out:resolve(opts['--out'])};
}

export async function fuzzMain(args) {
  const opts = fuzzOptions(args), start = performance.now(), deadline = start + opts.budget * 1000;
  opts.out = familyExports('control').outputDirectory(opts.out, ROOT);
  mkdirSync(opts.out);
  const compile = compiler(opts.compiler);
  const inputs = identity();
  inputs.compilerSha256 = sha(readFileSync(opts.compiler));
  writeFileSync(resolve(opts.out,'inputs.json'),JSON.stringify(inputs)+'\n');
  const known = await replayFindings(compile,opts.out,{family:opts.family,timeout:Math.max(0,deadline-performance.now())});
  for (const row of known) console.log(JSON.stringify({finding:row.path,status:row.status}));
  const summary = {requested:opts.count,generated:0,bilateral:0,agree:0,mismatch:0,invalid:0,blocked:0,
    shrunk:0,unresolvedShrinks:0,knownRecurrences:0,findings:[],known,variant:variants[0]};
  const iterator = generate(opts.seed,opts.count,{family:opts.family,size:opts.size}), memo = new Map();
  while (summary.generated < opts.count && performance.now() < deadline) {
    const records = [];
    for (let i=0; i<16 && summary.generated+records.length<opts.count; i++) records.push(iterator.next().value);
    const results = await evaluateFuzzBatch(records,compile,opts.out,Math.max(1,Math.min(300000,deadline-performance.now())));
    for (const [i,record] of records.entries()) {
      const actual = results[i]; summary.generated++; summary[actual.status]++;
      if (actual.status === 'agree' || actual.status === 'mismatch') summary.bilateral++;
      appendFileSync(resolve(opts.out,'observations.jsonl'),JSON.stringify({record,actual})+'\n');
      if (actual.status === 'mismatch') {
        // Exempt only the exact original input and committed observations. A
        // new failure that merely shrinks into an old finding still fails.
        if (known.some(row => row.status === 'known-mismatch' && row.saved.family === record.family && row.saved.program === record.program &&
            row.saved.function === record.function && JSON.stringify(row.saved.args) === JSON.stringify(record.args) &&
            findingVerdict(row.saved,actual) === 'known-mismatch')) summary.knownRecurrences++;
        // Shrinks of one cause revisit the same candidates: reuse this run's
        // completed bilateral outcome for identical text (both sides are
        // deterministic), never a blocked one.
        const evaluate = async candidate => {
          if (memo.has(candidate.program)) return memo.get(candidate.program);
          if (performance.now() >= deadline) return {status:'blocked',reason:'campaign deadline'};
          const [actual] = await evaluateFuzzBatch([candidate],compile,opts.out,Math.max(1,Math.min(300000,deadline-performance.now())));
          if (actual.status !== 'blocked') memo.set(candidate.program,actual);
          return actual;
        };
        try {
          const reduced = await minimizeFamily(record,evaluate);
          appendFileSync(resolve(opts.out,'shrinks.jsonl'),JSON.stringify(reduced)+'\n');
          if (reduced.complete) {
            const fixture = finding(reduced.record,reduced.observation,reduced.minimality);
            const dir = resolve(ROOT,'scripts/differential/findings'); mkdirSync(dir,{recursive:true});
            const path = resolve(dir,fixture.name);
            // Never overwrite a committed fixture: its old observations are the replay baseline.
            try { writeFileSync(path,JSON.stringify(fixture.data,null,2)+'\n',{flag:'wx'}); }
            catch (error) {
              if (error.code !== 'EEXIST') throw error;
              validateExistingFinding(path,fixture.data);
            }
            summary.shrunk++; if (!summary.findings.includes(fixture.name)) summary.findings.push(fixture.name);
          } else summary.unresolvedShrinks++;
        } catch (error) {
          summary.unresolvedShrinks++;
          appendFileSync(resolve(opts.out,'shrinks.jsonl'),JSON.stringify({index:record.index,error:String(error)})+'\n');
        }
      }
    }
    summary.elapsedSeconds = (performance.now()-start)/1000;
    writeFileSync(resolve(opts.out,'progress.json'),JSON.stringify(summary)+'\n');
    console.log(JSON.stringify({completed:summary.generated,bilateral:summary.bilateral,mismatch:summary.mismatch,blocked:summary.blocked,seconds:summary.elapsedSeconds}));
  }
  const after = identity();
  after.compilerSha256 = sha(readFileSync(opts.compiler));
  writeFileSync(resolve(opts.out,'inputs-after.json'),JSON.stringify(after)+'\n');
  const stable = input => ({...input,status:input.status.split('\n').filter(line => !line.includes('scripts/differential/findings/')).join('\n')});
  require(JSON.stringify(stable(inputs)) === JSON.stringify(stable(after)), 'execution inputs changed during fuzz run');
  summary.unrun = opts.count-summary.generated;
  summary.elapsedSeconds = (performance.now()-start)/1000;
  writeFileSync(resolve(opts.out,'report.json'),JSON.stringify({options:opts,summary,boundary:'External executable observations, not a kernel theorem. Fuzz uses legacy unoptimized solc; ordinary sample mode retains all four variants.'})+'\n');
  console.log(JSON.stringify(summary));
  return summary.unrun || summary.invalid || summary.blocked || summary.mismatch > summary.knownRecurrences || summary.unresolvedShrinks ||
    known.some(r => ['blocked','changed-mismatch'].includes(r.status)) ? 1 : 0;
}

/** Do not count a collision, directory, symlink or stale observation as a saved
 * fixture. Existing baselines are never overwritten by a campaign. */
export function validateExistingFinding(path, expected) {
  require(lstatSync(path).isFile(), 'existing finding must be a regular file');
  const saved = JSON.parse(readFileSync(path,'utf8'));
  require(saved.program === expected.program && saved.function === expected.function &&
    JSON.stringify(saved.args) === JSON.stringify(expected.args) && saved.family === expected.family &&
    saved.variant?.viaIR === expected.variant.viaIR && saved.variant?.optimizer === expected.variant.optimizer &&
    typeof saved.note === 'string' && findingVerdict(saved,compareFuzz(expected.lean,expected.reference)) === 'known-mismatch',
    'existing finding differs; review its baseline before continuing');
}

// ---------------------------------------------------------------------------
// State-sensitive replay on one deployment (relation packet df2-state-relation/1.0.0-draft4).
// Opt-in API for generated programs; `main` and `fuzzMain` do not call it.
import {checkSubsetV2, solcLayoutV2, checkLayoutV2, layoutBatchCommandV2, leanLayoutsV2,
  referenceBoundaryMachineV2, observeReferenceSequenceV2, stepVectorsV2, generatedManifestV2,
  contextBatchCommandV2, checkContextV2, compareStateSequenceV2, sealReplayV2, checkReplayV2, referenceProfileV2,
  boundaryObserverV2, ReplayIdentityError, canonicalWireV2, replayIdentityV2} from './state-observation.mjs';

export const stateRelationV2 = 'df2-state-relation/1.0.0-draft4';
const referenceSenderV2 = '0x' + '12'.repeat(20);

function leanRun(dir, name, text, deadline) {
  const remaining = Math.floor(deadline - performance.now());
  require(remaining > 0, 'batch deadline');
  const file = resolve(dir, name);
  writeFileSync(file, text);
  return execFileSync('lake', ['env', 'lean', '--tstack=131072', '-j1', file],
    {cwd:ROOT, env:{...process.env, LEAN_NUM_THREADS:'1'}, encoding:'utf8', timeout:remaining, maxBuffer:64 * 1024 * 1024});
}

/** The Lean build the observations come from: the toolchain, the committed tree of
 * `Solidity/` and the digest of any uncommitted change to it or the build files. */
function leanBuildV2() {
  const git = args => execFileSync('git', args, {cwd:ROOT, encoding:'utf8', maxBuffer:256 * 1024 * 1024});
  return {toolchain:readFileSync(resolve(ROOT, 'lean-toolchain'), 'utf8').trim(),
    tree:git(['rev-parse', 'HEAD:Solidity']).trim(),
    uncommitted:sha(git(['diff', 'HEAD', '--', 'Solidity', 'lakefile.toml', 'lean-toolchain']) +
      git(['ls-files', '--others', '--exclude-standard', '--', 'Solidity']))};
}

/** The relation context of a sequence whose step 0 created the contract. */
function sequenceContext(sequence, deployed) {
  const before = sequence.reached[0].boundaries.before.world;
  return {target:sequence.reached[0].created, sender:referenceSenderV2,
    senderBefore:BigInt(before.accounts.find(a => a.address === referenceSenderV2)?.account?.balance ?? '0'),
    accountsBefore:before.accounts.filter(a => a.account !== null).map(a => a.address), deployed, timestamp:0n};
}

/** Each record `{program, calls}` (contract `Generated`; `calls` are canonical
 * signatures without arguments, static returns) runs on one deployment on both sides:
 * the v1 subset (§1a) and layout admission (L) gate it; the reference sequence comes
 * first and its outcomes are the Lean vectors' expectations; the Lean profile batch
 * records each boundary (`observing`); `compareStateSequenceV2` gives the verdict.
 * Results keep input order: `invalid` (unadmitted, never a mismatch), `blocked` (a
 * tool failed or the deadline passed), or the comparison with its sealed replay
 * identity: the fixture with the batch manifest the Lean rows carry (so a record
 * replays within its batch, `replayStateSequenceBatch`), the source, the calls, the
 * compiler (the pinned hash enforced by `compiler()`, the version measured from solc's
 * metadata, the variant) and the observation (reference machine, profile, observer,
 * relation, Lean build). One Lean process derives every layout (one per record when
 * that fails) and one runs the observed batch; if it fails every ready record is blocked. */
export async function stateSequenceBatch(records, compile, work, timeout = 300000) {
  const results = new Array(records.length), ready = [];
  const deadline = performance.now() + timeout;
  const unsupported = reason => ({status:'invalid', reason});
  for (const [i, record] of records.entries()) {
    try {
      require(typeof record?.program === 'string' && Array.isArray(record.calls) && record.calls.length > 0 &&
        record.calls.every(c => typeof c === 'string' && /^[A-Za-z_][A-Za-z0-9_]*\(\)$/.test(c)), 'unsupported state sequence');
      const prepared = prepareFuzz(record, compile);
      if (prepared.status !== 'ready') { results[i] = prepared; continue; }
      const sources = {'generated.sol':{content:record.program}, 'Empty.sol':{content:'pragma solidity 0.8.38;'}};
      const meta = compile({language:'Solidity', sources, settings:{viaIR:prepared.variant.viaIR,
        optimizer:{enabled:prepared.variant.optimizer, runs:200}, evmVersion:'osaka', libraries:{}, remappings:[],
        metadata:{appendCBOR:false}, outputSelection:{'*':{'*':['abi', 'metadata', 'storageLayout',
          'evm.deployedBytecode.immutableReferences', 'evm.deployedBytecode.object']}}}}).contracts?.['generated.sol']?.Generated;
      require(meta?.evm?.deployedBytecode?.object === prepared.artifact.deployedBytecode.object, 'layout compilation differs');
      const version = JSON.parse(meta.metadata).compiler.version;
      require(COMPILERS[1].version.startsWith(version + '.'), 'compiler version differs from the pin: ' + version);
      const subset = checkSubsetV2(meta.storageLayout);
      if (subset.status !== 'admitted') { results[i] = {status:'invalid', reason:subset.reason, subset}; continue; }
      const ids = prepared.artifact.methodIdentifiers;
      if (!record.calls.every(c => /^[0-9a-f]{8}$/.test(ids[c] ?? ''))) { results[i] = unsupported('call without an external selector'); continue; }
      // §3 v1: static return types only (value types and fixed arrays of them).
      const staticType = /^(bool|address|u?int[0-9]*|bytes([1-9]|[12][0-9]|3[0-2]))(\[[0-9]+\])*$/;
      const outputs = c => meta.abi.find(f => f.type === 'function' && f.name + '()' === c && f.inputs.length === 0)?.outputs;
      if (!record.calls.every(c => outputs(c)?.every(o => staticType.test(o.type)))) {
        results[i] = unsupported('dynamic or tuple return (static returns only)'); continue;
      }
      require(performance.now() < deadline, 'batch deadline');
      const sequence = await observeReferenceSequenceV2(await referenceBoundaryMachineV2(), [
        {identity:'deploy', to:null, data:'0x' + prepared.artifact.bytecode.object},
        ...record.calls.map((c, k) => ({identity:'call' + k, to:{deployed:'0'}, data:'0x' + ids[c]}))]);
      let vectors;
      try { vectors = stepVectorsV2(sequence, record.calls); }
      catch (error) { results[i] = unsupported(String(error)); continue; }
      ready.push({i, record, prepared, meta, version, sequence, vectors});
    } catch (error) { results[i] = {status:'blocked', reason:String(error)}; }
  }
  if (!ready.length) return results;
  const dir = mkdtempSync(resolve(work, 'state-'));
  try {
    const lean = leanBuildV2();
    const fixtures = ready.map((r, j) => {
      const fixture = resolve(dir, `${j}.json`);
      writeFileSync(fixture, JSON.stringify(r.prepared.fixture));
      return fixture;
    });
    // A layout the Lean importer cannot derive leaves only its own record unadmitted.
    let layouts;
    try {
      layouts = leanLayoutsV2(leanRun(dir, 'Layout.lean',
        layoutBatchCommandV2(fixtures.map(fixture => ({fixture, contract:'Generated'}))), deadline), ready.length);
    } catch {
      layouts = fixtures.map((fixture, j) => {
        try { return leanLayoutsV2(leanRun(dir, `Layout${j}.lean`, layoutBatchCommandV2([{fixture, contract:'Generated'}]), deadline), 1)[0]; }
        catch (error) { return {error:String(error)}; }
      });
    }
    const manifest = resolve(dir, 'manifest.json'), input = resolve(dir, 'jobs.json'), output = resolve(dir, 'rows.json');
    const manifestText = JSON.stringify(generatedManifestV2(fixtures));
    writeFileSync(manifest, manifestText);
    writeFileSync(input, JSON.stringify(ready.map((r, j) => ({path:String(j), fixture:fixtures[j], contract:'Generated',
      pipeline:'legacy', vectors:r.vectors}))));
    leanRun(dir, 'Batch.lean', contextBatchCommandV2(manifest, input, output, {observe:true}), deadline);
    const rows = JSON.parse(readFileSync(output, 'utf8'));
    require(Array.isArray(rows) && rows.length === ready.length && rows.every((r, j) => r.path === String(j)),
      'Lean batch identity mismatch');
    for (const [j, r] of ready.entries()) {
      try {
        if (layouts[j].error !== undefined) { results[r.i] = {status:'blocked', reason:'Lean layout: ' + layouts[j].error}; continue; }
        const admission = checkLayoutV2(solcLayoutV2(r.meta.storageLayout), layouts[j]);
        if (admission.status !== 'admitted') { results[r.i] = {status:'invalid', reason:'layout not admitted', admission}; continue; }
        const components = {
          fixture:{manifestSha256:sha(manifestText), sha256:sha(readFileSync(fixtures[j]))},
          source:{sha256:sha(r.record.program)}, calls:r.sequence.calls,
          compiler:{pin:COMPILERS[1].sha256, version:r.version, variant:mode(r.prepared.variant)},
          observation:{machine:r.sequence.machine, context:referenceProfileV2, observer:boundaryObserverV2,
            relation:stateRelationV2, lean}};
        checkContextV2(components, [rows[j]]);
        const context = sequenceContext(r.sequence, {object:r.prepared.artifact.deployedBytecode.object,
          immutableReferences:r.meta.evm.deployedBytecode.immutableReferences});
        const comparison = compareStateSequenceV2(layouts[j].storage, rows[j], r.sequence, context, r.record.calls);
        results[r.i] = {status:comparison.status, comparison, components, seal:sealReplayV2(components, r.sequence),
          sequence:r.sequence};
      } catch (error) { results[r.i] = {status:'blocked', reason:String(error)}; }
    }
  } catch (error) {
    for (const r of ready) results[r.i] ??= {status:'blocked', reason:String(error)};
  } finally { rmSync(dir, {recursive:true, force:true}); }
  return results;
}

/** Replay saved state-sequence results: re-run the same records as one batch (the
 * identity binds the batch manifest) and check each sealed identity with
 * `checkReplayV2`; a changed component throws `ReplayIdentityError`. Per record:
 * `replayed` (same reference sequence and verdict), `nondeterministic` (the sequence
 * or the verdict differs under the same identity), `unreplayable` (no sealed result
 * now, e.g. now unadmitted or blocked; `result` says why), or `unsealed` (the saved
 * result was itself unadmitted or blocked, so there is no identity to check). */
export async function replayStateSequenceBatch(saved, records, compile, work, timeout = 300000) {
  require(Array.isArray(saved) && Array.isArray(records) && saved.length === records.length && saved.length > 0,
    'one saved result per record');
  const now = await stateSequenceBatch(records, compile, work, timeout);
  return now.map((result, i) => {
    // Only a comparison is sealed; a saved verdict without its seal is no replay record.
    if (!saved[i]?.seal) {
      if (['agree', 'mismatch', 'inconclusive'].includes(saved[i]?.status))
        throw new ReplayIdentityError('saved result ' + i + ' has no sealed identity', ['observation']);
      return {status:'unsealed', verdict:result.status, result};
    }
    if (!result.seal) return {status:'unreplayable', result};
    const replay = checkReplayV2(saved[i].seal, result.components, result.sequence);
    const status = replay === 'replayed' && result.status === saved[i].status ? 'replayed' : 'nondeterministic';
    return {status, verdict:result.status, result};
  });
}

/** The cause of a state-sequence mismatch, as minimization keeps it: the kind at the
 * first violation (`creation-lean` / `creation-reference` for the side whose creation
 * failed, `outcome-status` / `outcome-data`, `panic`, `evm-failure:<exception>` for a
 * reference failure other than revert, or `state`), and for `state` each failed
 * relation as relation:kind:path:reason, without the values (deleting an earlier call
 * may change a value, not the cause). `key` is that cause as one string. */
export function stateTriage(result) {
  require(result?.status === 'mismatch' && Number.isInteger(result.comparison?.at), 'only mismatches are triaged');
  const step = result.comparison.steps[result.comparison.at];
  const reason = String(step?.reason ?? '');
  const kind = /^triage: /.test(reason) ? 'evm-failure:' + reason.slice('triage: reference '.length) :
    reason === 'outcome' ? (step.lean?.failed === (step.reference?.status === 'failed') ? 'outcome-data' : 'outcome-status') :
    reason === 'Lean panic' ? 'panic' : reason === 'Lean deployment failed' ? 'creation-lean' :
    reason === 'the reference creation failed' ? 'creation-reference' : 'state';
  const relations = kind !== 'state' ? [] : [...new Set((step.failures ?? []).map(f =>
    [f.relation, f.kind, f.path ?? '', f.reason ?? ''].join(':')))].sort();
  require(kind !== 'state' || relations.length > 0, 'state mismatch without failed relations');
  return {at:result.comparison.at, kind, relations, key:[kind, ...relations].join('|')};
}

/** Call-sequence minimization for a mismatching record, by the same cause
 * (`stateTriage` key): first the calls after the first violation are dropped (a
 * candidate like any other, kept only if the cause is unchanged), then single calls are
 * deleted to a fixed point, each round's candidates evaluated in one batch. `1-minimal`
 * is claimed only at a fixed point where every candidate of the last round was
 * evaluated (none blocked) before the deadline; otherwise the scope says why not. A
 * quarter of `timeout` is kept for the final run of the record alone, so its sealed
 * identity replays alone; if that run is blocked, `result` is null. The program is not
 * reduced here (family minimizers reduce programs). `evaluate` defaults to
 * `stateSequenceBatch` (records, compile, work, timeout). */
export async function minimizeStateSequence(record, compile, work, {timeout = 300000, evaluate = stateSequenceBatch} = {}) {
  const deadline = performance.now() + timeout, reserve = timeout / 4;
  const run = async (batch, until) => evaluate(batch, compile, work, Math.max(1, Math.floor(until - performance.now())));
  const [first] = await run([record], deadline - reserve);
  const cause = stateTriage(first).key;
  const same = r => r?.status === 'mismatch' && stateTriage(r).key === cause;
  let best = record, attempts = 1, unknown = false, fixed = false;
  const at = first.comparison.at;
  if (at >= 1 && at < record.calls.length) {
    const cut = {...record, calls:record.calls.slice(0, at)};
    const [r] = await run([cut], deadline - reserve); attempts++;
    if (same(r)) best = cut;
  }
  while (best.calls.length > 1 && performance.now() < deadline - reserve) {
    const candidates = best.calls.map((_, k) => ({...best, calls:best.calls.filter((__, j) => j !== k)}));
    const results = await run(candidates, deadline - reserve); attempts += candidates.length;
    const k = results.findIndex(same);
    if (k >= 0) { best = candidates[k]; continue; }
    unknown = results.some(r => r?.status === 'blocked');
    fixed = true;
    break;
  }
  const [result] = await run([best], deadline); attempts++;
  if (result?.status !== 'blocked') require(same(result), 'minimized record does not reproduce the mismatch');
  const scope = best.calls.length === 1 || (fixed && !unknown) ? '1-minimal' :
    unknown ? 'not minimal: a candidate was blocked' : 'not minimal: deadline reached';
  return {record:best, result:result?.status === 'blocked' ? null : result, attempts, cause,
    scope:scope + ' under call deletion for one cause; program not reduced'};
}

/** A saved state-sequence finding: the record, its triage, the comparison up to the
 * first violation, and the sealed replay identity (which covers the record, not the
 * triage: the triage is recomputed on replay). Untriaged as a semantic claim. */
export function stateFinding(record, result, scope) {
  require(result?.seal && result.components, 'a finding needs a sealed result');
  const triage = stateTriage(result);
  const data = {schema:'df2-state-finding/1', program:record.program, calls:record.calls, triage,
    steps:result.comparison.steps.slice(0, triage.at + 1), status:result.status, seal:result.seal,
    components:result.components, variant:variants[0], note:'Untriaged state disagreement; ' + scope};
  const hash = sha(JSON.stringify([data.program, data.calls, data.variant])).slice(0, 24);
  return {name:`state-${hash}.json`, data};
}

/** `fixed` (now agrees), `known-mismatch` (same first violation and cause),
 * `changed-mismatch`, or `blocked` (anything else, including now unadmitted). */
export function stateFindingVerdict(saved, actual) {
  require(typeof saved?.triage?.key === 'string' && Number.isInteger(saved.triage.at), 'finding without triage');
  if (actual?.status === 'agree') return 'fixed';
  if (actual?.status !== 'mismatch') return 'blocked';
  const now = stateTriage(actual);
  return now.at === saved.triage.at && now.key === saved.triage.key ? 'known-mismatch' : 'changed-mismatch';
}

/** Replay one saved finding by its sealed identity (`replayStateSequenceBatch`): a
 * changed component throws `ReplayIdentityError`. Under the same identity the verdict is
 * `known-mismatch` when it replays, `nondeterministic` when the reference sequence or
 * the verdict changed, `blocked` when no sealed result came back. Opt-in
 * `acrossLeanBuilds` (off by default): when the only changed component is the
 * observation's Lean build (toolchain, `Solidity/` tree or uncommitted change), with
 * every other component, the rest of the observation and the reference-sequence digest
 * byte-identical to the saved ones, the verdict is judged anew (`stateFindingVerdict`)
 * with replay `lean-build-changed`, so a Lean fix can show `fixed`. */
export async function replayStateFinding(saved, compile, work, {timeout = 300000, acrossLeanBuilds = false} = {}) {
  require(saved?.schema === 'df2-state-finding/1' && saved.status === 'mismatch' && saved.seal &&
    saved.components !== null && typeof saved.components === 'object', 'unsupported state finding');
  require(acrossLeanBuilds === true || acrossLeanBuilds === false, 'acrossLeanBuilds flag');
  require(canonicalWireV2(replayIdentityV2(saved.components)) === canonicalWireV2(saved.seal.identity),
    'saved components differ from the seal');
  const deadline = performance.now() + timeout;
  const record = {program:saved.program, calls:saved.calls};
  try {
    const [replay] = await replayStateSequenceBatch([{status:saved.status, seal:saved.seal}], [record], compile, work, timeout);
    const verdict = replay.status === 'replayed' ? stateFindingVerdict(saved, replay.result) :
      replay.status === 'nondeterministic' ? 'nondeterministic' : 'blocked';
    return {verdict, replay:replay.status, result:replay.result};
  } catch (error) {
    if (!acrossLeanBuilds || !(error instanceof ReplayIdentityError) || error.changed?.join() !== 'observation') throw error;
    const [now] = await stateSequenceBatch([record], compile, work, Math.max(1, Math.floor(deadline - performance.now())));
    if (!now.seal) return {verdict:'blocked', replay:'unreplayable', result:now};
    const strip = c => canonicalWireV2({...c, observation:{...c.observation, lean:null}});
    if (strip(now.components) !== strip(saved.components)) throw error;
    if (now.seal.sequence !== saved.seal.sequence) return {verdict:'nondeterministic', replay:'nondeterministic', result:now};
    return {verdict:stateFindingVerdict(saved, now), replay:'lean-build-changed', result:now};
  }
}
