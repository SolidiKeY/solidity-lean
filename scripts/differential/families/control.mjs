import {realpathSync} from 'node:fs';
import {resolve, dirname, basename} from 'node:path';

/** Bounded control-flow programs. Statements are closed over a/b, so deletion
 * preserves scope during the framework's statement/literal minimization. */
export function generate(rng, size) {
  if (!Number.isSafeInteger(size) || size < 1 || size > 32) throw Error('size must be 1..32');
  const n = () => rng.int(17), pick = xs => xs[rng.int(xs.length)];
  const statements = [];
  for (let k = 0; k < size; k++) {
    const x = n(), y = n(), limit = 1 + rng.int(5);
    const condition = `a ${pick(['<', '<=', '==', '!=', '>', '>='])} uint256(${x})`;
    const step = `a = (a + uint256(${y})) % uint256(257);`;
    const loopBody = `if (i == uint256(${rng.int(limit + 1)})) continue; if (a == uint256(${x})) break; ${step}`;
    statements.push(pick([
      `if (${condition}) { ${step} } else { b = a; }`,
      `{ uint256 bound = uint256(${limit}); for (uint256 i = 0; i < bound; i++) { ${loopBody} } }`,
      `{ uint256 bound = uint256(${limit}); uint256 i = 0; while (i < bound) { i++; ${loopBody} } }`,
      `{ uint256 bound = uint256(${limit}); uint256 i = 0; do { i++; ${loopBody} } while (i < bound); }`,
      `a = helper(a, uint256(${x}));`,
      `require(${condition}, "control require");`,
      `assert(${condition});`,
      `if (${condition}) revert("control revert");`,
      `if (${condition}) revert Control(a);`,
      `if (${condition}) return a + ticks;`,
      `try this.probe(a, uint256(${x})) returns (uint256 value) { a = value; } catch Error(string memory) { a = uint256(${y}); } catch Panic(uint256) { b = a; } catch (bytes memory) { a = b; }`
    ]));
  }
  return render({family:'control', a:String(n()), b:String(n()), modifier:rng.int(3), statements});
}
export function render(spec) {
  const {a, b, statements} = spec;
  const modifier = ['',` guarded(uint256(${a}))`,' twice'][spec.modifier];
  const program = `pragma solidity 0.8.38; contract Generated {
    error Control(uint256 value);
    uint256 ticks;
    modifier guarded(uint256 x) { require(x != 16, "guard"); _; }
    modifier twice() { ticks++; _; ticks++; _; }
    function helper(uint256 x, uint256 y) internal pure returns (uint256) {
      if (x < y) return y; return x % 257;
    }
    function probe(uint256 x, uint256 y) external pure returns (uint256) {
      if (x == y) revert Control(x);
      require(x > y, "probe"); assert(x != 16); return x;
    }
    function run() external${modifier} returns (uint256) {
      uint256 a = uint256(${a}); uint256 b = uint256(${b});
      ${statements.join(' ')} return a + ticks;
    }
  }`;
  return {...spec, program, function:'run()', args:[]};
}

/** Family-local entry point because the frozen registry only admits arithmetic.
 * Uses production source admission, interpreter and reference EVM; refusals and
 * incomplete shrinking fail the campaign and remain in its denominator.
 * node scripts/differential/families/control.mjs --fuzz SEED COUNT --family control --compiler /path/to/soljson.js --out /absolute/path
 */
export async function controlOptions(args) {
  const {fuzzOptions} = await import('../run.mjs');
  const familyIndex = args.indexOf('--family');
  if (familyIndex < 0 || args[familyIndex + 1] !== 'control') throw Error('expected --family control');
  const parsed = [...args]; parsed[familyIndex + 1] = 'arithmetic';
  return {...fuzzOptions(parsed), family:'control'};
}
/** Family-local deployment adapter. The generic runner uses selfAddress=0;
 * that is not the environment of a deployed self-call. Supply the existing
 * replay context protocol and check its address against every actual EVM deployment.
 * The protocol tag does not invoke the self-try structural admission helper.
 * No expected return value or call outcome comes from this adapter.
 */
export async function evaluateBatch(records, compile, work, timeout = 300000) {
  const {prepareFuzz,leanFuzzObservation,compareFuzz}=await import('../run.mjs');
  const {SELF_TRY_ADDRESS}=await import('../../self-try-adapter.mjs');
  const {machine,observation,creationObservation}=await import('../../evm-reference/replay.mjs');
  const {mkdtempSync,writeFileSync,readFileSync,rmSync}=await import('node:fs');
  const {resolve}=await import('node:path');
  const {execFileSync}=await import('node:child_process');
  const {createHash}=await import('node:crypto');
  const sha=b=>createHash('sha256').update(b).digest('hex');
  const root=resolve(import.meta.dirname,'../../..');
  const results=new Array(records.length), prepared=[], indices=[];
  for(const [i,record] of records.entries()) {
    try {
      if(record.family!=='control'||record.function!=='run()'||!Array.isArray(record.args)||record.args.length) throw Error('unsupported control family entry');
      const p=prepareFuzz(record,compile);
      if(p.status!=='ready') results[i]=p;
      else {prepared.push(p);indices.push(i);}
    } catch(error) {results[i]={status:'blocked',reason:String(error)};}
  }
  if(!prepared.length) return results;
  const dir=mkdtempSync(resolve(work,'control-lean-'));
  let lean;
  try {
    const jobs=prepared.map((p,i)=>{
      const fixture=resolve(dir,i+'.json');writeFileSync(fixture,JSON.stringify(p.fixture));
      return {path:String(i),fixture,contract:'Generated',pipeline:'legacy',requiresSelfContext:true,
        hostContext:{kind:'direct-self-try',selfAddress:SELF_TRY_ADDRESS},
        vectors:[{signature:'run()',args:[],failure:false,expected:['0'],revertBytes:[]}]};
    });
    const input=resolve(dir,'jobs.json'),output=resolve(dir,'results.json'),wrapper=resolve(dir,'Replay.lean');
    writeFileSync(input,JSON.stringify(jobs));
    writeFileSync(wrapper,`import Solidity.Tools.Upstream\n#upstream_batch ${JSON.stringify(input)} to ${JSON.stringify(output)}\n`);
    execFileSync('lake',['env','lean','--tstack=131072','-j1',wrapper],
      {cwd:root,env:{...process.env,LEAN_NUM_THREADS:'1'},encoding:'utf8',timeout:Math.max(1,Math.floor(timeout)),maxBuffer:16*1024*1024});
    const rows=JSON.parse(readFileSync(output,'utf8'));
    if(!Array.isArray(rows)||rows.length!==prepared.length||rows.some((r,i)=>r.path!==String(i))) throw Error('incomplete control Lean batch');
    lean=rows.map(row=>row.selfAddress===SELF_TRY_ADDRESS ? leanFuzzObservation(row) :
      {status:'blocked',reason:'Lean deployment context was not confirmed'});
  } catch(error) {lean=prepared.map(()=>({status:'blocked',reason:String(error)}));}
  finally {rmSync(dir,{recursive:true,force:true});}
  for(const [i,p] of prepared.entries()) {
    let reference;
    try {
      const vm=await machine(), bytes=hex=>Uint8Array.from(Buffer.from(hex,'hex'));
      const deployment=await vm.call({data:bytes(p.artifact.bytecode.object)});
      const created=creationObservation(deployment.result.execResult,'constructor',deployment.metrics);
      const address=deployment.result.createdAddress;
      if(created.failed||!address||BigInt(address.toString()).toString()!==SELF_TRY_ADDRESS) throw Error('control deployment context differs from EVM');
      if(created.runtimeCodeSha256!==sha(bytes(p.artifact.deployedBytecode.object))) throw Error('deployed runtime hash differs');
      const selector=p.artifact.methodIdentifiers['run()'];
      if(!/^[a-f0-9]{8}$/.test(selector)) throw Error('missing run selector');
      const run=await vm.call({to:address,data:bytes(selector)});
      const actual=observation(run.result.execResult,'run()',run.metrics);
      if((actual.failed&&actual.exception!=='revert')||(!actual.failed&&actual.values.length!==1)) throw Error('incomplete control EVM observation');
      reference={status:'observed',failed:actual.failed,returnData:actual.returnData};
    } catch(error) {reference={status:'blocked',reason:String(error)};}
    results[indices[i]]=compareFuzz(lean[i],reference);
  }
  return results;
}

/** Resolve the existing parent before creating output: lexical containment alone
 * lets an external symlink route campaign evidence back into the checkout. */
export function outputDirectory(path, root) {
  const target = resolve(path);
  const actual = resolve(realpathSync(dirname(target)), basename(target));
  const checkout = realpathSync(root);
  if (actual === checkout || actual.startsWith(checkout + '/'))
    throw Error('output must be outside checkout');
  return actual;
}

export async function main(args) {
  const {finding, findingVerdict, validateExistingFinding} = await import('../run.mjs');
  const {seeded, minimize} = await import('../generate.mjs');
  const {compiler} = await import('../../evm-reference/generated.mjs');
  const {mkdirSync, appendFileSync, writeFileSync, readFileSync} = await import('node:fs');
  const {execFileSync} = await import('node:child_process');
  const {createHash} = await import('node:crypto');
  const opts = await controlOptions(args);
  const root = resolve(import.meta.dirname, '../../..');
  opts.out = outputDirectory(opts.out, root);
  mkdirSync(opts.out);
  const compile = compiler(opts.compiler), rng = seeded(opts.seed);
  const hash = path => createHash('sha256').update(readFileSync(path)).digest('hex');
  const call = (cmd, argv) => execFileSync(cmd,argv,{cwd:root,encoding:'utf8'}).trim();
  const inputs = () => ({head:call('git',['rev-parse','HEAD']),
    diff:call('git',['diff','HEAD']), lean:call('lean',['--version']), lake:call('lake',['--version']),
    node:process.version, compiler:hash(opts.compiler),
    files:Object.fromEntries(['families/control.mjs','generate.mjs','run.mjs'].map(p =>
      [p,hash(resolve(import.meta.dirname,'..',p))]))});
  const before = inputs();
  writeFileSync(resolve(opts.out,'inputs.json'),JSON.stringify(before)+'\n');
  const summary = {requested:opts.count, generated:0, agree:0, mismatch:0, invalid:0, blocked:0, unresolved:0, findings:[]};
  const deadline = performance.now() + opts.budget * 1000;
  const timeout = () => Math.max(1,Math.min(300000,deadline-performance.now()));
  // Replay only this family's committed fixtures; generic replay is arithmetic-only.
  const paths = call('git',['ls-tree','-r','--name-only','HEAD','--','scripts/differential/findings/'])
    .split('\n').filter(p => /\/control-[0-9a-f]+\.json$/.test(p));
  summary.known = [];
  for (const path of paths) {
    const saved = JSON.parse(call('git',['show',`HEAD:${path}`]));
    if (saved.family !== 'control' || saved.function !== 'run()' || saved.args?.length !== 0 ||
        saved.variant?.viaIR !== false || saved.variant?.optimizer !== false) throw Error('unsupported control finding');
    const [actual] = await evaluateBatch([saved],compile,opts.out,timeout());
    summary.known.push({path,status:findingVerdict(saved,actual)});
  }
  const memo = new Map();
  for (let index = 0; index < opts.count && performance.now() < deadline;) {
    const records = Array.from({length:Math.min(16, opts.count-index)}, () => ({seed:opts.seed, index:index++, ...generate(rng,opts.size)}));
    const results = await evaluateBatch(records,compile,opts.out,timeout());
    for (const [i, record] of records.entries()) {
      const actual = results[i]; summary.generated++; summary[actual.status]++;
      appendFileSync(resolve(opts.out,'observations.jsonl'),JSON.stringify({record,actual})+'\n');
      if (actual.status === 'mismatch') {
        const evaluate = async candidate => {
          if (memo.has(candidate.program)) return memo.get(candidate.program);
          if (performance.now() >= deadline) return {status:'blocked'};
          const [result] = await evaluateBatch([candidate],compile,opts.out,timeout());
          if (result.status !== 'blocked') memo.set(candidate.program,result);
          return result;
        };
        let reduced;
        try { reduced = await minimize(record,evaluate,render); }
        catch (error) {
          summary.unresolved++;
          appendFileSync(resolve(opts.out,'shrinks.jsonl'),JSON.stringify({index:record.index,error:String(error)})+'\n');
          continue;
        }
        appendFileSync(resolve(opts.out,'shrinks.jsonl'),JSON.stringify(reduced)+'\n');
        if (!reduced.complete) summary.unresolved++;
        else {
          const fixture = finding(reduced.record,reduced.observation,reduced.minimality);
          const path = resolve(import.meta.dirname,'../findings',fixture.name);
          try { writeFileSync(path,JSON.stringify(fixture.data,null,2)+'\n',{flag:'wx'}); }
          catch (error) { if (error.code !== 'EEXIST') throw error; validateExistingFinding(path,fixture.data); }
          if (!summary.findings.includes(fixture.name)) summary.findings.push(fixture.name);
        }
      }
    }
    writeFileSync(resolve(opts.out,'report.json'),JSON.stringify(summary)+'\n');
    console.log(JSON.stringify(summary));
  }
  const after = inputs();
  writeFileSync(resolve(opts.out,'inputs-after.json'),JSON.stringify(after)+'\n');
  if (JSON.stringify(before) !== JSON.stringify(after)) throw Error('campaign inputs changed');
  summary.unrun = opts.count-summary.generated;
  writeFileSync(resolve(opts.out,'report.json'),JSON.stringify(summary)+'\n');
  return summary.known.some(r => !['fixed','known-mismatch'].includes(r.status)) || summary.generated !== summary.requested || summary.invalid || summary.blocked || summary.mismatch || summary.unresolved ? 1 : 0;
}
if (process.argv[1] && new URL(import.meta.url).pathname === process.argv[1])
  main(process.argv.slice(2)).then(code => {process.exitCode=code;}).catch(error => {console.error(error);process.exitCode=2;});
