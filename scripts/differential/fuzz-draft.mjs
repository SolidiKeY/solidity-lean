
const findingDirectory = resolve(ROOT, 'scripts/differential/findings');
const wordHex = words => '0x' + words.map(n => BigInt(n).toString(16).padStart(64, '0')).join('');
const byteHex = bytes => '0x' + Buffer.from(bytes).toString('hex');

/** Only concrete observations are comparable. Import errors and exhausted fuel
 * are not semantic mismatches, even when Upstream labels them `broken`. */
export function fuzzObservation(row) {
  const observed = row?.observed;
  if (!['working', 'broken'].includes(row?.status) || observed?.length !== 1 ||
      observed[0].signature !== 'run()' ||
      (row.status === 'broken' && row.reason !== 'runtime expectation mismatch: run()'))
    return {status:'blocked', reason:row?.reason ?? 'missing Lean checkpoint'};
  const o = observed[0];
  if (typeof o.failed !== 'boolean' || !Array.isArray(o.values) || !Array.isArray(o.revertBytes) ||
      (!o.failed && (o.values.length !== 1 || !o.values.every(v => /^(0|[1-9][0-9]*)$/.test(v) && BigInt(v) < 2n**256n))) ||
      o.revertBytes.some(v => !Number.isInteger(v) || v < 0 || v > 255))
    return {status:'blocked', reason:'invalid Lean observation'};
  return {status:'observed', failed:o.failed,
    returnData:o.failed ? byteHex(o.revertBytes) : wordHex(o.values)};
}

/** Compile once for both AST admission and independently executed EVM bytecode. */
export async function prepareFuzz(record, variant, compile, work, id) {
  const settings = {viaIR:variant.viaIR, optimizer:{enabled:variant.optimizer,runs:200},
    evmVersion:'osaka', libraries:{}, remappings:[], outputSelection:{'*':{'':['ast'],
      '*':['abi','evm.bytecode.object','evm.deployedBytecode.object','evm.methodIdentifiers']}}};
  const output = compile({language:'Solidity',sources:{'generated.sol':{content:record.program}},settings});
  const errors = (output.errors ?? []).filter(e => e.severity === 'error');
  if (errors.length) return {status:'blocked', stage:'solc', reason:errors.map(e => e.formattedMessage).join('\n')};
  const artifact = output.contracts?.['generated.sol']?.Generated;
  const ast = output.sources?.['generated.sol']?.ast;
  require(artifact && ast, 'missing compiler artifact');
  require(record.function === 'run()' && record.args.length === 0, 'unsupported fuzz entry');
  const selector = artifact.evm.methodIdentifiers[record.function];
  require(/^[0-9a-f]{8}$/.test(selector), 'missing fuzz selector');
  const vm = await machine();
  const deployed = await vm.call({data:hexToBytes('0x' + artifact.evm.bytecode.object)});
  const address = deployed.result.createdAddress;
  const deployment = creationObservation(deployed.result.execResult, 'constructor', deployed.metrics);
  require(!deployment.failed && address, 'fuzz deployment failed');
  require(deployment.runtimeCodeSha256 === sha(Buffer.from(artifact.evm.deployedBytecode.object, 'hex')), 'fuzz runtime hash differs');
  const call = await vm.call({to:address, data:hexToBytes('0x' + selector)});
  const actual = observation(call.result.execResult, record.function, call.metrics);
  require(!actual.failed || actual.exception === 'revert', 'unadapted EVM failure');
  require(/^0x(?:[0-9a-f]{2})*$/.test(actual.returnData) && (actual.failed || actual.returnData.length === 66), 'unadapted EVM return');
  const reference = {failed:actual.failed, returnData:actual.returnData};
  const pin = COMPILERS.find(p => p.sha256 === COMPILER_SHA);
  const fixture = resolve(work, id + '.ast.json');
  writeFileSync(fixture, JSON.stringify({header:{solcVersion:pin.version,sourceSha256:sha(record.program),
    solkeyCommit:'',source:'generated.sol',provenanceVersion:1,compilerFile:pin.file,
    compilerSha256:pin.sha256,validationStage:'analysis',
    settings:{...settings,outputSelection:{'*':{'':['ast']}}},
    acceptedPragmas:ast.nodes.filter(n => n.nodeType === 'PragmaDirective').map(n => n.literals)},
    ast:normaliseUnit(ast,record.program,output.sources['generated.sol'].id)}));
  return {reference, job:{path:id,pipeline:mode(variant),contract:'Generated',fixture,
    vectors:[{signature:record.function,args:record.args,failure:reference.failed,
      expected:reference.failed ? [] : [BigInt(reference.returnData).toString()],
      revertBytes:reference.failed ? [...Buffer.from(reference.returnData.slice(2),'hex')] : []}]}};
}

export function observeFuzzBatch(prepared, work, timeoutMs = 300000) {
  const jobs = prepared.filter(p => p.job).map(p => p.job);
  if (!jobs.length) return prepared;
  const input = resolve(work,'batch.json'), checkpoint = resolve(work,'checkpoint.json');
  const wrapper = resolve(work,'Batch.lean');
  writeFileSync(input,JSON.stringify(jobs)); writeFileSync(checkpoint,'[]');
  writeFileSync(wrapper,`import Solidity.Tools.Upstream\n#upstream_batch ${JSON.stringify(input)} to ${JSON.stringify(checkpoint)}\n`);
  let failure;
  try { runTool('lake',['--quiet','--no-build','lean',wrapper,'--','--tstack=131072','-j1'],timeoutMs); }
  catch(e) { failure = e.message; }
  const rows = JSON.parse(readFileSync(checkpoint,'utf8'));
  return prepared.map(p => {
    if (!p.job) return p;
    const row = rows.find(r => r.path === p.job.path && r.pipeline === p.job.pipeline);
    const lean = fuzzObservation(row);
    if (lean.status === 'blocked') return {status:'blocked',stage:'lean',reason:lean.reason,
      diagnostic:row ?? failure,reference:p.reference};
    const observation = {failed:lean.failed,returnData:lean.returnData};
    return {status:observation.failed === p.reference.failed && observation.returnData === p.reference.returnData ? 'agree' : 'mismatch',
      lean:observation,reference:p.reference};
  });
}

export function saveFinding(record, outcome, variant, directory = findingDirectory, minimality = '') {
  require(outcome.status === 'mismatch', 'only bilateral mismatches are findings');
  const key = sha(JSON.stringify([record.program,record.function,record.args,variant])).slice(0,24);
  mkdirSync(directory,{recursive:true});
  const path = resolve(directory,`${record.family}-${key}.json`);
  const finding = {program:record.program,function:record.function,args:record.args,
    lean:outcome.lean,reference:outcome.reference,
    note:{family:record.family,variant,minimality,triage:'untriaged'},generator:record};
  // Repeated discoveries must not overwrite a reviewed triage note.
  if (!existsSync(path)) writeFileSync(path,JSON.stringify(finding,null,2)+'\n');
  return path;
}

export async function fuzzMain(args) {
  const started = performance.now(), seed = Number(args[1]), count = Number(args[2]);
  require(args[0] === '--fuzz' && args.length >= 3 && (args.length - 3) % 2 === 0,
    'usage: --fuzz SEED COUNT --compiler PATH --out DIRECTORY [--family F] [--budget-seconds N]');
  const opts = {};
  for (let i=3;i<args.length;i+=2) {
    require(['--family','--compiler','--out','--budget-seconds'].includes(args[i]) && !(args[i] in opts),'unknown/duplicate fuzz option');
    opts[args[i]]=args[i+1];
  }
  // Generator validates count, seed and family before any filesystem effects.
  const records = [...generate(seed,count,{family:opts['--family'] ?? 'arithmetic'})];
  require(opts['--compiler'] && opts['--out'],'required: --compiler PATH --out DIRECTORY');
  const budget = Number(opts['--budget-seconds'] ?? 840);
  require(Number.isSafeInteger(budget) && budget > 0,'invalid budget');
  const out = resolve(opts['--out']);
  require(out !== ROOT && !out.startsWith(ROOT+'/'),'observations must be outside checkout');
  mkdirSync(out);
  const work = resolve(out,'work'); mkdirSync(work);
  const compile = compiler(resolve(opts['--compiler']));
  const summary = {requested:count,completed:0,agree:0,mismatch:0,blocked:0,
    comparisons:{agree:0,mismatch:0,blocked:0},known:{stillMismatch:0,fixed:0,blocked:0},findings:[]};
  const before = identity();
  writeFileSync(resolve(out,'inputs-before.json'),JSON.stringify({...before,compilerSha256:sha(readFileSync(opts['--compiler']))}));
  let serial = 0;
  const inBudget = () => performance.now() - started < budget * 1000;
  async function prepare(record,variant) {
    if (!inBudget()) return {status:'blocked',reason:'overall budget exhausted'};
    try { return await prepareFuzz(record,variant,compile,work,String(serial++)); }
    catch(e) { return {status:'blocked',stage:'reference',reason:e.message}; }
  }
  async function observe(record,variant) {
    return observeFuzzBatch([await prepare(record,variant)],work)[0];
  }
  // Recompute both sides, ignoring stored observations as an oracle. Fixed known
  // cases are printed distinctly and do not make the campaign fail.
  if (existsSync(findingDirectory)) for (const name of readdirSync(findingDirectory).filter(n => n.endsWith('.json')).sort()) {
    const known = JSON.parse(readFileSync(resolve(findingDirectory,name),'utf8'));
    const actual = await observe(known,known.note.variant);
    const status = actual.status === 'agree' ? 'fixed' : actual.status === 'mismatch' ? 'stillMismatch' : 'blocked';
    summary.known[status]++;
    console.log(JSON.stringify({finding:name,status,actual}));
    appendFileSync(resolve(out,'known.jsonl'),JSON.stringify({finding:name,status,actual})+'\n');
  }
  for (let first = 0; first < records.length; first += 4) {
    const batch = records.slice(first,first+4), prepared = [];
    for (const record of batch) for (const variant of variants) prepared.push(await prepare(record,variant));
    const outcomes = observeFuzzBatch(prepared,work);
    for (const [i,record] of batch.entries()) {
      const actual = outcomes.slice(i*variants.length,(i+1)*variants.length);
      const status = actual.some(o => o.status === 'blocked') ? 'blocked' : actual.some(o => o.status === 'mismatch') ? 'mismatch' : 'agree';
      summary[status]++; summary.completed++;
      for (const [j,outcome] of actual.entries()) {
        summary.comparisons[outcome.status]++;
        if (outcome.status !== 'mismatch') continue;
        if (!inBudget()) { outcome.shrink = {incomplete:true,reason:'budget exhausted'}; continue; }
        try {
          const shrunk = await shrinkProgram(record,r => observe(r,variants[j]));
          // A blocked probe cannot establish minimality. Budget expiry is fatal
          // to this reduction, never silently advertised as minimal.
          require(inBudget(),'budget exhausted during shrinking');
          const path = saveFinding(shrunk.record,shrunk.outcome,variants[j],findingDirectory,shrunk.minimality);
          summary.findings.push(path);
          outcome.shrink = {path,attempts:shrunk.attempts};
        } catch(e) { outcome.shrink = {incomplete:true,reason:e.message}; }
      }
      appendFileSync(resolve(out,'observations.jsonl'),JSON.stringify({record,variants:actual})+'\n');
    }
    summary.elapsedSeconds = (performance.now()-started)/1000;
    writeFileSync(resolve(out,'summary.json'),JSON.stringify(summary,null,2)+'\n');
    console.log(JSON.stringify(summary));
  }
  writeFileSync(resolve(out,'inputs-after.json'),JSON.stringify(identity()));
  return summary.blocked || summary.mismatch || summary.known.blocked ? 1 : 0;
}
