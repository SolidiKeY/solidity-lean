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
  const kind = pick(kinds), shape = rng.int(13), declarations = [], setup = [];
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
  } else if (shape === 8) {
    declarations.push('struct S { uint256 n; bytes data; }');
    setup.push('S[] memory xs = new S[](1);', `xs[0] = S(uint256(${uint(256)}), hex"${bytes(pick(lengths))}");`);
    value = {type:'S[]',value:'xs',reference:true};
  }
  if (shape === 9) {
    declarations.push('enum E { Zero, One, Two }');
    value = {type:'E',value:pick(['E.Zero','E.One','E.Two'])};
  }
  if (shape === 10) {
    declarations.push('type U is uint32;');
    value = {type:'U',value:`U.wrap(uint32(${uint(32)}))`};
  }
  if (shape === 11) {
    declarations.push('function token(uint8 x) external pure returns (uint8) { return x; }');
    value = {type:'function(uint8) external pure returns (uint8)',value:'Generated(address(0)).token'};
  }
  if (shape === 12) value = {type:'Generated',value:`Generated(address(uint160(${uint(160)})))`};
  // Packed encoding forbids structs and nested/dynamic-element arrays in solc.
  if (kind === 'packed' && value.reference && !value.packed && !['bytes','string'].includes(value.type)) value = scalar();
  const location = value.reference ? ' memory' : '';
  setup.push(`${value.type}${location} v = ${value.value};`);
  const parameter = `${value.type}${location} x`;
  // Solidity's decode type grammar has no external function type syntax.
  const decodedType = shape === 11 ? 'bytes24' : value.type;
  let expression;
  if (kind === 'encode') expression = 'keccak256(abi.encode(v))';
  if (kind === 'packed') expression = 'keccak256(abi.encodePacked(v))';
  if (kind === 'decode') {
    setup.push(`${decodedType}${location} decoded = abi.decode(abi.encode(v), (${decodedType}));`);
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
  if (kind === 'self' && value.reference) {
    // Pending ABI-FRAGMENT: production external frames currently accept values
    // only. Keep aggregate ABI traversal observable locally, then transmit its
    // digest through a real external scalar call. This does not claim coverage
    // of external aggregate arguments; those require the pending prerequisite.
    declarations.push('function echo(uint256 x) external pure returns (uint256) { return x; }');
    expression = 'this.echo(uint256(keccak256(abi.encode(v))))';
  } else if (kind === 'self' && shape === 11) {
    // An explicit try-return binder preserves the external function signature;
    // ordinary call expressions currently lose it in frontend type recovery.
    declarations.push(`function echo(${parameter}) external pure returns (${value.type}) { return x; }`);
    setup.push('bytes32 digest;',
      `try this.echo(v) returns (${value.type} returned) { digest = keccak256(abi.encode(returned)); } catch { revert(); }`);
    expression = 'digest';
  } else if (kind === 'self') {
    declarations.push(`function echo(${parameter}) external pure returns (${value.type}) { return x; }`);
    expression = 'keccak256(abi.encode(this.echo(v)))';
  }
  if (kind === 'tuple') {
    setup.push(`(${decodedType}${location} decoded, uint256 tag) = abi.decode(abi.encode(v, uint256(${uint(256)})), (${decodedType}, uint256));`);
    expression = 'keccak256(abi.encode(decoded, tag))';
    if (!value.reference) {
      // Preserve the local tuple round trip, then observe both components after
      // external return decoding. Reference-valued transport remains pending.
      declarations.push(`function echoTuple(${decodedType} x, uint256 tag) external pure returns (${decodedType}, uint256) { return (x, tag); }`);
      setup.push('bytes32 tupleDigest;',
        `try this.echoTuple(decoded, tag) returns (${decodedType} returned, uint256 returnedTag) { tupleDigest = keccak256(abi.encode(returned, returnedTag)); } catch { revert(); }`);
      expression = 'tupleDigest';
    }
  }
  if (kind === 'call' && value.reference) {
    declarations.push('function echo(uint256 x) external pure returns (uint256) { return x; }');
    expression = 'keccak256(abi.encodeCall(this.echo, (uint256(keccak256(abi.encode(v))))))';
  } else if (['selector','signature','call'].includes(kind)) {
    declarations.push(`function echo(${parameter}) external pure returns (uint256) { return uint256(keccak256(abi.encode(x))); }`);
    // Struct selectors need the canonical tuple signature, not the source name.
    const signatureType = value.type.replace(/S/g, shape === 6 ? '(uint256,bytes,string)' : '(uint256,bytes)')
      .replace(/^E$/, 'uint8').replace(/^U$/, 'uint32').replace(/^Generated$/, 'address').replace(/^function.*$/, 'function');
    expression = kind === 'selector' ? 'keccak256(abi.encodeWithSelector(this.echo.selector, v))' :
      kind === 'signature' ? `keccak256(abi.encodeWithSignature("echo(${signatureType})", v))` :
      'keccak256(abi.encodeCall(this.echo, (v)))';
  }
  if (kind === 'event') {
    declarations.push(`event Seen(${value.type} indexed value, uint256 tag);`);
    // Logs remain unobserved, but admitted emit arguments must execute and
    // propagate reverts. Observe the helper's state effect in the return digest.
    declarations.push('event Observed(bytes32 indexed digest, uint256 tag);', 'uint256 eventCount;',
      'function eventTag(uint256 tag) internal returns (uint256) { require(tag != 0, "event argument"); eventCount += 1; return tag; }');
    // Whole narrow/reference arguments to emit are not all admitted by the
    // frontend. Traverse their ABI locally, then emit a scalar digest. This
    // covers argument effects, not aggregate event arguments or log topics.
    setup.push(`emit Observed(keccak256(abi.encode(v)), eventTag(${rng.int(3)}));`,
      'uint256 observedEventCount = eventCount;');
    expression = 'keccak256(abi.encode(Seen.selector, v, observedEventCount))';
  }
  return render({family:'abi',kind,shape, declarations, statements:setup, expression});
}

/** A pure renderer also used by shrinking; no compiler or oracle side effects. */
export function render(spec) {
  return {...spec, program:`pragma solidity 0.8.38; contract Generated { ${spec.declarations.join(' ')} function run() external${spec.kind === 'event' ? '' : ' view'} returns (uint256) { ${spec.statements.join(' ')} return uint256(${spec.expression}); } }`, function:'run()', args:[]};
}

/** Reduce ABI payloads as well as the framework's statement/numeric grammar.
 * A candidate counts only after bilateral reproduction; invalid and refused
 * candidates remain outside the mismatch set. Fixed-byte widths stay intact.
 */
export async function minimizeAbi(record, evaluate) {
  const {minimize}=await import('../generate.mjs');
  let best=record, attempts=0, unresolved=0, generic;
  for(;;) {
    generic=await minimize(best,evaluate,render);
    best=generic.record; attempts+=generic.attempts; unresolved=generic.unresolved;
    let changed=false;
    outer: for(let i=0;i<best.statements.length;i++) {
      const statement=best.statements[i];
      const matches=[...statement.matchAll(/hex"([0-9a-f]*)"|"((?:[^"\\]|\\.)*)"/g)];
      for(const match of matches) {
        const hex=match[1]!==undefined;
        const value=hex ? match[1] : JSON.parse(match[0]);
        const units=hex ? value.match(/../g)??[] : [...value];
        const candidates=[[],units.slice(0,Math.floor(units.length/2))];
        for(let j=0;j<units.length;j++) candidates.push(units.filter((_,k)=>j!==k));
        for(const candidate of candidates) {
          if(candidate.length>=units.length) continue;
          const replacement=hex ? `hex"${candidate.join('')}"` : JSON.stringify(candidate.join(''));
          const statements=best.statements.with(i,statement.slice(0,match.index)+replacement+statement.slice(match.index+match[0].length));
          const next=render({...best,statements}), actual=await evaluate(next); attempts++;
          if(!['agree','mismatch','invalid','blocked'].includes(actual.status)) throw Error('unknown shrink oracle status');
          if(actual.status==='blocked') unresolved++;
          if(actual.status==='mismatch') {best=next;changed=true;break outer;}
        }
      }
    }
    if(!changed) break;
  }
  const observation=await evaluate(best); attempts++;
  if(observation.status!=='mismatch') unresolved++;
  return {record:best,observation,attempts,complete:unresolved===0,unresolved,
    minimality:generic.minimality+'; fixed point also under empty/half/single-unit deletion of ABI byte and string statement literals'};
}

/** Return/revert-only ABI observation. FeatureInfo admits emit argument effects
 * for properties that do not observe logs. Call only after full EVM execution;
 * this projection does not adapt generic replay or claim log/topic agreement.
 */
export async function observeAbiReturn(exec, metrics) {
  const {observation}=await import('../../evm-reference/replay.mjs');
  const actual=observation({...exec,logs:[]},'run()',metrics);
  if((actual.failed&&actual.exception!=='revert')||(!actual.failed&&actual.values.length!==1))
    throw Error('incomplete ABI EVM observation');
  return {status:'observed',failed:actual.failed,returnData:actual.returnData};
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
  const {machine,creationObservation}=await import('../../evm-reference/replay.mjs');
  const {mkdtempSync,writeFileSync,readFileSync,rmSync}=await import('node:fs');
  const {resolve}=await import('node:path');
  const {execFileSync}=await import('node:child_process');
  const {createHash}=await import('node:crypto');
  const sha=b=>createHash('sha256').update(b).digest('hex');
  const root=resolve(import.meta.dirname,'../../..');
  const results=new Array(records.length), prepared=[], indices=[];
  for(const [i,record] of records.entries()) {
    try {
      if(record.family!=='abi'||record.function!=='run()'||!Array.isArray(record.args)||record.args.length) throw Error('unsupported ABI family entry');
      const p=prepareFuzz(record,compile);
      if(p.status!=='ready') results[i]=p;
      else {prepared.push(p);indices.push(i);}
    } catch(error) {results[i]={status:'blocked',reason:String(error)};}
  }
  if(!prepared.length) return results;
  const dir=mkdtempSync(resolve(work,'abi-lean-'));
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
      {cwd:root,env:{...process.env,LEAN_NUM_THREADS:'1'},encoding:'utf8',timeout,maxBuffer:16*1024*1024});
    const rows=JSON.parse(readFileSync(output,'utf8'));
    if(!Array.isArray(rows)||rows.length!==prepared.length||rows.some((r,i)=>r.path!==String(i))) throw Error('incomplete ABI Lean batch');
    lean=rows.map(row=>row.selfAddress===SELF_TRY_ADDRESS ? leanFuzzObservation(row) :
      {status:'blocked',reason:'Lean deployment context was not confirmed: '+JSON.stringify(row).slice(0,8192)});
  } catch(error) {
    const reason=[String(error),error.stdout,error.stderr].filter(Boolean).join('\n').slice(0,8192);
    lean=prepared.map(()=>({status:'blocked',reason}));
  }
  finally {rmSync(dir,{recursive:true,force:true});}
  for(const [i,p] of prepared.entries()) {
    let reference;
    try {
      const vm=await machine(), bytes=hex=>Uint8Array.from(Buffer.from(hex,'hex'));
      const deployment=await vm.call({data:bytes(p.artifact.bytecode.object)});
      const created=creationObservation(deployment.result.execResult,'constructor',deployment.metrics);
      const address=deployment.result.createdAddress;
      if(created.failed||!address||BigInt(address.toString()).toString()!==SELF_TRY_ADDRESS) throw Error('ABI deployment context differs from EVM');
      if(created.runtimeCodeSha256!==sha(bytes(p.artifact.deployedBytecode.object))) throw Error('deployed runtime hash differs');
      const selector=p.artifact.methodIdentifiers['run()'];
      if(!/^[a-f0-9]{8}$/.test(selector)) throw Error('missing run selector');
      const run=await vm.call({to:address,data:bytes(selector)});
      reference=await observeAbiReturn(run.result.execResult,run.metrics);
    } catch(error) {reference={status:'blocked',reason:String(error)};}
    results[indices[i]]=compareFuzz(lean[i],reference);
  }
  return results;
}

/** Family-local campaign entry point, alongside the shared --family abi CLI.
 * Uses the production bilateral evaluator, never a JS model as the oracle.
 * node scripts/differential/families/abi.mjs --fuzz SEED COUNT --compiler PATH --out DIR
 */
export async function campaign(args) {
  const {resolve} = await import('node:path');
  const {mkdirSync,writeFileSync,appendFileSync,existsSync,readFileSync,readdirSync,lstatSync,realpathSync} = await import('node:fs');
  const {createHash} = await import('node:crypto');
  const {seeded} = await import('../generate.mjs');
  const {compiler} = await import('../../evm-reference/generated.mjs');
  const {finding,findingVerdict,validateExistingFinding} = await import('../run.mjs');
  if(args[0] !== '--fuzz' || !/^\d+$/.test(args[1]??'') || !/^\d+$/.test(args[2]??'')) throw Error('usage: --fuzz SEED COUNT --compiler PATH --out DIR [--size N]');
  const seed=Number(args[1]), count=Number(args[2]), opts={};
  if(!Number.isSafeInteger(count)||count<1) throw Error('count must be positive');
  const rng=seeded(seed);
  for(let i=3;i<args.length;i+=2) {
    if(!['--compiler','--out','--size','--family'].includes(args[i]) || args[i+1]===undefined || Object.hasOwn(opts,args[i])) throw Error('unknown, duplicate or missing option');
    opts[args[i]]=args[i+1];
  }
  if(opts['--family']!==undefined && opts['--family']!=='abi') throw Error('unknown family');
  if(!opts['--compiler']||!opts['--out']) throw Error('compiler and out required');
  const size=Number(opts['--size']??3);
  if(!Number.isSafeInteger(size)||size<1||size>32) throw Error('size must be 1..32');
  const {outputDirectory}=await import('./control.mjs');
  const root=resolve(import.meta.dirname,'../../..'), out=outputDirectory(opts['--out'],root);
  mkdirSync(out); // Refuse to overwrite any previous campaign.
  const compile=compiler(resolve(opts['--compiler']));
  const sha=b=>createHash('sha256').update(b).digest('hex');
  const {execFileSync}=await import('node:child_process');
  const inputs=()=>({head:execFileSync('git',['rev-parse','HEAD'],{cwd:root,encoding:'utf8'}).trim(),
    diff:sha(execFileSync('git',['diff','HEAD','--','scripts/differential'],{cwd:root})),
    family:sha(readFileSync(new URL(import.meta.url))),compiler:sha(readFileSync(opts['--compiler'])),
    node:process.version,lean:execFileSync('lean',['--version'],{encoding:'utf8'}).trim()});
  const originalInputs=inputs;
  const treeHash=path=> {
    const st=lstatSync(path);
    if(st.isDirectory()) return sha(JSON.stringify(readdirSync(path).sort().map(name=>[name,treeHash(resolve(path,name))])));
    return sha(readFileSync(path));
  };
  const identity=()=>({...originalInputs(),
    runtime:treeHash(resolve(root,'scripts/evm-reference/node_modules')),
    sources:Object.fromEntries(['scripts/differential/run.mjs','scripts/differential/generate.mjs',
      'scripts/differential/families/arithmetic.mjs','scripts/evm-reference/generated.mjs',
      'scripts/evm-reference/replay.mjs','scripts/self-try-adapter.mjs','scripts/solc-unit.mjs','lean-toolchain','lakefile.toml'].map(p=>[p,treeHash(resolve(root,p))])),
    lake:execFileSync('lake',['--version'],{encoding:'utf8'}).trim(),
    nodeExecutable:sha(readFileSync(realpathSync(process.execPath)))});
  const before=identity(); writeFileSync(resolve(out,'inputs.json'),JSON.stringify(before)+'\n');
  const summary={requested:count,generated:0,bilateral:0,agree:0,mismatch:0,invalid:0,blocked:0,shrunk:0,unresolvedShrinks:0,findings:[],coverage:{}};
  const memo=new Map(), start=performance.now();
  const evaluate=async record=>{
    if(memo.has(record.program)) return memo.get(record.program);
    const [actual]=await evaluateBatch([record],compile,out);
    if(['agree','mismatch'].includes(actual.status)) memo.set(record.program,actual);
    return actual;
  };
  // Reproduce saved baselines before admitting a new campaign as successful.
  const known=[];
  const paths=execFileSync('git',['ls-tree','-r','--name-only','HEAD','--','scripts/differential/findings/'],{cwd:root,encoding:'utf8'}).trim().split('\n').filter(p=>/^scripts\/differential\/findings\/abi-.*\.json$/.test(p));
  for(const path of paths) {
    const saved=JSON.parse(execFileSync('git',['show',`HEAD:${path}`],{cwd:root,encoding:'utf8'}));
    const actual=await evaluate(saved);
    known.push({path,status:findingVerdict(saved,actual),actual});
  }
  writeFileSync(resolve(out,'replay.json'),JSON.stringify(known)+'\n');
  for(let index=0;index<count;) {
    const records=Array.from({length:Math.min(32,count-index)},(_,i)=>({seed,index:index+i,...generate(rng,size)}));
    const results=await evaluateBatch(records,compile,out);
    for(const [i,record] of records.entries()) {
      const actual=results[i]; summary.generated++; summary[actual.status]++;
      if(['agree','mismatch'].includes(actual.status)) {summary.bilateral++;memo.set(record.program,actual);}
      const key=record.kind+':'+record.shape;
      summary.coverage[key]??={}; summary.coverage[key][actual.status]=(summary.coverage[key][actual.status]??0)+1;
      appendFileSync(resolve(out,'observations.jsonl'),JSON.stringify({record,actual})+'\n');
      if(actual.status==='mismatch') {
        try {
          const reduced=await minimizeAbi(record,evaluate);
          appendFileSync(resolve(out,'shrinks.jsonl'),JSON.stringify(reduced)+'\n');
          if(!reduced.complete) {summary.unresolvedShrinks++;continue;}
          const fixture=finding(reduced.record,reduced.observation,reduced.minimality);
          const path=resolve(root,'scripts/differential/findings',fixture.name);
          mkdirSync(resolve(root,'scripts/differential/findings'),{recursive:true});
          if(existsSync(path)) validateExistingFinding(path,fixture.data);
          else writeFileSync(path,JSON.stringify(fixture.data,null,2)+'\n',{flag:'wx'});
          summary.shrunk++;
          if(!summary.findings.includes(fixture.name)) summary.findings.push(fixture.name);
        } catch(error) {
          summary.unresolvedShrinks++;
          appendFileSync(resolve(out,'shrinks.jsonl'),JSON.stringify({index:record.index,error:String(error)})+'\n');
        }
      }
    }
    index+=records.length;
    summary.seconds=(performance.now()-start)/1000;
    writeFileSync(resolve(out,'progress.json'),JSON.stringify(summary)+'\n');
    console.log(JSON.stringify({generated:summary.generated,bilateral:summary.bilateral,mismatch:summary.mismatch,blocked:summary.blocked,seconds:summary.seconds}));
  }
  const after=identity(); writeFileSync(resolve(out,'inputs-after.json'),JSON.stringify(after)+'\n');
  if(JSON.stringify(before)!==JSON.stringify(after)) throw Error('campaign inputs changed');
  writeFileSync(resolve(out,'report.json'),JSON.stringify({summary,known,boundary:'Executable observations, not a proof. Hashes do not establish collision freedom. Logs/topics and external reference-valued returns excluded.'})+'\n');
  return summary.invalid||summary.blocked||summary.mismatch||summary.unresolvedShrinks||known.some(r=>['blocked','changed-mismatch'].includes(r.status)) ? 1:0;
}

if(process.argv[1]) {
  const {resolve}=await import('node:path');
  const {fileURLToPath}=await import('node:url');
  if(resolve(process.argv[1])===fileURLToPath(import.meta.url))
    campaign(process.argv.slice(2)).then(code=>{process.exitCode=code;}).catch(error=>{console.error(error);process.exitCode=2;});
}
