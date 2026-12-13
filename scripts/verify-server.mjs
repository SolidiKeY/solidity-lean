#!/usr/bin/env node
/** Warm verify server for agent loops: JSON lines over stdio.
 *
 * The server is a cache in front of one-shot `verify --mode certified --json`,
 * never a second verifier: every status it returns is a row that
 * `scripts/verify.mjs` printed, for the whole contract or for one function
 * (`--function NAME`), on the exact input text. What stays warm: the Lean
 * build (built once at start, then every run passes `--no-build`), the rows of
 * every function keyed by its source and spec (`verify-server/source.mjs`,
 * `unitKeys`), and the proof trees zoom asked for. A call re-checks only the
 * functions whose key changed, in parallel; each Lean run still elaborates
 * the contract afresh in its own process.
 *
 * Usage: node scripts/verify-server.mjs [--jobs N] [-- VERIFY_FLAGS...]
 *   VERIFY_FLAGS go to every verify/inspect run (e.g. --solkey DIR,
 *   --self-address A, --require K=V); they are part of every cache key.
 * Requests:  {"id":1,"method":"verify","params":{"source":"A.sol","contract":"A","edits":[...]}}
 *            {"id":2,"method":"batch","params":{"source":"A.sol","contract":"A","candidates":[{"label":"a","edits":[...]}]}}
 *            {"id":3,"method":"zoom","params":{"row":"<row id>","line":12}}   or "step":k / "open":j
 *            {"id":4,"method":"stats"}   {"id":5,"method":"shutdown"}
 * Replies:   {"id":1,"ok":true,"result":{...},"elapsedMs":...} or {"id":1,"ok":false,"error":"..."}
 * See .agents/skills/solidity-verify-agent/SKILL.md. */
import {spawn} from 'node:child_process';
import {readFileSync,writeFileSync,rmSync,existsSync,statSync,readdirSync} from 'node:fs';
import {resolve,dirname,basename,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {performance} from 'node:perf_hooks';
import {createInterface} from 'node:readline';
import {cpus} from 'node:os';
import {parse,contractOf,unitKeys,applyEdits,importsOf,sha256} from './verify-server/source.mjs';
import {zoomTrace,zoomLine} from './verify-server/zoom.mjs';
import {withReports} from './verify.mjs';
import {createRequire} from 'node:module';
const projectTools=createRequire(import.meta.url)('../vscode/src/project.cjs');

const root=resolve(dirname(fileURLToPath(import.meta.url)),'..');
const REASON=240;
/** Variant files beside a source, removed on exit or signal (not on SIGKILL). */
const live=new Set();
export function removeVariants() {for(const file of live) rmSync(file,{force:true});live.clear();}

/** Run a node script of this repository; resolve with its parsed JSON stdout. */
function nodeJson(args,timeoutMs=900000) {
  return new Promise((done,fail)=>{
    const child=spawn(process.execPath,args,{cwd:root,stdio:['ignore','pipe','pipe']});
    let out='',err='';
    const timer=setTimeout(()=>child.kill('SIGKILL'),timeoutMs);
    child.stdout.on('data',d=>{out+=d;});child.stderr.on('data',d=>{err+=d;});
    child.on('error',fail);
    child.on('close',code=>{
      clearTimeout(timer);
      try {done(JSON.parse(out));}
      catch {fail(new Error(`${basename(args[0])} exited ${code} without JSON: ${(err||out).slice(-600)}`));}
    });
  });
}

/** The real runner: one-shot `verify` and `inspect` processes. */
/** inspect takes no assumption policy (it gives no verdict): drop --require/--deny and their values. */
export const inspectFlagsOf=flags=>flags.filter((f,i)=>!['--require','--deny'].includes(f) && !['--require','--deny'].includes(flags[i-1]));

export function processRunner(flags=[]) {
  const inspectFlags=inspectFlagsOf(flags);
  return {
    build:()=>new Promise((done,fail)=>{
      const lake=process.env.LAKE??'lake';
      const child=spawn(lake,['build','Solidity.Frontend.Testing','Solidity.Frontend.Cli'],{cwd:root,stdio:['ignore','ignore','pipe']});
      let err='';child.stderr.on('data',d=>{err+=d;});
      child.on('error',fail);child.on('close',code=>code===0?done():fail(new Error('lake build failed: '+err.slice(-600))));
    }),
    verify:({file,contract,fn})=>nodeJson(['scripts/verify.mjs',...flags,'--no-build','--mode','certified','--json',
      '--contract',contract,...(fn===undefined?[]:['--function',fn]),'--',file]),
    inspect:({file,contract,signature})=>nodeJson(['scripts/solidity-lean.mjs','inspect',...inspectFlags,'--no-build','--show','tree','--json',
      '--contract',contract,'--function',signature,'--',file]),
  };
}

/** Identity of what a `--no-build` run would read: Lean sources, the
 * scripts, toolchain and lakefile (path, size, mtime). A change rebuilds and
 * empties the cache. */
export function buildFingerprint(flags=[]) {
  const entries=[];
  const add=path=>{try {const s=statSync(path);entries.push([path,s.size,s.mtimeMs]);} catch {entries.push([path,null]);}};
  const walk=(dir,accept)=>{
    let list;try {list=readdirSync(dir,{withFileTypes:true});} catch {return;}
    for(const name of list) {
      const path=join(dir,name.name);
      if(name.isDirectory()) {if(!name.name.startsWith('.') && name.name!=='node_modules') walk(path,accept);}
      else if(accept(name.name)) add(path);
    }
  };
  for(const dir of ['Solidity','Bridge','vendor']) walk(join(root,dir),n=>n.endsWith('.lean'));
  walk(join(root,'scripts'),n=>/\.(?:mjs|js|py|json)$/.test(n) && !n.endsWith('.test.mjs'));
  for(const name of readdirSync(root)) if(/\.(?:lean|toml|json)$/.test(name) || name==='lean-toolchain') add(join(root,name));
  // The solkey checkout and compiler a run reads (flags, else SOLKEY_ROOT, else ../solkey).
  const flag=name=>{const i=flags.indexOf(name);return i<0?undefined:flags[i+1];};
  const solkey=resolve(flag('--solkey')??process.env.SOLKEY_ROOT??join(root,'../solkey'));
  add(join(solkey,'keyext.solidity.core/build.gradle'));add(join(solkey,'snapshot.json'));
  walk(resolve(flag('--soljson')??join(solkey,'keyext.solidity.core/build/soljson')),()=>true);
  return sha256(JSON.stringify(entries.sort()));
}

/** Identity of what the compiler reads besides the main text: every source
 * the import closure resolves to and the project files (remappings.txt,
 * foundry.toml, ...) that steered resolution, computed by the very resolver
 * `scripts/solc-ast.mjs` uses (`vscode/src/project.cjs` `snapshot`, with
 * verify's default project root). `null` when it cannot resolve: such an
 * input is never cached or zoomed. */
export function importsSalt(path,text) {
  if(!importsOf(text).length) return [];
  try {
    const unit=projectTools.snapshot(path,text,{projectRoot:dirname(path)});
    const files=Object.entries(unit.files).filter(([name])=>name!==unit.mainSource)
      .map(([name,f])=>[name,f.canonicalPath,f.hash]).sort();
    const config=unit.configuration?[unit.configuration.root,unit.configuration.files.map(f=>[f.path,f.hash]),unit.configuration.absent]:null;
    return [files,unit.remappings,config];
  } catch {return null;}
}

class Pool {
  constructor(n) {this.n=n;this.active=0;this.queue=[];}
  run(task) {
    return new Promise((done,fail)=>{
      const go=()=>{this.active++;task().then(done,fail).finally(()=>{this.active--;this.queue.shift()?.();});};
      this.active<this.n?go():this.queue.push(go);
    });
  }
}

const compact=row=>({row:row.id,function:row.function,signature:row.signature??row.function,status:row.status,
  cached:row.cached,...(row.checkedInput?{checkedInput:row.checkedInput.slice(0,12)}:{}),line:row.range?.start?.line===undefined?null:row.range.start.line+1,
  ...(row.status!=='proved' && row.reason?{reason:String(row.reason).slice(0,REASON)}:{}),
  ...(row.report?{report:row.report}:{})});

export class VerifyServer {
  constructor({runner,jobs=Math.max(1,Math.min(4,Math.floor(cpus().length/2))),flags=[],fingerprint,now=()=>performance.now()}={}) {
    this.runner=runner??processRunner(flags);this.flags=flags;this.pool=new Pool(jobs);this.fingerprint=fingerprint??(()=>buildFingerprint(flags));this.now=now;
    this.units=new Map();      // unit key -> {rows, anchor, input}
    this.known=new Map();      // source#contract -> names seen in rows
    this.rows=new Map();       // row id -> {row, text, path, contract}
    this.trees=new Map();      // unit key#signature -> tree
    this.inflight=new Map();   // unit key or input sha -> promise
    this.stats={calls:0,runs:0,hits:0,misses:0,builds:0};
    this.built=null;this.serial=0;
  }

  async warm() {
    const fp=this.fingerprint();
    if(this.built===fp) return 0;
    const t=this.now();await this.runner.build();this.stats.builds++;
    if(this.built!==null) {this.units.clear();this.trees.clear();this.rows.clear();}
    this.built=fp;return this.now()-t;
  }

  /** Write `text` beside `path` (so relative imports resolve) unless it is the file itself. */
  materialize(path,text) {
    if(existsSync(path) && readFileSync(path,'utf8')===text) return {file:path,dispose:()=>{}};
    const file=join(dirname(path),`.${basename(path,'.sol')}.vs-${sha256(text).slice(0,12)}-${process.pid}-${++this.serial}.sol`);
    writeFileSync(file,text);live.add(file);
    return {file,dispose:()=>{live.delete(file);rmSync(file,{force:true});}};
  }

  async candidate(source,contract,edits) {
    const path=resolve(source),base=readFileSync(path,'utf8');
    const model0=parse(base),name=contractOf(model0,contract).name;
    const text=applyEdits(base,edits??[],name),model=parse(text);
    const imports=importsSalt(path,text),cacheable=imports!==null;
    // An uncacheable input gets a key nothing else shares: always re-checked, never served to another call.
    const salt=JSON.stringify([this.built,this.flags,cacheable?imports:'uncacheable:'+(++this.serial)]);
    const knownKey=path+'#'+name;
    const keys=unitKeys(model,name,[...(this.known.get(knownKey)??[])],salt);
    const input=sha256(text),missing=[...keys].filter(([,u])=>!this.units.has(u.key));
    const errors=[],rechecked=[],fresh=new Map();let runs=0,mode='cache';
    this.stats.hits+=keys.size-missing.length;this.stats.misses+=missing.length;
    let own=0;
    if(!missing.length) return this.answer(path,name,text,input,keys,fresh,{mode,runs,rechecked,errors,cacheable,imports});
    const holder=this.materialize(path,text);
    const clean=new Set();
    const keep=(u,rows,ok)=>{fresh.set(u.key,{rows,anchor:u.anchor,input});if(ok) clean.add(u.key);};
    // Cache only after every run, and only if no imported file changed meanwhile.
    const commit=()=>{
      if(!cacheable || JSON.stringify(importsSalt(path,text))!==JSON.stringify(imports)) return false;
      for(const key of clean) this.units.set(key,fresh.get(key));
      return true;
    };
    const whole=async()=>{
      mode='contract';rechecked.length=0;errors.length=0;
      const report=await this.shared('input:'+input+salt+name,()=>this.pool.run(()=>{this.stats.runs++;own++;return this.runner.verify({file:holder.file,contract:name});}));
      errors.push(...report.errors);
      const seen=report.results.map(r=>r.function);
      this.known.set(knownKey,new Set([...(this.known.get(knownKey)??[]),...seen]));
      const all=unitKeys(model,name,[...keys.keys(),...seen],salt);
      for(const [fn,u] of all) {rechecked.push(fn);keep(u,report.results.filter(r=>r.function===fn),!report.errors.length);}
      return all;
    };
    try {
      let final=keys;
      if(!this.known.has(knownKey) || missing.length===keys.size) final=await whole();
      else {
        mode='functions';
        // allSettled: the variant file stays until every started run has finished.
        const settled=await Promise.allSettled(missing.map(([fn,u])=>this.shared(u.key+input,()=>this.pool.run(()=>{
          this.stats.runs++;own++;return this.runner.verify({file:holder.file,contract:name,fn});})).then(report=>({fn,u,report}))));
        const failed=settled.find(p=>p.status==='rejected');
        if(failed) throw failed.reason;
        const parts=settled.map(p=>p.value);
        // A function run must answer for exactly that function; otherwise fall back to the contract.
        const odd=parts.some(p=>p.report.results.some(r=>r.function!==p.fn)
          || (!p.report.results.length && this.known.get(knownKey).has(p.fn)));
        if(odd) final=await whole();
        else for(const {fn,u,report} of parts) {rechecked.push(fn);errors.push(...report.errors);keep(u,report.results,!report.errors.length);}
      }
      runs=own;
      if(cacheable && !commit()) throw new Error('an imported file changed during verification: verify again');
      return this.answer(path,name,text,input,final,fresh,{mode,runs,rechecked,errors,cacheable,imports});
    } finally {holder.dispose();}
  }

  shared(key,task) {
    if(!this.inflight.has(key)) this.inflight.set(key,task().finally(()=>this.inflight.delete(key)));
    return this.inflight.get(key);
  }

  /** Assemble rows for `text` from the unit cache: a row checked on another
   * input keeps its status; its lines move with its function and its failure
   * report is rebuilt against this text. */
  answer(path,contract,text,input,keys,fresh,meta) {
    const rows=[];
    for(const [fn,u] of keys) {
      const entry=fresh.get(u.key)??this.units.get(u.key);if(!entry) continue;
      const shift=u.anchor-entry.anchor,cached=!meta.rechecked.includes(fn);
      for(const original of entry.rows) {
        let row={...original,source:path,input,cached};
        // Only a declaration in the main file moves with the edited text; one
        // located in an imported unit keeps its file, range and report.
        const main=!original.diagnosticSource || original.diagnosticSource===original.source;
        if(main) {
          if(original.range && shift) row.range={start:{...original.range.start,line:original.range.start.line+shift},end:{...original.range.end,line:original.range.end.line+shift}};
          if(row.diagnosticSource) row.diagnosticSource=path;
          if(entry.input!==input) {delete row.report;[row]=withReports([row],()=>text);}
        }
        if(entry.input!==input) row.checkedInput=entry.input;
        row.id=`${input.slice(0,12)}:${contract}.${row.signature??row.function}`;
        this.rows.set(row.id,{row,text,path,contract,unit:u.key,imports:meta.imports});
        rows.push(row);
      }
    }
    rows.sort((a,b)=>(a.range?.start?.line??0)-(b.range?.start?.line??0));
    const summary={};for(const r of rows) summary[r.status]=(summary[r.status]??0)+1;
    return {source:path,contract,input,rows:rows.map(compact),summary,errors:meta.errors,
      mode:meta.mode,runs:meta.runs,rechecked:meta.rechecked,
      ...(meta.cacheable?{}:{cache:'off: its imports do not resolve here'})};
  }

  async zoom({row,line,step,open}) {
    const entry=this.rows.get(row);
    if(!entry) throw new Error('unknown row id (ids come from a verify reply of this server)');
    // The tree must come from the inputs the status came from.
    if(entry.imports===null) throw new Error('zoom needs fingerprinted imports; this input\'s imports do not resolve here');
    if(JSON.stringify(importsSalt(entry.path,entry.text))!==JSON.stringify(entry.imports))
      throw new Error('an imported file changed since this row was verified: verify again, then zoom the new row');
    const r=entry.row,signature=r.signature??r.function;
    const key=entry.unit+'#'+signature;
    if(!this.trees.has(key)) {
      const holder=this.materialize(entry.path,entry.text);
      try {
        const report=await this.pool.run(()=>{this.stats.runs++;return this.runner.inspect({file:holder.file,contract:entry.contract,signature});});
        const tree=report.results?.find(x=>x.tree)?.tree;
        if(!tree) throw new Error('inspect gave no tree: '+JSON.stringify(report.results?.[0]?.reason??report.errors).slice(0,REASON));
        // A dependency that changed while inspect ran would pair the status with another input's tree.
        if(JSON.stringify(importsSalt(entry.path,entry.text))!==JSON.stringify(entry.imports))
          throw new Error('an imported file changed during zoom: verify again, then zoom the new row');
        this.trees.set(key,tree);
      } finally {holder.dispose();}
    }
    const tree=this.trees.get(key);
    const view=line!==undefined ? zoomLine(tree,entry.text,line) : zoomTrace(tree,{open,step});
    return {row,status:r.status,...(r.counterexample?{counterexample:r.counterexample}:{}),
      ...(r.openBranches?{openBranches:r.openBranches.length}:{}),note:'diagnostic proof tree from inspect; the status above is the verify row',...view};
  }

  async handle(message) {
    const t=this.now();this.stats.calls++;
    const {id=null,method,params={}}=message??{};
    try {
      let result;
      if(method==='verify') {await this.warm();result=await this.candidate(params.source,params.contract,params.edits);}
      else if(method==='batch') {
        await this.warm();
        if(!Array.isArray(params.candidates) || !params.candidates.length) throw new Error('candidates must be a non-empty list');
        const out=await Promise.all(params.candidates.map((c,i)=>this.candidate(params.source,params.contract,c?.edits)
          .then(r=>({label:c?.label??String(i),...r}),e=>({label:c?.label??String(i),error:e.message}))));
        result={candidates:out};
      }
      else if(method==='zoom') {await this.warm();result=await this.zoom(params);}
      else if(method==='stats') result={...this.stats,units:this.units.size,rows:this.rows.size,trees:this.trees.size};
      else if(method==='shutdown') result={bye:true};
      else throw new Error('unknown method: '+method);
      return {id,ok:true,result,elapsedMs:Math.round(this.now()-t)};
    } catch(error) {return {id,ok:false,error:error.message,elapsedMs:Math.round(this.now()-t)};}
  }
}

/** Serve JSON lines: one request per input line, replies in request order. */
export async function serve(input,output,server) {
  const write=obj=>output.write(JSON.stringify(obj)+'\n');
  try {const buildMs=await server.warm();write({ready:true,buildMs:Math.round(buildMs)});}
  catch(error) {write({ready:false,error:error.message});return 2;}
  for await (const line of createInterface({input,crlfDelay:Infinity})) {
    if(!line.trim()) continue;
    let message;
    try {message=JSON.parse(line);} catch {write({id:null,ok:false,error:'invalid JSON'});continue;}
    const reply=await server.handle(message);write(reply);
    if(message?.method==='shutdown') break;
  }
  return 0;
}

if(process.argv[1] && resolve(process.argv[1])===fileURLToPath(import.meta.url)) {
  const args=process.argv.slice(2),cut=args.indexOf('--');
  const own=cut<0?args:args.slice(0,cut),flags=cut<0?[]:args.slice(cut+1);
  let jobs;
  for(let i=0;i<own.length;i++) {
    if(own[i]==='--jobs') jobs=Number(own[++i]);
    else if(own[i]==='--help' || own[i]==='-h') {console.log('Usage: verify-server [--jobs N] [-- VERIFY_FLAGS...]  (JSON lines on stdin/stdout)');process.exit(0);}
    else {console.error('verify-server: unknown option '+own[i]);process.exit(2);}
  }
  if(jobs!==undefined && !(Number.isSafeInteger(jobs) && jobs>0)) {console.error('verify-server: --jobs must be positive');process.exit(2);}
  if(flags.includes('--no-build') || flags.includes('--')) {console.error('verify-server: the server owns --no-build and paths');process.exit(2);}
  process.on('exit',removeVariants);
  for(const signal of ['SIGINT','SIGTERM','SIGHUP']) process.on(signal,()=>{removeVariants();process.exit(130);});
  serve(process.stdin,process.stdout,new VerifyServer({jobs,flags})).then(code=>{process.exitCode=code;});
}
