import test from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync, readdirSync, readFileSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';
import {createTelemetry, COVERAGE_ID, MAX_RECORD_BYTES} from './telemetry.mjs';

const context = {schemaVersion:1, runId:'run-1', selectionId:'source-hash:C:42:f(uint256)', mode:'fast', parentSpanId:'supervisor:1'};
function memory(options={}) {
  const rows=[]; let time=0n;
  const stream=createTelemetry(context, {workerId:'123:456', write:b=>rows.push(JSON.parse(b)), clock:()=>++time, ...options});
  return {stream, rows};
}

test('nested scopes preserve identity, consecutive sequence and explicit completion', () => {
  const {stream, rows}=memory();
  const outer=stream.begin('source-compile'), inner=stream.begin('overhead');
  stream.end(inner,'error'); stream.end(outer,'ok'); stream.finish();
  assert.deepEqual(rows.map(r=>r.sequence), [1,2,3,4,5]);
  assert.equal(rows[1].parentSpanId, outer);
  assert.equal(rows[0].parentSpanId, context.parentSpanId);
  assert.deepEqual(rows.map(r=>r.monoNs), ['1','2','3','4','5']);
  assert.ok(rows.every(r=>r.selectionId===context.selectionId && r.mode==='fast'));
  assert.equal(rows[4].event,'finish'); assert.equal(rows[4].lastSequence,4);
  assert.equal(rows[4].spanCount,2); assert.equal(rows[4].coverageId,COVERAGE_ID);
  assert.throws(()=>stream.finish(), /closed/);
});

test('invalid nesting, phase, incomplete span, clock and writer poison the stream', () => {
  for(const damage of [s=>s.begin('unclassified'), s=>s.end('missing','ok'), s=>{s.begin('kernel');s.finish();}]) {
    const {stream}=memory(); assert.throws(()=>damage(stream)); assert.throws(()=>stream.finish());
  }
  for(const clock of [()=>-1n, ()=>1, (()=>{let i=2n;return ()=>i--;})()]) {
    const {stream}=memory({clock});
    assert.throws(()=>{const id=stream.begin('kernel');stream.end(id,'ok');stream.finish();});
    assert.throws(()=>stream.finish());
  }
  const {stream}=memory({write:()=>{throw new Error('disk full');}});
  assert.throws(()=>stream.begin('audit'), /disk full/); assert.throws(()=>stream.finish());
});

test('context checks, identity snapshot and bounded UTF-8 framing', () => {
  for(const change of [{mode:'direct'}, {schemaVersion:2}, {parentSpanId:null}, {selectionId:''}])
    assert.throws(()=>createTelemetry({...context,...change},{workerId:'w',write:()=>{}}));
  const original={...context}, rows=[];
  const stream=createTelemetry(original,{workerId:'w',write:b=>rows.push(JSON.parse(b)),clock:()=>1n});
  original.runId='mutated'; const id=stream.begin('audit'); stream.end(id,'ok'); stream.finish();
  assert.equal(rows[0].runId,context.runId);
  const boundary={...context, runId:'\u0000'.repeat(4096), selectionId:'\u0000'.repeat(4096), parentSpanId:'\u0000'.repeat(2500)};
  let size;
  createTelemetry(boundary,{workerId:'w',clock:()=>1n,write:b=>{size=b.length;}}).begin('overhead');
  assert.ok(size<MAX_RECORD_BYTES);
  boundary.parentSpanId += 'x'.repeat(MAX_RECORD_BYTES-size);
  assert.ok(boundary.parentSpanId.length<4096);
  let writes=0;
  createTelemetry(boundary,{workerId:'w',clock:()=>1n,write:b=>{writes++;assert.equal(b.length,MAX_RECORD_BYTES);}}).begin('overhead');
  assert.equal(writes,1);
  const oversized=createTelemetry({...boundary,parentSpanId:boundary.parentSpanId+'x'},
    {workerId:'w',clock:()=>1n,write:()=>{writes++;}});
  assert.throws(()=>oversized.begin('overhead'), /^Error: oversized U01 telemetry record$/);
  assert.equal(writes,1,'oversized record never reached writer');
  assert.throws(()=>oversized.finish());
});

const moduleUrl=new URL('./telemetry.mjs',import.meta.url).href;
const run=(code, telemetry)=>spawnSync(process.execPath,['--input-type=module','-e',code],
  {encoding:'utf8', env:Object.fromEntries(Object.entries({...process.env, SOLKEY_U01_TELEMETRY:telemetry}).filter(([,v])=>v!==undefined))});

test('off/on leaves result unchanged; exceptions retained; invalid telemetry is distinct', () => {
  const dir=mkdtempSync(join(tmpdir(),'u01-events-'));
  try {
    const code=`import {withTelemetryPhase as phase} from ${JSON.stringify(moduleUrl)};
      console.log(phase('prepare',()=>42)); try {phase('close',()=>{throw new Error('original');});} catch(e){console.log(e.message);}`;
    const off=run(code,undefined), on=run(code,JSON.stringify({...context,directory:dir}));
    assert.equal(off.status,0); assert.equal(on.status,0); assert.equal(on.stdout,off.stdout);
    const files=readdirSync(dir); assert.equal(files.length,1);
    const rows=readFileSync(join(dir,files[0]),'utf8').trim().split('\n').map(JSON.parse);
    assert.equal(rows.at(-1).event,'finish'); assert.equal(rows[3].outcome,'error');
    const bad=run(code,'not-json'); assert.equal(bad.stdout,off.stdout);
    assert.match(bad.stderr,/U01_TELEMETRY_ERROR/); assert.equal(readdirSync(dir).length,1);
  } finally {rmSync(dir,{recursive:true,force:true});}
});

test('child producers use separate bounded channels and inherited parent spans', () => {
  const dir=mkdtempSync(join(tmpdir(),'u01-children-'));
  try {
    const child=`import {withTelemetryPhase as p} from ${JSON.stringify(moduleUrl)};p('native-check',()=>{});`;
    const code=`import {withTelemetryPhase as p} from ${JSON.stringify(moduleUrl)};import {spawnSync} from 'node:child_process';
      p('native-prepare',()=>{const r=spawnSync(process.execPath,['--input-type=module','-e',${JSON.stringify(child)}],{env:process.env});if(r.status!==0)throw new Error('child failed');});`;
    const result=run(code,JSON.stringify({...context,directory:dir})); assert.equal(result.status,0,result.stderr);
    const streams=readdirSync(dir).map(f=>readFileSync(join(dir,f),'utf8').trim().split('\n').map(JSON.parse));
    assert.equal(streams.length,2); assert.ok(streams.every(s=>s.at(-1).event==='finish'));
    const parent=streams.find(s=>s[0].phase==='native-prepare'), nested=streams.find(s=>s[0].phase==='native-check');
    assert.notEqual(parent[0].workerId,nested[0].workerId); assert.equal(nested[0].parentSpanId,parent[0].spanId);
  } finally {rmSync(dir,{recursive:true,force:true});}
});


test('closed diagnostic descriptor cannot prevent action or replace its exception', () => {
  const code=`import {withTelemetryPhase as p} from ${JSON.stringify(moduleUrl)};import {closeSync} from 'node:fs';
    closeSync(2); console.log(p('prepare',()=>42)); try{p('close',()=>{throw new Error('original');});}catch(e){console.log(e.message);}`;
  const result=run(code,'invalid-json');
  assert.equal(result.status,0); assert.equal(result.stdout,'42\noriginal\n');
});

test('async misuse preserves Promise but cannot produce completed telemetry', () => {
  const dir=mkdtempSync(join(tmpdir(),'u01-async-'));
  try {
    const code=`import {withTelemetryPhase as p} from ${JSON.stringify(moduleUrl)};
      const promise=Promise.resolve(42); const result=p('prepare',()=>promise); console.log(result===promise,await result);`;
    const result=run(code,JSON.stringify({...context,directory:dir}));
    assert.equal(result.status,0); assert.equal(result.stdout,'true 42\n');
    assert.match(result.stderr,/async result/);
    const rows=readdirSync(dir).flatMap(f=>readFileSync(join(dir,f),'utf8').trim().split('\n').map(JSON.parse));
    assert.equal(rows.length,1); assert.equal(rows[0].event,'begin');
  } finally {rmSync(dir,{recursive:true,force:true});}
});
