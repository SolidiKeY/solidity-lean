/** JS boundary controls only; no complete U01 admission or kernel telemetry. */
import test from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync, readdirSync, readFileSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';
const url=name=>new URL('../'+name,import.meta.url).href;
const base={schemaVersion:1,runId:'boundary-control',selectionId:'control:C:1:f()',mode:'fast',parentSpanId:'supervisor:1'};
function execute(code, config) {
  const env={...process.env}; delete env.SOLKEY_U01_TELEMETRY;
  if(config) env.SOLKEY_U01_TELEMETRY=JSON.stringify(config);
  return spawnSync(process.execPath,['--input-type=module','-e',code],{env,encoding:'utf8'});
}
function records(dir) {return readdirSync(dir).map(f=>readFileSync(join(dir,f),'utf8').trim().split('\n').map(JSON.parse));}

test('source and native boundary failures are unchanged with telemetry enabled',()=>{
  const dir=mkdtempSync(join(tmpdir(),'u01-producer-control-'));
  try {
    const missing=join(dir,'missing.sol');
    const code=`import {compileSnapshot,discoverSnapshot} from ${JSON.stringify(url('verify-source.mjs'))};
      import {runNative} from ${JSON.stringify(url('verify-native.mjs'))};
      import {runExtended,runReadings} from ${JSON.stringify(url('verify-meta.mjs'))};
      const calls=[()=>compileSnapshot(${JSON.stringify(missing)}),()=>discoverSnapshot({},${JSON.stringify(missing)}),
        ()=>runNative([],{directory:${JSON.stringify(join(dir,'missing-native'))}}),
        ()=>runExtended(Buffer.alloc(0),'invalid-name',[]),()=>runReadings(Buffer.alloc(0),'invalid-name',[])];
      console.log(JSON.stringify(calls.map(call=>{try{call();return 'unexpected success';}catch(e){return {message:e.message,code:e.code??null};}})));`;
    const off=execute(code),on=execute(code,{...base,directory:dir});
    assert.equal(off.status,0,off.stderr);assert.equal(on.status,0,on.stderr);assert.equal(on.stdout,off.stdout);
    const [events]=records(dir);assert.equal(events.at(-1).event,'finish');assert.equal(events.at(-1).spanCount,5);
    assert.deepEqual(events.filter(e=>e.event==='begin').map(e=>e.phase),['source-compile','import-elaborate','native-check','native-check','prepare']);
    assert.ok(events.filter(e=>e.event==='end').every(e=>e.outcome==='error'));
  } finally {rmSync(dir,{recursive:true,force:true});}
});

test('existing tool supervisor preserves outputs and child telemetry parent correlation',()=>{
  const dir=mkdtempSync(join(tmpdir(),'u01-tool-control-'));
  try {
    const child=`import {withTelemetryPhase as p} from ${JSON.stringify(new URL('./telemetry.mjs',import.meta.url).href)};
      p('native-check',()=>console.log('unchanged tool output'));`;
    const code=`import {runTool} from ${JSON.stringify(url('test-solidity.mjs'))};
      import {withTelemetryPhase as p} from ${JSON.stringify(new URL('./telemetry.mjs',import.meta.url).href)};
      console.log(p('source-compile',()=>runTool(process.execPath,['--input-type=module','-e',${JSON.stringify(child)}],2000)));`;
    const off=execute(code),on=execute(code,{...base,directory:dir});
    assert.equal(off.status,0,off.stderr);assert.equal(on.status,0,on.stderr);assert.equal(on.stdout,off.stdout);
    const streams=records(dir);assert.equal(streams.length,2);
    const parent=streams.find(s=>s[0].phase==='source-compile'),nested=streams.find(s=>s[0].phase==='native-check');
    assert.equal(nested[0].parentSpanId,parent[0].spanId);
    assert.ok(streams.every(s=>s.at(-1).event==='finish'));
  } finally {rmSync(dir,{recursive:true,force:true});}
});


test('Lean completion command is opt-in and final generated-source suffix',()=>{
  const code=`import {leanTelemetryFinish} from ${JSON.stringify(new URL('./telemetry.mjs',import.meta.url).href)};
    console.log(JSON.stringify('existing source\\n'+leanTelemetryFinish()));`;
  assert.equal(execute(code).stdout,JSON.stringify('existing source\n')+'\n');
  assert.equal(execute(code,base).stdout,JSON.stringify('existing source\n#u01_telemetry_finish\n')+'\n');
});
