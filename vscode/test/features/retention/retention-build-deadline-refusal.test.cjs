// Row scenario:retention-build-deadline-refusal.
// Production SolidityService and build launcher process; the Lake command is a fake executable. No Lean build runs.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {SolidityService}=require('../../../src/lsp-server.cjs'),{processState}=require('../../../src/process-state.cjs');
function lake(directory,marker){const executable=path.join(directory,'fake-lake');fs.mkdirSync(path.join(directory,'scripts'));fs.writeFileSync(executable,'#!'+process.execPath+'\nrequire("node:fs").writeFileSync('+JSON.stringify(marker)+',"started");\n',{mode:0o700});fs.writeFileSync(path.join(directory,'scripts/lake-command.mjs'),'export const lakeCommand=()=>'+JSON.stringify(executable)+';');}
test('scenario:retention-build-deadline-refusal: a build whose ownership is never acknowledged fails at the build deadline without running the command',{skip:!s.linux},async()=>{
 const directory=s.temporary('build-deadline'),marker=path.join(directory,'command-started');lake(directory,marker);
 let owned;const service=new SolidityService({ownedProcessRegistration:true,notify(){},request:(method,params)=>{owned={pid:params.pid,birth:params.birth};return new Promise(()=>{});}},directory,{timeoutMs:150},{fingerprint:()=>'injected-fingerprint'});
 try{
  const start=Date.now(),error=await service.build().then(()=>null,error=>error),elapsed=Date.now()-start;
  assert.ok(error instanceof Error,'build succeeded without acknowledged ownership');assert.equal(error.code,-32800);assert.match(error.message,/timed out/);
  assert.ok(elapsed>=140&&elapsed<2000,'refusal did not happen at the configured deadline: '+elapsed+' ms');
  assert.equal(fs.existsSync(marker),false,'unacknowledged build command ran');assert.notEqual(service.legacyBuilt,true);
  await s.until(()=>!s.live(owned),'the unacknowledged launcher to be retired',2000);
 }finally{await service.dispose().catch(()=>{});s.remove(directory);}
});
test('scenario:retention-build-deadline-refusal: a refusal that arrives after the launcher is ready cannot be overtaken by a fast build',{skip:!s.linux},async()=>{
 const directory=s.temporary('build-refusal'),marker=path.join(directory,'command-started');lake(directory,marker);
 let service,owned;const peer={ownedProcessRegistration:true,notify(){},request:(method,params)=>new Promise(resolve=>{owned={pid:params.pid,birth:params.birth};service.buildChild.once('message',()=>setTimeout(()=>resolve(false),50));})};
 service=new SolidityService(peer,directory,{timeoutMs:5000},{fingerprint:()=>'injected-fingerprint'});
 try{
  const error=await service.build().then(()=>null,error=>error);
  assert.ok(error instanceof Error,'build succeeded without accepted ownership');assert.match(error.message,/refused child registration/);
  assert.equal(fs.existsSync(marker),false,'refused build command ran');assert.notEqual(service.legacyBuilt,true);
  await s.until(()=>!s.live(owned),'the refused launcher to be retired',2000);
  // A refused build is not cached as success: the next request asks for ownership again.
  owned=null;const again=await service.build().then(()=>null,error=>error);assert.ok(again instanceof Error);assert.ok(owned,'a failed build was remembered instead of retried');
 }finally{await service.dispose().catch(()=>{});s.remove(directory);}
});
