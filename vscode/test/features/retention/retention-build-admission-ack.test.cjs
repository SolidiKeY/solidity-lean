// Row scenario:retention-build-admission-ack.
// Production SolidityService and build launcher process; the Lake command is a fake executable. No Lean build runs.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const s=require('./support.cjs');
const {once}=require('node:events');
const {SolidityService}=require('../../../src/lsp-server.cjs'),{processState}=require('../../../src/process-state.cjs');
function lake(directory,body){const executable=path.join(directory,'fake-lake');fs.mkdirSync(path.join(directory,'scripts'));fs.writeFileSync(executable,'#!'+process.execPath+'\n'+body+'\n',{mode:0o700});fs.writeFileSync(path.join(directory,'scripts/lake-command.mjs'),'export const lakeCommand=()=>'+JSON.stringify(executable)+';');return executable;}
test('scenario:retention-build-admission-ack: the launcher waits for the ownership acknowledgement before starting the unchanged build command',{skip:!s.linux},async()=>{
 const directory=s.temporary('build-ack'),marker=path.join(directory,'command-started');lake(directory,'require("node:fs").writeFileSync('+JSON.stringify(marker)+',JSON.stringify(process.argv.slice(2)));');
 let service,release,ready;const requests=[];
 const peer={ownedProcessRegistration:true,notify(){},request:(method,params)=>new Promise(resolve=>{requests.push({method,params});ready=once(service.buildChild,'message');release=()=>resolve(true);})};
 service=new SolidityService(peer,directory,{},{fingerprint:()=>'injected-fingerprint'});const pending=service.build();
 try{
  await s.until(()=>ready,'the registration request');
  assert.deepEqual((await ready)[0],{ready:true});
  const child=service.buildChild,state=processState(child.pid);
  assert.deepEqual(requests,[{method:'solidityLean/registerOwnedProcess',params:{pid:child.pid,birth:state.birth,kind:'build'}}]);
  assert.equal(state.group,child.pid);assert.equal(state.session,child.pid);
  await s.sleep(50);assert.equal(fs.existsSync(marker),false,'the build command started before acknowledged ownership');assert.notEqual(service.legacyBuilt,true);
  release();await pending;
  assert.deepEqual(JSON.parse(fs.readFileSync(marker,'utf8')),['build','Solidity.Frontend.Testing'],'the build command or its arguments changed');
  assert.equal(service.legacyBuilt,true);assert.equal(service.buildChild,null);assert.equal(s.present({pid:child.pid,birth:state.birth}),null);
 }finally{release?.();await pending.catch(()=>{});await service.dispose().catch(()=>{});s.remove(directory);}
});
test('scenario:retention-build-admission-ack: the running build child identity is the one transferred to its owner',{skip:!s.linux},async()=>{
 const directory=s.temporary('build-owner'),events=[];lake(directory,'setInterval(()=>{},1000);');
 const service=new SolidityService({ownedProcessRegistration:true,request:async(method,params)=>{events.push({method,params});return true;},notify:(method,params)=>events.push({method,params})},directory,{},{fingerprint:()=>'injected-fingerprint'}),pending=service.build().catch(error=>error);
 try{
  await s.until(()=>service.buildChild&&events.length,'the build child');const child=service.buildChild,owned={pid:child.pid,birth:processState(child.pid).birth};
  assert.deepEqual(events[0],{method:'solidityLean/registerOwnedProcess',params:{...owned,kind:'build'}});
  await s.until(()=>s.descendants(child.pid).length===1,'the fake build command');const command=s.descendants(child.pid)[0];
  await service.dispose();
  assert.equal(s.present(owned),null,'build launcher survived disposal');assert.equal(s.live({pid:command.pid,birth:command.birth}),false,'build command survived disposal');
  assert.ok((await pending) instanceof Error,'a disposed build reported success');assert.notEqual(service.legacyBuilt,true);
 }finally{await service.dispose().catch(()=>{});await pending;s.remove(directory);}
});
