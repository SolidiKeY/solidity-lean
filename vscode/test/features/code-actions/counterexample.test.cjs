// dafny/counterExample (protocol:dafny/counterExample, handler:DafnyCounterExampleHandler).
// Real SolidityService and RPC peers; compilation and verification are injected. No kernel proofs.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {PassThrough}=require('node:stream'),{pathToFileURL}=require('node:url'),{createHash}=require('node:crypto');
const {SolidityService}=require('../../../src/lsp-server.cjs'),{RpcPeer}=require('../../../src/rpc.cjs');
const registry=require('../../../src/server-features/index.cjs'),{createHandler}=require('../../../src/server-features/code-action-counterexample.cjs');
const {counterExampleItems,limitDepth}=require('../../../src/counterexample.cjs'),{evidence}=require('../../witness.cjs');
const hash=s=>createHash('sha256').update(s).digest('hex'),deferred=()=>{let resolve;const promise=new Promise(r=>{resolve=r;});return{promise,resolve};};
const range={start:{line:0,character:13},end:{line:0,character:60}};
const text='contract C { function f(uint x) public pure returns(uint) { return x; } }';
function compiled(source){const start=source.indexOf('function'),name=source.indexOf('f(');return{fixture:{header:{sourceSha256:hash(source)}},rawAst:{nodeType:'SourceUnit',id:0,src:`0:${Buffer.byteLength(source)}:0`,nodes:[{nodeType:'FunctionDefinition',id:1,name:'f',src:`${start}:${source.length-start-2}:0`,nameLocation:`${name}:1:0`}]},diagnostics:[]};}
const refuted=(overrides={})=>({source:'C.sol',contract:'C',function:'f',signature:'f(uint256)',status:'refuted',range,counterexample:evidence({arguments:[{modelName:'p0',sourceName:'x',sourceType:'uint256',type:'uint',value:'7'}],initialStorage:'total = [1, [2, 3]]; owner = 5',initialLedger:[{address:'5',amount:'-2'}],...overrides})});
function setup(t,verify=async()=>({results:[refuted()],errors:[]})){
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'counterexample-feature-'));
  const service=new SolidityService({notify(){}},root,{automaticVerification:'never',counterexamples:true},{fingerprint:()=> 'fixed',analyze:async doc=>compiled(doc.text),verify:async task=>{const r=await verify(task);return{...r,results:r.results.map(row=>({...row,source:task.source,sourceHash:hash(task.text)}))};}});
  const uri=pathToFileURL(path.join(root,'C.sol')).href,doc=service.open({uri,version:1,text});clearTimeout(doc.timer);
  t.after(()=>{service.dispose();fs.rmSync(root,{recursive:true,force:true});});
  return {service,uri,doc,handler:createHandler(service)};
}

test('items carry the refuted obligation position and named model variables',()=>{
  const [item]=counterExampleItems({results:[refuted()]});
  assert.deepEqual(item.position,range.start);
  assert.equal(item.variables['x:uint256'],'7');
  assert.equal(item.variables['storage.total'],'[1, [2, 3]]');assert.equal(item.variables['storage.owner'],'5');
  assert.equal(item.variables['ledger[5]'],'-2');assert.equal(item.variables['msg.sender'],'0');
  assert.deepEqual(counterExampleItems({results:[refuted()]},{depth:1})[0].variables['storage.total'],'[1, […]]');
  assert.equal(limitDepth('{a: [1], b: 2}',0),'{…}');
  for(const malformed of [']{secret}','[a}','[[1]','{x'])assert.equal(limitDepth(malformed,0),'…');
  const clash=counterExampleItems({results:[refuted({initialStorage:'initialBalance = 9',arguments:[{modelName:'p',type:'uint',value:'1'},{modelName:'p',type:'uint',value:'2'}]})]})[0].variables;
  assert.equal(clash.initialBalance,'0');assert.equal(clash['storage.initialBalance'],'9');assert.equal(clash['p:uint'],'1');assert.equal(clash['p:uint#2'],'2');
});

test('only validated refuted evidence becomes an item; no fields are invented',()=>{
  const rows=[{contract:'C',function:'g',status:'proved'},{contract:'C',function:'h',status:'refuted'},refuted({axioms:['sorryAx']}),refuted({certified:false}),refuted({arguments:[{modelName:'p',type:'uint',value:'-1'}]})];
  assert.deepEqual(counterExampleItems({results:rows}),[]);
  assert.deepEqual(counterExampleItems(null),[]);
  const control=counterExampleItems({results:[refuted({lines:['a\u001bb']}),refuted({initialStorage:'not storage text'})]});
  assert.equal(control.length,2);assert.equal(control[1].variables.initialStorage,'not storage text');
  assert.throws(()=>counterExampleItems({results:[]},{depth:-1}),/depth/);
});

test('handler reads the latest verification of the current version and never starts one',async t=>{
  let calls=0;const s=setup(t,async()=>{calls++;return{results:[refuted()],errors:[]};});
  assert.deepEqual(await s.handler({textDocument:{uri:s.uri}},1),[],'no verification yet: empty list, no proof started');
  assert.equal(calls,0);
  await s.service.verify(s.uri,{version:1});assert.equal(calls,1);
  const items=await s.handler({textDocument:{uri:s.uri,version:1},counterExampleDepth:5},2);
  assert.equal(items.length,1);assert.equal(items[0].variables['x:uint256'],'7');assert.equal(calls,1);
  assert.equal(s.service.requests.size,0);
  assert.deepEqual(await s.handler({textDocument:{uri:'file:///unknown.sol'}},3),[]);
  await assert.rejects(s.handler({textDocument:{uri:s.uri,version:0}},4),{code:-32801});
  await assert.rejects(s.handler({textDocument:{uri:s.uri},counterExampleDepth:1.5},5),{code:-32602});
  await assert.rejects(s.handler({},6),{code:-32602});
  s.service.change({textDocument:{uri:s.uri,version:2},contentChanges:[{text:text+' '}]});
  assert.deepEqual(await s.handler({textDocument:{uri:s.uri,version:2}},7),[],'an edit discards the old counterexample');
  s.service.closed=true;await assert.rejects(s.handler({textDocument:{uri:s.uri}},8),{code:-32002});s.service.closed=false;
});

test('handler waits for running verification and refuses a result superseded by an edit',async t=>{
  const gate=deferred(),started=deferred();
  const s=setup(t,async()=>{started.resolve();await gate.promise;return{results:[refuted()],errors:[]};});
  const verification=s.service.verify(s.uri,{version:1});await started.promise;
  const waiting=s.handler({textDocument:{uri:s.uri}},1);
  gate.resolve();await verification;
  assert.equal((await waiting).length,1);
  const second=deferred(),again=deferred();
  const t2=setup(t,async()=>{again.resolve();await second.promise;return{results:[refuted()],errors:[]};});
  const run=t2.service.verify(t2.uri,{version:1}).catch(error=>error);await again.promise;
  const stale=t2.handler({textDocument:{uri:t2.uri}},9);
  t2.service.change({textDocument:{uri:t2.uri,version:2},contentChanges:[{text:text+' '}]});second.resolve();await run;
  await assert.rejects(stale,{code:-32801});
});

test('cancellation releases a waiting request',async t=>{
  const gate=deferred(),started=deferred();
  const s=setup(t,async()=>{started.resolve();await gate.promise;return{results:[],errors:[]};});
  const run=s.service.verify(s.uri,{version:1});await started.promise;
  const waiting=s.handler({textDocument:{uri:s.uri}},3);s.service.requests.get(3).abort();
  await assert.rejects(waiting,{code:-32800});assert.equal(s.service.requests.size,0);
  gate.resolve();await run;
});

test('the server feature registers the exact Dafny wire method over RPC',async t=>{
  const up=new PassThrough(),down=new PassThrough(),peer=new RpcPeer(up,down),client=new RpcPeer(down,up);
  t.after(()=>{peer.close();client.close();up.destroy();down.destroy();});
  const s=setup(t);await s.service.verify(s.uri,{version:1});
  const features=await registry.register(peer,s.service);t.after(()=>features.dispose());
  assert.ok(features.requests.includes('dafny/counterExample'));
  const items=await client.request('dafny/counterExample',{textDocument:{uri:s.uri},counterExampleDepth:1});
  assert.deepEqual(items[0].position,range.start);assert.equal(items[0].variables['storage.total'],'[1, […]]');
});
