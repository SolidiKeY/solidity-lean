// behavior:verification-tests, the feature row over the automatic and hierarchy scenarios:
// verification shown as tests, from declarations to outcomes, in one session.
// Editor API, language service and verifier are injected; this is not rendered-UI or proof evidence.
'use strict';
const {test}=require('node:test');
const {assert,fixture,row,tick,range,symbol,names,of,children,leaves,fileItem,packet,display,edit,wellFormed,allEnded,manual,idle}=require('./support.cjs');
const F='function f() external {}',G='function g() external {}',TEXT=`contract C { ${F} ${G} }`;
const at=part=>range(TEXT.indexOf(part),TEXT.indexOf(part)+part.length);
const symbols=()=>[symbol('C',5,range(0,TEXT.length),range(9,10),[symbol('f',12,at(F),range(at(F).start.character+9,at(F).start.character+10)),symbol('g',12,at(G),range(at(G).start.character+9,at(G).start.character+10))])];

test('behavior:verification-tests',async()=>{
 const profiles=[],proofs=[];
 const e=fixture(async args=>{proofs.push(args.listing?'listing':args.contract+'.'+args.function);const r={...row(args.document),function:args.function?.split('(')[0]||'f',signature:args.function||'f()',range:args.function==='g()'?at(G):at(F)};return{results:[r],errors:[]};},e=>{
  e.vscode.TestTag=class{constructor(id){this.id=id;}};
  const create=e.controller.createRunProfile.bind(e.controller);
  e.controller.createRunProfile=(label,kind,handler,isDefault)=>{const profile=create(label,kind,handler,isDefault);profiles.push({label,kind,isDefault,profile});return profile;};
  e.doc.text=TEXT;
 });
 try{
  e.service.request=async()=>symbols();
  // One default "Verify" run profile, restricted to discovered obligations.
  assert.deepEqual(profiles.map(p=>[p.label,p.kind,p.isDefault]),[['Verify',e.vscode.TestRunProfileKind.Run,true]]);
  assert.equal(profiles[0].profile.tag.id,'solidityLean.discoveredObligation');
  // 1. Opening the Testing view shows the compiler's declarations; nothing is verified.
  await e.controller.resolveHandler();
  let file=fileItem(e);
  assert.deepEqual(children(file).map(item=>[item.label,children(item).map(child=>child.label)]),[['C',['f','g']]]);
  assert.match(file.description,/no verification outcomes/);
  assert.deepEqual(proofs,[]);assert.equal(e.runs.length,0);
  // 2. Automatic verification reports progress, then outcomes: one run, leaves under the contract.
  const rf={...row(e.doc),range:at(F)},rg={...row(e.doc),function:'g',signature:'g()',range:at(G)};
  e.service.emit('report',packet(e.doc,[{...rf,status:'ready'},{...rg,status:'ready'}]));await tick();
  file=fileItem(e);const [c]=children(file),[f,g]=leaves(c);
  assert.equal(c.description,'Current compiler symbol');assert.deepEqual([f.label,g.label],['C.f()','C.g()']);assert.equal(e.runs.length,0,'listed obligations have no outcome');
  e.service.emit('status',{uri:e.doc.uri.toString(),version:e.doc.version,sourceHash:rf.sourceHash,state:'running',progressScope:'functions',functions:[{name:'C.f()',range:rf.range,status:'running'},{name:'C.g()',range:rg.range,status:'queued'}]});
  e.service.emit('report',packet(e.doc,[rf,{...rg,status:'pending',reason:'postcondition open'}]));await tick();
  assert.equal(e.runs.length,1);
  assert.deepEqual(e.runs[0].calls.map(call=>[call[0],call[1]?.label]),[['started','C.f()'],['enqueued','C.g()'],['passed','C.f()'],['failed','C.g()'],['end',undefined]]);
  assert.match(of(e.runs[0],'failed')[0][2].message,/postcondition open/);
  assert.deepEqual([f.description,g.description],['proved','pending']);
  assert.deepEqual(proofs,[],'automatic display never calls the verifier');
  // 3. The user re-runs the failing function by hand from the tree.
  await e.controller.run({include:[c],exclude:[f]},null);await tick();
  assert.deepEqual(proofs,['C.g()']);
  assert.deepEqual(e.runs[1].calls.map(call=>[call[0],call[1]?.label]),[['enqueued','C.g()'],['started','C.g()'],['passed','C.g()'],['end',undefined]]);
  assert.equal(leaves(fileItem(e)).find(item=>item.label==='C.g()').description,'proved');
  assert.equal(e.runs.length,2,'the manual outcome is not replayed as an automatic run');
  // 4. An edit retires tree and outcomes; the new text starts from declarations again.
  edit(e,e.doc,' ');assert.equal(e.controller.items.size,0);
  e.service.request=async()=>[symbol('C',5,range(0,TEXT.length),range(9,10),[])];
  await e.controller.resolveHandler();assert.deepEqual(children(fileItem(e)).map(item=>item.label),['C']);
  // 5. The setting turns the whole display off and on again without verifying.
  display(e,false);assert.equal(e.controller.items.size,0);
  e.service.emit('report',packet(e.doc,[{...row(e.doc),range:at(F)}]));assert.equal(e.controller.items.size,0);assert.equal(e.runs.length,2);
  display(e,true);await tick();assert.equal(leaves(fileItem(e))[0].description,'proved');
  assert.deepEqual(proofs,['C.g()']);assert.equal(e.calls.restarts,0);
  // 6. Deactivation leaves nothing behind.
  await e.api.dispose();
  assert.equal(e.controller.items.size,0);assert.ok(allEnded(e));wellFormed(e);
 }finally{await e.api.dispose();}
});

test('behavior:verification-tests: without a language service, discovery lists and the profile verifies',async()=>{
 const e=manual({'/tmp/contract.sol':{C:['f']},'/tmp/other.sol':{D:['g']}});try{
  // Refresh discovers every workspace Solidity file by listing; listing reports no outcome.
  await e.controller.refreshHandler();
  assert.deepEqual(e.calls.map(call=>call.listing),[true,true]);assert.equal(e.runs.length,0);
  assert.deepEqual(e.documents.map(doc=>leaves(fileItem(e,doc)).map(item=>[item.label,item.description])),[[['C.f()','ready']],[['D.g()','ready']]]);
  // Run all verifies each listed obligation once and records the outcome on its leaf.
  e.calls=[];await e.controller.run({},idle);
  assert.deepEqual(e.ran(),['contract.sol:C.f()','other.sol:D.g()']);
  assert.deepEqual(names(e.runs[0]),['enqueued','enqueued','started','passed','started','passed','end']);
  assert.deepEqual(e.documents.map(doc=>leaves(fileItem(e,doc))[0].description),['proved','proved']);
  // An untrusted workspace neither discovers nor verifies.
  e.vscode.workspace.isTrusted=false;e.calls=[];
  await e.controller.refreshHandler();assert.equal(e.calls.length,0);
  await e.controller.run({},idle);assert.equal(e.calls.length,0);
  assert.deepEqual(names(e.runs[1]),['enqueued','enqueued','started','errored','started','errored','end']);
  assert.match(of(e.runs[1],'errored')[0][2].message,/trusted workspace/);wellFormed(e);
 }finally{await e.api.dispose();}
});
