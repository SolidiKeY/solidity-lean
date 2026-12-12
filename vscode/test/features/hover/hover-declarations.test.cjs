// Declaration hover content (handler:DafnyHoverHandler and its content
// scenarios: exact-service-assertion, markdown-declaration-signatures,
// compiler-documentation, lexical-shadowing-and-scope-exit,
// unknown-invocation-null, incremental-utf16-ranges, foreign-dependency-update,
// parse-recovery-difference, type-recovery-difference, nested-header-braces).
// Tiers: a SolidityService on recorded pinned compiler output (always), and the
// parity hover scenarios on the production stdio server with the pinned
// compiler where it is installed. No Dafny counterpart process and no rendered
// hover widget.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),path=require('node:path');
const support=require('./support.cjs'),{src,root}=support;
const language=require(path.join(src,'language-services.cjs'));
const {hoverWorkload,assertHoverObservation,servicesWorkload,assertServiceResponse}=require(path.join(root,'vscode/parity/workloads.cjs'));
const hover=(s,doc,position)=>s.service.language('textDocument/hover',{textDocument:{uri:doc.uri,version:doc.version},position});
const definition=(s,doc,position)=>s.service.language('textDocument/definition',{textDocument:{uri:doc.uri,version:doc.version},position});
const byId=(workload,id)=>workload.cases.find(row=>row.id===id);

test('fixtures.json is the pinned compiler output for the current sources',async t=>{
  const available=await support.compiler();if(available.unavailable){t.skip(available.unavailable);return;}
  for(const name of Object.keys(support.sources)){const row=support.fixture(name),fresh=available.compile(name,row.text);assert.equal(fresh.sourceHash,row.sourceSha256);assert.deepEqual(support.portable(fresh.rawAst,name),row.rawAst,name);}
});
test('every workload position hovers its exact Markdown declaration, range and definition',async()=>{
  const s=support.service(),workload=hoverWorkload('local');
  try{
    const doc=s.open('hover-cases');assert.equal(doc.text,workload.text);
    for(const row of workload.cases){
      const value=await hover(s,doc,row.position);assertHoverObservation(value,row.expected);assert.equal(value.contents.kind,'markdown',row.id);
      const target=await definition(s,doc,row.position);assert.equal(target.uri,doc.uri);assert.deepEqual(target.range,row.declarationRange,row.id);
    }
  }finally{s.dispose();}
});
test('a function hover is its documentation followed by the source signature without the body',async()=>{
  const s=support.service(),workload=hoverWorkload('local');
  try{
    const doc=s.open('hover-cases'),value=await hover(s,doc,byId(workload,'helper-use').position);
    assert.equal(value.contents.value,'@notice Add values.\n@param a Left input.\n```solidity\nfunction helper(uint256 a) public pure returns (uint256)\n```');
    assert.doesNotMatch(value.contents.value,/return a|\{|\/\/\//,'no body and no comment markers');
    assert.deepEqual(value.range,byId(workload,'helper-use').expected.range,'the range is the hovered name, not the declaration');
  }finally{s.dispose();}
});
test('shadowed names resolve lexically: inner block, scope exit, parameter and explicit state access',async()=>{
  const s=support.service(),workload=hoverWorkload('local'),text=async id=>(await hover(s,doc,byId(workload,id).position)).contents.value;let doc;
  try{
    doc=s.open('hover-cases');
    assert.equal(await text('inner-use'),'```solidity\nx: uint256\n```');assert.equal(await text('scope-exit-use'),'```solidity\nx: bool\n```');
    assert.equal(await text('outer-declaration'),'```solidity\nx: bool\n```');assert.equal(await text('explicit-field-use'),'```solidity\nx: uint256\n```');assert.equal(await text('parameter-use'),'```solidity\na: uint256\n```');
    const targets=await Promise.all(['inner-use','scope-exit-use','explicit-field-use'].map(id=>definition(s,doc,byId(workload,id).position)));
    assert.equal(new Set(targets.map(target=>JSON.stringify(target.range))).size,3,'three different declarations named x');
  }finally{s.dispose();}
});
test('positions without a declaration hover nothing: keywords, literals, whitespace and comments',async()=>{
  const s=support.service(),text=support.text('hover-cases');
  try{
    const doc=s.open('hover-cases');
    for(const [needle,at]of [['pragma',true],['contract HoverCases',true],['return a;',true],['true',true],['/// @notice',true],['  uint256 public x;',true],['= 1; uint256 inside',true]])
      assert.equal(await hover(s,doc,support.point(text,needle,{at})),null,needle);
    assertHoverObservation(await hover(s,doc,support.point(text,'= 1; uint256 inside',{at:true})),{absent:true});
  }finally{s.dispose();}
});
test('a modifier argument with nested braces stays in the declaration header',async()=>{
  const s=support.service(),text=support.text('hover-header');
  try{
    const doc=s.open('hover-header'),start=text.indexOf('tricky'),value=await hover(s,doc,language.position(text,start));
    assertHoverObservation(value,{text:'```solidity\nfunction tricky() public check(S({x: 1})) returns (uint256)\n```',exact:true,range:{start:language.position(text,start),end:language.position(text,start+6)}});
    assert.equal((await hover(s,doc,support.point(text,'struct S',{at:true}))),null,'the keyword is not the declaration name');
    assert.equal((await hover(s,doc,support.point(text,'struct ',{}))).contents.value,'```solidity\nstruct S\n```');
    assert.equal((await hover(s,doc,support.point(text,'modifier ',{}))).contents.value,'```solidity\nmodifier check(S memory s)\n```');
  }finally{s.dispose();}
});
test('an incremental UTF-16 edit moves compiler authority only through an Outdated plaintext answer',async()=>{
  const s=support.service(),workload=hoverWorkload('local'),text=workload.text;
  try{
    const doc=s.open('hover-cases'),use=byId(workload,'helper-use');assertHoverObservation(await hover(s,doc,use.position),use.expected);
    const at=language.position(text,text.indexOf('bool outside')),insert='/* 😀 */ ';assert.equal(insert.length,9,'UTF-16 length counts the surrogate pair');
    s.service.change({textDocument:{uri:doc.uri,version:2},contentChanges:[{range:{start:at,end:at},text:insert}]});clearTimeout(doc.timer);
    // The edited text has no recorded compiler output, so analysis fails here.
    const edited=text.slice(0,text.indexOf('bool outside'))+insert+text.slice(text.indexOf('bool outside')),moved=hoverWorkload('local',edited);
    assert.equal(doc.text,edited);
    const before=await hover(s,doc,byId(moved,'helper-declaration').position);
    assert.equal(before.contents.kind,'plaintext','historical authority is never rendered as Markdown');assert.match(before.contents.value,/^Outdated: helper\b/);
    assert.deepEqual(before.range,byId(moved,'helper-declaration').expected.range,'a declaration before the edit keeps its range');
    const after=await hover(s,doc,byId(moved,'scope-exit-use').position);
    assert.equal(after.contents.kind,'plaintext');assert.match(after.contents.value,/^Outdated: x: bool$/);
    assert.deepEqual(after.range,byId(moved,'scope-exit-use').expected.range,'a use after the edit moves by the UTF-16 length of the insertion');
    assert.equal(await hover(s,doc,at),null,'the inserted comment has no declaration');
  }finally{s.dispose();}
});
test('a full replacement with a parse or type error has no hover, and the fix restores exact answers',async()=>{
  const s=support.service(),workload=hoverWorkload('local'),valid=workload.text;
  try{
    const doc=s.open('hover-cases');let version=1;const replace=text=>{s.service.change({textDocument:{uri:doc.uri,version:++version},contentChanges:[{text}]});clearTimeout(doc.timer);};
    for(const [label,broken,id]of [['parse',valid+'\n/','helper-use'],['type',valid.replace('this.helper(','this.helper(false, '),'outer-declaration']]){
      replace(broken);assert.equal(await hover(s,doc,byId(workload,id).position),null,label+': no historical compiler authority after a full replacement');
      assert.ok(s.events.some(event=>event.method==='textDocument/publishDiagnostics'&&event.params.version===version&&event.params.diagnostics.some(d=>d.severity===1)),label+': the error is reported as a diagnostic instead');
      replace(valid);for(const row of workload.cases)assertHoverObservation(await hover(s,doc,row.position),row.expected);
    }
  }finally{s.dispose();}
});
test('the parity hover assertion accepts the service answer and rejects every changed field',async()=>{
  const s=support.service(),workload=hoverWorkload('local'),row=byId(workload,'helper-use');
  try{
    const doc=s.open('hover-cases'),value=await hover(s,doc,row.position);assertHoverObservation(value,row.expected);
    for(const mutate of [h=>{h.contents.value=h.contents.value.replace('helper','other');},h=>{h.contents.value=h.contents.value.replace('uint256','bool');},h=>{h.contents.value=h.contents.value.replace('Add values.','Wrong.');},h=>{h.range.start.character++;},h=>{h.contents.kind='plaintext';}]){
      const changed=structuredClone(value);mutate(changed);assert.throws(()=>assertHoverObservation(changed,row.expected));}
    assert.throws(()=>assertHoverObservation(null,row.expected));assert.throws(()=>assertHoverObservation(value,{absent:true}));
  }finally{s.dispose();}
});

test('the production stdio server passes every parity hover scenario on the pinned compiler',{timeout:240000},async t=>{
  const server=await support.stdio(t);if(!server)return;
  assert.equal(server.initialization.capabilities.hoverProvider,true);
  const results=new Map(),scenario=async(id,fn)=>{try{results.set(id,{value:await fn()});}catch(error){results.set(id,{error});}};
  await require(path.join(root,'vscode/parity/hover-observations.cjs')).run({target:'local',open:server.open,change:server.change,request:server.request,peer:server.peer,scenario,workspace:server.workspace});
  const expected=['hover-lexical-declarations-comments','hover-utf16-incremental','hover-parse-error-fix','hover-unknown-invocation','hover-type-error-fix','hover-close-reopen','hover-config-reset','hover-import-update','hover-nested-header-braces'];
  assert.deepEqual([...results.keys()],expected);
  for(const [id,result]of results)await t.test(id,()=>{if(result.error)throw result.error;assert.equal(result.value.status,'partial','the scenario records a local observation, never a parity verdict');});
  await t.test('exact service hover assertion',async()=>{
    const fixture=servicesWorkload('local'),doc=server.open('services',fixture.text),value=await server.request('textDocument/hover',{textDocument:{uri:doc.uri,version:1},position:fixture.call});
    assertServiceResponse('hover',fixture,doc.uri,value);
  });
  await t.test('unknown invocation is null in an otherwise valid document',async()=>{
    const text='// SPDX-License-Identifier: MIT\npragma solidity ^0.8.34;\ncontract Known { function run() public pure returns (uint256) { return 1; } }',doc=server.open('known',text);
    assert.equal(await server.request('textDocument/hover',{textDocument:{uri:doc.uri,version:1},position:support.point(text,'return ',{})}),null);
    assert.match((await server.request('textDocument/hover',{textDocument:{uri:doc.uri,version:1},position:support.point(text,'function ',{})})).contents.value,/^```solidity\nfunction run\(\) public pure returns \(uint256\)\n```$/);
  });
});
