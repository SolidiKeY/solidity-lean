'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {mkdtempSync,rmSync}=require('node:fs');
const {tmpdir}=require('node:os');
const {join}=require('node:path');
const {pathToFileURL}=require('node:url');
const {createHash}=require('node:crypto');
const {SolidityService}=require('../src/lsp-server.cjs');
const hash=text=>createHash('sha256').update(text).digest('hex');
test('edit analysis coalesces superseded buffers within the editor latency allowance',async t=>{
  const root=mkdtempSync(join(tmpdir(),'solidity-latency-')),events=[],seen=[];
  const text='contract C { function f() public pure returns(uint) { return 1; } }',uri=pathToFileURL(join(root,'C.sol')).href;
  const service=new SolidityService({notify:(method,params)=>events.push({method,params})},root,{automaticVerification:'never'},
    {fingerprint:()=>'latency-test',analyze:async doc=>{seen.push(doc.text);return {
      fixture:{header:{sourceSha256:hash(doc.text)},ast:{nodes:[]}},rawAst:{nodeType:'SourceUnit',nodes:[]},diagnostics:[],text:'{}',hash:'0x0'
    };}});
  try{
    service.open({uri,version:1,text});clearTimeout(service.docs.get(uri).timer);
    t.mock.timers.enable({apis:['setTimeout']});
    service.change({textDocument:{uri,version:2},contentChanges:[{text:text+'\n// superseded'}]});
    t.mock.timers.tick(99);assert.deepEqual(seen,[],'rapid edits still coalesce');
    const latest=text+'\n// current';
    service.change({textDocument:{uri,version:3},contentChanges:[{text:latest}]});
    t.mock.timers.tick(99);assert.deepEqual(seen,[],'superseded timer cannot analyze current text early');
    t.mock.timers.tick(1);await new Promise(resolve=>setImmediate(resolve));
    assert.deepEqual(seen,[latest],'latest edit starts compilation within 100ms');
    const diagnostics=events.filter(e=>e.method==='textDocument/publishDiagnostics').at(-1).params;
    assert.equal(diagnostics.version,3);assert.equal(diagnostics.sourceHash,hash(latest));
  }finally{await service.dispose();t.mock.timers.reset();rmSync(root,{recursive:true,force:true});}
});
