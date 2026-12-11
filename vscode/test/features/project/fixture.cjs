'use strict';
// Shared helpers for project feature tests: temporary trees and a real
// SolidityService whose injected compiler returns exact project snapshots.
const fs=require('node:fs');
const {join,dirname}=require('node:path');
const {tmpdir}=require('node:os');
const {pathToFileURL}=require('node:url');
const {createHash}=require('node:crypto');
const {SolidityService}=require('../../../src/lsp-server.cjs');
const projects=require('../../../src/project.cjs');
const hash=text=>createHash('sha256').update(text).digest('hex');

function tree(files={}){
  const root=fs.realpathSync(fs.mkdtempSync(join(tmpdir(),'solidity-project-feature-')));
  const write=(name,text)=>{const path=join(root,name);fs.mkdirSync(dirname(path),{recursive:true});fs.writeFileSync(path,text);return path;};
  for(const [name,text] of Object.entries(files))write(name,text);
  return {root,write,path:name=>join(root,name),uri:name=>pathToFileURL(join(root,name)).href,dispose(){fs.rmSync(root,{recursive:true,force:true});}};
}

function service(root,settings={},hooks={}){
  const events=[],compiles=[],verifies=[];let instance;
  instance=new SolidityService({notify:(method,params)=>events.push({method,params:structuredClone(params)})},root,{automaticVerification:'never',...settings},{
    fingerprint:()=>'generation-1',
    analyze:async doc=>{
      const project=projects.snapshot(doc.path,doc.text,instance.settings,instance.projectDocuments());compiles.push({uri:doc.uri,version:doc.version,project});
      return {fixture:{header:{sourceSha256:hash(doc.text)},ast:{nodes:[]}},rawAst:{nodeType:'SourceUnit',nodes:[]},diagnostics:[],text:'{}',hash:'0x0',project};
    },
    verify:async task=>{verifies.push(task.source);return {results:[{source:task.source,sourceHash:hash(task.text),contract:'C',function:'f',signature:'f()',sourceId:1,status:'proved'}],errors:[]};},
    ...hooks});
  const quiet=()=>{for(const doc of instance.docs.values())clearTimeout(doc.timer);};
  return {service:instance,events,compiles,verifies,quiet,
    open(uri,text,version=1){instance.open({uri,version,text});quiet();return instance.docs.get(uri);},
    change(uri,version,text){instance.change({textDocument:{uri,version},contentChanges:[{text}]});quiet();},
    of(method,uri){return events.filter(e=>e.method===method&&(!uri||e.params.uri===uri));},
    async dispose(){quiet();await instance.dispose();}};
}
module.exports={tree,service,projects,hash};
