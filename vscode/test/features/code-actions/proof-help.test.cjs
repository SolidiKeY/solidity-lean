// Proof-help documents (scenario:native-certified-proof-help-documents): the
// status menu and the proof code action share one resolver for both H80
// destinations. Injected VS Code configuration; real files and symlinks.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),os=require('node:os'),path=require('node:path');
const {proofDocuments}=require('../../../src/editor-services.cjs');
const vscodeFor=(backendPath,folder)=>({workspace:{getConfiguration:()=>({get:(k,d)=>k==='backendPath'?backendPath:d}),getWorkspaceFolder:()=>folder&&{uri:{fsPath:folder}}}});
function repository(t){
  const root=fs.mkdtempSync(path.join(os.tmpdir(),'proof-help-docs-'));t.after(()=>fs.rmSync(root,{recursive:true,force:true}));
  fs.mkdirSync(path.join(root,'docs'));fs.writeFileSync(path.join(root,'docs','README.md'),'index');fs.writeFileSync(path.join(root,'docs','calculus.md'),'guide');
  return fs.realpathSync(root);
}

test('both destinations resolve inside the configured or workspace repository',t=>{
  const root=repository(t),expected={guide:path.join(root,'docs','calculus.md'),index:path.join(root,'docs','README.md')};
  assert.deepEqual(proofDocuments(vscodeFor(root),{}),expected);
  assert.deepEqual(proofDocuments(vscodeFor('',root),{}),expected);
  assert.deepEqual(proofDocuments(vscodeFor('.',root),{}),expected,'a relative backendPath resolves against the workspace folder');
});

test('missing configuration, missing files and escaping symlinks are refused',t=>{
  assert.throws(()=>proofDocuments(vscodeFor(''),{}),/documentation is unavailable/);
  const root=repository(t);fs.rmSync(path.join(root,'docs','README.md'));
  assert.throws(()=>proofDocuments(vscodeFor(root),{}),/documentation is unavailable/);
  const other=repository(t),outside=fs.mkdtempSync(path.join(os.tmpdir(),'proof-help-outside-'));t.after(()=>fs.rmSync(outside,{recursive:true,force:true}));
  fs.writeFileSync(path.join(outside,'calculus.md'),'outside');fs.rmSync(path.join(other,'docs','calculus.md'));
  try{fs.symlinkSync(path.join(outside,'calculus.md'),path.join(other,'docs','calculus.md'));}
  catch(error){if(['EPERM','EACCES','ENOTSUP'].includes(error.code)){t.skip('File symlinks unavailable');return;}throw error;}
  assert.throws(()=>proofDocuments(vscodeFor(other),{}),error=>/unavailable/.test(error.message)&&/escapes/.test(error.cause.message));
});
