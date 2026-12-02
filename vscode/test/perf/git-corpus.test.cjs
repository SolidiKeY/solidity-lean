'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),os=require('node:os');
const {createHash}=require('node:crypto');
const {execFileSync}=require('node:child_process');
const {pathToFileURL}=require('node:url');
const {createProof,openProof,blobOid}=require('./git-corpus.cjs');
function stored(type,bytes){
  bytes=Buffer.from(bytes);
  const id=createHash('sha1').update(Buffer.from(type+' '+bytes.length+'\0')).update(bytes).digest('hex');
  return [id,{type,data:bytes.toString('base64')}];
}
function treeEntry(mode,name,id){return Buffer.concat([Buffer.from(mode+' '),Buffer.from(name),Buffer.from([0]),Buffer.from(id,'hex')]);}
function synthetic(treeBytes,extra=[]){
  const tree=stored('tree',treeBytes),commit=stored('commit','tree '+tree[0]+'\nauthor Test <test@example.invalid> 1 +0000\ncommitter Test <test@example.invalid> 1 +0000\n\nproof test\n');
  return {revision:commit[0],proof:{version:1,objects:Object.fromEntries([commit,tree,...extra])}};
}
function fixture(t){
  const directory=fs.mkdtempSync(path.join(os.tmpdir(),'git-corpus-proof-')),root=path.join(directory,'repo');fs.mkdirSync(root);
  t.after(()=>fs.rmSync(directory,{recursive:true,force:true}));
  const git=(...args)=>execFileSync('git',['-C',root,...args],{stdio:['ignore','pipe','pipe']}).toString().trim();
  const write=(file,bytes)=>{const target=path.join(root,file);fs.mkdirSync(path.dirname(target),{recursive:true});fs.writeFileSync(target,bytes);};
  const commit=()=>{git('add','.');git('-c','user.name=Proof Test','-c','user.email=proof@example.invalid','-c','commit.gpgsign=false','commit','-qm','fixture');return git('rev-parse','HEAD');};
  git('init','-q');
  write('corpus/A.lean','def a := 1\n');write('corpus/sub/B.lean','def b := 2\n');write('corpus/sub/nested/only.txt','nonmatching but inventoried subtree\n');
  write('pins/pin.json','{"pin":1}\n');write('pins/data/source.sol','contract Pinned { function f() public {} }\n');write('unrelated/X.txt','not part of witness\n');
  const revision=commit(),paths=['corpus/A.lean','pins/pin.json','pins/data/source.sol'];
  return {directory,root,git,write,commit,revision,paths,proof:createProof(root,revision,paths,'corpus/')};
}
test('Git corpus proof binds exact blobs and exhaustive inventory without copied source blobs',t=>{
  const f=fixture(t),reader=openProof(f.proof,f.revision);
  assert.deepEqual(reader.inventory('corpus/','.lean'),['corpus/A.lean','corpus/sub/B.lean']);
  assert.deepEqual(reader.inventory('corpus','.txt'),['corpus/sub/nested/only.txt']);
  for(const file of f.paths){const row=reader.blob(file);assert.equal(row.mode,'100644');assert.equal(row.oid,blobOid(fs.readFileSync(path.join(f.root,file))));assert.equal(row.oid,f.git('rev-parse',f.revision+':'+file));assert.ok(!Object.hasOwn(f.proof.objects,row.oid));}
  assert.ok(Object.values(f.proof.objects).every(row=>row.type==='commit'||row.type==='tree'));
  assert.deepEqual(createProof(f.root,f.revision,[...f.paths].reverse(),'corpus'),f.proof,'Witness must be deterministic');
  assert.throws(()=>reader.blob('unrelated/X.txt'),/Missing Git proof object/);
});
test('proof opens offline in a genuine depth-one clone lacking the frozen commit',t=>{
  const f=fixture(t);f.write('unrelated/X.txt','later unrelated change\n');f.commit();
  const clone=path.join(f.directory,'shallow');
  execFileSync('git',['clone','-q','--depth','1',pathToFileURL(f.root).href,clone],{stdio:['ignore','pipe','pipe']});
  assert.throws(()=>execFileSync('git',['-C',clone,'cat-file','-e',f.revision+'^{commit}'],{stdio:['ignore','pipe','pipe']}));
  const reader=openProof(JSON.parse(JSON.stringify(f.proof)),f.revision);
  assert.equal(reader.blob('corpus/A.lean').oid,blobOid(fs.readFileSync(path.join(clone,'corpus/A.lean'))));
  fs.writeFileSync(path.join(clone,'corpus/A.lean'),'def a := 999\n');
  assert.notEqual(reader.blob('corpus/A.lean').oid,blobOid(fs.readFileSync(path.join(clone,'corpus/A.lean'))),'Offline binding cannot fall back to edited checkout bytes');
});
test('hash tampering, malformed base64 and object type substitutions are refused',t=>{
  const f=fixture(t),treeId=f.git('rev-parse',f.revision+':corpus');
  const changed=structuredClone(f.proof);changed.objects[treeId].data=Buffer.from('altered').toString('base64');assert.throws(()=>openProof(changed,f.revision),/hash mismatch/);
  const alias=structuredClone(f.proof);alias.objects[treeId].data+='\n';assert.throws(()=>openProof(alias,f.revision),/base64 must be canonical/);
  const wrongType=structuredClone(f.proof);wrongType.objects[treeId].type='commit';assert.throws(()=>openProof(wrongType,f.revision),/hash mismatch/);
  const blob=stored('blob','source content'),withBlob=structuredClone(f.proof);withBlob.objects[blob[0]]=blob[1];assert.throws(()=>openProof(withBlob,f.revision),/only commit\/tree/);
});
test('rehashing a substituted child cannot change the frozen commit root linkage',t=>{
  const f=fixture(t),old=f.git('rev-parse',f.revision+':corpus/sub/nested');
  const replacement=stored('tree',treeEntry('100644','different.txt',blobOid('different'))),proof=structuredClone(f.proof);
  delete proof.objects[old];proof.objects[replacement[0]]=replacement[1];
  assert.throws(()=>openProof(proof,f.revision),/not linked/);
  const extra=structuredClone(f.proof);extra.objects[replacement[0]]=replacement[1];assert.throws(()=>openProof(extra,f.revision),/not linked/);
  assert.throws(()=>openProof(f.proof,'f'.repeat(40)),/exact frozen commit/);
});
test('inventory demands even missing subtrees that contain no matching suffix',t=>{
  const f=fixture(t),proof=structuredClone(f.proof);delete proof.objects[f.git('rev-parse',f.revision+':corpus/sub/nested')];
  const reader=openProof(proof,f.revision);
  assert.equal(reader.blob('corpus/A.lean').oid,blobOid('def a := 1\n'));
  assert.throws(()=>reader.inventory('corpus','.lean'),/Missing Git proof object/,'Missing nonmatching subtree cannot be pruned from completeness checks');
});
test('tree parsing refuses aliases, duplicate paths, unsafe modes, invalid UTF-8 and truncation',()=>{
  const id=blobOid('x');
  const invalid=[
    treeEntry('100644','..',id),treeEntry('100644','a/b',id),treeEntry('100644','a\\b',id),treeEntry('100644','.',id),
    Buffer.concat([Buffer.from([0xb1]),treeEntry('100644','high-bit-mode',id).subarray(1)]),
    treeEntry('120000','link',id),treeEntry('160000','module',id),treeEntry('0100644','alias-mode',id),
    Buffer.concat([treeEntry('100644','a',id),treeEntry('100755','a',id)]),
    Buffer.concat([treeEntry('100644','z',id),treeEntry('100644','a',id)]),
    treeEntry('100644',Buffer.from([0xff]),id),treeEntry('100644','truncated',id).subarray(0,-1)
  ];
  for(const bytes of invalid){const {proof,revision}=synthetic(bytes);assert.throws(()=>openProof(proof,revision));}
});
test('typed tree links refuse a regular blob entry naming a provided tree',()=>{
  const child=stored('tree',Buffer.alloc(0)),{proof,revision}=synthetic(treeEntry('100644','not-a-blob',child[0]),[child]);
  assert.throws(()=>openProof(proof,revision),/Regular blob cannot refer/);
});
test('commit parsing refuses ambiguous root headers and absent root tree objects',t=>{
  const f=fixture(t),root=f.git('rev-parse',f.revision+'^{tree}'),proof=structuredClone(f.proof);delete proof.objects[root];assert.throws(()=>openProof(proof,f.revision),/Missing Git proof object/);
  const tree=stored('tree',Buffer.alloc(0)),commit=stored('commit','tree '+tree[0]+'\ntree '+tree[0]+'\n\nambiguous\n');
  assert.throws(()=>openProof({version:1,objects:Object.fromEntries([tree,commit])},commit[0]),/one root tree/);
});
test('reader rejects path aliases, directory/blob confusion and invalid suffixes',t=>{
  const f=fixture(t),reader=openProof(f.proof,f.revision);
  for(const value of ['', '/corpus/A.lean','corpus//A.lean','corpus/./A.lean','corpus/../A.lean','corpus\\A.lean','C:/corpus/A.lean'])assert.throws(()=>reader.blob(value));
  assert.throws(()=>reader.blob('corpus'),/regular blob/);assert.throws(()=>reader.inventory('corpus/A.lean','.lean'),/must not traverse a file/);
  assert.throws(()=>reader.inventory('corpus//','.lean'));assert.throws(()=>reader.inventory('corpus','../.lean'),/Invalid inventory suffix/);
});
test('opened proof is isolated from later input mutation and returned metadata mutation',t=>{
  const f=fixture(t),reader=openProof(f.proof,f.revision),expected=reader.blob('corpus/A.lean');
  const result=reader.blob('corpus/A.lean');result.oid='0'.repeat(40);result.mode='120000';
  f.proof.objects={};assert.deepEqual(reader.blob('corpus/A.lean'),expected);
});
test('generator refuses noncommit revisions, missing paths and unsafe inventory entries',t=>{
  const f=fixture(t);
  assert.throws(()=>createProof(f.root,f.git('rev-parse',f.revision+'^{tree}'),f.paths,'corpus'),/type mismatch/);
  assert.throws(()=>createProof(f.root,f.revision,['pins/missing.json'],'corpus'),/Missing frozen Git file/);
  fs.symlinkSync('A.lean',path.join(f.root,'corpus/link'));const next=f.commit();
  assert.throws(()=>createProof(f.root,next,f.paths,'corpus'),/symlinks/);
});
