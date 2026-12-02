'use strict';
// A compact Git SHA-1 Merkle witness: the exact frozen commit and only the
// ancestor/inventory trees. Source blobs remain in the checkout, never copied
// into this proof. Opening a proof uses no Git executable, history, or network.
const assert=require('node:assert/strict');
const {createHash}=require('node:crypto');
const {execFileSync}=require('node:child_process');
const {TextDecoder}=require('node:util');
const utf8=new TextDecoder('utf-8',{fatal:true});
function oid(value){assert.ok(typeof value==='string'&&/^[a-f0-9]{40}$/.test(value),'Expected exact Git SHA-1 object identity');}
function objectId(type,bytes){
  return createHash('sha1').update(Buffer.from(type+' '+bytes.length+'\0')).update(bytes).digest('hex');
}
function blobOid(bytes){
  assert.ok(typeof bytes==='string'||Buffer.isBuffer(bytes)||bytes instanceof Uint8Array,'Blob bytes must be text or bytes');
  return objectId('blob',Buffer.from(bytes));
}
function record(value,keys,label){
  assert.ok(value&&typeof value==='object'&&!Array.isArray(value),label+' must be an object');
  assert.deepEqual(Object.keys(value).sort(),[...keys].sort(),label+' schema mismatch');
}
function segment(value){
  assert.ok(value&&value!=='.'&&value!=='..'&&!/[\\/\x00-\x1f\x7f]/.test(value),'Unsafe Git path component');
}
function filePath(value){
  assert.equal(typeof value,'string','Expected canonical Git path');
  assert.ok(value.length&&!value.startsWith('/')&&!/^[A-Za-z]:/.test(value),'Expected relative Git path');
  for(const name of value.split('/'))segment(name);
  return value;
}
function directoryPath(value){
  assert.equal(typeof value,'string','Expected inventory prefix');
  return filePath(value.endsWith('/')?value.slice(0,-1):value);
}
function commitTree(bytes){
  const end=bytes.indexOf(Buffer.from('\n\n'));
  assert.ok(end>=0,'Malformed commit headers');
  const header=bytes.subarray(0,end).toString('utf8').split('\n');
  assert.match(header[0],/^tree [a-f0-9]{40}$/,'Commit must start with its exact root tree');
  assert.equal(header.filter(line=>line.startsWith('tree ')).length,1,'Commit must have one root tree');
  return header[0].slice(5);
}
function parseTree(bytes){
  const entries=new Map();let offset=0,previous;
  while(offset<bytes.length){
    const space=bytes.indexOf(32,offset);assert.ok(space>offset,'Malformed tree mode');
    const mode=bytes.subarray(offset,space).toString('utf8');
    assert.ok(['40000','100644','100755'].includes(mode),'Unsupported Git mode (symlinks and submodules are refused)');
    const nul=bytes.indexOf(0,space+1);assert.ok(nul>space+1&&nul+21<=bytes.length,'Malformed tree entry');
    const nameBytes=bytes.subarray(space+1,nul),name=utf8.decode(nameBytes);segment(name);
    assert.ok(Buffer.from(name).equals(nameBytes),'Noncanonical Git tree name');
    assert.ok(!entries.has(name),'Duplicate Git tree path');
    // Git sorts directories as if their basename ended in '/', files in NUL.
    const key=Buffer.concat([nameBytes,Buffer.from(mode==='40000'?'/':'\0')]);
    assert.ok(!previous||Buffer.compare(previous,key)<0,'Git tree entries must be canonically ordered');previous=key;
    entries.set(name,{mode,oid:bytes.subarray(nul+1,nul+21).toString('hex')});offset=nul+21;
  }
  return entries;
}
function view(load,revision){
  const root=commitTree(load(revision,'commit')),trees=new Map();
  function tree(id){if(!trees.has(id))trees.set(id,parseTree(load(id,'tree')));return trees.get(id);}
  function directory(value){
    let id=root;
    for(const name of directoryPath(value).split('/')){
      const entry=tree(id).get(name);assert.ok(entry,'Missing frozen Git directory: '+value);
      assert.equal(entry.mode,'40000','Git directory path must not traverse a file');id=entry.oid;
    }
    return id;
  }
  return {
    blob(file){
      const names=filePath(file).split('/'),name=names.pop(),parent=names.length?directory(names.join('/')):root;
      const entry=tree(parent).get(name);assert.ok(entry,'Missing frozen Git file: '+file);
      assert.ok(entry.mode==='100644'||entry.mode==='100755','Git source must be a regular blob');
      return {mode:entry.mode,oid:entry.oid};
    },
    inventory(prefix,suffix=''){
      const base=directoryPath(prefix);assert.ok(typeof suffix==='string'&&!/[\\/\x00-\x1f\x7f]/.test(suffix),'Invalid inventory suffix');
      const result=[];
      function visit(id,parent,ancestors){
        assert.ok(!ancestors.has(id),'Cyclic Git tree graph');const next=new Set(ancestors);next.add(id);
        for(const [name,entry] of tree(id)){
          const file=parent+'/'+name;
          if(entry.mode==='40000')visit(entry.oid,file,next); // Never prune unknown suffix subtrees.
          else if(name.endsWith(suffix))result.push(file);
        }
      }
      visit(directory(base),base,new Set());return result.sort();
    }
  };
}
function openProof(proof,revision){
  oid(revision);record(proof,['version','objects'],'Git proof');assert.equal(proof.version,1,'Unknown Git proof version');
  assert.ok(proof.objects&&typeof proof.objects==='object'&&!Array.isArray(proof.objects),'Git proof objects must be a map');
  const objects=new Map(),trees=new Map();
  for(const [id,value] of Object.entries(proof.objects)){
    oid(id);record(value,['type','data'],'Git proof object');assert.ok(value.type==='commit'||value.type==='tree','Proof must contain only commit/tree objects');
    assert.equal(typeof value.data,'string','Git object data must be base64');
    const bytes=Buffer.from(value.data,'base64');assert.equal(bytes.toString('base64'),value.data,'Git object base64 must be canonical');
    assert.equal(objectId(value.type,bytes),id,'Git object hash mismatch');
    if(value.type==='commit')assert.equal(id,revision,'Proof may contain only the exact frozen commit');
    else trees.set(id,parseTree(bytes));
    objects.set(id,{type:value.type,bytes});
  }
  function load(id,type){
    const item=objects.get(id);assert.ok(item,'Missing Git proof object: '+id);assert.equal(item.type,type,'Git object type mismatch');return item.bytes;
  }
  const root=commitTree(load(revision,'commit')),reachable=new Set([revision]);
  function visit(id,ancestors){
    assert.ok(!ancestors.has(id),'Cyclic Git proof tree');load(id,'tree');
    if(reachable.has(id))return;reachable.add(id);const next=new Set(ancestors);next.add(id);
    for(const entry of trees.get(id).values()){
      if(entry.mode==='40000'){if(objects.has(entry.oid))visit(entry.oid,next);}
      else assert.ok(!objects.has(entry.oid),'Regular blob cannot refer to a provided commit/tree object');
    }
  }
  visit(root,new Set());
  assert.equal(reachable.size,objects.size,'Git proof contains objects not linked from its frozen root');
  return view(load,revision);
}
function createProof(root,revision,paths,inventoryPrefix){
  oid(revision);assert.ok(Array.isArray(paths),'Git-bound paths must be an array');
  const objects=new Map();
  const git=(...args)=>execFileSync('git',['--no-replace-objects','-C',root,...args],{maxBuffer:64*1024*1024,stdio:['ignore','pipe','pipe']});
  function load(id,type){
    oid(id);
    if(!objects.has(id)){
      assert.equal(git('cat-file','-t',id).toString().trim(),type,'Git generator object type mismatch');
      const bytes=git('cat-file',type,id);assert.equal(objectId(type,bytes),id,'Git generator object hash mismatch');
      objects.set(id,{type,data:bytes.toString('base64')});
    }
    const value=objects.get(id);assert.equal(value.type,type,'Git generator object type mismatch');return Buffer.from(value.data,'base64');
  }
  const reader=view(load,revision);
  for(const file of paths)reader.blob(file);
  reader.inventory(inventoryPrefix); // Capture every subtree, including those without .lean leaves.
  const proof={version:1,objects:Object.fromEntries([...objects].sort(([a],[b])=>a.localeCompare(b)))};
  openProof(proof,revision);return proof;
}
module.exports={createProof,openProof,blobOid};
