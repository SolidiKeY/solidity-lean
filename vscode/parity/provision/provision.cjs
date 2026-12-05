#!/usr/bin/env node
'use strict';
// Idempotent user-local installer for the prerequisites pinned in manifest.json.
// It never calls sudo, apt or dpkg -i and writes only under the prefix
// (--prefix, else $PARITY_PREFIX, else ${XDG_CACHE_HOME:-~/.cache}/solidity-lean-parity):
// downloads/ (sha256-checked archives), items/<id>/ (one directory per item with
// stamp.json), bin/ (links) and env.sh. An item whose census already reports the
// pinned version is left alone. A download that fails or does not hash to the pin
// is reported and nothing replaces it. It ends by running the census.
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib'),{spawnSync,spawn}=require('node:child_process');
const L=require('./lib.cjs'),{census,format,MATCHED}=require('./census.cjs');

class Failure extends Error{constructor(message,detail){super(message);this.detail=detail;}}
function sh(file,args,options={}){
 const r=spawnSync(file,args,{encoding:'utf8',stdio:['ignore','pipe','pipe'],maxBuffer:1<<26,...options});
 if(r.status!==0)throw new Failure(`${file} ${args.join(' ')} failed (${r.error?.message??'exit '+r.status})`,((r.stderr||'')+(r.stdout||'')).trim().slice(-2000));
 return r.stdout;
}
const log=message=>process.stderr.write(message+'\n');

// Downloads once into downloads/<sha256>-<name>; a cached file is re-hashed before reuse.
function fetchPinned(p,entry){
 fs.mkdirSync(p.downloads,{recursive:true});
 const target=path.join(p.downloads,entry.sha256+'-'+decodeURIComponent(path.basename(new URL(entry.url).pathname)));
 if(fs.existsSync(target)&&L.sha256File(target)===entry.sha256)return target;
 const partial=target+'.part-'+process.pid;
 try{
  const r=spawnSync('curl',['--fail','--location','--silent','--show-error','--retry','3','--output',partial,entry.url],{encoding:'utf8'});
  if(r.status!==0)throw new Failure('download failed: '+entry.url,(r.stderr||r.error?.message||'').trim());
  const hash=L.sha256File(partial);
  if(hash!==entry.sha256)throw new Failure('sha256 mismatch: '+entry.url,`expected ${entry.sha256}, got ${hash}`);
  if(entry.bytes!==undefined&&fs.statSync(partial).size!==entry.bytes)throw new Failure('size mismatch: '+entry.url,`expected ${entry.bytes}, got ${fs.statSync(partial).size}`);
  fs.renameSync(partial,target);return target;
 }finally{fs.rmSync(partial,{force:true});}
}

// Builds the item in a fresh sibling directory and swaps it in with its stamp,
// so an interrupted run never leaves a half-installed item that looks complete.
async function install(p,item,build){
 const final=L.itemDir(p.prefix,item),work=final+'.tmp-'+process.pid;
 fs.rmSync(work,{recursive:true,force:true});fs.mkdirSync(work,{recursive:true});
 try{
  const extra=(await build(work))||{};
  fs.writeFileSync(path.join(work,'stamp.json'),JSON.stringify({pin:L.pinOf(item),version:item.version??null,installedAt:new Date().toISOString(),...extra},null,1)+'\n');
  fs.rmSync(final,{recursive:true,force:true});fs.renameSync(work,final);
 }catch(error){fs.rmSync(work,{recursive:true,force:true});throw error;}
}

async function untarZstd(archive,into){
 if(typeof zlib.createZstdDecompress!=='function')throw new Failure('this Node has no zstd decompressor','zlib.createZstdDecompress is unavailable');
 const tar=spawn('tar',['-x','-C',into],{stdio:['pipe','ignore','pipe']});let stderr='';tar.stderr.on('data',d=>{stderr+=d;});
 const done=new Promise((resolve,reject)=>{tar.on('error',reject);tar.on('close',code=>code===0?resolve():reject(new Failure('tar -x failed for '+archive,stderr.trim())));});
 const input=fs.createReadStream(archive).pipe(zlib.createZstdDecompress());
 input.on('error',error=>tar.stdin.destroy(error));input.pipe(tar.stdin);
 await done;
}
function extract(archive,kind,into){
 if(kind==='zip')sh('unzip',['-q',archive,'-d',into]);
 else if(kind==='tar.gz')sh('tar',['-xzf',archive,'-C',into]);
 else throw new Failure('unsupported archive '+kind);
}
function gitCheckout(item,into,npmCache){
 sh('git',['init','-q',into]);sh('git',['-C',into,'remote','add','origin',item.repository]);
 sh('git',['-C',into,'-c','protocol.version=2','fetch','-q','--depth','1','origin',item.commit]);
 sh('git',['-C',into,'-c','advice.detachedHead=false','checkout','-q','--detach','FETCH_HEAD']);
 const head=sh('git',['-C',into,'rev-parse','HEAD']).trim();if(head!==item.commit)throw new Failure('checked-out commit differs from the pin',head);
 for(const step of item.build||[])sh(step[0],step.slice(1),{cwd:into,env:{...process.env,npm_config_cache:npmCache,npm_config_update_notifier:'false'}});
}
function link(target,at){fs.mkdirSync(path.dirname(at),{recursive:true});fs.rmSync(at,{force:true});fs.symlinkSync(target,at);}
function wrapper(file,body){fs.writeFileSync(file,'#!/bin/sh\n'+body+'\n',{mode:0o755});}

const installers={
 async vscode(p,item){await install(p,item,dir=>{extract(fetchPinned(p,item),item.archive,dir);});},
 async dafny(p,item){await install(p,item,dir=>{extract(fetchPinned(p,item),item.archive,dir);for(const glob of item.executableGlobs){const base=path.join(dir,path.dirname(glob)),name=path.basename(glob);for(const f of name==='*'?fs.readdirSync(base):[name])fs.chmodSync(path.join(base,f),0o755);}});},
 async 'dafny-extension'(p,item){await install(p,item,dir=>{gitCheckout(item,path.join(dir,'ide-vscode'),path.join(p.prefix,'npm-cache'));});},
 async 'dafny-source'(p,item){await install(p,item,dir=>{gitCheckout(item,path.join(dir,'dafny'),path.join(p.prefix,'npm-cache'));});},
 async dotnet(p,item){await install(p,item,dir=>{const root=path.join(dir,'root');fs.mkdirSync(root);for(const pkg of item.packages)sh('dpkg-deb',['-x',fetchPinned(p,pkg),root]);});},
 async solc(p,item){
  const gradleSource=path.join(L.repo,item.gradleSource),pinned=fs.readFileSync(gradleSource,'utf8').match(/ext\.soljsonSha256\s*=\s*"([0-9a-f]{64})"/)?.[1];
  if(pinned!==item.sha256)throw new Failure('repository build.gradle pin differs from the manifest',`${item.gradleSource}: ${pinned}`);
  await install(p,item,dir=>{const file=path.join(dir,item.file);fs.mkdirSync(path.dirname(file),{recursive:true});fs.copyFileSync(fetchPinned(p,item),file);fs.mkdirSync(path.dirname(path.join(dir,item.gradleTarget)),{recursive:true});fs.copyFileSync(gradleSource,path.join(dir,item.gradleTarget));});
 },
 async lean(p,item){
  // A user's elan toolchain that reports the pinned commit is linked, not downloaded again.
  const elan=L.elanToolchainBin(item.elanToolchain),lean=path.join(elan,'lean');
  if(L.isExecutable(lean)&&L.isExecutable(path.join(elan,'lake'))){
   const r=L.run(lean,['--version']);
   if(r.status===0&&r.stdout.includes('version '+item.version+',')&&r.stdout.includes('commit '+item.commit)){
    await install(p,item,()=>({source:'elan',bin:fs.realpathSync(elan)}));link(lean,p.leanLink);link(path.join(elan,'lake'),p.lakeLink);return;
   }
  }
  const archive=fetchPinned(p,item);
  await install(p,item,async dir=>{await untarZstd(archive,dir);return {source:'archive'};});
  link(p.leanArchive,p.leanLink);link(path.join(path.dirname(p.leanArchive),'lake'),p.lakeLink);
 },
 async xvfb(p,item,current){
  // A system install of the pinned package versions is used as is (nothing is installed).
  if(current.found?.source==='system'&&current.status===MATCHED)return 'system';
  await install(p,item,dir=>{
   const root=path.join(dir,'root'),bin=path.join(dir,'bin');fs.mkdirSync(root);fs.mkdirSync(bin);
   for(const pkg of item.packages)sh('dpkg-deb',['-x',fetchPinned(p,pkg),root]);
   // Relocatable: each wrapper finds root/ next to its own bin/ directory.
   const head='here=$(cd "${0%/*}/.." && pwd)\nexport LD_LIBRARY_PATH="$here/root/usr/lib/x86_64-linux-gnu${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"';
   wrapper(path.join(bin,'Xvfb'),head+'\nexec "$here/root/usr/bin/Xvfb" -xkbdir "$here/root/usr/share/X11/xkb" "$@"');
   for(const name of ['xauth','xkbcomp'])wrapper(path.join(bin,name),head+`\nexec "$here/root/usr/bin/${name}" "$@"`);
   wrapper(path.join(bin,'xvfb-run'),'here=$(cd "${0%/*}/.." && pwd)\nPATH="$here/bin:$PATH" exec "$here/root/usr/bin/xvfb-run" "$@"');
   return {source:'prefix'};
  });
  return 'prefix';
 },
};

// Links and env.sh name only installed items; a missing item's variable is left unset.
function writeEnv(p,xvfbSource){
 const q=s=>"'"+s.replaceAll("'","'\\''")+"'";
 for(const [name,target] of [['dotnet',p.dotnet],['dafny',p.dafny],['code',p.code]]){if(fs.existsSync(target))link(target,path.join(p.bin,name));else fs.rmSync(path.join(p.bin,name),{force:true});}
 const lines=['# Generated by vscode/parity/provision/provision.cjs; source it before vscode/parity/run.cjs.',
  `export PARITY_PREFIX=${q(p.prefix)}`,
  ...[['PARITY_CODE',p.code],['PARITY_DAFNY',p.dafny],['PARITY_DAFNY_EXTENSION',p.dafnyExtension],['PARITY_DAFNY_SOURCE',p.dafnySource],['PARITY_DOTNET',p.dotnet],['SOLKEY_ROOT',p.solkeyRoot]].filter(([,v])=>fs.existsSync(v)).map(([k,v])=>`export ${k}=${q(v)}`),
  'export DOTNET_CLI_TELEMETRY_OPTOUT=1 DOTNET_NOLOGO=1',
  `export PATH=${q(p.bin)}${xvfbSource==='prefix'?':'+q(p.xvfbBin):''}:"$PATH"`,''];
 fs.mkdirSync(p.bin,{recursive:true});const partial=p.env+'.part-'+process.pid;fs.writeFileSync(partial,lines.join('\n'));fs.renameSync(partial,p.env);
}

// One installer per prefix at a time; a lock left by a dead process is taken over.
function lock(prefix){
 const file=path.join(prefix,'provision.lock');
 for(let attempt=0;attempt<2;attempt++){
  try{fs.writeFileSync(file,String(process.pid),{flag:'wx'});return ()=>fs.rmSync(file,{force:true});}
  catch(error){if(error.code!=='EEXIST')throw error;const owner=Number(fs.readFileSync(file,'utf8'));let alive=false;try{process.kill(owner,0);alive=true;}catch(e){alive=e.code==='EPERM';}
   if(alive)throw new Failure('another provision.cjs (pid '+owner+') holds '+file);fs.rmSync(file,{force:true});}
 }
 throw new Failure('cannot take '+file);
}
async function provision({prefix,only}){
 fs.mkdirSync(prefix,{recursive:true});const release=lock(prefix);
 try{return await provisionLocked({prefix,only});}finally{release();}
}
async function provisionLocked({prefix,only}){
 const manifest=L.loadManifest(),p={...L.paths(prefix,manifest),prefix};
 const before=await census({prefix,manifest}),byId=Object.fromEntries(before.items.map(i=>[i.id,i]));
 const outcomes=[];let xvfbSource=L.readStamp(prefix,manifest.items.find(i=>i.id==='xvfb'))?.source==='prefix'?'prefix':'system';
 for(const item of manifest.items){
  if(only&&!only.includes(item.id))continue;
  const install=installers[item.id];if(!install){outcomes.push({id:item.id,action:'checked only (not installable without root or outside this installer)',status:byId[item.id].status});continue;}
  if(byId[item.id].status===MATCHED){outcomes.push({id:item.id,action:'already provisioned'});if(item.id==='xvfb')xvfbSource=byId.xvfb.found?.source??xvfbSource;continue;}
  log(`provisioning ${item.id} ${item.version??item.commit}`);
  try{const source=await install(p,item,byId[item.id]);if(item.id==='xvfb')xvfbSource=source;outcomes.push({id:item.id,action:item.id==='xvfb'&&source==='system'?'system install used':'installed'});}
  catch(error){outcomes.push({id:item.id,action:'failed',error:error.message,detail:error.detail});log(`FAILED ${item.id}: ${error.message}${error.detail?'\n  '+error.detail.split('\n').join('\n  '):''}`);}
 }
 writeEnv(p,xvfbSource);
 const after=await census({prefix,manifest});
 return {outcomes,census:after,ok:after.ok&&!outcomes.some(o=>o.action==='failed')};
}

if(require.main===module){
 const args=process.argv.slice(2),options={};
 for(let i=0;i<args.length;i++){
  if(args[i]==='--prefix'&&args[i+1])options.prefix=args[++i];
  else if(args[i]==='--only'&&args[i+1])options.only=args[++i].split(',');
  else if(args[i]==='--json')options.json=true;
  else if(args[i]==='--help'){process.stdout.write('Usage: node vscode/parity/provision/provision.cjs [--prefix DIR] [--only id,...] [--json]\n');process.exit(0);}
  else{process.stderr.write('Invalid option '+args[i]+'\n');process.exit(2);}
 }
 const ids=L.loadManifest().items.map(i=>i.id);
 if(options.only?.some(id=>!ids.includes(id))){process.stderr.write('Unknown item in --only; known: '+ids.join(', ')+'\n');process.exit(2);}
 provision({prefix:L.prefixOf(options.prefix),only:options.only}).then(result=>{
  if(options.json)process.stdout.write(JSON.stringify(result,null,1)+'\n');
  else{for(const o of result.outcomes)process.stdout.write(`${o.id}: ${o.action}${o.error?' — '+o.error:''}\n`);process.stdout.write('\n'+format(result.census)+'\n');}
  process.exitCode=result.ok?0:1;
 },error=>{process.stderr.write(error.stack+'\n');process.exitCode=2;});
}
module.exports={provision};
