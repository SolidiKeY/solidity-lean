'use strict';
// Shared reading of the pinned manifest and the prefix layout for census.cjs
// (read-only) and provision.cjs (installer). Nothing here writes.
const fs=require('node:fs'),path=require('node:path'),os=require('node:os'),crypto=require('node:crypto');
const {spawnSync}=require('node:child_process');

const repo=path.resolve(__dirname,'../../..');
const manifestPath=path.join(__dirname,'manifest.json');
function loadManifest(file=manifestPath){
 const manifest=JSON.parse(fs.readFileSync(file,'utf8'));
 if(manifest.schemaVersion!==1||!Array.isArray(manifest.items))throw Error('Unsupported provisioning manifest '+file);
 const ids=new Set();
 for(const item of manifest.items){
  if(typeof item.id!=='string'||ids.has(item.id))throw Error('Missing or duplicate manifest id '+item.id);ids.add(item.id);
  for(const entry of [item,...(item.packages||[])])if(entry.url!==undefined&&!/^[0-9a-f]{64}$/.test(entry.sha256||''))throw Error('Manifest entry without sha256: '+(entry.package||item.id));
  if(item.kind==='git'&&!/^[0-9a-f]{40}$/.test(item.commit||''))throw Error('Git item without full commit: '+item.id);
 }
 return manifest;
}

// The prefix holds downloads/, items/<id>/, bin/ and env.sh; nothing else is written.
function prefixOf(explicit,env=process.env){
 if(explicit)return path.resolve(explicit);
 if(env.PARITY_PREFIX)return path.resolve(env.PARITY_PREFIX);
 return path.join(env.XDG_CACHE_HOME?path.resolve(env.XDG_CACHE_HOME):path.join(os.homedir(),'.cache'),'solidity-lean-parity');
}
const itemDir=(prefix,item)=>path.join(prefix,'items',item.id);
const stampPath=(prefix,item)=>path.join(itemDir(prefix,item),'stamp.json');
function readStamp(prefix,item){try{return JSON.parse(fs.readFileSync(stampPath(prefix,item),'utf8'));}catch{return null;}}
// The identity a stamp must repeat for the item to count as installed from this manifest.
function pinOf(item){
 return {id:item.id,version:item.version??null,commit:item.commit??null,sha256:item.sha256??null,
  packages:item.packages?item.packages.map(p=>p.package+'='+p.version+'@'+p.sha256):null};
}
const samePin=(stamp,item)=>!!stamp&&JSON.stringify(stamp.pin)===JSON.stringify(pinOf(item));

function sha256File(file){
 const hash=crypto.createHash('sha256'),fd=fs.openSync(file,'r'),buffer=Buffer.allocUnsafe(1<<20);
 try{let n;while((n=fs.readSync(fd,buffer,0,buffer.length,null))>0)hash.update(buffer.subarray(0,n));}finally{fs.closeSync(fd);}
 return hash.digest('hex');
}
function which(name,env=process.env){
 for(const dir of (env.PATH||'').split(path.delimiter)){if(!dir)continue;const file=path.join(dir,name);try{fs.accessSync(file,fs.constants.X_OK);if(fs.statSync(file).isFile())return file;}catch{}}
 return null;
}
const isExecutable=file=>{try{fs.accessSync(file,fs.constants.X_OK);return fs.statSync(file).isFile();}catch{return false;}};
// Child processes of the census must not create first-run state (for example ~/.dotnet).
function quietEnv(extra={}){
 return {...process.env,DOTNET_CLI_TELEMETRY_OPTOUT:'1',DOTNET_NOLOGO:'1',DOTNET_SKIP_FIRST_TIME_EXPERIENCE:'1',DOTNET_GENERATE_ASPNET_CERTIFICATE:'false',DOTNET_ADD_GLOBAL_TOOLS_TO_PATH:'0',...extra};
}
function run(file,args,options={}){
 const result=spawnSync(file,args,{encoding:'utf8',timeout:options.timeout??30000,env:options.env??quietEnv(),cwd:options.cwd,maxBuffer:1<<24});
 return {status:result.status,signal:result.signal,stdout:(result.stdout||'').trim(),stderr:(result.stderr||'').trim(),error:result.error?.message};
}
// Where the installer places each runnable; the census checks these paths.
function paths(prefix,manifest){
 const by=Object.fromEntries(manifest.items.map(i=>[i.id,i])),dir=id=>itemDir(prefix,by[id]);
 return {
  bin:path.join(prefix,'bin'),env:path.join(prefix,'env.sh'),downloads:path.join(prefix,'downloads'),
  code:path.join(dir('vscode'),by.vscode.executable),
  dafnyExtension:path.join(dir('dafny-extension'),'ide-vscode'),
  dafnySource:path.join(dir('dafny-source'),'dafny'),
  dafny:path.join(dir('dafny'),by.dafny.executable),
  dotnetRoot:path.join(dir('dotnet'),'root'),
  dotnet:path.join(dir('dotnet'),'root',by.dotnet.executable),
  leanArchive:path.join(dir('lean'),by.lean.executable),
  leanLink:path.join(prefix,'bin','lean'),
  lakeLink:path.join(prefix,'bin','lake'),
  solkeyRoot:path.join(dir('solc'),'solkey'),
  soljson:path.join(dir('solc'),by.solc.file),
  gradle:path.join(dir('solc'),by.solc.gradleTarget),
  xvfbRoot:path.join(dir('xvfb'),'root'),
  xvfbBin:path.join(dir('xvfb'),'bin'),
 };
}
function elanToolchainBin(name,env=process.env){
 const home=env.ELAN_HOME?path.resolve(env.ELAN_HOME):path.join(os.homedir(),'.elan');
 return path.join(home,'toolchains',name,'bin');
}
module.exports={repo,manifestPath,loadManifest,prefixOf,itemDir,stampPath,readStamp,pinOf,samePin,sha256File,which,isExecutable,quietEnv,run,paths,elanToolchainBin};
