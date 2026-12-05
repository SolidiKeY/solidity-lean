#!/usr/bin/env node
'use strict';
// Read-only census of the paired native editor-parity prerequisites pinned in
// manifest.json. It reads files, PATH and package metadata and runs version
// queries; it never downloads, installs or writes. `--probe-display` also starts
// Xvfb on a free display for two seconds and stops it (off by default).
// Exit 0: every required item is version-matched (pinned) or present (unpinned).
// Exit 1: some required item is missing or does not match its pin. Exit 2: usage.
const fs=require('node:fs'),path=require('node:path'),{spawn}=require('node:child_process');
const L=require('./lib.cjs');

const MATCHED='version-matched',PRESENT='present',MISSING='missing';
function entry(item,status,fields={}){return {id:item.id,required:item.required!==false,status,expected:item.version??item.commit??null,...fields};}

function gitHead(dir){
 if(!fs.existsSync(path.join(dir,'.git')))return null;
 const r=L.run('git',['-C',dir,'rev-parse','HEAD']);return r.status===0?r.stdout:null;
}
function dpkgVersion(name){const r=L.run('dpkg-query',['-W','-f=${Status}\t${Version}',name]);if(r.status!==0)return null;const [state,version]=r.stdout.split('\t');return state.endsWith(' installed')?version:null;}

const checks={
 'node-major'(item){const [major,minor,patch]=process.version.slice(1).split('.').map(Number),[a,b,c]=(item.minimum||item.version+'.0.0').split('.').map(Number);
  const atLeast=minor>b||minor===b&&patch>=c;return entry(item,String(major)===item.version&&atLeast?MATCHED:PRESENT,{found:process.version,location:process.execPath,detail:atLeast?undefined:'older than '+item.minimum});},
 libraries(item){
  const r=L.run('ldconfig',['-p']);if(r.status!==0)return entry(item,MISSING,{detail:'ldconfig -p failed: '+(r.error||r.stderr)});
  const names=new Set(r.stdout.split('\n').map(l=>l.trim().split(' ')[0]).filter(Boolean));
  const has=lib=>names.has(lib)||[...names].some(n=>n.startsWith(lib+'.')),absent=item.libraries.filter(l=>!has(l));
  return entry(item,absent.length?MISSING:PRESENT,{found:Object.fromEntries(item.libraries.map(l=>[l,has(l)])),detail:absent.length?'not in the linker cache: '+absent.join(', '):undefined});
 },
 commands(item){const found=Object.fromEntries(item.commands.map(c=>[c,L.which(c)])),absent=item.commands.filter(c=>!found[c]);
  return entry(item,absent.length?MISSING:PRESENT,{found,detail:absent.length?'not on PATH: '+absent.join(', '):undefined});},
 'resource-admission'(item,context){
  const resource=require('../resource-state.cjs');let state;
  try{state=resource.resourceState();}catch(error){return entry(item,MISSING,{detail:'cannot read /proc/meminfo: '+error.message});}
  const reserve=context.memoryReserveMiB??item.check.defaultReserveMiB,ok=resource.resourcesAllowed(state,{memoryReserveMiB:reserve});
  const problems=[];if(state.swapTotalBytes!==0)problems.push(`SwapTotal ${state.swapTotalBytes/1048576} MiB (must be 0)`);if(state.availableBytes<reserve*1048576)problems.push(`MemAvailable ${Math.floor(state.availableBytes/1048576)} MiB < reserve ${reserve} MiB`);
  return entry(item,ok?PRESENT:MISSING,{found:{availableMiB:Math.floor(state.availableBytes/1048576),swapMiB:state.swapTotalBytes/1048576,reserveMiB:reserve},detail:problems.join('; ')||undefined});
 },
 vscode(item,{p}){
  if(!L.isExecutable(p.code))return entry(item,MISSING,{location:p.code});
  const app=path.join(path.dirname(p.code),'resources/app');let version=null,commit=null;
  try{version=JSON.parse(fs.readFileSync(path.join(app,'package.json'),'utf8')).version;}catch{}
  try{commit=JSON.parse(fs.readFileSync(path.join(app,'product.json'),'utf8')).commit;}catch{}
  return entry(item,version===item.version&&commit===item.commit?MATCHED:PRESENT,{found:{version,commit},location:p.code});
 },
 'dafny-extension'(item,{p}){
  const dir=p.dafnyExtension,head=gitHead(dir);if(!head)return entry(item,MISSING,{location:dir});
  let pkg=null;try{pkg=JSON.parse(fs.readFileSync(path.join(dir,'package.json'),'utf8'));}catch{}
  const main=pkg?.main?path.resolve(dir,pkg.main):null,compiled=!!main&&(fs.existsSync(main)||fs.existsSync(main+'.js'));
  const ok=head===item.commit&&pkg?.version===item.version&&compiled;
  return entry(item,ok?MATCHED:PRESENT,{found:{commit:head,version:pkg?.version??null,compiled},location:dir,detail:compiled?undefined:'compiled entry point '+(pkg?.main??'(none)')+' is absent: run npm ci and npm run compile'});
 },
 'git-commit'(item,{p}){const dir=p.dafnySource,head=gitHead(dir);if(!head)return entry(item,MISSING,{location:dir});return entry(item,head===item.commit?MATCHED:PRESENT,{found:head,location:dir});},
 dafny(item,{p}){
  if(!L.isExecutable(p.dafny))return entry(item,MISSING,{location:p.dafny});
  const r=L.run(p.dafny,['--version']),z3=path.join(path.dirname(p.dafny),'z3/bin'),solvers=fs.existsSync(z3)?fs.readdirSync(z3).filter(f=>L.isExecutable(path.join(z3,f))):[];
  const ok=r.status===0&&r.stdout===(item.versionString??item.version)&&solvers.length>0;
  return entry(item,ok?MATCHED:PRESENT,{found:{version:r.stdout||null,z3:solvers},location:p.dafny,detail:r.status===0?undefined:(r.error||r.stderr).slice(0,500)});
 },
 dotnet(item,{p}){
  if(!L.isExecutable(p.dotnet))return entry(item,MISSING,{location:p.dotnet});
  const sdks=L.run(p.dotnet,['--list-sdks']),runtimes=L.run(p.dotnet,['--list-runtimes']);
  const sdk=sdks.stdout.split('\n').some(l=>l.startsWith(item.version+' ')),runtime=runtimes.stdout.split('\n').some(l=>l.startsWith('Microsoft.NETCore.App '+item.runtimeVersion+' '));
  return entry(item,sdk&&runtime?MATCHED:PRESENT,{found:{sdks:sdks.stdout||null,runtimes:runtimes.stdout||null},location:p.dotnet,detail:sdks.status===0?undefined:(sdks.error||sdks.stderr).slice(0,500)});
 },
 lean(item,{p}){
  if(!L.isExecutable(p.leanLink))return entry(item,MISSING,{location:p.leanLink,detail:'no lean in the prefix bin directory'});
  const r=L.run(p.leanLink,['--version']),lake=L.isExecutable(p.lakeLink)?L.run(p.lakeLink,['--version']):null;
  const ok=r.status===0&&r.stdout.includes('version '+item.version+',')&&r.stdout.includes('commit '+item.commit)&&lake?.status===0;
  return entry(item,ok?MATCHED:PRESENT,{found:{lean:r.stdout||null,lake:lake?.stdout??null},location:fs.realpathSync(p.leanLink)});
 },
 solc(item,{p}){
  if(!fs.existsSync(p.soljson))return entry(item,MISSING,{location:p.soljson});
  const hash=L.sha256File(p.soljson);let gradle=null;try{gradle=fs.readFileSync(p.gradle,'utf8').match(/ext\.soljsonSha256\s*=\s*"([0-9a-f]{64})"/)?.[1]??null;}catch{}
  return entry(item,hash===item.sha256&&gradle===item.sha256?MATCHED:PRESENT,{found:{sha256:hash,gradleSha256:gradle},location:p.solkeyRoot});
 },
 xvfb(item,{p}){
  const stamp=L.readStamp(p.prefix,item),local=L.samePin(stamp,item)&&stamp.source==='prefix';
  if(local){
   const local=c=>L.isExecutable(path.join(p.xvfbBin,c))&&L.isExecutable(path.join(p.xvfbRoot,'usr/bin',c));
   const commands=Object.fromEntries(item.systemCommands.map(c=>[c,local(c)?path.join(p.xvfbBin,c):null])),absent=item.systemCommands.filter(c=>!commands[c]);
   // The pinned Xvfb runs its keymap compiler from the compiled-in /usr/bin, not from the prefix.
   if(!L.isExecutable('/usr/bin/xkbcomp'))absent.push('/usr/bin/xkbcomp (compiled-in path of the pinned Xvfb)');
   return entry(item,absent.length?PRESENT:MATCHED,{found:{source:'prefix',version:stamp.version,commands},location:p.xvfbBin,detail:absent.length?'absent or unwrapped under the prefix: '+absent.join(', '):undefined});
  }
  const commands=Object.fromEntries(item.systemCommands.map(c=>[c,L.which(c)])),absent=item.systemCommands.filter(c=>!commands[c]);
  if(!commands.Xvfb)return entry(item,MISSING,{found:{source:'system',commands},detail:'absent: '+absent.join(', ')});
  const versions=Object.fromEntries(item.packages.map(pkg=>[pkg.package,dpkgVersion(pkg.package)])),mismatched=item.packages.filter(pkg=>versions[pkg.package]!==pkg.version).map(pkg=>pkg.package);
  return entry(item,!absent.length&&!mismatched.length?MATCHED:PRESENT,{found:{source:'system',commands,packages:versions},detail:[absent.length&&'absent: '+absent.join(', '),mismatched.length&&'unpinned versions: '+mismatched.join(', ')].filter(Boolean).join('; ')||undefined});
 },
 'backend-build'(item){const file=path.join(L.repo,item.check.olean);return entry(item,fs.existsSync(file)?PRESENT:MISSING,{location:item.check.olean,detail:fs.existsSync(file)?undefined:'run LEAN_NUM_THREADS=1 lake build Solidity.Frontend.Testing under the writer lock'});},
};

// Starts the census-selected Xvfb on a free display, keeps it two seconds and stops it.
async function probeDisplay(result,p){
 const xvfb=result.found?.commands?.Xvfb;if(!xvfb)return {ok:false,detail:'no Xvfb'};
 let display=99;while(fs.existsSync(`/tmp/.X${display}-lock`)&&display<199)display++;
 const child=spawn(xvfb,[':'+display,'-screen','0','1280x1024x24','-nolisten','tcp'],{stdio:['ignore','ignore','pipe']});let stderr='';child.stderr.on('data',d=>{stderr+=d;});
 const exited=new Promise(r=>child.once('exit',(code,signal)=>r({code,signal})));
 const outcome=await Promise.race([exited,new Promise(r=>setTimeout(()=>r(null),2000))]);
 if(outcome)return {ok:false,display,detail:`Xvfb exited ${JSON.stringify(outcome)}: ${stderr.trim().slice(-400)}`};
 const socket=fs.existsSync(`/tmp/.X11-unix/X${display}`);child.kill('SIGTERM');await exited;
 return {ok:socket,display,detail:socket?'listening socket created and server stopped':'no listening socket'};
}

async function census({prefix,manifest=L.loadManifest(),memoryReserveMiB,probe=false}={}){
 const p={...L.paths(prefix,manifest),prefix},items=[];
 for(const item of manifest.items){
  let result;try{result=checks[item.check.type](item,{p,memoryReserveMiB});}catch(error){result=entry(item,MISSING,{detail:'census error: '+error.message});}
  if(item.id==='xvfb'&&!probe)result.note='display not started (use --probe-display)';
  if(probe&&item.id==='xvfb'&&result.status!==MISSING){result.probe=await probeDisplay(result,p);if(!result.probe.ok)result.status=PRESENT;}
  result.ok=result.status===MATCHED||(result.status===PRESENT&&!item.version&&!item.commit&&item.check.type!=='xvfb');
  items.push(result);
 }
 const failing=items.filter(i=>i.required&&!i.ok).map(i=>i.id),backend=items.find(i=>i.id==='backend-build');
 return {schemaVersion:1,prefix,manifestSha256:L.sha256File(L.manifestPath),host:{platform:process.platform,arch:process.arch,node:process.version},items,failing,ok:failing.length===0,
  backendBuilt:backend?.ok??null,launch:failing.length||!backend?.ok?null:`. ${p.env} && xvfb-run -a node vscode/parity/run.cjs --code "$PARITY_CODE" --dafny "$PARITY_DAFNY" --dafny-extension "$PARITY_DAFNY_EXTENSION" --dotnet "$PARITY_DOTNET" --output NEW_OUTPUT`};
}

function format(report){
 const lines=[`prefix: ${report.prefix}`,''];
 for(const i of report.items){
  const found=typeof i.found==='object'&&i.found!==null?JSON.stringify(i.found):(i.found??'');
  lines.push(`${i.ok?'ok  ':i.required?'FAIL':'info'} ${i.id.padEnd(18)} ${i.status.padEnd(15)} expected ${i.expected??'(unpinned)'}`);
  if(found)lines.push(`       found ${found.length>300?found.slice(0,300)+'…':found}`);
  if(i.location)lines.push(`       at ${i.location}`);
  if(i.detail)lines.push(`       ${i.detail}`);
  if(i.probe)lines.push(`       display probe :${i.probe.display}: ${i.probe.ok?'ok':'FAIL'} ${i.probe.detail}`);
 }
 lines.push('',report.ok?'census: all required external prerequisites present and version-matched'+(report.backendBuilt?'':' (the local backend is not built yet, so no launch line)'):'census: missing or unmatched: '+report.failing.join(', '));
 if(report.launch)lines.push('launch: '+report.launch);
 return lines.join('\n');
}

function parse(args){
 const options={};
 for(let i=0;i<args.length;i++){
  const a=args[i];
  if(a==='--json')options.json=true;else if(a==='--probe-display')options.probe=true;else if(a==='--help'||a==='-h')options.help=true;
  else if(a==='--prefix'&&args[i+1])options.prefix=args[++i];
  else if(a==='--memory-reserve-mib'&&/^[1-9][0-9]*$/.test(args[i+1]||''))options.memoryReserveMiB=Number(args[++i]);
  else throw Error('Invalid option '+a);
 }
 return options;
}
if(require.main===module){
 let options;try{options=parse(process.argv.slice(2));}catch(error){process.stderr.write(error.message+'\n');process.exit(2);}
 if(options.help){process.stdout.write('Usage: node vscode/parity/provision/census.cjs [--prefix DIR] [--memory-reserve-mib N] [--probe-display] [--json]\n');process.exit(0);}
 census({prefix:L.prefixOf(options.prefix),memoryReserveMiB:options.memoryReserveMiB,probe:options.probe}).then(report=>{
  process.stdout.write((options.json?JSON.stringify(report,null,1):format(report))+'\n');process.exitCode=report.ok?0:1;
 },error=>{process.stderr.write(error.stack+'\n');process.exitCode=2;});
}
module.exports={census,format,MATCHED,PRESENT,MISSING};
