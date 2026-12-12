'use strict';
const fs=require('node:fs');
const {resolve,relative,dirname,isAbsolute,join,posix}=require('node:path');
const {createHash}=require('node:crypto');
const {imports}=require('./solidity-text.cjs');
const hash=text=>createHash('sha256').update(text).digest('hex');
const identity=path=>fs.existsSync(path)?fs.realpathSync(path):resolve(path);
const slash=p=>p.replaceAll('\\','/');
const inside=(root,path)=>{const r=relative(root,path);return r===''||!r.startsWith('..')&&!isAbsolute(r);};

// Project files, nearest first, like Dafny's dfyconfig.toml discovery. A
// directory holding either one owns every source below it up to the next one.
const markers=['foundry.toml','remappings.txt'];
const fail=(file,line,message)=>{throw new Error(`Invalid project file ${file}${line?':'+line:''}: ${message}`);};
/** Minimal TOML reader for project files: tables, dotted keys, strings, numbers,
 * booleans, arrays (multi-line) and inline tables. Unknown values are kept raw. */
function toml(text,file='foundry.toml'){
  const result=Object.create(null);let table=result,i=0,line=1;
  const at=()=>text[i],eof=()=>i>=text.length;
  const space=()=>{while(!eof()){const c=at();if(c===' '||c==='\t'||c==='\r')i++;else if(c==='#'){while(!eof()&&at()!=='\n')i++;}else break;}};
  const blank=()=>{for(;;){space();if(at()==='\n'){i++;line++;}else break;}};
  const str=()=>{
    const quote=at(),triple=text.startsWith(quote.repeat(3),i);i+=triple?3:1;let out='';
    for(;;){
      if(eof())fail(file,line,'unterminated string');
      if(triple&&text.startsWith(quote.repeat(3),i)){i+=3;return out;}
      const c=text[i++];
      if(!triple&&c===quote)return out;
      if(c==='\n'){if(!triple)fail(file,line,'newline in string');line++;}
      if(c==='\\'&&quote==='"'&&triple&&/^[ \t]*\r?\n/.test(text.slice(i))){while(/\s/.test(text[i]??'')){if(text[i]==='\n')line++;i++;}continue;}
      if(c==='\\'&&quote==='"'){const e=text[i++],map={n:'\n',t:'\t',r:'\r','"':'"','\\':'\\',b:'\b',f:'\f'};
        if(e==='u'||e==='U'){const n=e==='u'?4:8,hex=text.slice(i,i+n);if(!/^[0-9a-fA-F]+$/.test(hex)||hex.length!==n)fail(file,line,'bad escape');out+=String.fromCodePoint(parseInt(hex,16));i+=n;}
        else if(e in map)out+=map[e];else fail(file,line,'bad escape');}
      else out+=c;
    }
  };
  const key=()=>{
    const parts=[];
    for(;;){space();if(at()==='"'||at()==="'")parts.push(str());else{const m=/^[A-Za-z0-9_-]+/.exec(text.slice(i));if(!m)fail(file,line,'expected key');parts.push(m[0]);i+=m[0].length;}
      space();if(at()==='.'){i++;continue;}return parts;}
  };
  const value=()=>{
    space();const c=at();
    if(c==='"'||c==="'")return str();
    if(c==='['){i++;const out=[];for(;;){blank();if(at()===']'){i++;return out;}out.push(value());blank();if(at()===','){i++;continue;}if(at()===']'){i++;return out;}fail(file,line,'expected , or ]');}}
    if(c==='{'){i++;const out=Object.create(null);space();if(at()==='}'){i++;return out;}for(;;){const k=key();if(at()!=='=')fail(file,line,'expected =');i++;assign(out,k,value());space();if(at()===','){i++;continue;}if(at()==='}'){i++;return out;}fail(file,line,'expected , or }');}}
    const m=/^\d{4}-\d{2}-\d{2}[ T]\d{2}:\d{2}(:\d{2}(\.\d+)?)?(Z|[+-]\d{2}:\d{2})?/.exec(text.slice(i))||/^[^\s,\]}#]+/.exec(text.slice(i));if(!m)fail(file,line,'expected value');i+=m[0].length;const raw=m[0];
    if(raw==='true')return true;if(raw==='false')return false;
    if(/^[+-]?(\d[\d_]*)(\.\d[\d_]*)?([eE][+-]?\d+)?$/.test(raw))return Number(raw.replaceAll('_',''));
    return raw;
  };
  const descend=(base,parts,array=false)=>{
    let node=base;parts.forEach((part,index)=>{
      const last=index===parts.length-1;
      if(last&&array){if(node[part]===undefined)node[part]=[];if(!Array.isArray(node[part]))fail(file,line,'table redefined as array');const item=Object.create(null);node[part].push(item);node=item;return;}
      if(node[part]===undefined)node[part]=Object.create(null);let next=node[part];if(Array.isArray(next))next=next[next.length-1];
      if(!next||typeof next!=='object')fail(file,line,'key redefined as table');node=next;});
    return node;
  };
  function assign(base,parts,v){const node=descend(base,parts.slice(0,-1)),k=parts[parts.length-1];if(k in node)fail(file,line,'duplicate key '+parts.join('.'));node[k]=v;}
  for(;;){
    blank();if(eof())return result;
    if(at()==='['){const array=text[i+1]==='[';i+=array?2:1;const parts=key();if(at()!==']'||array&&text[i+1]!==']')fail(file,line,'expected ]');i+=array?2:1;table=descend(result,parts,array);}
    else{const parts=key();if(at()!=='=')fail(file,line,'expected =');i++;assign(table,parts,value());}
    space();if(!eof()&&at()!=='\n')fail(file,line,'expected end of line');
  }
}
const strings=(file,name,v)=>{if(v===undefined)return [];if(typeof v==='string')return [v];if(!Array.isArray(v)||v.some(x=>typeof x!=='string'))fail(file,0,name+' must be a string array');return v;};
const remappingLines=(text,file)=>text.split(/\r?\n/).map(l=>l.trim()).filter(l=>l&&!l.startsWith('#')).map(l=>{if(l.indexOf('=')<1)fail(file,0,'invalid remapping '+l);return l;});
/** Find the project owning source: the nearest directory with a project file,
 * searched upward and never above the configured projectRoot that contains it.
 * Returns null when none exists or configuration.projectDiscovery is false. */
function discover(source,configuration={}){
  if(configuration.projectDiscovery===false)return null;
  const limit=configuration.projectRoot&&inside(resolve(configuration.projectRoot),resolve(source))?resolve(configuration.projectRoot):null;
  const absent=[];let directory=dirname(resolve(source));
  for(;;){
    const found=markers.map(name=>join(directory,name)).filter(path=>{let ok=false;try{ok=fs.statSync(path).isFile();}catch{}if(!ok)absent.push(path);return ok;});
    if(found.length)return load(directory,found,absent,configuration);
    const parent=dirname(directory);if(directory===limit||parent===directory)return null;directory=parent;
  }
}
function load(root,found,absent,configuration){
  const files=found.map(path=>{const bytes=fs.readFileSync(path);return {path,text:new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(bytes),hash:hash(bytes)};});
  const toml_=files.find(f=>f.path.endsWith('foundry.toml')),txt=files.find(f=>f.path.endsWith('remappings.txt'));
  const parsed=toml_?toml(toml_.text,toml_.path):Object.create(null),profiles=parsed.profile||Object.create(null);
  const profile=configuration.projectProfile||'default';
  const merged={...(profiles.default||{}),...(profile!=='default'&&profiles[profile]||{})};
  const checker={...(profiles.default?.model_checker||{}),...(profile!=='default'&&profiles[profile]?.model_checker||{})};
  const file=toml_?.path;
  const libs=toml_?strings(file,'libs',merged.libs??['lib']):[];
  const includePaths=[...strings(file,'include_paths',merged.include_paths),...libs].map(p=>resolve(root,p));
  const detected=[];
  if(toml_&&merged.auto_detect_remappings!==false)for(const lib of libs){
    const base=resolve(root,lib);let entries=[];try{entries=fs.readdirSync(base,{withFileTypes:true});}catch{}
    for(const entry of entries.filter(e=>e.isDirectory()).sort((a,b)=>a.name<b.name?-1:1)){
      const sub=['src','contracts'].find(d=>{try{return fs.statSync(join(base,entry.name,d)).isDirectory();}catch{return false;}});
      detected.push(`${entry.name}/=${slash(relative(root,join(base,entry.name,sub||'')))}/`);
    }
  }
  // Later entries win ties: detected < remappings.txt < foundry.toml.
  const remappings=[...detected,...(txt?remappingLines(txt.text,txt.path):[]),...(toml_?strings(file,'remappings',merged.remappings):[])];
  const options={};
  // Options inform the solver/compiler; an invalid one is dropped with a
  // warning instead of blocking resolution of the whole project.
  const warnings=[],put=(name,v,ok)=>{if(v!==undefined){if(ok(v))options[name]=v;else warnings.push(`${file}: ignored invalid ${name}`);}};
  const nonNegative=v=>Number.isSafeInteger(v)&&v>=0;
  put('solverTimeoutMs',checker.timeout,nonNegative);
  put('solvers',checker.solvers,v=>Array.isArray(v)&&v.every(x=>typeof x==='string'));
  put('engine',checker.engine,v=>typeof v==='string');
  put('targets',checker.targets,v=>Array.isArray(v)&&v.every(x=>typeof x==='string'));
  put('solcVersion',merged.solc_version??merged.solc,v=>typeof v==='string');
  put('evmVersion',merged.evm_version,v=>typeof v==='string');
  put('viaIR',merged.via_ir,v=>typeof v==='boolean');
  put('optimizer',merged.optimizer,v=>typeof v==='boolean');
  put('optimizerRuns',merged.optimizer_runs,nonNegative);
  return {root,profile,files:files.map(({path,hash})=>({path,hash})),absent,includePaths,remappings,options,warnings,
    sources:toml_?strings(file,'src',merged.src??'src').map(p=>resolve(root,p)):[]};
}
/** True when source belongs to the discovered project (it lies under its root). */
function owns(project,source){const configuration=project?.configuration;return !!configuration&&inside(configuration.root,resolve(source));}

/** Resolve a finite original compilation unit, preserving every source identity.
 * Open editor buffers override disk; no source is concatenated or rewritten.
 * A discovered project file contributes its root, includes and remappings;
 * explicit settings keep priority and the configured root stays an include root. */
function snapshot(source,text,configuration={},documents=[]){
  const configured=resolve(configuration.projectRoot||dirname(source)),found=discover(source,configuration);
  const root=found?found.root:configured;
  const includePaths=[...(found?found.includePaths:[]),...(found&&found.root!==configured?[configured]:[]),...(configuration.includePaths||[]).map(p=>resolve(configured,p))];
  const roots=[root,...includePaths];
  const remappings=[...(found?found.remappings:[]),...(configuration.remappings||[])].map((r,index)=>{
    const at=r.indexOf('=');if(at<1)throw new Error('Invalid Solidity remapping: '+r);
    const head=r.slice(0,at),colon=head.indexOf(':');
    return {context:colon<0?'':head.slice(0,colon),prefix:colon<0?head:head.slice(colon+1),target:slash(r.slice(at+1)),original:r,index};
  });
  const open=new Map();for(const doc of documents){const key=identity(doc.path),old=open.get(key);if(old&&old.text!==doc.text)throw new Error('Conflicting open buffers for aliased Solidity source: '+doc.path);open.set(key,doc);}
  open.set(identity(source),{...open.get(identity(source)),path:resolve(source),text});
  const mainSource=slash(relative(root,resolve(source))),files=Object.create(null),sources=Object.create(null);let size=0;
  const visit=(name,path)=>{
    if(sources[name])return;
    const actual=fs.existsSync(path)?fs.realpathSync(path):resolve(path);
    if(!roots.some(r=>inside(fs.existsSync(r)?fs.realpathSync(r):r,actual)))throw new Error('Import is outside configured project/include roots: '+name);
    const doc=open.get(actual);const bytes=doc?Buffer.from(doc.text):fs.readFileSync(path);
    const content=new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(bytes);
    size+=bytes.length;if(size>16*1024*1024||Object.keys(sources).length>=256)throw new Error('Compilation unit exceeds 256 files or 16 MiB');
    sources[name]={content};files[name]={path:doc?.path??resolve(path),canonicalPath:actual,text:content,version:doc?.version,hash:hash(content)};
    for(const spelling of imports(content)){
      let key=spelling;
      if(spelling.startsWith('.'))key=posix.normalize(posix.join(posix.dirname(name),spelling));
      const rule=remappings.filter(r=>key.startsWith(r.prefix)&&name.startsWith(r.context)).sort((a,b)=>b.context.length-a.context.length||b.prefix.length-a.prefix.length||b.index-a.index)[0];if(rule)key=rule.target+key.slice(rule.prefix.length);
      const candidates=[resolve(root,key),...includePaths.map(p=>resolve(p,key))];
      const target=candidates.find(p=>open.has(identity(p))||fs.existsSync(p));if(!target)throw new Error('Cannot resolve Solidity import '+spelling+' from '+name);
      visit(slash(key),target);
    }
  };
  visit(mainSource,resolve(source));
  const digest=hash(JSON.stringify(Object.entries(files).map(([name,f])=>[name,f.path,f.hash]).sort()));
  const result={mainSource,sources,files,digest,remappings:remappings.map(r=>r.original)};
  if(found){const {root:projectRoot,profile,files:projectFiles,absent,includePaths:includes,remappings:mapped,options,warnings,sources:sourceDirs}=found;
    result.configuration={root:projectRoot,profile,files:projectFiles,absent,includePaths:includes,remappings:mapped,options,warnings,sources:sourceDirs};
    result.digest=hash(JSON.stringify([digest,projectFiles.map(f=>[f.path,f.hash])]));}
  return result;
}
/** Project files (or their absence) that the snapshot depended on are unchanged. */
function configurationCurrent(project){
  const c=project?.configuration;if(!c)return true;
  try{return c.files.every(f=>hash(fs.readFileSync(f.path))===f.hash)&&c.absent.every(path=>{try{return !fs.statSync(path).isFile();}catch{return true;}});}catch{return false;}
}
/** True when path is a source or project file this snapshot depends on. */
function depends(project,path){
  const id=identity(path);
  return Object.values(project?.files||{}).some(f=>identity(f.path)===id)||!!project?.configuration&&[...project.configuration.files.map(f=>f.path),...project.configuration.absent].some(p=>resolve(p)===resolve(path));
}
function current(project,documents=[],checkVersions=false){
  const open=new Map();for(const doc of documents){const key=identity(doc.path);if(open.has(key)&&open.get(key)!==doc.text)return false;open.set(key,doc.text);}
  const versions=new Map(documents.map(d=>[identity(d.path),d.version]));
  if(!configurationCurrent(project))return false;
  return Object.values(project.files).every(file=>{try{return (!checkVersions||versions.get(identity(file.path))===file.version)&&hash(open.get(identity(file.path))??fs.readFileSync(file.path))===file.hash;}catch{return false;}});
}
module.exports={snapshot,current,hash,identity,discover,owns,depends,configurationCurrent,toml,markers};
