// Settings schema and production readers; not native settings-editor evidence.
'use strict';
const test=require('node:test'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),manifest=require('../../../package.json');
const properties=manifest.contributes.configuration.properties;
const dir=path.join(__dirname,'../../../src');
const files=d=>fs.readdirSync(d,{withFileTypes:true}).flatMap(f=>f.isDirectory()?files(path.join(d,f.name)):f.name.endsWith('.cjs')?[path.join(d,f.name)]:[]);
const text=files(dir).map(f=>fs.readFileSync(f,'utf8')).join('\n');

test('every contributed setting is read by production code under its own name',()=>{
  for(const key of Object.keys(properties)){
    assert.match(key,/^solidityLean\.[a-zA-Z]+$/);
    const name=key.slice('solidityLean.'.length);
    assert.ok(text.includes("get('"+name+"'")||text.includes('get("'+name+'"'),'setting has no production reader: '+key);
  }
});

test('setting schemas are well formed: defaults validate and executable paths need trust',()=>{
  for(const [key,s] of Object.entries(properties)){
    assert.ok(s.description,'undocumented setting '+key);
    assert.ok(['resource','window','machine','machine-overridable','application','language-overridable'].includes(s.scope),key);
    const types=[].concat(s.type);
    const typeOf=v=>v===null?'null':Array.isArray(v)?'array':Number.isInteger(v)?'integer':typeof v;
    assert.ok(types.includes(typeOf(s.default))||types.includes('number')&&typeof s.default==='number','default type '+key);
    if(s.enum)assert.ok(s.enum.includes(s.default),'enum default '+key);
    if(s.minimum!==undefined)assert.ok(s.default>=s.minimum,key);
    if(s.maximum!==undefined)assert.ok(s.default<=s.maximum,key);
  }
  for(const key of ['backendPath','nodePath','compilerOutputDir'])assert.equal(properties['solidityLean.'+key].restricted,true,key);
});

test('Dafny settings map to the documented analogues and absent ones stay absent until read',()=>{
  const analogues={automaticVerification:'automaticVerification',verificationTimeLimit:'timeoutMs',verificationVirtualCores:'workers',displayGutterStatus:'displayGutterStatus',displayVerificationAsTests:'displayVerificationAsTests',cliPath:'backendPath',dotnetExecutablePath:'nodePath',compilerOutputDir:'compilerOutputDir',colorVerificationTrace:'verificationTraceColor'};
  for(const name of Object.values(analogues))assert.ok(properties['solidityLean.'+name],name);
  assert.deepEqual(properties['solidityLean.automaticVerification'].enum,['never','onchange','onsave']);
  for(const name of ['verificationCachingPolicy','markGhostStatements','dafnyPlugins','dafnyServerArguments','dafnyRunArguments','version','terminalCommandPrefix'])
    assert.ok(!properties['solidityLean.'+name]||text.includes("get('"+name+"'"),'contributed without reader: '+name);
});
