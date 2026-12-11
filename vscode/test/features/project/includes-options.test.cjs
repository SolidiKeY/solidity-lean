'use strict';
// behavior:project-includes-and-solver-options: a project file contributes
// include roots, remappings (with explicit settings winning) and solver
// options; profiles override the default profile.
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {tree,projects}=require('./fixture.cjs');

const foundry=`# project
[profile.default]
src = "src"
libs = ["lib", 'vendor'] # inline comment
include_paths = ["shared"]
remappings = [
  "@oz/=lib/openzeppelin/contracts/",   # trailing comma below
  "win/=vendor/a/",
]
solc_version = "0.8.34"
evm_version = "cancun"
optimizer = true
optimizer_runs = 1_000
via_ir = false
fs_permissions = [{ access = "read", path = "./" }]
rpc_endpoints = { mainnet = "\${RPC}" }

[profile.default.model_checker]
engine = "chc"
timeout = 20000
solvers = ["z3", "eld"]
targets = ["assert"]

[profile.ci]
optimizer_runs = 200
[profile.ci.model_checker]
timeout = 5000

[[profile.default.extra]]
name = 'x'
`;

test('project includes, remappings and auto-detected libraries resolve imports',()=>{
  const t=tree({'foundry.toml':foundry,'remappings.txt':'win/=vendor/b/\n# comment\n',
    'src/Main.sol':'import "@oz/Token.sol"; import "forge-std/Test.sol"; import "Shared.sol"; import "win/W.sol"; contract Main {}',
    'lib/openzeppelin/contracts/Token.sol':'contract Token {}','lib/forge-std/src/Test.sol':'contract Test {}','shared/Shared.sol':'contract Shared {}',
    'vendor/a/W.sol':'contract WA {}','vendor/b/W.sol':'contract WB {}'});
  try{
    const main=t.path('src/Main.sol'),text=require('node:fs').readFileSync(main,'utf8'),found=projects.discover(main,{projectRoot:t.root});
    assert.deepEqual(found.includePaths,[t.path('shared'),t.path('lib'),t.path('vendor')]);
    assert.deepEqual(found.remappings,['forge-std/=lib/forge-std/src/','openzeppelin/=lib/openzeppelin/contracts/','a/=vendor/a/','b/=vendor/b/','win/=vendor/b/','@oz/=lib/openzeppelin/contracts/','win/=vendor/a/']);
    const project=projects.snapshot(main,text,{projectRoot:t.root});
    assert.deepEqual(Object.keys(project.sources).sort(),['Shared.sol','lib/forge-std/src/Test.sol','lib/openzeppelin/contracts/Token.sol','src/Main.sol','vendor/a/W.sol']);
    assert.equal(project.files['Shared.sol'].path,t.path('shared/Shared.sol'));
    // foundry.toml beats remappings.txt; explicit settings beat both.
    const explicit=projects.snapshot(main,text,{projectRoot:t.root,remappings:['win/=vendor/b/']});
    assert.ok(explicit.sources['vendor/b/W.sol']);assert.equal(explicit.sources['vendor/a/W.sol'],undefined);
    assert.deepEqual(explicit.remappings.slice(-2),['win/=vendor/a/','win/=vendor/b/']);
  }finally{t.dispose();}
});

test('solver and compiler options come from the selected profile and are validated',()=>{
  const t=tree({'foundry.toml':foundry,'src/A.sol':'contract A {}'});
  try{
    const source=t.path('src/A.sol');
    assert.deepEqual(projects.discover(source,{projectRoot:t.root}).options,{solverTimeoutMs:20000,solvers:['z3','eld'],engine:'chc',targets:['assert'],solcVersion:'0.8.34',evmVersion:'cancun',viaIR:false,optimizer:true,optimizerRuns:1000});
    const ci=projects.snapshot(source,'contract A {}',{projectRoot:t.root,projectProfile:'ci'}).configuration;
    assert.equal(ci.profile,'ci');assert.equal(ci.options.solverTimeoutMs,5000);assert.equal(ci.options.optimizerRuns,200);assert.deepEqual(ci.options.solvers,['z3','eld']);
    t.write('foundry.toml','[profile.default.model_checker]\ntimeout = -1\nsolvers = ["z3"]\n');
    const dropped=projects.snapshot(source,'contract A {}',{projectRoot:t.root}).configuration;
    assert.deepEqual(dropped.options,{solvers:['z3']});assert.deepEqual(dropped.warnings,[t.path('foundry.toml')+': ignored invalid solverTimeoutMs']);
    t.write('foundry.toml','[profile.default]\nlibs = "lib"\nremappings = [1]\n');
    assert.throws(()=>projects.discover(source,{projectRoot:t.root}),/remappings must be a string array/);
    t.write('foundry.toml','[profile.default]\nsrc = "a"\nsrc = "b"\n');
    assert.throws(()=>projects.discover(source,{projectRoot:t.root}),/duplicate key src/);
  }finally{t.dispose();}
});

test('TOML reader keeps strings exact and refuses malformed syntax',()=>{
  const v=projects.toml(`a = "x\\ty\\u00e9" \nb = 'C:\\\\raw'\nc = """multi\nline"""\nd.e = [ [1, 2], [] ]\n"q k" = 1.5e2\n`);
  const w=projects.toml('s = "a # not comment" # comment\r\nt = """one \\\n   two"""\r\nwhen = 1979-05-27 07:32:00Z\nday = 1979-05-27\n');
  assert.equal(w.s,'a # not comment');assert.equal(w.t,'one two');assert.equal(w.when,'1979-05-27 07:32:00Z');assert.equal(w.day,'1979-05-27');
  assert.equal(v.a,'x\tyé');assert.equal(v.b,'C:\\\\raw');assert.equal(v.c,'multi\nline');assert.deepEqual(v.d.e,[[1,2],[]]);assert.equal(v['q k'],150);
  for(const bad of ['a = [1, 2','a = "x','[t','a 1','a = 1 2','a = "\\q"'])assert.throws(()=>projects.toml(bad,'f.toml'),/Invalid project file f\.toml:1/);
});

test('settings includes and the configured root stay import roots inside a nested project',()=>{
  const t=tree({'ws/remappings.txt':'','ws/Main.sol':'import "common/C.sol"; import "Top.sol"; contract Main {}','extra/common/C.sol':'contract C {}','Top.sol':'contract Top {}'});
  try{
    const main=t.path('ws/Main.sol'),text=require('node:fs').readFileSync(main,'utf8');
    const project=projects.snapshot(main,text,{projectRoot:t.root,includePaths:['extra']});
    assert.equal(project.configuration.root,t.path('ws'));assert.equal(project.mainSource,'Main.sol');
    assert.equal(project.files['common/C.sol'].path,t.path('extra/common/C.sol'));assert.equal(project.files['Top.sol'].path,t.path('Top.sol'));
  }finally{t.dispose();}
});
