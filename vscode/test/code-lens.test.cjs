"use strict";
const test = require("node:test"), assert = require("node:assert/strict");
const {lenses} = require("../src/server-features/code-lens.cjs");
const grammar = require("../syntaxes/solidity.tmLanguage.json");
const range = {start:{line:2,character:2},end:{line:2,character:5}};
const row = (status,extra={}) => ({contract:"C", function:"f", signature:"f(uint)", range, status, elapsedMs:12,...extra});
test("lenses retain overload identity and project result timing and status", () => {
  const rows = [row("ready"), row("proved"), row("refuted",{verification:"direct"}), row("pending"), row("unsupported",{source:"/path/C.sol",reason:"C.sol:3: unsupported form"}), row("unsupported",{verification:"direct"}),row("excluded")];
  const values = lenses({results:rows},"file:///a.sol",7);
  assert.deepEqual(values.map(x=>x.command.title),["Verify","Verify","proved (12 ms)","Verify","wrong (12 ms)","Verify","unknown (12 ms)","Verify","import gap (12 ms)","Verify","unknown (12 ms)","Verify","import gap (12 ms)"]);
  assert.deepEqual(values[0].command.arguments,[{uri:"file:///a.sol",version:7,contract:"C",function:"f(uint)"}]);
});
test("specification grammar recognizes frontend clauses and expression tokens in documentation", () => {
  const doc = grammar.patterns[0], spec = doc.patterns[0];
  assert.equal(doc.name,"comment.line.documentation.solidity");
  const clause = new RegExp(spec.begin.replace("\\G", "^")), op = new RegExp(spec.patterns[0].match,"g");
  for (const keyword of ["box","requires","ensures","invariant","assignable","skip","decreases","unwind"]) {
    const sample = `/// @custom:key ${keyword} \\old(x) == \\result`;
    assert.equal(clause.exec(sample.slice(3))?.[2],keyword);
  }
  const example = "/// @custom:key ensures \\forall uint x; \\old(x) == \\result && x \\in uint(x; 1)";
  assert.deepEqual([...example.matchAll(op)].map(m=>m[1]),["forall","old","result","in"]);
  assert.equal(clause.test("/// @custom:other requires true"),false);
  assert.equal(clause.test("/// @custom:key invented true"),false);
  assert.equal(spec.beginCaptures[1].name,"storage.type.annotation.specification.solidity");
  assert.equal(spec.beginCaptures[2].name,"keyword.control.specification.solidity");
});

test("certified refutation is not reported as a direct wrong verdict", () => {
  const result = lenses({results:[row("refuted",{elapsedMs:undefined})]},"file:///a.sol",1);
  assert.equal(result[1].command.title,"refuted; certified model prestate (time unavailable)");
});

test("client routes current selections through extension controller without a second provider", async () => {
  const {createHash}=require("node:crypto"),commands=new Map(),subs=[],calls=[],retained=new Map();let providers=0;
  const doc={uri:{toString:()=>"file:///a.sol"},version:3,isClosed:false,getText:()=>"contract C {}"};
  const vscode={ProgressLocation:{Notification:1},extensions:{getExtension:()=>({exports:{reports:retained,verify:async (...args)=>calls.push(args)}})},
    languages:{registerCodeLensProvider(){providers++;return {dispose(){}};}},
    commands:{registerCommand(name,fn){commands.set(name,fn);return {dispose(){commands.delete(name);}};}},
    window:{withProgress:async (_options,fn)=>fn(null,{token:true}),showErrorMessage:e=>{throw Error(e);}},
    workspace:{isTrusted:true,textDocuments:[doc]}};
  require("../src/features/code-lens.cjs").activate({subscriptions:subs},{vscode,output:{appendLine(){}}});
  const sourceHash=createHash("sha256").update(doc.getText()).digest("hex");
  retained.set(doc.uri.toString(),{results:[row("ready",{sourceHash})],errors:[]});
  const target=lenses(retained.get(doc.uri.toString()),doc.uri.toString(),doc.version)[0].command.arguments[0];
  await commands.get("solidityLean.codeLens.verify")(target);
  assert.deepEqual(calls,[[doc,{contract:"C",function:"f(uint)",token:{token:true}}]]);assert.equal(providers,0);
  doc.version=4;await commands.get("solidityLean.codeLens.verify")(target);assert.equal(calls.length,1);
  for(const sub of subs)sub.dispose();assert.equal(commands.size,0);
});

test("server registry exposes retained lenses without starting backend work", async () => {
  const registry=require("../src/server-features/index.cjs"),uri="file:///a.sol",doc={uri,version:3,report:{results:[row("ready")]}};
  const peer={requests:new Map(),onRequest(name,handler){this.requests.set(name,handler);},notify(){}};
  const registered=await registry.register(peer,{docs:new Map([[uri,doc]])});
  assert.equal(registered.codeLens,true);const request=peer.requests.get("textDocument/codeLens");
  assert.equal((await request({textDocument:{uri,version:3}})).length,1);
  assert.deepEqual(await request({textDocument:{uri,version:2}}),[]);
  doc.report=null;assert.deepEqual(await request({textDocument:{uri}}),[]);
  await registered.dispose();assert.equal(peer.requests.has("textDocument/codeLens"),false);
});

test("TextMate tokenizes specification documentation fixtures", async t => {
  let tm,onig,wasm;
  try {tm=require("vscode-textmate");onig=require("vscode-oniguruma");wasm=require.resolve("vscode-oniguruma/release/onig.wasm");}
  catch {t.skip("Optional TextMate test tools unavailable");return;}
  const fs=require("node:fs"),path=require("node:path"),bytes=fs.readFileSync(wasm);
  await onig.loadWASM(bytes.buffer.slice(bytes.byteOffset,bytes.byteOffset+bytes.byteLength));
  const registry=new tm.Registry({onigLib:Promise.resolve({createOnigScanner:p=>new onig.OnigScanner(p),createOnigString:s=>new onig.OnigString(s)}),loadGrammar:async()=>tm.parseRawGrammar(fs.readFileSync(path.join(__dirname,"../syntaxes/solidity.tmLanguage.json"),"utf8"),"solidity.json")});
  const parsed=await registry.loadGrammar("source.solidity");let stack=tm.INITIAL;
  const tokenize=line=>{const result=parsed.tokenizeLine(line,stack);stack=result.ruleStack;return result.tokens.map(token=>({text:line.slice(token.startIndex,token.endIndex),scopes:token.scopes}));};
  const has=(tokens,text,scope)=>tokens.some(token=>token.text===text&&token.scopes.includes(scope));
  let tokens=tokenize("/// @custom:key ensures \\forall uint x;");
  assert.ok(has(tokens,"@custom:key","storage.type.annotation.specification.solidity"));
  assert.ok(has(tokens,"ensures","keyword.control.specification.solidity"));
  assert.ok(has(tokens,"\\forall","keyword.operator.specification.solidity"));
  tokens=tokenize("/// \\old(x) == \\result");assert.ok(has(tokens,"\\old","keyword.operator.specification.solidity"));
  tokens=tokenize("/// @notice \\old(y)");assert.equal(has(tokens,"\\old","keyword.operator.specification.solidity"),false);
  tokens=tokenize("function f() {}");assert.ok(has(tokens,"function","keyword.control.solidity"));
  tokenize("/**");tokens=tokenize(" * @custom:key requires \\old(x)");assert.ok(has(tokens,"requires","keyword.control.specification.solidity"));
  tokenize(" */");tokens=tokenize("function g() {}");assert.ok(has(tokens,"function","keyword.control.solidity"));
  tokens=tokenize("// @custom:key ensures \\old(x)");assert.equal(has(tokens,"\\old","keyword.operator.specification.solidity"),false);
  tokenize("/// @custom:key");tokens=tokenize("/// ensures \\old(x)");assert.ok(has(tokens,"ensures","keyword.control.specification.solidity"));assert.ok(has(tokens,"\\old","keyword.operator.specification.solidity"));
  tokens=tokenize("contract C { /// @custom:key ensures true");assert.ok(has(tokens,"ensures","keyword.control.specification.solidity"));
  tokens=tokenize("function f() {}");assert.ok(has(tokens,"function","keyword.control.solidity"));
  tokens=tokenize("/**/ function f() {}");assert.ok(has(tokens,"function","keyword.control.solidity"));
  tokens=tokenize("function g() {}");assert.ok(has(tokens,"function","keyword.control.solidity"));
  tokens=tokenize("string s = \"/// @custom:key ensures true\";");assert.equal(has(tokens,"ensures","keyword.control.specification.solidity"),false);
  tokens=tokenize("// ordinary /// @custom:key ensures true");assert.equal(has(tokens,"ensures","keyword.control.specification.solidity"),false);
  tokenize("/// @custom:key ensures true");tokens=tokenize("//// \\old(x)");assert.equal(has(tokens,"\\old","keyword.operator.specification.solidity"),false);
  tokens=tokenize("function h() {}");assert.ok(has(tokens,"function","keyword.control.solidity"));
  tokenize("/***");tokens=tokenize(" * @custom:key requires \\old(x)");assert.equal(has(tokens,"requires","keyword.control.specification.solidity"),false);
  tokenize(" */");tokens=tokenize("function j() {}");assert.ok(has(tokens,"function","keyword.control.solidity"));

});

test("unsupported proof search is not mislabeled as an import gap", () => {
  const result=lenses({results:[row("unsupported",{reason:"proof uses nonstandard axioms"})]},"file:///a.sol",1);
  assert.equal(result[1].command.title,"unknown (12 ms)");
});

test("malformed or missing ranges cannot create editor lenses", () => {
  const result=lenses({results:[row("ready",{range:null}),row("ready",{range:{start:{line:-1,character:0},end:{line:2,character:0}}})]},"file:///a.sol",1);
  assert.deepEqual(result,[]);
});

test("server projects only current retained document reports", () => {
  const {forDocument}=require("../src/server-features/code-lens.cjs"),uri="file:///a.sol";
  const doc={uri,version:3,report:{results:[row("ready")]}};
  const service={docs:new Map([[uri,doc]])};
  assert.equal(forDocument(service,{textDocument:{uri,version:3}}).length,1);
  assert.deepEqual(forDocument(service,{textDocument:{uri,version:2}}),[]);
  assert.deepEqual(forDocument(service,{textDocument:{uri:"file:///other.sol"}}),[]);
  doc.report=null;assert.deepEqual(forDocument(service,{textDocument:{uri}}),[]);
});

test("skipped and internal results retain honest timed statuses", () => {
  const result=lenses({results:[row("skipped"),row("internal")]},"file:///a.sol",1);
  assert.deepEqual(result.map(lens=>lens.command.title),["Verify","skipped (12 ms)","Verify","internal (12 ms)"]);
});

test("direct outcomes do not claim a kernel proof", () => {
  const result=lenses({results:[row("proved",{verification:"direct"}),row("proved")]},"file:///a.sol",1);
  assert.deepEqual(result.map(lens=>lens.command.title),["Verify","correct; direct (12 ms)","Verify","proved (12 ms)"]);
});

test("located import gaps remain visible when direct mode was requested", () => {
  const result=lenses({results:[row("unsupported",{verification:"direct",source:"/path/C.sol",reason:"C.sol:3: unsupported form"})]},"file:///a.sol",1);
  assert.equal(result[1].command.title,"import gap (12 ms)");
});

test("unrelated location-like reason is not asserted as an import gap", () => {
  const result=lenses({results:[row("unsupported",{source:"/path/C.sol",reason:"proof:3: undecided"})]},"file:///a.sol",1);
  assert.equal(result[1].command.title,"unknown (12 ms)");
});

test("non-string reason in an accepted report does not break other lenses", () => {
  const report={results:[row("pending",{source:"/path/C.sol",reason:42}),row("proved")],errors:[]};
  require("../src/report.cjs").parseReport(JSON.stringify({...report,results:report.results.map(r=>({...r,source:r.source||"/path/C.sol"}))}));
  assert.deepEqual(lenses(report,"file:///a.sol",1).map(lens=>lens.command.title),["Verify","unknown (12 ms)","Verify","proved (12 ms)"]);
});

test("malformed signature cannot become a verification selector", () => {
  const report={results:[row("ready",{source:"/path/C.sol",signature:{bad:1}}),row("ready",{source:"/path/C.sol",signature:"f(uint)"})],errors:[]};
  require("../src/report.cjs").parseReport(JSON.stringify(report));
  const result=lenses(report,"file:///a.sol",1);
  assert.equal(result.length,1);assert.equal(result[0].command.arguments[0].function,"f(uint)");
});

test("existing provider refreshes on verifier events but not identity", async () => {
  const {fixture}=require("./controller-fixture.cjs"),{EventEmitter}=require("node:events"),Module=require("node:module");
  const e=fixture();await e.api.dispose();const context={subscriptions:[]},clients=require("../src/lsp-client.cjs"),Original=clients.LanguageServers,load=Module._load;
  let instance,provider,fires=0;
  e.vscode.window.showInformationMessage=()=>{};
  e.vscode.EventEmitter=class {constructor(){this.event=()=>{};}fire(){fires++;}dispose(){}};
  e.vscode.CodeLens=class {constructor(range,command){this.range=range;this.command=command;}};
  e.vscode.languages.registerCodeLensProvider=(_selector,p)=>{provider=p;return {dispose(){}};};
  class Servers extends EventEmitter {constructor(){super();instance=this;}async open(){this.emit("identity",{});return {capabilities:{codeLensProvider:true}};}async request(){return [];}cancel(){}save(){}close(){}async restart(){}async dispose(){}}
  clients.LanguageServers=Servers;Module._load=function(name,...args){return name==="vscode"?e.vscode:load.call(this,name,...args);};let api;
  try{
    api=require("../src/extension.cjs").activate(context);instance.emit("report",{});instance.emit("status",{});instance.emit("invalidated",{uri:"file:///missing.sol",version:-1});instance.emit("serverError",{code:-32800});
    assert.equal(fires,4);await provider.provideCodeLenses(e.doc);assert.equal(fires,4);
  }finally{Module._load=load;clients.LanguageServers=Original;await api?.dispose();}
  for(const event of ["report","status","invalidated","serverError"])assert.equal(instance.listenerCount(event),0);
});
