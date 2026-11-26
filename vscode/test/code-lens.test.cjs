"use strict";
const test = require("node:test"), assert = require("node:assert/strict");
const {lenses} = require("../src/server-features/code-lens.cjs");
const grammar = require("../syntaxes/solidity.tmLanguage.json");
const range = {start:{line:2,character:2},end:{line:2,character:5}};
const row = (status,extra={}) => ({contract:"C", function:"f", signature:"f(uint)", range, status, elapsedMs:12,...extra});
test("lenses retain overload identity and project result timing and status", () => {
  const rows = [row("ready"), row("proved"), row("refuted",{verification:"direct"}), row("pending"), row("unsupported"), row("unsupported",{verification:"direct"}),row("excluded")];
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

test("client refreshes current reports and routes selections through extension controller", async () => {
  const {EventEmitter} = require("node:events"), {createHash} = require("node:crypto");
  const service = new EventEmitter(), commands = new Map(), handlers = {}, subs = [], calls = [];
  let provider, fires=0, enabled=true;
  const doc = {uri:{toString:()=>"file:///a.sol"},version:3,isClosed:false,getText:()=>"contract C {}"};
  const vscode = {
    EventEmitter:class {constructor(){this.event=()=>{};} fire(){fires++;} dispose(){}},
    CodeLens:class {constructor(range,command){this.range=range;this.command=command;}},
    Range:class {constructor(...args){this.args=args;}},
    ProgressLocation:{Notification:1},
    extensions:{getExtension:id=>{assert.equal(id,"SolidiKeY.solidity-lean");return {exports:{verify:async (...args)=>calls.push(args)}};}},
    languages:{registerCodeLensProvider(_selector,p){provider=p;return {dispose(){}};}},
    commands:{registerCommand(name,fn){commands.set(name,fn);return {dispose(){commands.delete(name);}};}},
    window:{withProgress:async (_options,fn)=>fn(null,{token:true}),showErrorMessage:e=>{throw Error(e);}},
    workspace:{isTrusted:true,textDocuments:[doc],getConfiguration:()=>({get:()=>enabled}),
      onDidChangeConfiguration:fn=>{handlers.config=fn;return {dispose(){}};},onDidCloseTextDocument:fn=>{handlers.close=fn;return {dispose(){}};}}
  };
  require("../src/features/code-lens.cjs").activate({subscriptions:subs},{vscode,service,output:{appendLine(){}}});
  const sourceHash=createHash("sha256").update(doc.getText()).digest("hex");
  service.emit("report",{uri:doc.uri.toString(),version:3,sourceHash,report:{results:[row("ready")],errors:[]}});
  assert.equal(fires,1);const values=provider.provideCodeLenses(doc);assert.equal(values.length,1);
  await commands.get("solidityLean.codeLens.verify")(values[0].command.arguments[0]);
  assert.deepEqual(calls,[[doc,{contract:"C",function:"f(uint)",token:{token:true}}]]);
  doc.version=4;assert.deepEqual(provider.provideCodeLenses(doc),[]);
  await commands.get("solidityLean.codeLens.verify")(values[0].command.arguments[0]);assert.equal(calls.length,1);
  doc.version=3;enabled=false;assert.deepEqual(provider.provideCodeLenses(doc),[]);
  handlers.close(doc);enabled=true;assert.deepEqual(provider.provideCodeLenses(doc),[]);
  for(const sub of subs)sub.dispose();assert.equal(service.listenerCount("report"),0);
});
