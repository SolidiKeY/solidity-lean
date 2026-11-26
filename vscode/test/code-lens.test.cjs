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
