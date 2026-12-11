"use strict";
const {validRange} = require("../model.cjs");
const gutter = require("./verification-gutter.cjs");
const lens = (range, title, command = "", args) => ({range, command: {title, command, ...(args ? {arguments: args} : {})}});
// Project retained verifier rows without starting discovery or verification.
// `live` adds what the open document already knows: its compiler symbols and
// the symbols of an unfinished verification job.
function lenses(report, uri, version, live = {}) {
  const active = live.active || [], cancel = (range, position) => [
    lens(range, "Cancel", "solidityLean.cancelVerifySymbol", [{uri, version, position}]), lens(range, "verification in progress")];
  const rows = report && Array.isArray(report.results) ? report.results.filter(row => validRange(row.range) && typeof row.contract === "string" && typeof row.function === "string" && (row.signature === undefined || typeof row.signature === "string")) : [];
  // Compiler symbols with no retained row keep a position-addressed lens; its
  // commands belong to the verification-gutter-symbols client feature.
  const unreported = (live.symbols || []).filter(symbol => !rows.includes(symbol.row)).flatMap(symbol => active.some(item => item.id === symbol.id) ? cancel(symbol.range, symbol.nameRange.start)
    : [lens(symbol.range, "Verify", "solidityLean.verifySymbol", [{uri, version, position: symbol.nameRange.start}])]);
  return [...unreported, ...rows.flatMap(row => {
    const running = active.find(symbol => symbol.row === row);
    if (running) return cancel(row.range, running.nameRange.start);
    const target = {uri, version, contract: row.contract, function: row.signature || row.function};
    const out = [lens(row.range, "Verify", "solidityLean.codeLens.verify", [target])];
    const sourceName = typeof row.source === "string" ? row.source.replace(/\\/g, "/").split("/").pop() : "";
    const reason = typeof row.reason === "string" ? row.reason : "";
    const locatedImport = !!sourceName && reason.startsWith(sourceName + ":") && /^\d+: /.test(reason.slice(sourceName.length + 1));
    const statuses = {proved: row.verification === "direct" ? "correct; direct" : "proved", refuted: row.verification === "direct" ? "wrong" : "refuted; certified model prestate", pending: "unknown", notRun: "unknown", skip: "skipped", skipped: "skipped", internal: "internal", unsupported: locatedImport ? "import gap" : "unknown", excluded: "import gap", error: "unknown"};
    const status = statuses[row.status];
    if (status) out.push(lens(row.range, status + (Number.isFinite(row.elapsedMs) ? ` (${row.elapsedMs} ms)` : " (time unavailable)")));
    return out;
  })];
}
// Read only an open document snapshot. Never trigger analysis or verification.
function forDocument(service, params) {
  const target = params?.textDocument, doc = target && service.docs.get(target.uri);
  if (!doc || (target.version !== undefined && target.version !== doc.version)) return [];
  return lenses(doc.report, doc.uri, doc.version, {symbols: gutter.symbols(doc) || [], active: gutter.activeSymbols(doc)});
}
function register(server) { server.registerCodeLensProvider(params => forDocument(server.service, params)); }
module.exports = {register, lenses, forDocument};
