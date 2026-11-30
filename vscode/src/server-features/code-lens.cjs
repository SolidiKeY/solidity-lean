"use strict";
const {validRange} = require("../model.cjs");
// Project retained verifier rows without starting discovery or verification.
function lenses(report, uri, version) {
  if (!report || !Array.isArray(report.results)) return [];
  return report.results.filter(row => validRange(row.range) && typeof row.contract === "string" && typeof row.function === "string" && (row.signature === undefined || typeof row.signature === "string")).flatMap(row => {
    const target = {uri, version, contract: row.contract, function: row.signature || row.function};
    const out = [{range: row.range, command: {title: "Verify", command: "solidityLean.codeLens.verify", arguments: [target]}}];
    const sourceName = typeof row.source === "string" ? row.source.replace(/\\/g, "/").split("/").pop() : "";
    const reason = typeof row.reason === "string" ? row.reason : "";
    const locatedImport = !!sourceName && reason.startsWith(sourceName + ":") && /^\d+: /.test(reason.slice(sourceName.length + 1));
    const statuses = {proved: row.verification === "direct" ? "correct; direct" : "proved", refuted: row.verification === "direct" ? "wrong" : "refuted; certified model prestate", pending: "unknown", notRun: "unknown", skip: "skipped", skipped: "skipped", internal: "internal", unsupported: locatedImport ? "import gap" : "unknown", excluded: "import gap", error: "unknown"};
    const status = statuses[row.status];
    if (status) out.push({range: row.range, command: {title: status + (Number.isFinite(row.elapsedMs) ? ` (${row.elapsedMs} ms)` : " (time unavailable)"), command: ""}});
    return out;
  });
}
// Read only an open document snapshot. Never trigger analysis or verification.
function forDocument(service, params) {
  const target = params?.textDocument, doc = target && service.docs.get(target.uri);
  if (!doc || (target.version !== undefined && target.version !== doc.version)) return [];
  return lenses(doc.report, doc.uri, doc.version);
}
function register(server) { server.registerCodeLensProvider(params => forDocument(server.service, params)); }
module.exports = {register, lenses, forDocument};
