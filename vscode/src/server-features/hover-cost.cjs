'use strict';
const {validRange,label,status}=require('../model.cjs');
const {contains}=require('../language-services.cjs');

// Wire request: solidityLean/hoverCost
// {textDocument:{uri,version},position:{line,character}} -> null or
// {range,verificationCost:{label,status,elapsedMs,rank,measured,obligations,
//  totalMs,costliest:[{label,elapsedMs,line}]}}.
// The counterpart of Dafny's verification-cost hover. The backend reports one
// wall-clock time per obligation (`elapsedMs`) and no resource count, so the
// unit is an obligation and the cost is its time. Only the retained report of
// the open document is read: this never starts analysis or verification, and a
// document whose report was invalidated by an edit has no cost.
const measuredMs=row=>Number.isFinite(row.elapsedMs)&&row.elapsedMs>=0?row.elapsedMs:null;
function verificationCost(report,position,limit=3){
  if(!report||!Array.isArray(report.results)||!validRange({start:position,end:position}))return null;
  const rows=report.results.filter(row=>row&&validRange(row.range)&&typeof row.contract==='string'&&typeof row.function==='string'&&(row.signature===undefined||typeof row.signature==='string')&&typeof row.status==='string');
  const matches=rows.filter(row=>contains(row.range,position));
  // A synthesized constructor spans its contract; prefer the declaration under the cursor.
  const row=matches.find(row=>Number.isSafeInteger(row.sourceId)&&row.sourceId>=0)||matches[0];
  if(!row)return null;
  const measured=rows.filter(row=>measuredMs(row)!==null).sort((a,b)=>measuredMs(b)-measuredMs(a));
  const elapsedMs=measuredMs(row);
  return {range:row.range,verificationCost:{label:label(row),status:status(row),elapsedMs,rank:elapsedMs===null?null:measured.indexOf(row)+1,measured:measured.length,obligations:rows.length,
    totalMs:measured.reduce((sum,row)=>sum+measuredMs(row),0),costliest:measured.slice(0,Math.max(0,limit)).map(row=>({label:label(row),elapsedMs:measuredMs(row),line:row.range.start.line}))}};
}
function forDocument(service,params){
  const target=params?.textDocument,doc=target&&service.docs.get(target.uri);
  if(!doc||!Number.isSafeInteger(target.version)||target.version!==doc.version)return null;
  return verificationCost(doc.report,params.position);
}
function register(server){server.onRequest('solidityLean/hoverCost',params=>forDocument(server.service,params));}
module.exports={register,verificationCost,forDocument};
