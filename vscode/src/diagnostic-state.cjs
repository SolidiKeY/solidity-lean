// Display-only diagnostic relocation. Migrated diagnostics are never verification results or cache entries.
'use strict';
const {offset,position,applyChanges}=require('./language-services.cjs');
const {tokens}=require('./solidity-text.cjs');
function migrateRange(range,text,change){
  if(!change.range)return null;
  const from=offset(text,change.range.start),to=offset(text,change.range.end);
  let start,end;try{start=offset(text,range.start);end=offset(text,range.end);}catch{return null;}
  if(end<start)return null;
  const next=applyChanges(text,[change]),delta=change.text.length-(to-from);
  let a=start,b=end;
  if(start===from&&end===to&&to>from)return null;
  if(end<=from){} // End affinity stays before an insertion.
  else if(start>=to){a+=delta;b+=delta;}
  else if(start<from&&end>to){b+=delta;}
  else return null; // An edit crossing an edge makes that old location unreliable.
  return {start:position(next,a),end:position(next,b)};
}
function migrateDiagnostics(items,sourceUri,editedUri,text,changes){
  let result=items;
  for(const change of changes){
    result=result.flatMap(item=>{
      const range=sourceUri===editedUri?migrateRange(item.range,text,change):item.range;if(!range)return [];
      let affected=sourceUri===editedUri;
      const relatedInformation=item.relatedInformation?.flatMap(info=>{
        if(info.location.uri!==editedUri)return [info];affected=true;
        const related=migrateRange(info.location.range,text,change);
        return related?[{...info,location:{...info.location,range:related}}]:[];
      });
      const migrated={...item,range,...(relatedInformation?{relatedInformation}:{})};
      if(affected){migrated.severity=item.severity===1?2:item.severity;migrated.message=item.message.startsWith('Outdated: ')?item.message:'Outdated: '+item.message;}
      return [migrated];
    });
    text=applyChanges(text,[change]);
  }
  return result;
}
function incrementalChange(before,after){
  let start=0;while(start<before.length&&start<after.length&&before[start]===after[start])start++;
  const split=(text,i)=>i>0&&i<text.length&&(text[i-1]==='\r'&&text[i]==='\n'||/[\uD800-\uDBFF]/.test(text[i-1])&&/[\uDC00-\uDFFF]/.test(text[i]));
  while(split(before,start)||split(after,start))start--;
  let oldEnd=before.length,newEnd=after.length;
  while(oldEnd>start&&newEnd>start&&before[oldEnd-1]===after[newEnd-1]){oldEnd--;newEnd--;}
  while(split(before,oldEnd)||split(after,newEnd)){oldEnd++;newEnd++;}
  return {range:{start:position(before,start),end:position(before,oldEnd)},text:after.slice(start,newEnd)};
}
// Ghost text: SolKey `@custom:key` specification annotations in NatSpec comments.
// They state proof obligations and are erased from compiled code, like Dafny ghost
// statements. A `///` line without its own tag continues the previous tag; inside a
// `/** */` block a tag runs until the next tag line or the end of the block.
const ghostTag=/^@custom:key(?![\w-])/,tagLine=/^@\S/;
// Offset -> UTF-16 position through one line-start table (linear for a whole scan).
function locator(text){
  const starts=[0];for(let i=0;i<text.length;i++){if(text[i]==='\r'){if(text[i+1]==='\n')i++;starts.push(i+1);}else if(text[i]==='\n')starts.push(i+1);}
  return n=>{let lo=0,hi=starts.length-1;while(lo<hi){const mid=(lo+hi+1)>>1;if(starts[mid]<=n)lo=mid;else hi=mid-1;}return {line:lo,character:n-starts[lo]};};
}
function ghostRanges(text){
  if(typeof text!=='string')return [];
  const at=locator(text),out=[],push=(a,b)=>{if(b>a)out.push({start:at(a),end:at(b)});};
  let previous=null,previousLine=-2;
  for(const token of tokens(text)){
    if(token.kind!=='comment'){previous=null;previousLine=-2;continue;} // Code between comments ends a NatSpec block.
    const line=at(token.start).line;
    if(token.text.startsWith('///')&&!token.text.startsWith('////')){
      const body=token.text.slice(3).trim(),tagged=tagLine.test(body);
      const ghost=tagged?ghostTag.test(body):previousLine===line-1&&previous===true&&body.length>0;
      if(ghost)push(token.start,token.start+token.text.trimEnd().length);
      previous=tagged?ghost:previousLine===line-1?previous:null;previousLine=line;continue;
    }
    previous=null;previousLine=-2;
    if(!token.text.startsWith('/**')||token.text.startsWith('/***')||token.text==='/**/')continue;
    // Split the block body into lines with their absolute offsets.
    const bodyStart=token.start+3,bodyEnd=token.text.endsWith('*/')?token.end-2:token.end;
    let inGhost=false,ghostStart=0,ghostEnd=0,cursor=bodyStart;
    for(const raw of text.slice(bodyStart,bodyEnd).split(/(?<=\r\n|\r(?!\n)|\n)/)){
      const lead=/^[ \t]*(?:\*(?!\/)[ \t]?)?[ \t]*/.exec(raw)[0].length,content=raw.slice(lead).replace(/[\r\n]+$/,''),trimmed=content.trimEnd();
      const from=cursor+lead,to=from+trimmed.length;
      if(tagLine.test(trimmed)){if(inGhost)push(ghostStart,ghostEnd);inGhost=ghostTag.test(trimmed);if(inGhost){ghostStart=from;ghostEnd=to;}}
      else if(inGhost&&trimmed)ghostEnd=to;
      cursor+=raw.length;
    }
    if(inGhost)push(ghostStart,ghostEnd);
  }
  return out;
}
// Ghost diagnostics on the Dafny wire shape: hints whose ranges are ghost text.
function ghostDiagnostics(text){return ghostRanges(text).map(range=>({range,severity:4,source:'Solidity Lean',message:'Ghost specification: checked by the verifier, erased from compiled code'}));}
// Relocate display-only ranges (ghost or decoration) through edits; affected ranges are dropped.
function migrateRanges(ranges,text,changes){
  let result=ranges;
  for(const change of changes){result=result.flatMap(range=>{const moved=migrateRange(range,text,change);return moved?[moved]:[];});text=applyChanges(text,[change]);}
  return result;
}
// Parse, resolution and verification diagnostics: solc names the failing phase in
// formattedMessage ("ParserError: ...", "TypeError: ..."); verifier rows use our source.
const parseKinds=new Set(['ParserError','SyntaxError','ScannerError','DocstringParsingError']);
function diagnosticPhase(diagnostic){
  if(!diagnostic||typeof diagnostic!=='object')return null;
  if(diagnostic.source==='Solidity Lean')return 'verification';
  if(diagnostic.source!=='solc')return null;
  const kind=/^(?:Outdated: )?([A-Za-z]+(?:Error|Warning)|Warning|Info)\b/.exec(String(diagnostic.message??''))?.[1];
  // Everything solc reports after parsing (declaration, type, analysis warnings) is resolution.
  return parseKinds.has(kind)?'parse':'resolution';
}
// Related-error decorations for one document: every related location that lies in
// `uri`, from diagnostics on any document (expanded related diagnostics). A
// location in another file never decorates this one.
function relatedDecorations(entries,uri){
  const out=[];
  for(const [owner,diagnostics] of entries)for(const diagnostic of diagnostics||[])for(const info of diagnostic?.relatedInformation||[]){
    const location=info?.location;if(!location||location.uri!==uri||!validRangeShape(location.range))continue;
    out.push({range:location.range,message:String(info.message??''),primary:{uri:owner,range:diagnostic.range,message:String(diagnostic.message??''),severity:diagnostic.severity}});
  }
  return out;
}
const validPoint=p=>p&&Number.isSafeInteger(p.line)&&p.line>=0&&Number.isSafeInteger(p.character)&&p.character>=0;
function validRangeShape(r){return !!r&&validPoint(r.start)&&validPoint(r.end)&&(r.end.line>r.start.line||r.end.line===r.start.line&&r.end.character>=r.start.character);}
module.exports={migrateRange,migrateDiagnostics,incrementalChange,ghostRanges,ghostDiagnostics,migrateRanges,diagnosticPhase,relatedDecorations};
