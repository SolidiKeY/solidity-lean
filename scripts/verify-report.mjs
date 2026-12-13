/** Source-level failure reports for `verify` rows that are not proved
 * (docs/cli.md, "Failure reports").
 *
 * A report is presentation only: it never changes a row's status, and it is
 * built from what the row already carries (status, reason, counterexample,
 * openBranches with their `names` and `stop`, range) plus the source text.
 * `pos(k)` is named from the walk's binder-name table when that name is unique
 * and declared in the source, else from the leading parameter binders when
 * they line up by position and type; any other internal name is listed in
 * `unnamed`, never presented as a source name. Statements carry no source
 * positions, so the stop line is the source line matching the walk's stop
 * statement (`lineFrom: 'walk'`), else one found in the function's source text
 * (`lineFrom: 'source'`). */

export const STUCK_CLASSES=['needs-invariant','nonlinear','search-budget','callback','unsupported-feature','likely-false'];
export const LIMITS={field:240,name:64,items:8,state:12,report:2048};
export const MARKER='…[truncated]';

export function truncate(text,limit=LIMITS.field) {
  text=String(text);
  return text.length<=limit ? text : text.slice(0,Math.max(0,limit-MARKER.length))+MARKER;
}

const KEYWORDS=new Set(['memory','storage','calldata','payable','indexed']);
const TYPE='(?:uint\\d*|int\\d*|bool|address(?:\\s+payable)?|bytes\\d*|string|[A-Z]\\w*(?:\\.\\w+)?)(?:\\s*\\[[^\\]]*\\])*';
const DECLARATION=new RegExp(`\\b${TYPE}\\s+(?:(?:memory|storage|calldata|public|private|internal|constant|immutable)\\s+)*([A-Za-z_]\\w*)\\s*(?:=[^=]|;|,|\\))`,'g');
const MAPPING=/\bmapping\s*\([^;]*\)\s*(?:(?:public|private|internal)\s+)?([A-Za-z_]\w*)\s*;/g;

function parameters(list) {
  return list.split(',').map(p=>p.trim()).filter(Boolean).map(p=>{
    const words=p.split(/\s+/).filter(w=>!KEYWORDS.has(w));
    return words.length>1 ? {type:words[0],name:words.at(-1)} : {type:words[0],name:null};
  });
}
function group(text,open) {
  let depth=0;
  for(let i=open;i<text.length;i++) {
    if(text[i]==='(') depth++;
    else if(text[i]===')' && --depth===0) return text.slice(open+1,i);
  }
  return '';
}

/** Every identifier the source declares (state variables, parameters, returns, locals). */
export function declaredNames(source) {
  const text=source.replace(/\/\/[^\n]*|\/\*[\s\S]*?\*\//g,' ');
  const names=new Set();
  for(const match of text.matchAll(DECLARATION)) names.add(match[1]);
  for(const match of text.matchAll(MAPPING)) names.add(match[1]);
  for(const match of text.matchAll(/\bfunction\s+\w*\s*\(/g))
    for(const p of parameters(group(text,match.index+match[0].length-1))) if(p.name) names.add(p.name);
  for(const match of text.matchAll(/\breturns\s*\(/g))
    for(const p of parameters(group(text,match.index+match[0].length-1))) if(p.name) names.add(p.name);
  for(const word of ['true','false','return','memory','storage','calldata','public','private','internal']) names.delete(word);
  return names;
}

/** The function's 1-based line span, header and body lines, from the row's range. */
export function sourceFunction(source,row) {
  const range=row.range;
  if(!range || !Number.isSafeInteger(range.start?.line) || !Number.isSafeInteger(range.end?.line)) return null;
  // Comments are blanked (newlines kept), so they never look like code.
  const all=source.replace(/\/\*[\s\S]*?\*\//g,c=>c.replace(/[^\n]/g,' ')).replace(/\/\/[^\n]*/g,'').split(/\r\n|\r|\n/);
  if(range.start.line<0 || range.start.line>=all.length || range.end.line<range.start.line) return null;
  const start=range.start.line+1,end=Math.min(range.end.line+1,all.length);
  const lines=all.slice(start-1,end);
  const text=lines.join('\n');
  const header=/\bfunction\s+(\w*)\s*\(/.exec(text);
  const params=header ? parameters(group(text,header.index+header[0].length-1)) : [];
  const name=header?.[1] || (typeof row.function==='string' && /^\w+$/.test(row.function) ? row.function : null);
  return {name,start,end,lines,params};
}

/** Split `text` on `separator` outside brackets. */
function splitTop(text,separator) {
  const parts=[];let depth=0,last=0;
  for(let i=0;i<text.length;i++) {
    const c=text[i];
    if('([{'.includes(c)) depth++;
    else if(')]}'.includes(c)) depth--;
    else if(depth===0 && text.startsWith(separator,i)) {parts.push(text.slice(last,i));last=i+separator.length;i+=separator.length-1;}
  }
  parts.push(text.slice(last));
  return parts.map(p=>p.trim()).filter(p=>p.length);
}
function unwrap(text) {
  while(text.startsWith('(') && text.endsWith(')') && group(text,0).length===text.length-2) text=text.slice(1,-1).trim();
  return text;
}

/** A printed branch as binders, premises and the residual conclusion.
 * Two printers produce branches: the compiled walk's first-order leaves
 * (`∀ uint pos(0); A → B`) and `sol_prove`'s goals (`h : A` lines, `⊢ goal`). */
export function parseSequent(text) {
  const binders=[],premises=[];
  if(text.includes('⊢')) {
    const [context,...goal]=text.split('⊢');
    for(const line of context.split('\n').map(l=>l.trim()).filter(Boolean)) {
      const colon=line.indexOf(' : ');
      if(colon<0) {premises.push(line);continue;}
      const names=line.slice(0,colon).split(/\s+/),type=line.slice(colon+3).trim();
      if(/^(u?int\d*|bool|address|bytes\d*|string|Val|State|.*Ty)$/.test(type)) for(const name of names) binders.push({type,name});
      else premises.push(type);
    }
    return {binders,premises,goal:goal.join('⊢').trim()};
  }
  const segments=splitTop(text,' → ');
  // `leading`: bound before any premise, as the obligation binds its parameters.
  const strip=(segment,leading)=>{
    let match;
    while((match=/^∀\s+(\S+)\s+([^;]+);\s*/.exec(segment))) {binders.push({type:match[1],name:match[2].trim(),leading});segment=segment.slice(match[0].length);}
    return segment;
  };
  const last=segments.pop()??'';
  segments.forEach((segment,k)=>{for(const part of splitTop(strip(segment,k===0),' ∧ ')) premises.push(part);});
  const goal=strip(last,segments.length===0);
  return {binders,premises,goal};
}

/** Parse a printed term into calls, groups and raw text, to rewrite storage reads. */
function parseTerm(text) {
  let i=0;
  // Items up to a top-level comma or closing parenthesis (or the end of `text`).
  const items=()=>{
    const out=[];let raw='';
    const flush=()=>{if(raw) out.push(raw);raw='';};
    while(i<text.length) {
      const c=text[i];
      if(c===')' || c===',') {i++;flush();return {items:out,end:c};}
      if(c!=='(') {raw+=c;i++;continue;}
      const name=/([A-Za-z_][\w.]*)$/.exec(raw)?.[1];
      if(name) raw=raw.slice(0,-name.length);
      flush();i++;
      const args=[];
      for(;;) {const part=items();args.push(part.items);if(part.end!==',') break;}
      out.push(name?{call:name,args}:{group:args.flat()});
    }
    flush();return {items:out,end:null};
  };
  const out=[];
  // A stray top-level `)` or `,` is kept as text.
  for(;;) {const part=items();out.push(...part.items);if(part.end===null) break;out.push(part.end);}
  return out;
}
const ident=items=>items.length===1 && typeof items[0]==='string' && /^\s*[A-Za-z_]\w*\s*$/.test(items[0]) ? items[0].trim() : null;

/** Print a parsed term, naming positions and reading storage back to source names. */
function render(items,context) {
  const out=[];
  for(const item of items) {
    if(typeof item==='string') out.push(item);
    else if(item.group) out.push('('+render(item.group,context)+')');
    else out.push(renderCall(item,context));
  }
  return out.join('');
}
function renderCall(item,context) {
  const [a,b,c]=item.args;
  if(item.call==='pos' && item.args.length===1) {
    const key=`pos(${render(a,context).trim()})`;
    if(context.names.has(key)) return context.names.get(key);
    context.unnamed.add(key);return key;
  }
  if(item.call==='find' && item.args.length===2 && ident(b)) {
    const value=read(a,ident(b),context);
    if(value!==undefined) return value;
  }
  if(item.call==='save' && item.args.length===3 && ident(b)) {
    const value=render(c,context).trim();
    context.writes.set(ident(b),value);
    return `${render(a,context).trim()}[${ident(b)} := ${value}]`;
  }
  return `${item.call}(${item.args.map(arg=>render(arg,context).trim()).join(', ')})`;
}
/** `find(storage, x)` is the entry value `old(x)`; a read over `save` resolves syntactically. */
function read(store,name,context) {
  if(ident(store)==='storage') {context.olds.add(name);return `old(${name})`;}
  if(store.length===1 && store[0].call==='save' && store[0].args.length===3 && ident(store[0].args[1])) {
    const [inner,key,value]=store[0].args;
    context.writes.set(ident(key),render(value,context).trim());
    return ident(key)===name ? render(value,context).trim() : read(inner,name,context);
  }
  return undefined;
}

/** The word bounds the walk prints in full, by their source spelling. */
const WORD_MAX=new Map([[(2n**256n-1n).toString(),'type(uint256).max'],[(2n**255n-1n).toString(),'type(int256).max'],
  [(2n**160n-1n).toString(),'type(uint160).max']]);
/** Drop the trivial premises (`true = true`, `t = t`, type-range bounds). */
function informative(premise,binders=[]) {
  const p=unwrap(premise);
  const eq=splitTop(p,' = ');
  if(eq.length===2 && unwrap(eq[0])===unwrap(eq[1])) return false;
  if(eq.length===2 && unwrap(eq[1])==='true') {
    const inner=unwrap(eq[0]);
    const bound=splitTop(inner,' <= ');
    // Only the type bounds of an unsigned bound variable are boilerplate.
    const unsigned=t=>binders.some(b=>b.name===t && /^(uint\d*|address)$/.test(b.type));
    const max=t=>WORD_MAX.has(t);
    if(bound.length===2 && ((bound[0]==='0' && unsigned(bound[1])) || (max(bound[1]) && unsigned(bound[0])))) return false;
  }
  return p!=='true';
}
function simplify(premise) {
  const eq=splitTop(unwrap(premise),' = ');
  return eq.length===2 && unwrap(eq[1])==='true' ? unwrap(eq[0]) : unwrap(premise);
}

const NONLINEAR=/([A-Za-z_)\]][\w)\]]*)\s*(\*\*|\*|\/|%)\s*([A-Za-z_(])/;
function nonlinearText(text) {return NONLINEAR.test(text.replace(/\b\d+\b/g,'0'));}
const LOOP=/\b(while|for|do)\b\s*[({]?/;
const CALLBACK=/\.(call|delegatecall|staticcall|send|transfer)\s*[({]|\btry\s+\w|\b[A-Za-z]\w*\s*\(\s*[A-Za-z_]\w*\s*\)\s*\.\w+\s*\(/;

const escape=text=>text.replace(/[.*+?^${}()|[\]\\]/g,'\\$&');
const SPELLING={uint:'uint256',int:'int256'};
const sameType=(a,b)=>(SPELLING[a]??a)===(SPELLING[b]??b);

/** The body's lines with their offset in the function; a one-line function's
 * body is the text after its `{`. */
function bodyLines(fn) {
  if(!fn) return [];
  if(fn.lines.length>1) return fn.lines.slice(1).map((text,i)=>({k:i+1,text}));
  const open=fn.lines[0].indexOf('{');
  return open<0 ? [] : [{k:0,text:fn.lines[0].slice(open+1)}];
}

/** The stuck class, from the strongest evidence first. */
export function stuckClass(row,fn,parsed) {
  const reason=String(row.reason??'');
  const body=bodyLines(fn).map(b=>b.text).join('\n');
  const branchText=parsed ? [...parsed.premises,parsed.goal].join('\n') : '';
  if(row.counterexample || row.status==='refuted') return 'likely-false';
  if(['unsupported','excluded','skipped','internal','notRun'].includes(row.status) || /unsupported|not supported/i.test(reason))
    return 'unsupported-feature';
  if(row.tool?.timedOut || /timed? ?out|heartbeat|deadline|budget/i.test(reason)) return 'search-budget';
  if(/callback/i.test(reason) || row.assumptions?.callback==='withCallback' || CALLBACK.test(body)) return 'callback';
  const recursive=fn?.name && new RegExp(`\\b${escape(fn.name)}\\s*\\(`).test(body);
  if(/recursi|loop|invariant/i.test(reason) || LOOP.test(body) || recursive || /\bwhile\b/.test(branchText)) return 'needs-invariant';
  // The body decides only when there is no branch to read.
  if(parsed ? nonlinearText(branchText) : nonlinearText(body)) return 'nonlinear';
  return 'search-budget';
}

/** The 1-based line where the branch stopped, always inside the function.
 * The walk's own `stop` statement wins; otherwise the line is found in the
 * source text from the class and the residual program (`lineFrom: 'source'`). */
export function stopLine(cls,fn,parsed,stop) {
  const at=(predicate,kind)=>{
    for(const {k,text} of bodyLines(fn)) if(predicate(text)) return {line:fn.start+k,lineKind:kind};
    return null;
  };
  const last=(predicate,kind)=>{
    for(const {k,text} of bodyLines(fn).reverse()) if(predicate(text)) return {line:fn.start+k,lineKind:kind};
    return null;
  };
  const statement=text=>{
    const first=String(text).split(/[;{]/)[0].replace(/\s+/g,'');
    return first ? at(l=>l.replace(/\s+/g,'').includes(first),'statement') : null;
  };
  if(stop?.kind==='program' && typeof stop.statement==='string') {
    const found=statement(stop.statement);
    if(found) return {...found,lineFrom:'walk'};
  }
  // A modality `[ stmts ]` opens a formula or follows `{`/`→`; an index `q[i]` follows a term.
  const program=/(?:^|[{→(]\s*)\[\s*([^\]]+?)\s*\]/.exec(parsed?.goal??'')?.[1];
  if(program) {
    const found=statement(program);
    if(found) return found;
  }
  const declaration={line:fn.start,lineKind:'declaration'};
  if(cls==='needs-invariant')
    return at(l=>LOOP.test(l),'loop') ?? (fn.name && at(l=>new RegExp(`\\b${escape(fn.name)}\\s*\\(`).test(l),'call')) ?? declaration;
  if(cls==='callback') return at(l=>CALLBACK.test(l),'call') ?? declaration;
  if(cls==='unsupported-feature') return declaration;
  if(cls==='nonlinear') return at(nonlinearText,'statement') ?? declaration;
  return last(l=>/\b(assert|require)\s*\(/.test(l),'assert') ?? {line:fn.end,lineKind:'exit'};
}

/** Name the leading binders after the parameters, only when every one lines up:
 * `pos(i)` is the i-th leading binder and has the i-th parameter's type. */
function positionNames(parsed,fn) {
  const names=new Map();
  const leading=parsed.binders.filter(b=>b.leading);
  const params=fn?.params??[];
  if(params.length && leading.length>=params.length
      && params.every((p,i)=>p.name && leading[i].name===`pos(${i})` && sameType(leading[i].type,p.type)))
    params.forEach((p,i)=>names.set(`pos(${i})`,p.name));
  return names;
}

/** The walk's binder-name table (`Fml.keyNames`): `pos(k)` named by its binder,
 * only where every entry for `k` gives the same name. */
function walkNames(branch) {
  const byKey=new Map();
  for(const entry of Array.isArray(branch?.names) ? branch.names : []) {
    if(!Number.isSafeInteger(entry?.key) || typeof entry.name!=='string' || !/^[A-Za-z_]\w*$/.test(entry.name)) continue;
    byKey.set(entry.key,[...(byKey.get(entry.key)??[]),entry.name]);
  }
  return [...byKey].filter(([,names])=>new Set(names).size===1).map(([k,names])=>[`pos(${k})`,names[0]]);
}

/** One compact report for a non-proved row, or undefined for a proved one. */
export function failureReport(row,source) {
  if(!row || typeof row!=='object' || row.status==='proved') return undefined;
  const fn=typeof source==='string' ? sourceFunction(source,row) : null;
  const declared=typeof source==='string' ? declaredNames(source) : new Set();
  const branches=Array.isArray(row.openBranches) ? row.openBranches : [];
  const branch=branches.find(b=>typeof b?.sequent==='string');
  const parsed=branch ? parseSequent(branch.sequent) : null;
  const cls=stuckClass(row,fn,parsed);
  const report={class:cls,line:null,lineKind:null,lineFrom:null,
    function:fn?{name:fn.name,startLine:fn.start,endLine:fn.end}:null,
    pathCondition:[],state:[],residual:null,unnamed:[],openBranches:branches.length,truncated:false};
  if(fn) Object.assign(report,{lineFrom:'source'},stopLine(cls,fn,parsed,branch?.stop));
  if(!parsed) return bound(report);
  // A walk name that is not declared in the source (a rule's capture) stays `pos(k)`.
  const context={names:new Map([...positionNames(parsed,fn),...walkNames(branch).filter(([,name])=>declared.has(name))]),unnamed:new Set(),writes:new Map(),olds:new Set()};
  // The walk's first-order printer writes equality as `=`; dl{} writes `==`.
  // A `sol_prove` goal is already in dl{} notation and is left as printed.
  const firstOrder=!branch.sequent.includes('⊢');
  const show=text=>{
    const shown=render(parseTerm(text),context).replace(/\s+/g,' ').trim().replace(/\b\d+\b/g,n=>WORD_MAX.get(n)??n);
    for(const fresh of shown.match(/[^\s(),;\[\]{}]*✝[^\s(),;\[\]{}]*/g)??[]) context.unnamed.add(fresh);
    return firstOrder ? shown.replace(/(?<![<>!:=])\s=\s(?!=)/g,' == ') : shown;
  };
  report.pathCondition=parsed.premises.filter(p=>informative(p,parsed.binders)).map(p=>show(simplify(p)));
  const goal=show(firstOrder ? simplify(parsed.goal) : parsed.goal);
  report.residual=/^(dl|spec)!?\{/.test(goal) ? goal : `dl{ ${goal} }`;
  const state=[];
  for(const b of parsed.binders) {
    const name=context.names.get(b.name) ?? b.name;
    // A binder the branch never mentions is noise; a mentioned one is in `unnamed` already.
    if(declared.has(name)) state.push({name,type:b.type});
  }
  for(const [name,value] of context.writes) if(declared.has(name)) state.push({name,value});
  for(const name of context.olds) if(declared.has(name)) state.push({name:`old(${name})`});
  report.state=state.filter((entry,i)=>state.findIndex(e=>e.name===entry.name)===i);
  report.unnamed=[...context.unnamed].filter(n=>!declared.has(n));
  return bound(report);
}

/** Keep every report within `LIMITS`, marking what was cut. */
function bound(report) {
  const cut=(list,limit)=>{
    if(list.length<=limit) return list;
    report.truncated=true;return [...list.slice(0,limit),MARKER];
  };
  const field=(text,limit)=>{const t=truncate(text,limit);if(t!==text) report.truncated=true;return t;};
  report.pathCondition=cut(report.pathCondition.map(t=>field(t)),LIMITS.items);
  // A state entry is never cut inside its name: an entry whose name is too long is dropped.
  const state=report.state.filter(e=>e.name.length<=LIMITS.name);
  if(state.length<report.state.length) report.truncated=true;
  report.state=state.map(e=>({...e,...(e.type===undefined?{}:{type:field(e.type,LIMITS.name)}),...(e.value===undefined?{}:{value:field(e.value)})}));
  if(report.state.length>LIMITS.state) {report.truncated=true;report.state=report.state.slice(0,LIMITS.state);}
  report.unnamed=cut(report.unnamed.map(t=>field(t,LIMITS.name)),LIMITS.items);
  if(report.residual) report.residual=field(report.residual);
  if(report.function?.name) report.function.name=field(report.function.name,LIMITS.name);
  // Shrink the longest parts until the whole report fits.
  const size=()=>JSON.stringify(report).length;
  while(size()>LIMITS.report && report.pathCondition.length>1) {report.truncated=true;report.pathCondition=[...report.pathCondition.slice(0,-2),MARKER];}
  while(size()>LIMITS.report && report.state.length) {report.truncated=true;report.state.pop();}
  while(size()>LIMITS.report && report.unnamed.length>1) {report.truncated=true;report.unnamed=[...report.unnamed.slice(0,-2),MARKER];}
  if(size()>LIMITS.report && report.residual) report.residual=field(report.residual,Math.max(MARKER.length,report.residual.length-(size()-LIMITS.report)));
  if(size()>LIMITS.report) {report.truncated=true;report.pathCondition=[MARKER];report.unnamed=[];}
  return report;
}

/** Text-mode lines, indented under the row. */
export function formatReport(report) {
  const lines=[`  stuck: ${report.class}${report.line===null?'':` at line ${report.line} (${report.lineKind})`}`];
  if(report.pathCondition.length) lines.push(`  path: ${report.pathCondition.join(' ∧ ')}`);
  if(report.state.length) lines.push(`  state: ${report.state.map(e=>e.value!==undefined?`${e.name} = ${e.value}`:e.type?`${e.name} : ${e.type}`:e.name).join(', ')}`);
  if(report.residual) lines.push(`  residual: ${report.residual}`);
  if(report.unnamed.length) lines.push(`  unnamed: ${report.unnamed.join(', ')}`);
  if(report.openBranches>1) lines.push(`  (${report.openBranches} open branches; --json lists them)`);
  if(report.truncated) lines.push(`  ${MARKER}`);
  return lines;
}
