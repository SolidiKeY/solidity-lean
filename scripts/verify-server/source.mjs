/** Light Solidity text model for the verify server: contracts, function
 * definitions with their NatSpec lines, loops; spec edits; per-function cache
 * keys. It never decides a verdict: it only says which functions' inputs
 * changed, and a wrong answer can only cost a re-check when it is
 * conservative (see `unitKeys`). */
import {createHash} from 'node:crypto';
import {createRequire} from 'node:module';
const solidityText=createRequire(import.meta.url)('../../vscode/src/solidity-text.cjs');

export const sha256=text=>createHash('sha256').update(text).digest('hex');

/** Blank comments and string literals (newlines kept) so braces and
 * identifiers inside them are never read as code. */
export function mask(text) {
  const out=text.split('');
  const blank=(a,b)=>{for(let i=a;i<b;i++) if(out[i]!=='\n') out[i]=' ';};
  for(let i=0;i<text.length;) {
    const c=text[i],d=text[i+1];
    if(c==='/' && d==='/') {const e=text.indexOf('\n',i);const end=e<0?text.length:e;blank(i,end);i=end;}
    else if(c==='/' && d==='*') {const e=text.indexOf('*/',i+2);const end=e<0?text.length:e+2;blank(i,end);i=end;}
    else if(c==='"' || c==="'") {
      let j=i+1;while(j<text.length && text[j]!==c && text[j]!=='\n') j+=text[j]==='\\'?2:1;
      blank(i+1,Math.min(j,text.length));i=j+1;
    } else i++;
  }
  return out.join('');
}

function matchBrace(masked,open) {
  let depth=0;
  for(let i=open;i<masked.length;i++) {
    if(masked[i]==='{') depth++;
    else if(masked[i]==='}' && --depth===0) return i;
  }
  return -1;
}

const DOC=/^\s*(?:\/\/\/|\/\*\*|\*)/;
/** Start index of the NatSpec block directly above the line holding `index`. */
function docStart(text,index) {
  let start=text.lastIndexOf('\n',index-1)+1;
  while(start>0) {
    const prev=text.lastIndexOf('\n',start-2)+1;
    const line=text.slice(prev,start-1);
    if(!DOC.test(line) && !/\*\/\s*$/.test(line)) break;
    start=prev;
  }
  return start;
}

export function lineOf(text,index) {
  let n=1;for(let i=0;i<index && i<text.length;i++) if(text[i]==='\n') n++;
  return n;
}

/** Contracts with their definitions. Indices are character offsets into `text`;
 * `start` includes the NatSpec block above. */
export function parse(text) {
  const masked=mask(text),contracts=[];
  const depth=new Int32Array(masked.length+1);
  for(let i=0,d=0;i<masked.length;i++) {depth[i]=d;if(masked[i]==='{') d++;else if(masked[i]==='}') d--;}
  for(const m of masked.matchAll(/\b(?:abstract\s+)?(?:contract|library|interface)\s+([A-Za-z_]\w*)/g)) {
    if(depth[m.index]!==0) continue;
    const open=masked.indexOf('{',m.index);if(open<0) continue;
    const end=matchBrace(masked,open);if(end<0) continue;
    const contract={name:m[1],keyword:m.index,start:docStart(text,m.index),open,end:end+1,defs:[]};
    const body=masked.slice(0,end);
    const re=/\b(?:function\s+([A-Za-z_]\w*)|function|constructor|fallback|receive)\s*\(/g;re.lastIndex=open;
    for(let f;(f=re.exec(body));) {
      if(depth[f.index]!==1) continue;
      const name=f[1]??(f[0].startsWith('function')?'':f[0].replace(/\s*\($/,''));
      let i=f.index+f[0].length-1,paren=0;
      for(;i<body.length;i++) {if(body[i]==='(') paren++;else if(body[i]===')') paren--;else if(paren===0 && (body[i]==='{' || body[i]===';')) break;}
      const bodyOpen=body[i]==='{'?i:-1, defEnd=bodyOpen<0?i+1:matchBrace(masked,bodyOpen)+1;
      if(defEnd<=0) continue;
      const loops=[];
      const closing=new Set();
      if(bodyOpen>=0) for(const l of masked.slice(bodyOpen,defEnd).matchAll(/\b(while|for|do)\b/g)) {
        const at=bodyOpen+l.index;
        if(closing.has(at)) continue;
        loops.push(at);
        if(l[1]==='do') {
          const open=masked.indexOf('{',at),close=open<0?-1:matchBrace(masked,open);
          const tail=close<0?null:/^\s*while\b/.exec(masked.slice(close+1));
          if(tail) closing.add(close+1+tail[0].length-5);
        }
      }
      contract.defs.push({name,keyword:f.index,start:docStart(text,f.index),header:text.slice(f.index,bodyOpen<0?defEnd:bodyOpen),
        bodyOpen,end:defEnd,loops});
      re.lastIndex=defEnd;
    }
    contracts.push(contract);
  }
  return {text,masked,contracts};
}

export function contractOf(model,name) {
  if(name===undefined || name===null) {
    if(model.contracts.length!==1) throw new Error('contract required: the source declares '+model.contracts.length+' contracts');
    return model.contracts[0];
  }
  const c=model.contracts.find(c=>c.name===name);
  if(!c) throw new Error('no contract '+name);
  return c;
}

/** Cache key per function name of contract `contract` (overloads share one
 * unit, as `verify --function NAME` selects them together). A unit's key
 * covers its own definitions with their NatSpec; the full text of every
 * function of the file it may reach: any function name its text or NatSpec
 * mentions (calls, `this.f`, pointers, selectors), transitively; the contract
 * with every function body removed but every header kept (state, modifiers,
 * invariants, signatures), plus every function the contract-level text
 * (modifier bodies, invariants) mentions; everything outside the contract;
 * and `salt` (build identity, imports, verify flags). Another function's spec
 * or body enters a key only through such a mention, so editing one function
 * re-checks it and the functions that mention it. */
export function unitKeys(model,contract,extraNames=[],salt='') {
  const c=contractOf(model,contract),text=model.text;
  const all=model.contracts.flatMap(k=>k.defs);
  const byName=new Map();for(const d of all) {if(!byName.has(d.name)) byName.set(d.name,[]);byName.get(d.name).push(d);}
  let skeleton=text.slice(c.start,c.end),bare=skeleton;
  for(const d of [...c.defs].sort((a,b)=>b.start-a.start)) {
    skeleton=skeleton.slice(0,d.start-c.start)+d.header+skeleton.slice(d.end-c.start);
    bare=bare.slice(0,d.start-c.start)+bare.slice(d.end-c.start);
  }
  const mentions=t=>[...t.matchAll(/\b([A-Za-z_]\w*)\b/g)].map(m=>m[1]);
  const closure=(start,names)=>{
    const seen=new Set(names),queue=[...start],texts=[];
    while(queue.length) {
      const d=queue.shift();const t=text.slice(d.start,d.end);texts.push(t);
      for(const n of mentions(t)) if(!seen.has(n) && byName.has(n)) {seen.add(n);queue.push(...byName.get(n));}
    }
    return texts.sort();
  };
  const shared=mentions(bare).filter(n=>byName.has(n));
  const context=sha256(JSON.stringify([text.slice(0,c.start),skeleton,text.slice(c.end),
    closure(shared.flatMap(n=>byName.get(n)),shared),salt]));
  const keys=new Map();
  for(const name of new Set([...c.defs.map(d=>d.name),...extraNames])) {
    const own=c.defs.filter(d=>d.name===name);
    keys.set(name,{key:sha256(JSON.stringify([contract??c.name,name,context,closure(byName.get(name)??[],[name])])),
      anchor:own.length?lineOf(text,own[0].keyword):lineOf(text,c.keyword)});
  }
  return keys;
}

const KEYED=/^\s*\/\/\/\s*@custom:key\s+([A-Za-z_]+)/;
/** Import paths named by `text`: the editor extension's tokenizer, so both read imports alike. */
export const importsOf=text=>solidityText.imports(text);
function checkClause(clause) {
  if(typeof clause!=='string' || !/^[a-z]+\b/.test(clause) || /[\r\n]|\*\//.test(clause) || clause.length>2000)
    throw new Error('a clause is one line starting with its keyword (requires, ensures, invariant, ...): '+JSON.stringify(clause));
  return clause.split(/\s/)[0];
}
/** Replace the keyed NatSpec lines directly above line `line` (1-based) whose
 * keyword is in `replace` or among the new clauses' keywords, keeping any
 * other doc line, and put the new clauses just above `line`. */
function rewriteDocs(text,offset,clauses,replace) {
  // Clauses go on their own lines above the declaration; code before it on its line would take them.
  const lineStart=text.lastIndexOf('\n',offset-1)+1;
  if(text.slice(lineStart,offset).trim())
    throw new Error('the declaration does not start its line: put it on its own line (line edits) before editing its clauses');
  const lines=text.split('\n'),line=lineOf(text,offset);
  const kws=new Set([...replace,...clauses.map(checkClause)]);
  let top=line-1;
  while(top>0 && (DOC.test(lines[top-1]) || /\*\/\s*$/.test(lines[top-1]))) top--;
  if(lines.slice(top,line-1).some(l=>/@custom:key/.test(l) && !KEYED.test(l)))
    throw new Error('clauses in a /** */ block or spanning lines: edit them with line edits');
  const indent=/^\s*/.exec(lines[line-1])[0];
  const kept=lines.slice(top,line-1).filter(l=>{const m=KEYED.exec(l);return !m || !kws.has(m[1]);});
  return [...lines.slice(0,top),...kept,...clauses.map(c=>`${indent}/// @custom:key ${c}`),...lines.slice(line-1)];
}

/** Apply spec edits in order; each edit sees the text the previous one left.
 *   {function, clauses, overload?, remove?}   requires/ensures/assignable (and
 *        every keyword a new clause uses, and `remove`) above the function
 *   {function, loop: k, clauses, overload?}  invariant/decreases above its k-th loop (0-based)
 *   {contract: true, clauses}                 invariant above the contract
 *   {line, text} | {line, insert} | {line, delete: true}   raw 1-based line edits */
export function applyEdits(text,edits=[],contract) {
  if(!Array.isArray(edits)) throw new Error('edits must be a list');
  for(const edit of edits) {
    if(!edit || typeof edit!=='object') throw new Error('an edit is an object');
    if(edit.clauses!==undefined && !Array.isArray(edit.clauses)) throw new Error('clauses must be a list');
    const lines=text.split('\n'),model=parse(text);
    if(Number.isSafeInteger(edit.line) && edit.function===undefined && edit.contract===undefined) {
      if(edit.line<1 || edit.line>lines.length+1) throw new Error('line out of range: '+edit.line);
      for(const v of [edit.text,edit.insert]) if(v!==undefined && (typeof v!=='string' || /[\r\n]/.test(v))) throw new Error('a line edit is one line');
      if(edit.insert!==undefined) lines.splice(edit.line-1,0,edit.insert);
      else if(edit.delete===true) lines.splice(edit.line-1,1);
      else if(typeof edit.text==='string') lines[edit.line-1]=edit.text;
      else throw new Error('line edit needs text, insert or delete');
      text=lines.join('\n');continue;
    }
    const c=contractOf(model,contract);
    if(edit.contract===true) {
      text=rewriteDocs(text,c.keyword,edit.clauses??[],['invariant']).join('\n');continue;
    }
    if(typeof edit.function!=='string') throw new Error('edit needs function, contract or line');
    const defs=c.defs.filter(d=>d.name===edit.function);
    if(!defs.length) throw new Error(`no function ${edit.function} in ${c.name}`);
    if(defs.length>1 && edit.overload===undefined) throw new Error(`${edit.function} is overloaded: give overload (0-based)`);
    const def=defs[edit.overload??0];
    if(!def) throw new Error('no overload '+edit.overload);
    if(edit.loop!==undefined) {
      const at=def.loops[edit.loop];
      if(!Number.isSafeInteger(edit.loop) || at===undefined) throw new Error(`no loop ${edit.loop} in ${edit.function}`);
      text=rewriteDocs(text,at,edit.clauses??[],['invariant','decreases',...(edit.remove??[])]).join('\n');
    } else text=rewriteDocs(text,def.keyword,edit.clauses??[],['requires','ensures','assignable',...(edit.remove??[])]).join('\n');
  }
  return text;
}

/** Code of 1-based source line `n`, comments blanked, whitespace squeezed. */
export function codeLine(text,n) {
  return (mask(text).split('\n')[n-1]??'').replace(/\s+/g,' ').trim();
}
