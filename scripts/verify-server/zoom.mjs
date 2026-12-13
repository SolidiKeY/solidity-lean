/** Zoom views over an `inspect --show tree --json` proof tree. Presentation
 * only: a zoom never changes a row's status. Tree nodes are
 * `[id, parent, rule, branch, kind]`; `sequents[id]` is node `id`'s sequent. */
import {codeLine} from './source.mjs';

export const ZOOM_LIMIT=4000;
const clip=(s,n=ZOOM_LIMIT)=>s.length<=n?{text:s}:{text:s.slice(0,n)+'…[truncated]',truncated:true};

function pathTo(tree,id) {
  const parent=new Map(tree.nodes.map(n=>[n[0],n[1]]));const path=[];
  for(let k=id;k!==undefined && k>=0;k=parent.get(k)) path.unshift(k);
  return path;
}
const stepOf=(tree,id)=>{const n=tree.nodes.find(n=>n[0]===id);return {node:id,rule:n?.[2]??null,...(n?.[3]?{branch:n[3]}:{})};};

/** The trace from the root to open goal `open` (0-based), every rule on the
 * way, and the sequent at `step` along it (default: the stuck point itself). */
export function zoomTrace(tree,{open=0,step}={}) {
  const opens=tree.nodes.filter(n=>n[4]==='open').map(n=>n[0]);
  if(!opens.length) return {openGoals:0,note:'no open goal: the tree closes every branch'};
  if(!Number.isSafeInteger(open) || open<0 || open>=opens.length) throw new Error(`open must be in 0..${opens.length-1}`);
  const path=pathTo(tree,opens[open]);
  const at=step===undefined?path.length-1:step;
  if(!Number.isSafeInteger(at) || at<0 || at>=path.length) throw new Error(`step must be in 0..${path.length-1}`);
  return {openGoals:opens.length,open,steps:path.length,trace:path.map(id=>stepOf(tree,id)),
    step:at,sequent:clip(tree.sequents[path[at]]??'')};
}

const norm=s=>s.replace(/\/\/\/[^]*?(?=\b(?:while|for|do|if)\b)/,'').replace(/\s+/g,'').replace(/;$/,'');
/** The first statement of a sequent's active program `[ … ]`, if any. */
export function activeStatement(sequent) {
  const open=sequent.indexOf('[ ');if(open<0) return null;
  let s=sequent.slice(open+2).replace(/^\/\/\/[^]*?(?=\b(?:while|for|do|if)\b)/,'');
  let depth=0;
  for(let i=0;i<s.length;i++) {
    const c=s[i];
    if(c==='(') depth++;
    else if(c===')') depth--;
    else if(depth===0 && (c==='{' || c===';' || c===']' || c==='}')) return s.slice(0,i).trim();
  }
  return s.trim();
}

/** The symbolic state when execution reaches source line `line`: the first
 * node (in tree order) whose active statement is that line's statement.
 * Statements carry no source positions, so the match is by text, as the
 * failure report's stop line is. */
export function zoomLine(tree,source,line) {
  const code=codeLine(source,line);
  if(!code) return {line,matched:false,note:'no code on that line'};
  const want=norm(code.replace(/\{\s*$/,'').replace(/^\}\s*/,''));
  const hits=[];
  for(const n of tree.nodes) {
    const stmt=activeStatement(tree.sequents[n[0]]??'');
    if(!stmt) continue;
    const have=norm(stmt);
    if(have.length>=3 && (want===have || want.startsWith(have) || have.startsWith(want) || want.endsWith(have))) hits.push(n[0]);
  }
  if(!hits.length) return {line,code,matched:false,note:'no tree node executes this line (it may be unreachable, folded by a rule, or written differently in the model)'};
  // Descend while a child still runs the same statement (premises moved left).
  let id=hits[0];const stmt=k=>norm(activeStatement(tree.sequents[k]??'')??'');
  for(let next;(next=tree.nodes.find(n=>n[1]===id && hits.includes(n[0]) && stmt(n[0])===stmt(id)));) id=next[0];
  return {line,code,matched:true,matches:hits.length,node:id,trace:pathTo(tree,id).map(k=>stepOf(tree,k)),sequent:clip(tree.sequents[id]??'')};
}
