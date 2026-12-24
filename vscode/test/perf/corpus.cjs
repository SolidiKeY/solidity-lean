'use strict';
// Offline structural provenance checks. Git-bound local bytes are authenticated
// against corpusRevision, except that a corpus module may change outside its
// contract text (H12781; reported as drift); remote revision-to-byte binding remains an external
// retrieval claim, even when a fixture and a declared hash agree.
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const {execFileSync}=require('node:child_process');
const {openProof,blobOid}=require('./git-corpus.cjs');
const prefix='Solidity/Examples/Benchmark/';
const adjacentInput=prefix+'Defi/StakingPool.lean';
const solkeyRepository='https://github.com/SolidiKeY/solkey';
const ownRepository='https://github.com/SolidiKeY/solidity-lean';
// Two lists (H12613). `accepted` is pinned to a current master commit, checked
// against the working files, and the only list used for acceptance and
// measurement. `record` is the list it replaced: it stays byte for byte as it was
// and is checked against its own Git proof only (validateRecord).
const lists=Object.freeze({
  accepted:Object.freeze({manifest:'corpus-current.json',directory:'corpus-current/'}),
  record:Object.freeze({manifest:'corpus-manifest.json',directory:'corpus/'})
});
// The accepted list's contract digests; needed where the frozen blobs are absent.
const contractsDigest='89387d9f6114ec9e92b16a078e16e758b0fe9b1e0b6ca1125e87bbf0ebe9bc8d';
const recordDigest='b4835db3451e986ba34370e641c7c21bfc35948112e3886e771efbce84a88e81';
const sha256=bytes=>crypto.createHash('sha256').update(bytes).digest('hex');
const object=(value,label)=>assert.ok(value&&typeof value==='object'&&!Array.isArray(value),label+' must be an object');
const text=(value,label)=>assert.ok(typeof value==='string'&&value.trim().length,label+' must be nonempty text');
function shape(value,required,optional,label){
  object(value,label);
  for(const key of required)assert.ok(Object.hasOwn(value,key),label+' missing '+key);
  for(const key of Object.keys(value))assert.ok([...required,...optional].includes(key),label+' unknown field '+key);
}
function relativeFile(value,label){
  text(value,label);
  assert.ok(/^[A-Za-z0-9._/-]+$/.test(value)&&!value.startsWith('/')&&value.split('/').every(p=>p&&p!=='.'&&p!=='..'),label+' must be a canonical relative path');
}
function files(directory,suffix){
  return fs.readdirSync(directory,{withFileTypes:true}).sort((a,b)=>a.name.localeCompare(b.name)).flatMap(e=>{
    assert.ok(!e.isSymbolicLink(),'Corpus inventory must not contain symlinks');
    return e.isDirectory()?files(path.join(directory,e.name),suffix):e.isFile()&&e.name.endsWith(suffix)?[path.join(directory,e.name)]:[];
  });
}
function inside(root,relative){
  relativeFile(relative,'Corpus path');
  const target=path.resolve(root,relative),realRoot=fs.realpathSync(root),real=fs.realpathSync(target);
  assert.ok(real.startsWith(realRoot+path.sep),'Corpus symlink must stay inside its root');
  assert.ok(fs.statSync(real).isFile(),'Corpus input must be a regular file');
  return target;
}
function digest(value,label){assert.match(value??'',/^[a-f0-9]{64}$/,label+' must be SHA256');}
function revision(value,label){assert.match(value??'',/^[a-f0-9]{40}$/,label+' must be an exact commit');}
// Per-construct correspondence (H9841). A construct is the text of one Solidity
// block of the checked input: `contract!{…}`, `sol{…}` or `sol[C]{…}` outside
// Lean comments, or one member of such a contract block. Every fixture is
// regenerated from input spans alone: nothing but the fixed envelope below is
// text the input does not contain.
// The source with Lean comments blanked; offsets and lines are unchanged.
// A comment marker inside a string literal opens no comment.
function leanCode(source){
  let code='',depth=0;
  for(let i=0;i<source.length;){
    if(!depth&&(source[i]==='"'||source.startsWith("'\"'",i))){
      const literal=source[i]==='"'?/"(?:[^"\\]|\\[^])*"/y:/'"'/y;literal.lastIndex=i;
      const match=literal.exec(source);assert.ok(match,'Unbalanced Lean string');code+=match[0];i+=match[0].length;
    }
    else if(source.startsWith('/-',i)){depth++;code+='  ';i+=2;}
    else if(depth&&source.startsWith('-/',i)){depth--;code+='  ';i+=2;}
    else if(!depth&&source.startsWith('--',i)){while(i<source.length&&source[i]!=='\n'){code+=' ';i++;}}
    else{code+=depth&&source[i]!=='\n'?' ':source[i];i++;}
  }
  assert.equal(depth,0,'Unbalanced Lean comment');
  return code;
}
function solidityBlocks(source){
  const code=leanCode(source);
  const position=at=>{const before=source.slice(0,at).split('\n');return {line:before.length,character:before.at(-1).length};};
  const blocks=[],opener=/(contract!|sol(?:\[([A-Za-z_][A-Za-z0-9_]*)\])?)\{/g;
  for(let m;(m=opener.exec(code));){
    let i=m.index+m[0].length,open=1,quoted=false;const inner=i;
    for(;i<code.length&&open;i++){const c=code[i];if(c==='"')quoted=!quoted;else if(!quoted)open+=c==='{'?1:c==='}'?-1:0;}
    assert.equal(open,0,'Unbalanced Solidity block');
    let a=inner,b=i-1;while(a<b&&/\s/.test(source[a]))a++;while(b>a&&/\s/.test(source[b-1]))b--;
    blocks.push({form:m[1]==='contract!'?'contract':'statements',target:m[2]??null,opener:m.index,startOffset:a,endOffset:b,start:position(a),end:position(b),text:source.slice(a,b)});
    opener.lastIndex=i;
  }
  return blocks;
}
// The recognized traces of Solidity in a module, Lean comments included: an
// excluded module must have none. This errs towards refusal; a module that quotes Solidity in
// prose, imports a compiled source or names a contract instance stays an input.
const solidityTraces=[
  ['a Solidity block opener',/\b(?:contract!|sol)\s*(?:\[[^\]\n]*\])?\s*\{/],
  ['a code fence',/```|~~~/],
  ['a contract value',/\bContract\b|\bInContract\b/],
  ['a compiler import',/\bsolc_import\b|\bsolc_\w+\s+"/],
  ['a Solidity source name',/\.sol\b|\bpragma\s+solidity\b/],
  ['a Solidity declaration',/\b(?:contract|interface|library|struct|enum)\s+[A-Za-z_$][\w$]*[^.;{}]*\{|\b(?:function|modifier|event|error)\s+[A-Za-z_$][\w$]*\s*\(|\b(?:constructor|receive|fallback|mapping)\s*\(/],
  ['a Solidity variable',/\b(?:u?int\d*|address|bool|string|bytes\d*)(?:\s*\[[^\]\n]*\])*\s+(?:(?:public|private|internal|constant|immutable|payable|memory|storage|calldata)\s+)*[A-Za-z_$][\w$]*\s*(?:=|;)/]
];
function solidityText(source){
  return [...solidityBlocks(source).map(block=>'a Solidity block at line '+block.start.line),...solidityTraces.filter(([,pattern])=>pattern.test(source)).map(([what])=>what)];
}
// The original's own verdict: a block is refused exactly when the docstring
// attached to its `#guard_msgs` command (no blank line between) pins an
// `error:` message.
function originalOutcome(source,at){
  const close=source.lastIndexOf('-/',at),open=close<0?-1:source.lastIndexOf('/-',close);
  const between=close<0?'':source.slice(close+2,at);
  if(open<0||!source.startsWith('/--',open)||/\n[ \t]*\n/.test(between)||!/^\s*#guard_msgs\b/.test(between))return {outcome:'elaborates'};
  const body=source.slice(open+3,close).trim();
  return body.split(/\n---\n/).some(message=>message.trim().startsWith('error:'))?{outcome:'refused',message:body}:{outcome:'elaborates'};
}
// The Solidity contract a block belongs to: the definition it is the body of,
// the contract `sol[C]{…}` names, the module's one `InContract` instance for a
// bare `sol{…}`, and `Line<N>` for a contract block no definition names.
function blockContract(source,block){
  if(block.form==='contract')return /def ([A-Za-z_][A-Za-z0-9_]*) : Contract := $/.exec(source.slice(0,block.opener))?.[1]??'Line'+block.start.line;
  if(block.target)return block.target;
  const instances=[...source.matchAll(/^local instance : InContract := ⟨([A-Za-z_][A-Za-z0-9_]*)⟩$/gm)];
  assert.equal(instances.length,1,'A bare sol{…} block needs exactly one InContract instance');
  assert.ok(instances[0].index<block.opener,'InContract instance must precede its sol{…} blocks');
  return instances[0][1];
}
// The contract text of a module (H12781, DP3-Q16-LIST-DRIFT option C): every
// `contract!{…}` block outside Lean comments, verbatim with its clauses, under
// the name it defines, and every whole compiler-import command (`solc_…  "file"`).
// Nothing else of a module is compared with the pinned module. A contract value
// built by hand is refused where it is recognized: a definition of the type, the
// constructor, or a structure literal or update of its fields. This is a scan of
// text, not of elaborated Lean: a macro of another module could still hide one.
const contractType=String.raw`:\s*\(?\s*(?:[A-Za-z_]\w*\.)*Contract\s*\)?\s*`;
function contractText(source){
  const code=leanCode(source),blocks=solidityBlocks(source).filter(block=>block.form==='contract');
  assert.equal([...code.matchAll(/\bcontract!/g)].length,blocks.length,'Unsupported spelling of a contract block');
  for(const match of code.matchAll(new RegExp(contractType+String.raw`(?::=|where\b|\|)`,'g')))
    assert.match(code.slice(match.index),new RegExp('^'+contractType+String.raw`:=\s*contract!\{`),'Unsupported contract definition');
  assert.doesNotMatch(code,/\bContract\.mk\b(?!\.)|(?:[{,]|\bwith\b)\s*(?:vars|transientRoots|funs|enums|inv|widths|ctor|inits|structs|errors)\s*:=/,'Unsupported contract definition');
  const named=new RegExp(String.raw`\b(?:def|abbrev)\s+([^\s:({\[]+)\s*`+contractType+String.raw`:=\s*$`);
  const items=blocks.map(block=>({at:block.opener,name:named.exec(code.slice(0,block.opener))?.[1]??null,text:block.text}));
  // An import command runs to the next blank line, so a clause on a later line counts.
  for(const match of code.matchAll(/\bsolc_\w+\s+"[^]*?(?=\n[ \t]*\n|$(?![^]))/g))items.push({at:match.index,name:null,text:match[0].trim().replace(/\s+/g,' ')});
  return items.sort((a,b)=>a.at-b.at).map(({name,text})=>({name,text}));
}
const contractDigest=source=>sha256(JSON.stringify(contractText(source)));
// The bytes of one blob of the frozen revision from local history, checked against
// its identity in the proof. Null in a shallow checkout; never fetched.
function historicalBytes(root,oid){
  let bytes;
  try{bytes=execFileSync('git',['cat-file','blob',oid],{cwd:root,maxBuffer:1<<26,stdio:['ignore','pipe','ignore'],env:{...process.env,GIT_NO_LAZY_FETCH:'1'}});}catch{return null;}
  assert.equal(blobOid(bytes),oid,'Git returned other bytes than the frozen blob');return bytes;
}
// Modules on disk that no list names. One without a contract of its own owes no
// editor input, whatever it proves about other modules' contracts; one with a
// contract must be listed.
function unlistedModules(manifest,root){
  const listed=new Set([...manifest.inputs,...manifest.exclusions].map(entry=>entry.input));
  const names=files(path.join(root,prefix),'.lean').map(f=>path.relative(root,f).split(path.sep).join('/')).filter(input=>!listed.has(input)).sort();
  for(const input of names)assert.deepEqual(contractText(fs.readFileSync(inside(root,input),'utf8')),[],'Unlisted module defines a contract: '+input);
  return names;
}
function constructFixtureHeader(input,inputRevision){
  return '// H9841 construct fixture; local DSL text, not recovered original Solidity.\n// Input: '+input+'\n// Input revision: '+inputRevision+
    '\n// Below the pragma, every line is verbatim input text inside a generated contract or function envelope (corpus manifest: constructCorrespondence).\npragma solidity 0.8.34;\n';
}
function renderConstructFixture(header,contracts,rows){
  const chunks=[Buffer.from(header)],spans=[];let offset=chunks[0].length,line=header.split('\n').length;
  const emit=value=>{const bytes=Buffer.from(value);chunks.push(bytes);offset+=bytes.length;line+=value.split('\n').length-1;};
  for(const contract of contracts){
    emit('\ncontract '+contract.name+' {\n');
    for(const id of contract.rows){
      const row=rows[id];assert.ok(row,'Unknown construct in fixture: '+id);
      emit(row.form==='statements'?'  function line'+row.start.line+'() public {\n    ':'  ');
      const byteOffset=offset,startLine=line;emit(row.text);
      spans.push({row:id,byteOffset,byteLength:offset-byteOffset,startLine,endLine:line});
      emit(row.form==='statements'?'\n  }\n':'\n');
    }
    emit('}\n');
  }
  return {bytes:Buffer.concat(chunks),spans};
}
// Evidence-only fixtures (H12464). For a construct whose refusal lies only in
// context, the refusal fixture with declared edits of that context: its verdict
// is evidence about the construct's own text, never correspondence or acceptance.
function evidenceFixtureHeader(refusalFixture,input,inputRevision){
  return '// H12464 evidence only: '+refusalFixture+' with declared edits, not input text.\n// Never counted as correspondence or acceptance; the refusal fixture stays the accepted coverage (H9841).\n// Input: '+input+'\n// Input revision: '+inputRevision+
    '\n// Edits and compiler verdict: corpus manifest, constructCorrespondence.evidenceOnly.\npragma solidity 0.8.34;\n';
}
// `edits` are ascending byte ranges of the refusal fixture; `span` is the
// construct's span in it. Returns the bytes and the construct's span in them.
function renderEvidenceFixture(refusalBytes,bodyOffset,span,edits,header){
  const chunks=[Buffer.from(header)];let at=bodyOffset,length=chunks[0].length,byteOffset;
  const emit=bytes=>{chunks.push(bytes);length+=bytes.length;};
  const copy=to=>{
    if(byteOffset===undefined&&span.byteOffset<to)byteOffset=length+span.byteOffset-at;
    emit(refusalBytes.subarray(at,to));at=to;
  };
  for(const edit of edits){copy(edit.byteOffset);emit(Buffer.from(edit.insert));at+=Buffer.byteLength(edit.remove);}
  copy(refusalBytes.length);
  return {bytes:Buffer.concat(chunks),span:{byteOffset,byteLength:span.byteLength}};
}
const identifier=/^[A-Za-z_][A-Za-z0-9_]*$/;
// The name a contract member declares, and the members a text reaches by name
// (transitively): the only context a construct is given.
function declaredName(member){
  const name=(/^(?:enum|event|error|modifier|function|struct)\s+([A-Za-z_][A-Za-z0-9_]*)/.exec(member)??/([A-Za-z_][A-Za-z0-9_]*)\s*(?:=[^;]*)?;$/.exec(member))?.[1];
  assert.ok(name,'Member declares no name: '+member);return name;
}
function reachedMembers(subject,members){
  const words=value=>value.match(/[A-Za-z_][A-Za-z0-9_]*/g)??[],seen=new Set(words(subject.text)),reached=new Set();
  for(let grew=true;grew;){grew=false;for(const member of members)if(member!==subject&&!reached.has(member)&&seen.has(declaredName(member.text))){reached.add(member);words(member.text).forEach(word=>seen.add(word));grew=true;}}
  return members.filter(member=>reached.has(member)).map(member=>member.id);
}
function point(value,label){shape(value,['line','character'],[],label);assert.ok(Number.isSafeInteger(value.line)&&value.line>0&&Number.isSafeInteger(value.character)&&value.character>=0,label+' must be a source position');}
function checkFrontend(frontend){
  object(frontend,'Frontend outcome');
  if(frontend.outcome==='refused'){
    shape(frontend,['outcome','errors'],[],'Frontend refusal');
    assert.ok(Array.isArray(frontend.errors)&&frontend.errors.length,'Frontend refusal needs its expected errors');
    for(const error of frontend.errors){
      shape(error,['type','errorCode','message','byteOffset','byteLength'],[],'Expected frontend error');
      text(error.type,'Frontend error type');assert.match(error.errorCode??'',/^[0-9]+$/,'Frontend error code');text(error.message,'Frontend error message');
      assert.ok(Number.isSafeInteger(error.byteOffset)&&error.byteOffset>=0&&Number.isSafeInteger(error.byteLength)&&error.byteLength>=0,'Frontend error span');
    }
  }else{shape(frontend,['outcome'],[],'Frontend outcome');assert.equal(frontend.outcome,'accepted','Unknown frontend outcome');}
}
const contains=(span,error)=>span.byteOffset<=error.byteOffset&&error.byteOffset+error.byteLength<=span.byteOffset+span.byteLength;
function validateConstructs(entry,inputText,fixtureRoot){
  const table=entry.constructCorrespondence;
  shape(table,['constructs','fixtures','evidenceOnly'],[],'Construct correspondence');
  assert.equal(entry.kind,'reconstructed','Construct correspondence belongs to a reconstructed input');
  assert.ok(Array.isArray(table.constructs)&&table.constructs.length,'Construct correspondence needs every construct');
  assert.ok(Array.isArray(table.fixtures)&&table.fixtures.length,'Construct correspondence needs its fixtures');
  const rows={},lines=inputText.split('\n');
  const offset=p=>{assert.ok(p.line<=lines.length&&p.character<=lines[p.line-1].length,'Construct position outside the input');return lines.slice(0,p.line-1).reduce((n,l)=>n+l.length+1,0)+p.character;};
  for(const row of table.constructs){
    shape(row,['id','form','contract','start','end','text','original','fixture','fixtureSpan'],['parent'],'Construct');
    assert.match(row.id??'',/^L[0-9]+(\.[0-9]+)?$/,'Construct id');assert.ok(!Object.hasOwn(rows,row.id),'Duplicate construct: '+row.id);rows[row.id]=row;
    assert.ok(['contract','member','statements'].includes(row.form),'Unknown construct form');assert.match(row.contract??'',identifier,'Construct contract');
    point(row.start,'Construct start');point(row.end,'Construct end');text(row.text,'Construct text');
    assert.equal(inputText.slice(offset(row.start),offset(row.end)),row.text,'Construct text must be the verbatim input span: '+row.id);
    assert.equal(row.id.split('.')[0],'L'+(row.form==='member'?rows[row.parent]?.start.line:row.start.line),'Construct id must name its input line: '+row.id);
    object(row.original,'Original outcome');
    if(row.original.outcome==='refused'){shape(row.original,['outcome','message'],[],'Original refusal');text(row.original.message,'Original refusal message');}
    else{shape(row.original,['outcome'],[],'Original outcome');assert.equal(row.original.outcome,'elaborates','Unknown original outcome');}
  }
  // Exhaustive: the block constructs are exactly the input's Solidity blocks.
  const blocks=solidityBlocks(inputText),declared=table.constructs.filter(row=>row.form!=='member');
  assert.equal(declared.length,blocks.length,'Every Solidity block of the input needs exactly one construct');
  blocks.forEach((block,i)=>{
    const row=declared[i],where='Construct '+row.id;
    assert.ok(!Object.hasOwn(row,'parent'),where+' is a block, not a member');
    assert.deepEqual({form:row.form,start:row.start,end:row.end,text:row.text},{form:block.form,start:block.start,end:block.end,text:block.text},where+' must be the input block');
    assert.equal(row.contract,blockContract(inputText,block),where+' contract');
    assert.deepEqual(row.original,originalOutcome(inputText,block.opener),where+' must record the original outcome');
  });
  // Members tile their contract block: nothing of it is left out.
  const parents=new Set(table.constructs.filter(row=>row.form==='member').map(row=>row.parent));
  for(const id of parents){
    const parent=rows[id];assert.ok(parent&&parent.form==='contract','Member parent must be a contract block');
    let at=offset(parent.start);
    for(const member of table.constructs.filter(row=>row.parent===id)){
      assert.equal(member.form,'member','Only a member has a parent');
      assert.ok(offset(member.start)>=at&&offset(member.end)>offset(member.start)&&offset(member.end)<=offset(parent.end),'Member must lie inside '+id+' after its predecessor');
      assert.equal(inputText.slice(at,offset(member.start)).trim(),'','Members must tile '+id+' in order');at=offset(member.end);
      assert.equal(member.contract,parent.contract,'Member contract');assert.deepEqual(member.original,parent.original,'Member shares its block outcome');
    }
    assert.equal(inputText.slice(at,offset(parent.end)).trim(),'','Members must cover all of '+id);
  }
  const header=constructFixtureHeader(entry.input,entry.inputRevision),seen=new Map(),directory=entry.fixture.replace(/\.sol$/,'/');
  for(const fixture of table.fixtures){
    shape(fixture,['path','sha256','contracts','frontend'],[],'Construct fixture');relativeFile(fixture.path,'Construct fixture path');
    assert.ok(!seen.has(fixture.path),'Duplicate construct fixture');
    assert.ok(fixture.path===entry.fixture||fixture.path.startsWith(directory)&&fixture.path.endsWith('.sol'),'Construct fixture must be the workload or lie in its directory');
    assert.ok(Array.isArray(fixture.contracts)&&fixture.contracts.length,'Construct fixture needs contracts');
    const names=new Set();
    for(const contract of fixture.contracts){
      shape(contract,['name','rows'],[],'Fixture contract');assert.match(contract.name??'',identifier,'Fixture contract name');
      assert.ok(!names.has(contract.name),'Duplicate fixture contract');names.add(contract.name);
      assert.ok(Array.isArray(contract.rows)&&contract.rows.length,'Fixture contract needs constructs');
      for(const id of contract.rows){
        const row=rows[id];assert.ok(row,'Unknown construct in fixture: '+id);
        assert.equal(row.contract,contract.name,'Construct placed in another contract: '+id);
      }
      assert.equal(new Set(contract.rows).size,contract.rows.length,'Construct repeated in a fixture contract');
    }
    const generated=renderConstructFixture(header,fixture.contracts,rows);
    digest(fixture.sha256,'Construct fixture digest');
    const bytes=fs.readFileSync(inside(fixtureRoot,fixture.path));
    assert.equal(sha256(bytes),fixture.sha256,'Fixture changed: '+fixture.path);
    assert.ok(bytes.equals(generated.bytes),'Construct fixture must be exactly its input spans in the generated envelope: '+fixture.path);
    checkFrontend(fixture.frontend);
    seen.set(fixture.path,{fixture,generated,subjects:[]});
  }
  const workload=seen.get(entry.fixture);assert.ok(workload,'The workload fixture must be a construct fixture');
  assert.equal(workload.fixture.sha256,entry.fixtureSha256,'Workload fixture digest');
  assert.equal(workload.fixture.frontend.outcome,'accepted','The workload fixture must be accepted by the frontend');
  for(const row of table.constructs){
    const home=seen.get(row.fixture);assert.ok(home,'Construct fixture is not declared: '+row.id);
    const spans=home.generated.spans.filter(span=>span.row===row.id);assert.equal(spans.length,1,'Construct must occur once in its fixture: '+row.id);
    const {row:_,...span}=spans[0];assert.deepEqual(row.fixtureSpan,span,'Stale fixture span: '+row.id);
    home.subjects.push(row.id);
  }
  // Context is derived, never chosen: a statement block or member stands with the
  // members of its contract block it reaches by name, or with the whole block
  // when the block has no member constructs; a contract block stands alone.
  const membersOf=id=>table.constructs.filter(row=>row.parent===id);
  function context(row){
    if(row.form==='contract')return [];
    const owners=row.form==='member'?[rows[row.parent]]:table.constructs.filter(other=>other.form==='contract'&&other.contract===row.contract);
    assert.equal(owners.length,1,'Construct needs exactly one contract block: '+row.id);
    const members=membersOf(owners[0].id);
    return members.length?reachedMembers(row,members):[owners[0].id];
  }
  const order=id=>table.constructs.indexOf(rows[id]),refusedRows=new Set();
  for(const {fixture,subjects} of seen.values())if(fixture.path!==entry.fixture){
    // Outside the workload, one fixture per construct: its derived context, then the construct.
    assert.equal(subjects.length,1,'A construct fixture outside the workload pins exactly one construct: '+fixture.path);
    assert.deepEqual(fixture.contracts.map(contract=>contract.rows),[[...context(rows[subjects[0]]),subjects[0]]],'A construct fixture is its construct after its derived context: '+fixture.path);
    if(fixture.frontend.outcome==='refused')refusedRows.add(subjects[0]);
    else assert.equal(rows[subjects[0]].original.outcome,'refused','A construct the original elaborates and the frontend accepts belongs in the workload: '+fixture.path);
  }else{
    // The workload holds only its own constructs, in input order, each with its context present.
    assert.ok(subjects.length,'Unused construct fixture: '+fixture.path);
    for(const contract of fixture.contracts){
      assert.deepEqual(contract.rows,[...contract.rows].sort((a,b)=>order(a)-order(b)),'Workload constructs keep input order');
      for(const id of contract.rows){
        assert.ok(subjects.includes(id),'The workload holds only its own constructs: '+id);
        for(const needed of context(rows[id]))assert.ok(contract.rows.includes(needed),'Construct '+id+' lacks its context '+needed+': '+fixture.path);
      }
    }
  }
  // A refusal lies in its construct, or in context that is itself a pinned refusal;
  // which of the two is reported, so a refusal through context is never read as
  // a refusal of the construct's own text.
  const refusedBy={};
  for(const {fixture,generated,subjects} of seen.values())for(const error of fixture.frontend.errors??[]){
    const part=generated.spans.find(span=>contains(span,error));
    assert.ok(part,'Frontend error must lie in input text, not in the envelope: '+fixture.path);
    assert.ok(part.row===subjects[0]||refusedRows.has(part.row),'Frontend error in context that is not itself a pinned refusal: '+fixture.path);
    if(part.row===subjects[0])refusedBy[subjects[0]]='construct';else refusedBy[subjects[0]]??='context';
  }
  // Negative coverage is retained: what the original refuses never hides in the workload.
  for(const row of table.constructs)if(row.original.outcome==='refused')assert.notEqual(row.fixture,entry.fixture,'An originally refused construct keeps its own fixture: '+row.id);
  // Exactly the constructs refused only through context carry evidence, one
  // fixture each, beside the refusal fixture that remains their coverage.
  assert.ok(Array.isArray(table.evidenceOnly),'Evidence-only fixtures must be listed');
  for(const item of table.evidenceOnly)shape(item,['construct','refusalFixture','path','sha256','edits','frontend'],[],'Evidence-only fixture');
  assert.deepEqual(table.evidenceOnly.map(item=>item.construct),table.constructs.filter(row=>refusedBy[row.id]==='context').map(row=>row.id),'Exactly the constructs refused only through context need one evidence-only fixture, in order');
  for(const item of table.evidenceOnly){
    const row=rows[item.construct],where='Evidence for '+item.construct,home=seen.get(row.fixture);
    assert.equal(item.refusalFixture,row.fixture,where+' must name the refusal fixture that covers it');
    assert.equal(item.path,row.fixture.replace(/\.sol$/,'Evidence.sol'),where+' must stand beside its refusal fixture');
    assert.ok(!seen.has(item.path),where+' cannot be a counted construct fixture');
    assert.ok(Array.isArray(item.edits)&&item.edits.length,where+' must declare its transformation');
    const refusal=home.generated.bytes;let last=0;
    for(const edit of item.edits){
      shape(edit,['byteOffset','remove','insert','reason'],[],'Evidence edit');text(edit.reason,'Evidence edit reason');
      assert.ok(typeof edit.remove==='string'&&typeof edit.insert==='string'&&edit.remove!==edit.insert,where+' has an edit that changes nothing');
      const range={byteOffset:edit.byteOffset,byteLength:Buffer.byteLength(edit.remove)},end=range.byteOffset+range.byteLength;
      assert.ok(Number.isSafeInteger(edit.byteOffset)&&edit.byteOffset>=last,where+' edits must be ascending and disjoint');last=end;
      assert.ok(home.generated.spans.some(span=>span.row!==row.id&&contains(span,range)),where+' may edit context only, never the construct or the envelope');
      assert.ok(refusal.subarray(range.byteOffset,end).equals(Buffer.from(edit.remove)),where+' removes text the refusal fixture does not have there');
    }
    const evidence=renderEvidenceFixture(refusal,Buffer.byteLength(header),row.fixtureSpan,item.edits,evidenceFixtureHeader(row.fixture,entry.input,entry.inputRevision));
    digest(item.sha256,'Evidence fixture digest');
    const bytes=fs.readFileSync(inside(fixtureRoot,item.path));
    assert.equal(sha256(bytes),item.sha256,'Fixture changed: '+item.path);
    assert.ok(bytes.equals(evidence.bytes),where+' must be exactly its refusal fixture with the declared edits');
    checkFrontend(item.frontend);
    // The frontend reports no error in context, so the verdict is on the construct's
    // own text; a parser error there can still mask a later check of the context.
    for(const error of item.frontend.errors??[])assert.ok(contains(evidence.span,error),where+' still has a frontend error outside the construct');
  }
  return {evidenceOnly:table.evidenceOnly.map(item=>({input:entry.input,construct:item.construct,path:item.path,refusalFixture:item.refusalFixture,frontend:item.frontend})),
    correspondence:correspondence(entry,seen,refusedRows,refusedBy),
    fixtures:[...seen.values()].map(({fixture})=>({input:entry.input,path:fixture.path,frontend:fixture.frontend})),
    constructs:table.constructs.map(row=>({input:entry.input,id:row.id,original:row.original.outcome,frontend:refusedRows.has(row.id)?'refused':'accepted',...(refusedRows.has(row.id)?{refusedBy:refusedBy[row.id]}:{}),fixture:row.fixture}))};
}
// The published per-construct table: every construct is covered by its span in the
// accepted workload or by its refusal fixture. Evidence-only fixtures are listed
// apart and enter no coverage count.
const pinnedCompiler='0.8.34+commit.80d5c536.Emscripten.clang';
function correspondence(entry,seen,refusedRows,refusedBy){
  const table=entry.constructCorrespondence,folders=entry.input.slice(prefix.length).split('/');
  const constructs=table.constructs.map(row=>{
    const home=seen.get(row.fixture),base={id:row.id,form:row.form,contract:row.contract,...(row.parent?{parent:row.parent}:{}),input:{start:row.start,end:row.end},text:row.text,original:row.original};
    if(!refusedRows.has(row.id)){
      assert.equal(home.fixture.frontend.outcome,'accepted','A construct without a refusal must be accepted: '+row.id);
      return {...base,coverage:'fixture-span',fixture:row.fixture,fixtureSha256:home.fixture.sha256,span:row.fixtureSpan};
    }
    // Each error names the construct whose verbatim text it lies in: the
    // construct itself, or context that has a pinned refusal of its own.
    const expectedRefusal=home.fixture.frontend.errors.map(error=>({...error,within:home.generated.spans.find(span=>contains(span,error)).row}));
    return {...base,coverage:'refusal-fixture',refusalFixture:row.fixture,fixtureSha256:home.fixture.sha256,span:row.fixtureSpan,refusedBy:refusedBy[row.id],expectedRefusal};
  });
  const count=(key,value)=>constructs.filter(c=>c[key]===value).length;
  return {schemaVersion:1,input:entry.input,inputRevision:entry.inputRevision,inputSha256:entry.inputSha256,
    manifest:lists.accepted.directory+(folders.length>1?folders[0]:'Root')+'.json',pathsRelativeTo:'vscode/test/perf',compiler:pinnedCompiler,
    workload:{fixture:entry.fixture,sha256:entry.fixtureSha256},
    originalEquivalence:entry.originalEquivalence,
    coverage:{constructs:constructs.length,fixtureSpan:count('coverage','fixture-span'),refusalFixture:count('coverage','refusal-fixture'),
      refusedByConstruct:count('refusedBy','construct'),refusedByContext:count('refusedBy','context'),
      note:'refusedBy "context": every frontend error lies in context text that is itself a pinned refusal, so the frontend verdict on the construct\'s own text is not observed.'},
    constructs,
    evidenceOnly:{counted:false,note:'H12464: the refusal fixture with declared edits of its context, and the frontend verdict on the construct\'s own text. Evidence only: no entry counts towards coverage, correspondence or acceptance; the verbatim refusal fixture stays the accepted coverage (H9841).',
      fixtures:table.evidenceOnly}};
}
const correspondenceText=value=>JSON.stringify(value,null,1)+'\n';
// Returns the checked paths. The excluded modules (H12463) are an explicit list, each with its reason and
// digest. An excluded module owes no editor input, so it must hold no Solidity.
function validateExclusions(manifest,root){
  assert.ok(Array.isArray(manifest.exclusions),'Corpus manifest needs its list of excluded modules');
  for(const item of manifest.exclusions){
    shape(item,['input','inputRevision','inputSha256','kind','decision','reason'],[],'Excluded module');
    relativeFile(item.input,'Excluded module path');assert.ok(item.input.startsWith(prefix)&&item.input.endsWith('.lean'),'Expected excluded corpus module');
    assert.equal(item.kind,'excluded','Excluded module kind');assert.match(item.decision??'',/^H[0-9]+$/,'Exclusion must cite its decision: '+item.input);
    text(item.reason,'Exclusion reason');digest(item.inputSha256,'Excluded module digest');
    assert.equal(item.inputRevision,manifest.corpusRevision,'Excluded module revision must equal frozen corpus revision');
    assert.ok(fs.existsSync(path.join(root,item.input)),'Excluded module is missing: '+item.input);
    const bytes=fs.readFileSync(inside(root,item.input));
    // Under the contract rule a proof edit of an excluded module does not matter
    // as long as it still holds no Solidity.
    if(!manifest.contractDigests)assert.equal(sha256(bytes),item.inputSha256,'Excluded module digest mismatch: '+item.input);
    assert.deepEqual(solidityText(bytes.toString('utf8')),[],'Excluded module contains Solidity text: '+item.input);
  }
  return manifest.exclusions.map(item=>item.input);
}
// `checkCorrespondence:false` is for the generator of correspondence.json alone.
function validate(manifest,root,fixtureRoot,{checkCorrespondence=true}={}){
  object(manifest,'Corpus manifest');
  assert.equal(manifest.schemaVersion,1,'Unknown corpus manifest schema');
  revision(manifest.corpusRevision,'Corpus revision');
  // The committed Git object proof authenticates the frozen revision even when
  // CI has only a shallow checkout. It never trusts a hash list as a tree proof.
  const proof=openProof(JSON.parse(fs.readFileSync(inside(fixtureRoot,manifest.gitProof),'utf8')),manifest.corpusRevision);
  const cached=new Map();
  function boundBytes(file){
    relativeFile(file,'Git-bound source path');
    if(!cached.has(file)){
      const item=proof.blob(file);
      assert.ok(['100644','100755'].includes(item.mode),'Git-bound source must be a regular tracked blob: '+file);
      const target=inside(root,file);assert.ok(fs.lstatSync(target).isFile(),'Git-bound current source must be a regular file');
      const current=fs.readFileSync(target);
      assert.equal(blobOid(current),item.oid,'Current bytes differ from corpus revision: '+file);
      cached.set(file,current);
    }
    return cached.get(file);
  }
  // Original modules. Without contract digests (the recorded list) current bytes
  // must be the frozen bytes. With them, a module whose bytes changed keeps its
  // place exactly when its contract text is the frozen one; what the manifest
  // says about the module is then checked on the frozen bytes, if history has them.
  const digests=manifest.contractDigests,drift=[];
  function originalBytes(file,strict=false){
    if(!digests)return boundBytes(file);
    const item=proof.blob(file);assert.ok(['100644','100755'].includes(item.mode),'Git-bound source must be a regular tracked blob: '+file);
    const target=inside(root,file);assert.ok(fs.lstatSync(target).isFile(),'Git-bound current source must be a regular file');
    const current=fs.readFileSync(target),same=blobOid(current)===item.oid;
    assert.ok(same||!strict,'Current bytes differ from corpus revision: '+file);
    assert.equal(contractDigest(current.toString('utf8')),digests[file],'Contract text differs from corpus revision: '+file);
    if(same)return current;
    const frozen=historicalBytes(root,item.oid);
    if(frozen)assert.equal(contractDigest(frozen.toString('utf8')),digests[file],'Contract digest is not that of the frozen module: '+file);
    drift.push({input:file,frozenTextChecked:frozen!==null});return frozen;
  }
  const excluded=validateExclusions(manifest,root);
  const expected=proof.inventory(prefix,'.lean').sort();
  assert.ok(expected.length,'Frozen Git corpus must not be empty');
  const current=files(path.join(root,prefix),'.lean').map(f=>path.relative(root,f).split(path.sep).join('/')).sort();
  const withoutContract=digests?unlistedModules(manifest,root):[];
  assert.deepEqual(current.filter(input=>!withoutContract.includes(input)),expected,'Current corpus must exactly match frozen Git inventory');
  if(digests)assert.deepEqual(Object.keys(digests).sort(),expected,'Contract digests must cover the frozen inventory exactly');
  assert.ok(Array.isArray(manifest.inputs)&&manifest.inputs.length,'Corpus manifest needs every original input');
  for(const entry of manifest.inputs)object(entry,'Corpus input');
  for(const input of expected)assert.ok(excluded.includes(input)||manifest.inputs.some(e=>e.input===input),'Manifest must retain every original input exactly once; neither in the corpus nor excluded: '+input);
  assert.deepEqual([...manifest.inputs.map(e=>e.input),...excluded].sort(),expected,'Manifest must retain every original input exactly once, in the corpus or on the exclusion list');
  for(const item of manifest.exclusions){const bytes=originalBytes(item.input);if(bytes)assert.equal(sha256(bytes),item.inputSha256,'Excluded module digest mismatch: '+item.input);}
  const fixtureNames=new Set(),constructFixtures=[],constructs=[],evidenceOnly=[],correspondences=[],unresolved=[],externalRetrievalClaims=[],openObligations=[];
  function trackedSource(source){
    shape(source,['repository','revision','path','sha256','trackedPath','snapshotManifestSha256'],[],'Tracked source');
    assert.equal(source.repository,solkeyRepository,'Tracked source repository must be the pinned Solkey repository');
    relativeFile(source.path,'Tracked source path');relativeFile(source.trackedPath,'Tracked repository path');
    digest(source.sha256,'Tracked source digest');digest(source.snapshotManifestSha256,'Snapshot manifest digest');
    revision(source.revision,'Tracked source revision');
    assert.equal(source.trackedPath,'tests/migration/solkey/'+source.path,'Tracked source path must bind the snapshot path');
    const pin=JSON.parse(boundBytes('tests/migration/solkey.pin.json'));
    revision(pin.commit,'Snapshot pin commit');digest(pin.manifestSha256,'Snapshot pin manifest digest');
    const bytes=boundBytes('tests/migration/solkey/snapshot.json');
    assert.equal(sha256(bytes),pin.manifestSha256,'Snapshot bytes must match pinned manifest hash');
    assert.equal(source.snapshotManifestSha256,pin.manifestSha256,'Source must use the pinned snapshot digest');
    const snapshot=JSON.parse(bytes);assert.equal(snapshot.commit,pin.commit,'Snapshot commit must match pin');
    assert.equal(source.revision,pin.commit,'Tracked source revision must match pin');
    assert.ok(Array.isArray(snapshot.files),'Snapshot files must be an array');
    const matches=snapshot.files.filter(row=>row.path===source.path);assert.equal(matches.length,1,'Source needs exactly one snapshot file row');
    assert.equal(matches[0].sha256,source.sha256,'Source digest must match snapshot row');
    const actual=boundBytes(source.trackedPath);assert.equal(sha256(actual),source.sha256,'Tracked source bytes must match snapshot row');
    assert.equal(matches[0].bytes,actual.length,'Snapshot byte count must match tracked source');
  }
  for(const entry of manifest.inputs){
    relativeFile(entry.input,'Original input path');
    assert.ok(entry.input.startsWith(prefix)&&entry.input.endsWith('.lean'),'Expected original corpus module');
    assert.equal(entry.inputRevision,manifest.corpusRevision,'Input revision must equal frozen corpus revision');
    digest(entry.inputSha256,'Input digest');
    // Construct fixtures quote spans and verdicts of the whole module: exact bytes.
    const inputBytes=originalBytes(entry.input,entry.constructCorrespondence!==undefined),inputText=inputBytes?.toString('utf8');
    const quotes=check=>inputBytes===null||check(inputText);
    if(inputBytes)assert.equal(sha256(inputBytes),entry.inputSha256,'Original input digest mismatch: '+entry.input);
    assert.ok(['pinned-source','reconstructed','unresolved'].includes(entry.kind),'Unknown source correspondence kind');
    object(entry.source,'Source provenance');relativeFile(entry.source.path,'Source path');
    digest(entry.source.sha256,'Source digest');revision(entry.source.revision,'Source revision');
    assert.ok(Array.isArray(entry.transformations),'Explicit transformations required');
    for(const transformation of entry.transformations)text(transformation,'Transformation');
    if(entry.kind==='reconstructed')assert.ok(entry.transformations.length,'Reconstruction must describe its transformations');
    if(entry.dependencies!==undefined)assert.deepEqual(entry.dependencies,[],'Dependency mappings require an explicit supported schema');
    object(entry.originalEquivalence,'Original-equivalence disposition');text(entry.originalEquivalence.reason,'Original-equivalence reason');
    assert.ok(['UNVERIFIABLE','verified-adjacent-source'].includes(entry.originalEquivalence.status),'Unsupported original-equivalence claim');
    if(entry.kind!=='pinned-source'){
      shape(entry.source,['revision','path','sha256'],[],'Reconstruction source');
      assert.equal(entry.source.path,entry.input,'Reconstruction source must be its checked input');
      assert.equal(entry.source.revision,entry.inputRevision,'Reconstruction revision must be its checked input');
      assert.equal(entry.source.sha256,entry.inputSha256,'Reconstruction digest must be its checked input');
      assert.equal(entry.originalEquivalence.status,'UNVERIFIABLE','Reconstruction or missing fixture cannot establish original identity');
    }else if(entry.source.trackedPath!==undefined){
      trackedSource(entry.source);
      assert.ok(quotes(s=>s.includes(entry.source.path)),'Tracked candidate must be named by checked input');
    }else if(entry.source.url!==undefined){
      shape(entry.source,['repository','revision','path','sha256','url','trackedCandidate'],[],'Historical source');
      assert.equal(entry.source.repository,solkeyRepository,'Historical source repository must be Solkey');
      const raw='https://raw.githubusercontent.com/SolidiKeY/solkey/'+entry.source.revision+'/'+entry.source.path;
      const blob=entry.source.repository+'/blob/'+entry.source.revision+'/'+entry.source.path;
      assert.equal(entry.source.url,raw,'Historical URL must canonically bind immutable repository/revision/path');
      assert.ok(quotes(s=>s.includes(blob)||s.includes(raw)),'Historical source must match an actual checked-input citation');
      trackedSource(entry.source.trackedCandidate);
      assert.equal(entry.source.trackedCandidate.path,entry.source.path.replace('/contracts/','/'),'Historical candidate path correspondence must be explicit');
      externalRetrievalClaims.push({input:entry.input,repository:entry.source.repository,revision:entry.source.revision,path:entry.source.path,sha256:entry.source.sha256,boundary:'Remote revision-to-byte binding is an external retrieval claim; it is not reauthenticated by this offline checker.'});
    }else{
      shape(entry.source,['repository','revision','path','sha256'],[],'Adjacent source');
      assert.equal(entry.input,adjacentInput,'Only the exact adjacent StakingPool source has a supported local pinned-source mapping');
      assert.equal(entry.source.repository,ownRepository,'Adjacent source repository mismatch');
      assert.equal(entry.source.revision,manifest.corpusRevision,'Adjacent source revision must equal corpus revision');
      assert.equal(entry.source.path,entry.input.replace(/\.lean$/,'.sol'),'Adjacent source must match checked input');
      assert.equal(sha256(boundBytes(entry.source.path)),entry.source.sha256,'Adjacent source digest mismatch');
    }
    if(Array.isArray(entry.provenance)){
      assert.ok(entry.provenance.length,'Structured provenance must not be empty');
      for(const row of entry.provenance){
        object(row,'Provenance row');text(row.kind,'Provenance kind');
        if(row.kind==='local-module-narrative'){
          shape(row,['kind','text'],[],'Narrative provenance');text(row.text,'Narrative');
          assert.ok(quotes(s=>s.includes(row.text)),'Narrative provenance must occur in checked input');
        }else if(['input-citation','cited-url-unverified'].includes(row.kind)){
          shape(row,['kind','url'],row.kind==='input-citation'?['inputLine']:[],'Citation provenance');text(row.url,'Citation URL');
          assert.ok(/^https?:\/\//.test(row.url)&&quotes(s=>s.includes(row.url)),'Citation must occur in checked input');
          if(row.inputLine!==undefined){assert.ok(Number.isSafeInteger(row.inputLine)&&row.inputLine>0,'Citation line must be positive');assert.ok(quotes(s=>s.split('\n')[row.inputLine-1]?.includes(row.url)),'Citation line must contain its URL');}
        }else if(row.kind==='historical-citation'){
          shape(row,['kind','url','revision','path','sha256','snapshotByteIdentity'],[],'Historical provenance');
          assert.ok(entry.source.url,'Historical provenance needs a historical source');
          for(const field of ['url','revision','path','sha256'])assert.equal(row[field],entry.source[field],'Historical provenance must match source '+field);
          assert.equal(row.snapshotByteIdentity,entry.source.sha256===entry.source.trackedCandidate.sha256,'Snapshot byte-identity claim must match checked digests');
        }else if(row.kind==='adjacent-solc-import'){
          shape(row,['kind','path','sha256'],[],'Adjacent import provenance');
          assert.equal(entry.input,adjacentInput,'Adjacent import mapping is StakingPool only');
          assert.equal(row.path,entry.input.replace(/\.lean$/,'.ast.json'),'Adjacent AST path mismatch');digest(row.sha256,'Adjacent AST digest');
          const bytes=boundBytes(row.path);assert.equal(sha256(bytes),row.sha256,'Adjacent AST digest mismatch');
          assert.ok(quotes(s=>s.includes('solc_import "'+path.posix.basename(row.path)+'"')),'Checked input must import adjacent AST');
          const header=JSON.parse(bytes).header;assert.equal(header?.sourceSha256,entry.source.sha256,'Adjacent AST must identify source bytes');assert.equal(header?.source,entry.source.path,'Adjacent AST must identify source path');
        }else assert.fail('Unsupported provenance kind: '+row.kind);
      }
    }else{
      shape(entry.provenance,['basis','urls','moduleNarrative'],[],'Local provenance');
      text(entry.provenance.basis,'Provenance basis');text(entry.provenance.moduleNarrative,'Module narrative');
      assert.ok(quotes(s=>s.includes(entry.provenance.moduleNarrative)),'Module narrative must occur in checked input');
      assert.ok(Array.isArray(entry.provenance.urls),'Provenance URLs must be an array');
      for(const url of entry.provenance.urls)assert.ok(typeof url==='string'&&/^https?:\/\//.test(url)&&quotes(s=>s.includes(url)),'Provenance URL must occur in checked input');
    }
    if(entry.source.url)assert.ok(Array.isArray(entry.provenance)&&entry.provenance.some(row=>row.kind==='historical-citation'),'Historical source needs explicit retrieval-claim provenance');
    if(entry.kind==='unresolved')assert.equal(entry.fixture,null,'Unresolved input must not invent a physical workload');
    // An input without a physical workload stays an open obligation: it names the
    // recorded question whose answer decides it, and is reported, never dropped.
    if(entry.kind==='unresolved'){
      assert.ok(typeof entry.openQuestion==='string'&&/^[A-Z][A-Z0-9]*(-[A-Z0-9]+)+$/.test(entry.openQuestion),'Unresolved input must cite its open question: '+entry.input);
      // A recorded answer that still requires a physical input leaves the entry
      // unfinished; it never resolves the entry by itself.
      if(Object.hasOwn(entry,'recordedAnswer'))text(entry.recordedAnswer,'Recorded answer');
      openObligations.push({input:entry.input,openQuestion:entry.openQuestion});
    }else assert.ok(!Object.hasOwn(entry,'openQuestion')&&!Object.hasOwn(entry,'recordedAnswer'),'Only an unresolved input cites an open question: '+entry.input);
    if(entry.fixture===null){
      assert.equal(entry.kind,'unresolved','Missing fixture must remain unresolved');assert.equal(entry.fixtureSha256,null,'Missing fixture has no digest');
    }else{
      relativeFile(entry.fixture,'Fixture path');assert.ok(entry.fixture.startsWith('fixtures/')&&entry.fixture.endsWith('.sol'),'Fixture must be a physical Solidity input');
      assert.ok(!fixtureNames.has(entry.fixture),'Each original input needs an explicit separate workload mapping');fixtureNames.add(entry.fixture);
      digest(entry.fixtureSha256,'Fixture digest');assert.equal(sha256(fs.readFileSync(inside(fixtureRoot,entry.fixture))),entry.fixtureSha256,'Fixture changed: '+entry.fixture);
      if(entry.kind==='pinned-source')assert.equal(entry.fixtureSha256,entry.source.sha256,'Pinned source fixture must retain exact bytes');
    }
    if(entry.constructCorrespondence!==undefined){
      assert.ok(entry.fixture,'Construct correspondence needs a physical workload');
      const table=validateConstructs(entry,inputText,fixtureRoot);
      for(const item of table.fixtures)if(item.path!==entry.fixture)assert.ok(!constructFixtures.some(other=>other.path===item.path),'Construct fixture is shared between inputs: '+item.path);
      constructFixtures.push(...table.fixtures);constructs.push(...table.constructs);evidenceOnly.push(...table.evidenceOnly);correspondences.push(table.correspondence);
      if(checkCorrespondence){
        const file=entry.fixture.replace(/\.sol$/,'/correspondence.json');
        assert.equal(fs.readFileSync(inside(fixtureRoot,file),'utf8'),correspondenceText(table.correspondence),'Construct correspondence is stale: '+file);
      }
    }
    if(entry.originalEquivalence.status==='verified-adjacent-source'){
      assert.equal(entry.input,adjacentInput,'Only exact adjacent StakingPool identity may be marked verified');
      assert.equal(entry.kind,'pinned-source','Adjacent source must retain exact bytes');
      assert.equal(entry.source.path,entry.input.replace(/\.lean$/,'.sol'),'Adjacent source correspondence must be explicit');
      assert.equal(entry.source.revision,manifest.corpusRevision,'Adjacent source revision mismatch');
      assert.equal(sha256(boundBytes(entry.source.path)),entry.source.sha256,'Adjacent original source changed');
      assert.equal(entry.fixtureSha256,entry.source.sha256,'Adjacent source fixture must retain exact bytes');
      assert.ok(Array.isArray(entry.provenance)&&entry.provenance.some(row=>row.kind==='adjacent-solc-import'),'Adjacent identity requires checked AST correspondence');
    }else unresolved.push({input:entry.input,reason:entry.originalEquivalence.reason});
  }
  const physical=files(fixtureRoot,'.sol').map(f=>path.relative(fixtureRoot,f).split(path.sep).join('/')).sort();
  const declaredFixtures=new Set(fixtureNames);
  for(const item of constructFixtures){assert.ok(item.path===manifest.inputs.find(e=>e.input===item.input).fixture||!fixtureNames.has(item.path),'Construct fixture is another input\'s workload: '+item.path);declaredFixtures.add(item.path);}
  // Evidence is declared so that no file is unaccounted for, and only that.
  for(const item of evidenceOnly){assert.ok(!declaredFixtures.has(item.path),'An evidence-only fixture is never counted: '+item.path);declaredFixtures.add(item.path);}
  assert.deepEqual([...declaredFixtures].sort(),physical,'Physical Solidity fixtures must exactly match declared workload mappings');
  return {inputs:manifest.inputs.length,physicalFixtures:fixtureNames.size,unresolved,openObligations,externalRetrievalClaims,constructFixtures,constructs,evidenceOnly,correspondences,exclusions:manifest.exclusions,originalCoverageComplete:unresolved.length===0,drift,withoutContract};
}
function loadManifest(fixtureRoot,list=lists.accepted,expectedContracts=contractsDigest){
  assert.ok(Object.values(lists).includes(list),'Unknown corpus list');
  const manifest=JSON.parse(fs.readFileSync(inside(fixtureRoot,list.manifest),'utf8'));
  shape(manifest,['schemaVersion','corpusRevision','disposition','fragments','gitProof'],['contractDigests'],'Corpus index');
  text(manifest.disposition,'Corpus disposition');
  assert.ok(Array.isArray(manifest.fragments)&&manifest.fragments.length,'Corpus index needs fragments');
  assert.equal(new Set(manifest.fragments).size,manifest.fragments.length,'Duplicate corpus fragment');
  const inputs=[],exclusions=[];
  for(const file of manifest.fragments){
    relativeFile(file,'Corpus fragment path');
    assert.ok(file.startsWith(list.directory)&&file.endsWith('.json'),'Corpus fragment must stay in corpus directory');
    const rows=JSON.parse(fs.readFileSync(inside(fixtureRoot,file),'utf8'));
    assert.ok(Array.isArray(rows)&&rows.length,'Corpus fragment must contain inputs');
    for(const row of rows)(row?.kind==='excluded'?exclusions:inputs).push(row);
  }
  const physical=files(path.join(fixtureRoot,list.directory),'.json').map(f=>path.relative(fixtureRoot,f).split(path.sep).join('/')).sort();
  assert.deepEqual([...manifest.fragments].sort(),physical,'Corpus fragments must exactly match declared index');
  if(manifest.contractDigests===undefined)return {...manifest,inputs,exclusions};
  const contractBytes=fs.readFileSync(inside(fixtureRoot,manifest.contractDigests)),contracts=JSON.parse(contractBytes);
  assert.equal(sha256(contractBytes),expectedContracts,'The contract digests must stay those generated from the frozen modules');
  shape(contracts,['corpusRevision','digests'],[],'Contract digests');object(contracts.digests,'Contract digests');
  assert.equal(contracts.corpusRevision,manifest.corpusRevision,'Contract digests belong to another corpus revision');
  for(const value of Object.values(contracts.digests))digest(value,'Contract digest');
  return {...manifest,inputs,exclusions,contractDigests:contracts.digests};
}
// The replaced list, as a record: its own bytes are pinned, and its inventory and
// revisions must agree with its own Git proof. It says nothing about current files
// or fixtures, and its result carries no coverage, so it cannot serve acceptance.
function validateRecord(fixtureRoot,expectedDigest=recordDigest){
  const manifest=loadManifest(fixtureRoot,lists.record),names=[lists.record.manifest,manifest.gitProof,...manifest.fragments].sort();
  const actual=sha256(names.map(name=>name+' '+sha256(fs.readFileSync(inside(fixtureRoot,name)))+'\n').join(''));
  assert.equal(actual,expectedDigest,'The recorded corpus list must stay byte for byte unchanged');
  assert.equal(manifest.schemaVersion,1,'Unknown corpus manifest schema');revision(manifest.corpusRevision,'Corpus revision');
  const proof=openProof(JSON.parse(fs.readFileSync(inside(fixtureRoot,manifest.gitProof),'utf8')),manifest.corpusRevision);
  const rows=[...manifest.inputs,...manifest.exclusions];
  assert.deepEqual(rows.map(row=>row.input).sort(),proof.inventory(prefix,'.lean').sort(),'The recorded list must match its own frozen Git inventory exactly');
  for(const row of rows){
    assert.equal(row.inputRevision,manifest.corpusRevision,'Recorded input revision must equal its corpus revision: '+row.input);
    digest(row.inputSha256,'Recorded input digest');proof.blob(row.input);
  }
  return {record:true,corpusRevision:manifest.corpusRevision,inputs:manifest.inputs.length,exclusions:manifest.exclusions.length};
}
// Generator of the contract digests: from the frozen blobs alone, never from
// current files, so it needs the history of the corpus revision.
function contractDigests(manifest,root,fixtureRoot){
  const proof=openProof(JSON.parse(fs.readFileSync(inside(fixtureRoot,manifest.gitProof),'utf8')),manifest.corpusRevision);
  const digests=Object.fromEntries(proof.inventory(prefix,'.lean').sort().map(input=>{
    const bytes=historicalBytes(root,proof.blob(input).oid);assert.ok(bytes,'The frozen module is not in local history: '+input);
    return [input,contractDigest(bytes.toString('utf8'))];
  }));
  return JSON.stringify({corpusRevision:manifest.corpusRevision,digests},null,1)+'\n';
}
function requireOriginals(result){
  assert.ok(result.record!==true,'The recorded list is not acceptance evidence');
  assert.equal(result.unresolved.length,0,'Original corpus equivalence remains UNVERIFIABLE; reconstruction is not acceptance');
  assert.equal(result.physicalFixtures,result.inputs,'Every original input requires a physical workload');
}
if(require.main===module){
  try{
    const root=path.resolve(__dirname,'../../..');
    if(process.argv.includes('--write-contract-digests')){
      const index=JSON.parse(fs.readFileSync(inside(__dirname,lists.accepted.manifest),'utf8'));
      fs.writeFileSync(inside(__dirname,index.contractDigests),contractDigests(index,root,__dirname));
    }
    const result=validate(loadManifest(__dirname),root,__dirname);
    result.record=validateRecord(__dirname);
    console.log(JSON.stringify(result,null,2));
    if(process.argv.includes('--require-originals'))requireOriginals(result);
  }catch(error){console.error(error.message);process.exitCode=1;}
}
module.exports={sha256,lists,contractText,contractDigest,contractDigests,unlistedModules,validateRecord,validate,validateExclusions,requireOriginals,loadManifest,correspondenceText,solidityBlocks,solidityText,evidenceFixtureHeader,renderEvidenceFixture,originalOutcome,blockContract,constructFixtureHeader,renderConstructFixture};
