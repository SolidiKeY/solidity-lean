'use strict';
// Workload contract v2 (H12989, extended by H13742), next to v1 in
// workloads.cjs, which it neither changes nor replaces. A v2 row runs a scenario
// without parameters from a starting state that the row itself declares. So it
// also admits what v1 refuses for want of a known state: addresses, arrays,
// functions without parameters, storage, sender, value, time and balances.
// The declared state relaxes H5592: it is written by the author of the test, and
// nothing here claims that a deployment reaches it, that the operation succeeds
// from it, or that a verifier ran. It must be complete and typed, and the
// original operation must use a part of it that the editor shows at a source
// declaration. To use a variable is to read or write it in the original or in what
// it calls; that this code is reached is not claimed. For an operand that comes
// from the caller v1's rule (meaningfulUse) holds, extended by operandUse, or it
// reaches a result indirectly (reachesResult). A payment assumes that its
// recipient, whose code is not declared, accepts it.
// An original without storage and without any parameter has nothing to show at a
// source line: its declared sender, value and balance appear in the tree only, and
// nothing claims that they matter to the operation (H13742).
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
const {pathToFileURL}=require('node:url');
const corpus=require('./corpus.cjs');
const {meaningfulUse,shape,canonical,regular,hash,freeze,inventory,baselineRef,contains,signature,v2Directory}=require('./workloads.cjs');
const {imports}=require('../../src/solidity-text.cjs');
const catalogs=new WeakSet(),selections=new WeakMap(),wordLimit=1n<<256n;
const unmet=(ok,message)=>{if(!ok)throw Object.assign(new Error('Unmet v2 workload prerequisites: '+message),{code:'UNMET_FUNCTIONAL_PREREQUISITES'});};
const decimal=(value,limit=wordLimit)=>typeof value==='string'&&/^(0|[1-9][0-9]*)$/.test(value)&&BigInt(value)<limit;

// Catalog: workload-declared-state.json {schemaVersion:2, corpusRevision, workloadV1:
// [input], fragments:[{family,path,sha256}]}; workloadV1 names the inputs without a
// v2 row that a whole-corpus run measures by their v1 row and not by their fixture; each fragment {schemaVersion:2, family, workloads:[row]}
// at workload-declared-state/<family>.json. A row names its caller file, the contract
// in it, the original operations in call order and the declared starting state.
function checkRow(row,baseline,repository,perf,family){
  shape(row,['input','baseline','workload','contract','operations','state'],'v2 workload record');
  const original=baseline.inputs.find(e=>e.input===row.input);assert.ok(original,'unknown original input');
  assert.ok(original.fixture,'null baseline remains unmet');
  assert.deepEqual(row.baseline,baselineRef(original),'authenticated baseline reference');
  shape(row.workload,['path','sha256'],'workload');hash(row.workload.sha256);
  assert.ok(canonical(row.workload.path).startsWith(family+'/')&&row.workload.path.endsWith('.sol'),'workload family path');
  const file=regular(repository,v2Directory+'/'+row.workload.path),originalFile=regular(perf,original.fixture);
  const read=(name,sha256)=>{const bytes=fs.readFileSync(name);assert.equal(corpus.sha256(bytes),sha256,'source hash mismatch');return {file:name,sha256,text:new TextDecoder('utf-8',{fatal:true}).decode(bytes)};};
  const main=read(file,row.workload.sha256),base=read(originalFile,original.fixtureSha256);
  assert.deepEqual(imports(main.text).map(imp=>path.resolve(path.dirname(file),imp)),[originalFile],'the caller must import exactly the original fixture');
  assert.deepEqual(imports(base.text),[],'the original fixture must be self-contained');
  assert.match(row.contract??'',/^[A-Za-z_][A-Za-z0-9_]*$/,'scenario contract name');
  assert.ok(Array.isArray(row.operations)&&row.operations.length,'original operations required');
  for(const operation of row.operations){shape(operation,['contract','signature'],'original operation');assert.ok(Object.values(operation).every(v=>typeof v==='string'&&v),'original operation identity');}
  const state=row.state;shape(state,['storage','transaction','balance','ledger'],'declared state');
  assert.ok(state.storage&&typeof state.storage==='object'&&!Array.isArray(state.storage),'declared storage');
  shape(state.transaction,['msgSender','selfAddress','msgValue','timestamp'],'declared transaction');
  for(const [key,value] of Object.entries(state.transaction))assert.ok(decimal(value,/^(msgSender|selfAddress)$/.test(key)?1n<<160n:wordLimit),'declared '+key);
  assert.ok(decimal(state.balance),'declared balance');
  assert.ok(Array.isArray(state.ledger),'declared ledger');
  for(const entry of state.ledger){shape(entry,['address','amount'],'ledger entry');assert.ok(decimal(entry.address,1n<<160n)&&decimal(entry.amount),'ledger entry values');}
  assert.equal(new Set(state.ledger.map(e=>e.address)).size,state.ledger.length,'duplicate ledger address');
  assert.ok(BigInt(state.balance)>=BigInt(state.transaction.msgValue),'the declared balance must hold the value sent');
  return {main,base};
}
function discoverWorkloadsV2(repository=path.resolve(__dirname,'../../..'),perf=__dirname,known){
  repository=path.resolve(repository);perf=path.resolve(perf);
  const baseline=known?.baseline??corpus.loadManifest(perf),provenance=known?.provenance??corpus.validate(baseline,repository,perf);
  assert.equal(baseline.inputs.length,152,'all original inputs required');
  const catalog=JSON.parse(fs.readFileSync(regular(perf,'workload-declared-state.json'),'utf8'));
  shape(catalog,['schemaVersion','corpusRevision','workloadV1','fragments'],'v2 catalog');assert.equal(catalog.schemaVersion,2,'unknown v2 catalog version');assert.equal(catalog.corpusRevision,baseline.corpusRevision,'baseline revision');
  assert.ok(Array.isArray(catalog.fragments),'fragment list required');
  const rows=[],families=new Set(),inputs=new Set(),declared=new Set();
  for(const item of catalog.fragments){
    shape(item,['family','path','sha256'],'fragment reference');assert.match(item.family??'',/^[A-Za-z][A-Za-z0-9]*$/,'family name');assert.ok(!families.has(item.family),'duplicate family');families.add(item.family);
    assert.equal(item.path,'workload-declared-state/'+item.family+'.json','canonical fragment path');hash(item.sha256);
    const bytes=fs.readFileSync(regular(perf,item.path));assert.equal(corpus.sha256(bytes),item.sha256,'fragment hash');
    const fragment=JSON.parse(bytes);shape(fragment,['schemaVersion','family','workloads'],'fragment');assert.equal(fragment.schemaVersion,2,'unknown fragment version');assert.equal(fragment.family,item.family);assert.ok(Array.isArray(fragment.workloads),'workload list');
    for(const row of fragment.workloads){
      assert.ok(!inputs.has(row.input),'duplicate workload input');inputs.add(row.input);
      const {main}=checkRow(row,baseline,repository,perf,item.family);
      assert.ok(!declared.has(main.file),'duplicate workload source');declared.add(main.file);rows.push(row);
    }
  }
  assert.deepEqual(inventory(path.join(repository,v2Directory)).sort(),[...declared].sort(),'undeclared v2 workload sources');
  assert.ok(Array.isArray(catalog.workloadV1)&&new Set(catalog.workloadV1).size===catalog.workloadV1.length,'v1 routes required');
  for(const input of catalog.workloadV1)assert.ok(baseline.inputs.some(e=>e.input===input)&&!inputs.has(input),'v1 route of an unknown input or beside a v2 row');
  const result=freeze({repository,perf,baseline,provenance,catalog,rows});catalogs.add(result);return result;
}
function selectWorkloadsV2(discovery,only){
  assert.ok(catalogs.has(discovery),'authenticated discovery required');
  const originals=only?discovery.baseline.inputs.filter(e=>e.input===only):discovery.baseline.inputs;
  assert.ok(originals.length,'unknown original selection');
  const missing=originals.filter(e=>!discovery.rows.some(r=>r.input===e.input)).map(e=>({input:e.input,reason:'no v2 workload'}));
  if(missing.length)throw Object.assign(new Error('Unmet workload prerequisites'),{code:'UNMET_WORKLOAD_PREREQUISITES',missing});
  return originals.map(e=>{
    const row=discovery.rows.find(r=>r.input===e.input);
    const result=freeze({input:e.input,baselineRef:row.baseline,mode:'declared-state-workload',contractVersion:2,sourceFile:path.join(discovery.repository,v2Directory,row.workload.path),
      contract:row.contract,operations:row.operations,state:row.state,sourcesAndHashes:[{path:v2Directory+'/'+row.workload.path,sha256:row.workload.sha256},{path:e.fixture,sha256:e.fixtureSha256}]});
    selections.set(result,{discovery,row});return result;
  });
}

// A declared value of a Solidity type: checked against the compiler's own type
// tree and turned into the tree the editor must show. `text` is spelled as the
// backend prints a storage (Solidity/Tools/Show.lean, fmtFold): an address or an
// enum is its number, bytes and string are their bytes, a mapping its entries and
// its default.
function declaredValue(index,type,value,at){
  const leaf=text=>({text,children:[]});
  const list=(values,item)=>{const children=values.map((v,i)=>({label:'['+i+']',...item(v,i)}));return {text:'['+children.map(c=>c.text).join(', ')+']',children};};
  if(type?.nodeType==='ElementaryTypeName'){
    const name=type.typeDescriptions?.typeString;
    if(name==='bool'){unmet(typeof value==='boolean',at+' needs a boolean');return leaf(String(value));}
    if(name==='address'||name==='address payable'){unmet(decimal(value,1n<<160n),at+' needs a decimal address below 2^160');return leaf(value);}
    if(name==='bytes'||name==='string'){unmet(Array.isArray(value)&&value.every(v=>decimal(v,256n)),at+' needs a list of byte values');return list(value,leaf);}
    const word=/^(u?int|bytes)([0-9]+)$/.exec(name??'');unmet(word,at+' has unsupported type '+name);
    const bits=Number(word[2])*(word[1]==='bytes'?8:1);
    if(word[1]!=='int'){unmet(decimal(value,1n<<BigInt(bits)),at+' is out of range for '+name);return leaf(value);}
    unmet(typeof value==='string'&&/^(0|-?[1-9][0-9]*)$/.test(value)&&BigInt(value)>=-(1n<<BigInt(bits-1))&&BigInt(value)<1n<<BigInt(bits-1),at+' is out of range for '+name);return leaf(value);
  }
  if(type?.nodeType==='ArrayTypeName'){
    unmet(Array.isArray(value),at+' needs a list');
    if(type.length)unmet(type.length.nodeType==='Literal'&&String(value.length)===type.length.value,at+' needs exactly the fixed number of elements');
    return list(value,(v,i)=>declaredValue(index,type.baseType,v,at+'['+i+']'));
  }
  if(type?.nodeType==='Mapping'){
    shape(value,['entries','default'],at);unmet(Array.isArray(value.entries),at+' needs entries');
    const children=value.entries.map(entry=>{
      unmet(Array.isArray(entry)&&entry.length===2,at+' needs [key, value] entries');
      unmet(type.keyType?.nodeType==='ElementaryTypeName'&&!['bytes','string'].includes(type.keyType.typeDescriptions?.typeString),at+' has an unsupported key type');
      return {label:declaredValue(index,type.keyType,entry[0],at+' key').text,...declaredValue(index,type.valueType,entry[1],at+' value')};
    });
    unmet(new Set(children.map(c=>c.label)).size===children.length,at+' repeats a key');
    children.push({label:'_',...declaredValue(index,type.valueType,value.default,at+' default')});
    return {text:'{'+children.map(c=>c.label+': '+c.text).join(', ')+'}',children};
  }
  const target=type?.nodeType==='UserDefinedTypeName'?index.declarations.get(type.referencedDeclaration??type.pathNode?.referencedDeclaration):undefined;
  if(target?.nodeType==='EnumDefinition'){unmet(decimal(value,BigInt(target.members.length)),at+' is no member of '+target.name);return leaf(value);}
  if(target?.nodeType==='StructDefinition'){
    shape(value,target.members.map(m=>m.name),at);
    const children=target.members.map(m=>({label:m.name,...declaredValue(index,m.typeName,value[m.name],at+'.'+m.name)}));
    return {text:'{'+children.map(c=>c.label+': '+c.text).join(', ')+'}',children};
  }
  unmet(false,at+' has unsupported type '+type?.typeDescriptions?.typeString);
}
const lineage=(index,owner)=>owner.linearizedBaseContracts.map(id=>{const base=index.declarations.get(id);assert.equal(base?.nodeType,'ContractDefinition','resolved base contract required');return base;});
// The complete storage of the scenario contract, in layout order. A constant has
// its value in the source; an immutable is not storage and stays undeclared.
function storageVariables(index,owner){
  const variables=lineage(index,owner).reverse().flatMap(c=>c.nodes.filter(n=>n.nodeType==='VariableDeclaration'&&n.stateVariable&&!n.constant&&n.mutability!=='immutable'));
  for(const v of variables)unmet(v.storageLocation!=='transient','transient storage has no starting state: '+v.name);
  assert.equal(new Set(variables.map(v=>v.name)).size,variables.length,'shadowed state variables are unsupported');return variables;
}

// What an original operation does, through its modifiers and internal calls. The
// declared state covers storage, sender, value, time, balances and transfers;
// anything else that it depends on is refused, never assumed.
const builtins=new Set(['require','assert','revert','keccak256','sha256','ripemd160','ecrecover','addmod','mulmod','type']);
const memberCalls=/^t_function_(?:arraypush|arraypop|abiencode|abiencodepacked|abiencodewithselector|abiencodewithsignature|abiencodecall|abidecode|stringconcat|bytesconcat|transfer|send|barecall)_/;
function operationState(index,owner,fn){
  const bases=lineage(index,owner),visited=new Set(),storage=new Set();
  const refuse=(node,reason)=>unmet(false,reason+' at '+node.src+' of '+fn.name);
  function visit(scope){
    if(visited.has(scope))return;visited.add(scope);
    if(!scope.body)refuse(scope,'missing callable body');
    // Dispatch is exact only when no contract of the scenario overrides the target.
    for(const base of bases)for(const n of base.nodes)if((n.baseFunctions??n.baseModifiers??[]).includes(scope.id))refuse(scope,'overridden virtual target');
    if(!bases.includes(index.parents.get(scope)))refuse(scope,'target outside the scenario contract');
    for(const m of scope.modifiers??[]){const target=index.declarations.get(m.modifierName?.referencedDeclaration);if(target?.nodeType!=='ModifierDefinition')refuse(scope,'unresolved modifier effects');visit(target);}
    for(const n of index.allNodes.filter(n=>contains(index,scope,n))){
      if(n.nodeType==='InlineAssembly')refuse(n,'opaque assembly effects');
      if(n.nodeType==='NewExpression'&&n.typeName?.nodeType!=='ArrayTypeName')refuse(n,'deployment effects');
      const declaration=index.declarations.get(n.referencedDeclaration);
      if(declaration?.stateVariable&&!declaration.constant){if(declaration.mutability==='immutable')refuse(n,'undeclared immutable '+declaration.name);storage.add(declaration);}
      if(n.nodeType==='MemberAccess'){
        const context=n.expression?.typeDescriptions?.typeIdentifier;
        if(context==='t_magic_message'&&!['sender','value'].includes(n.memberName)||context==='t_magic_transaction'||context==='t_magic_block'&&n.memberName!=='timestamp')refuse(n,'undeclared ambient value '+n.memberName);
        const self=n.expression?.kind==='typeConversion'&&n.expression.arguments[0]?.typeDescriptions?.typeIdentifier?.startsWith('t_contract')&&n.expression.arguments[0].name==='this';
        if(n.memberName==='balance'&&context?.startsWith('t_address')&&!self)refuse(n,'undeclared balance of another account');
        if(context?.startsWith('t_address')&&['code','codehash','staticcall','delegatecall','callcode'].includes(n.memberName))refuse(n,'undeclared account state '+n.memberName);
      }
      if(n.nodeType!=='FunctionCall'||['typeConversion','structConstructorCall'].includes(n.kind)||n.expression?.nodeType==='NewExpression')continue;
      const callee=n.expression?.nodeType==='FunctionCallOptions'?n.expression.expression:n.expression,id=callee?.referencedDeclaration,target=index.declarations.get(id);
      if(['ErrorDefinition','EventDefinition'].includes(target?.nodeType))continue;
      if(target===undefined&&callee?.nodeType==='Identifier'&&builtins.has(callee.name)&&Number.isSafeInteger(id)&&(id<0||id>=0xffff0000))continue;
      // Data sent to an unknown account could run any code; an empty call only pays.
      if(callee?.typeDescriptions?.typeIdentifier?.startsWith('t_function_barecall_')&&!(n.arguments.length===1&&n.arguments[0].nodeType==='Literal'&&n.arguments[0].value===''))refuse(n,'call with data to an undeclared account');
      if(target===undefined&&callee?.nodeType==='MemberAccess'&&memberCalls.test(callee.typeDescriptions?.typeIdentifier??''))continue;
      if(callee?.nodeType!=='Identifier'||target?.nodeType!=='FunctionDefinition')refuse(n,'unresolved or external call effects');
      visit(target);
    }
  }
  visit(fn);return storage;
}
// v1's rule, and for an address also the receiver of a transfer: v1 counts only
// the amount, because it admits no address at all.
function operandUse(index,node,fn,parameter){
  if(meaningfulUse(index,node,fn))return true;
  const member=index.parents.get(node),call=index.parents.get(member);
  if(!parameter.typeDescriptions.typeString.startsWith('address')||member?.nodeType!=='MemberAccess'||!['transfer','send'].includes(member.memberName)||call?.nodeType!=='FunctionCall'||call.expression!==member)return false;
  for(let p=index.parents.get(call);p&&p!==fn;p=index.parents.get(p))if(['IfStatement','Conditional','WhileStatement','ForStatement','DoWhileStatement','TryStatement'].includes(p.nodeType))return false;
  return true;
}
// Whether a parameter reaches a result of the function: a returned value, contract
// storage, or a memory array that the caller passed in (H13742). It gets there by
// assignments, and by deciding a condition or loop around an assignment or return.
// The order of statements is not followed, so a value that is later overwritten
// still counts, and so does one that cancels out or whose length alone matters
// (EncodePackedLength). Refused although they may matter: a guard (require), an
// argument of another function, a write through a storage pointer or alias, push,
// and a condition that only decides a break, a continue or a return without value.
const pureCalls=new Set(['keccak256','sha256','ripemd160','addmod','mulmod']);
function reachesResult(index,fn,parameter){
  const inside=index.allNodes.filter(n=>contains(index,fn.body,n));
  const root=n=>{let element=false;while(['IndexAccess','MemberAccess'].includes(n?.nodeType)){element=true;n=n.baseExpression??n.expression;}return {id:n?.referencedDeclaration,element};};
  const targets=n=>n?.nodeType==='TupleExpression'?n.components.filter(Boolean).flatMap(targets):n?[root(n)]:[];
  const opaque=n=>n.nodeType==='FunctionCall'&&!['typeConversion','structConstructorCall'].includes(n.kind)&&
    !(n.expression?.nodeType==='Identifier'&&pureCalls.has(n.expression.name)&&!index.declarations.has(n.expression.referencedDeclaration))&&
    !/^t_function_(?:abiencode|abidecode|stringconcat|bytesconcat)/.test(n.expression?.typeDescriptions?.typeIdentifier??'')||
    ['BinaryOperation','UnaryOperation'].includes(n.nodeType)&&n.function!==undefined&&n.function!==null;
  // The variables an expression reads, except through a call that is not followed.
  const reads=e=>e?inside.filter(n=>{
    if(n.nodeType!=='Identifier'||!contains(index,e,n))return false;
    for(let p=n;p!==index.parents.get(e);p=index.parents.get(p))if(opaque(p))return false;
    return true;}).map(n=>n.referencedDeclaration):[];
  // The conditions that decide whether a statement runs.
  const conditions=n=>{const found=[];for(let child=n,p=index.parents.get(n);p&&p!==fn;child=p,p=index.parents.get(p))
    if(p.condition&&child!==p.condition&&child!==p.initializationExpression)found.push(p.condition);return found;};
  const indices=n=>{const found=[];for(;['IndexAccess','MemberAccess'].includes(n?.nodeType);n=n.baseExpression??n.expression)if(n.indexExpression)found.push(n.indexExpression);return found;};
  const paired=(l,e)=>l.nodeType==='TupleExpression'&&e.nodeType==='TupleExpression'&&l.components.length===e.components.length?l.components.map((x,i)=>[x,e.components[i]]).filter(([x])=>x):null;
  const flows=[],rebound=new Set();
  for(const n of inside){
    if(n.nodeType==='Assignment'){
      const to=targets(n.leftHandSide);
      if(n.operator==='=')for(const x of to)if(!x.element)rebound.add(x.id);
      const pairs=paired(n.leftHandSide,n.rightHandSide);
      if(pairs){for(const [l,e] of pairs)flows.push({to:targets(l),from:[e,...indices(l),...conditions(n)].flatMap(reads)});continue;}
      const from=[n.rightHandSide,...(n.leftHandSide.nodeType==='TupleExpression'?[]:indices(n.leftHandSide)),...conditions(n)].flatMap(reads);
      if(n.operator!=='=')from.push(...to.map(x=>x.id));flows.push({to,from});
    }else if(n.nodeType==='VariableDeclarationStatement'&&n.declarations.length>1&&n.initialValue?.nodeType==='TupleExpression'){
      n.declarations.forEach((d,i)=>{if(d)flows.push({to:[{id:d.id,element:false}],from:reads(n.initialValue.components[i])});});
    }else if(n.nodeType==='VariableDeclarationStatement')flows.push({to:n.declarations.filter(Boolean).map(d=>({id:d.id,element:false})),from:reads(n.initialValue)});
    else if(n.nodeType==='UnaryOperation'&&['++','--','delete'].includes(n.operator)){
      const to=targets(n.subExpression);if(n.operator==='delete')for(const x of to)if(!x.element)rebound.add(x.id);
      flows.push({to,from:[...(n.operator==='delete'?[]:to.map(x=>x.id)),...indices(n.subExpression),...conditions(n).flatMap(reads)].flatMap(x=>typeof x==='object'?reads(x):[x])});
    }else if(n.nodeType==='Return'&&(n.expression||fn.returnParameters.parameters.length))flows.push({to:[{id:'return',element:false}],from:[n.expression,...conditions(n)].flatMap(reads)});
  }
  // A parameter that is assigned as a whole no longer holds what the caller passed.
  if(rebound.has(parameter.id))return false;
  const memory=new Set(fn.parameters.parameters.filter(p=>p.storageLocation==='memory'&&!rebound.has(p.id)).map(p=>p.id));
  const results=new Set(['return',...fn.returnParameters.parameters.map(p=>p.id)]);
  const isResult=x=>results.has(x.id)||index.declarations.get(x.id)?.stateVariable===true||x.element&&memory.has(x.id);
  // A memory array that the function writes to is itself a result.
  if(memory.has(parameter.id)&&flows.some(f=>f.to.some(x=>x.element&&x.id===parameter.id)))return true;
  const reached=new Set([parameter.id]);
  for(let size=0;size!==reached.size;){size=reached.size;for(const f of flows)if(f.from.some(id=>reached.has(id)))for(const x of f.to){if(isResult(x))return true;reached.add(x.id);}}
  return false;
}
// An operand written in the call: a literal, or a literal under conversions, as
// `address(1)`, `payable(address(1))` or an enum member. It is not shown as an
// argument, so it needs no label in the editor, and it is no evidence of use.
function literalOperand(index,node){
  if(node?.nodeType==='FunctionCall'&&node.kind==='typeConversion'&&node.arguments.length===1)return literalOperand(index,node.arguments[0]);
  if(node?.nodeType==='UnaryOperation'&&node.operator==='-')return node.subExpression.nodeType==='Literal';
  if(node?.nodeType==='MemberAccess')return index.declarations.get(node.expression?.referencedDeclaration)?.nodeType==='EnumDefinition';
  return node?.nodeType==='Literal';
}
function bindWorkloadV2(selection,index){
  const saved=selections.get(selection);assert.ok(saved,'authenticated selection required');
  const {discovery,row}=saved,{main,base}=checkRow(row,discovery.baseline,discovery.repository,discovery.perf,row.workload.path.split('/')[0]);
  const byUri=new Map([main,base].map(s=>[pathToFileURL(s.file).href,s])),seen=new Set();
  for(const o of new Set(index.allNodes.map(n=>index.origins.get(n)))){
    const source=byUri.get(o?.uri);assert.ok(source,'compiler closure substitution');
    assert.equal(o.text,source.text,'compiled source snapshot mismatch');assert.equal(corpus.sha256(o.text),source.sha256,'compiled source hash mismatch');seen.add(o.uri);
  }
  assert.equal(seen.size,2,'compiler closure substitution');
  const from=(node,source)=>index.origins.get(node).uri===pathToFileURL(source.file).href;
  const owners=index.allNodes.filter(n=>n.nodeType==='ContractDefinition'&&from(n,main));
  assert.equal(owners.length,1,'the caller file must hold exactly the scenario contract');
  const owner=owners[0];assert.equal(owner.name,row.contract,'scenario contract');
  assert.ok(owner.contractKind==='contract'&&!owner.abstract,'the scenario contract must be deployable');
  const functions=owner.nodes.filter(n=>n.nodeType==='FunctionDefinition'&&n.kind==='function');
  for(const n of owner.nodes)if(['constructor','receive'].includes(n.kind))assert.ok(n.body&&!n.body.statements.length,'the constructor or receive function of the caller must be empty');
  assert.ok(owner.nodes.every(n=>functions.includes(n)||['constructor','receive'].includes(n.kind)||n.nodeType==='VariableDeclaration'&&!n.value&&!n.constant&&n.mutability!=='immutable'),'only a scenario, its caller, an empty constructor or receive function and plain state variables are supported');
  assert.deepEqual(functions.map(f=>f.name),['scenario','run'],'exactly scenario() and run() are supported');
  const [fn,caller]=functions;
  for(const f of functions)assert.ok(!f.parameters.parameters.length&&!f.returnParameters.parameters.length&&!f.modifiers.length&&!f.virtual&&!f.overrides&&['public','external'].includes(f.visibility)&&f.body,'scenario and caller are plain callable functions without parameters');
  const calls=f=>f.body.statements.map(s=>{assert.ok(s.nodeType==='ExpressionStatement'&&s.expression?.nodeType==='FunctionCall'&&!s.expression.names?.length,'only straight-line calls are supported');return s.expression;});
  const [call,...others]=calls(caller);assert.ok(call&&!others.length&&call.expression.nodeType==='Identifier'&&call.expression.referencedDeclaration===fn.id,'the caller must call exactly the scenario');

  // The declared state is complete: every storage variable, and no other name.
  const variables=storageVariables(index,owner);
  assert.deepEqual(Object.keys(row.state.storage),variables.map(v=>v.name),'the declared storage must list every state variable in layout order');
  const storage=variables.map(v=>({declaration:v,label:v.name,...declaredValue(index,v.typeName,row.state.storage[v.name],v.name)}));
  const operations=calls(fn),used=new Set(),operands=new Set();assert.equal(operations.length,row.operations.length,'unreviewed scenario calls');
  // Nothing else could be shown: the original declares no state variable at all,
  // and none of its functions and modifiers has a parameter.
  const treeOnly=!variables.length&&index.allNodes.every(n=>!from(n,base)||!n.stateVariable&&!(['FunctionDefinition','ModifierDefinition'].includes(n.nodeType)&&n.parameters.parameters.length));
  let payable=false;
  operations.forEach((operation,i)=>{
    const link=row.operations[i],callee=operation.expression,target=index.declarations.get(callee.referencedDeclaration);
    assert.ok(target?.nodeType==='FunctionDefinition'&&from(target,base),'operation must belong to the selected original fixture');
    assert.equal(index.parents.get(target).name,link.contract,'original contract');assert.equal(signature(target),link.signature,'original overload');
    assert.ok(target.body?.statements?.length,'original callable body required');
    const self=callee.nodeType==='MemberAccess'&&callee.expression?.nodeType==='Identifier'&&callee.expression.name==='this'&&!index.declarations.has(callee.expression.referencedDeclaration);
    assert.ok(callee.nodeType==='Identifier'||self,'an operation is called by name or through this');
    // Through `this` the sender is the contract itself and no value is sent.
    if(self){unmet(target.stateMutability!=='payable','payable operation through this');unmet(row.state.transaction.msgSender===row.state.transaction.selfAddress,'an operation through this is sent by the contract itself');}
    payable||=target.stateMutability==='payable';
    const parameters=target.parameters.parameters;
    operation.arguments.forEach((a,position)=>{
      const variable=a.nodeType==='Identifier'?index.declarations.get(a.referencedDeclaration):undefined,parameter=parameters[position];
      if(!variable){unmet(literalOperand(index,a),'an operand is a literal or a declared state variable of the caller');return;}
      unmet(variable.stateVariable&&index.parents.get(variable)===owner,'an operand is a literal or a declared state variable of the caller');
      const plain=p=>p.typeDescriptions.typeString.replace(/ (?:storage ref|memory|calldata|storage pointer)$/,'');
      unmet(plain(variable)===plain(parameter),'unsupported operand transformation');
      unmet(index.allNodes.some(n=>n.nodeType==='Identifier'&&n.referencedDeclaration===parameter.id&&contains(index,target.body,n)&&operandUse(index,n,target,parameter))||reachesResult(index,target,parameter),'ignored or guard-only original argument '+parameter.name);
      used.add(variable);operands.add(variable);
    });
    const touched=operationState(index,owner,target);touched.forEach(v=>used.add(v));
    unmet(treeOnly||touched.size||operation.arguments.some(a=>operands.has(index.declarations.get(a.referencedDeclaration))),'operation '+link.signature+' uses no declared storage');
  });
  // A variable of the caller exists only to be an operand.
  for(const v of variables)if(index.parents.get(v)===owner)unmet(operands.has(v),'unused caller variable '+v.name);
  assert.ok(treeOnly||used.size,'the operations use no declared storage');
  assert.equal(fn.stateMutability==='payable',payable,'the scenario is payable exactly when an operation is');
  unmet(payable||row.state.transaction.msgValue==='0','value sent to a scenario that is not payable');
  return {version:2,fn,call,parent:owner,signature:signature(fn),arguments:[],storage,treeOnly,used:[...used].map(v=>v.name),selection,
    counterexample:{arguments:[],initialStorage:storage.map(s=>s.label+' = '+s.text).join('; '),transaction:{...row.state.transaction,ext:[]},
      initialLedger:row.state.ledger.map(e=>({...e})),initialBalance:row.state.balance}};
}
// The structural effect check alone is not authenticated workload admission.
module.exports={discoverWorkloadsV2,selectWorkloadsV2,bindWorkloadV2,declaredValue,storageVariables,operationState,literalOperand,reachesResult};
