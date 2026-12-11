'use strict';
// Offline structural provenance checks. Git-bound local bytes are authenticated
// against corpusRevision; remote revision-to-byte binding remains an external
// retrieval claim, even when a fixture and a declared hash agree.
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const {openProof,blobOid}=require('./git-corpus.cjs');
const prefix='Solidity/Examples/Benchmark/';
const adjacentInput=prefix+'Defi/StakingPool.lean';
const solkeyRepository='https://github.com/SolidiKeY/solkey';
const ownRepository='https://github.com/SolidiKeY/solidity-lean';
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
function validate(manifest,root,fixtureRoot){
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
  const expected=proof.inventory(prefix,'.lean').sort();
  assert.ok(expected.length,'Frozen Git corpus must not be empty');
  const current=files(path.join(root,prefix),'.lean').map(f=>path.relative(root,f).split(path.sep).join('/')).sort();
  assert.deepEqual(current,expected,'Current corpus must exactly match frozen Git inventory');
  assert.ok(Array.isArray(manifest.inputs)&&manifest.inputs.length,'Corpus manifest needs every original input');
  for(const entry of manifest.inputs)object(entry,'Corpus input');
  assert.deepEqual(manifest.inputs.map(e=>e.input).sort(),expected,'Manifest must retain every original input exactly once');
  const fixtureNames=new Set(),unresolved=[],externalRetrievalClaims=[],openObligations=[];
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
    const inputBytes=boundBytes(entry.input),inputText=inputBytes.toString('utf8');
    assert.equal(sha256(inputBytes),entry.inputSha256,'Original input digest mismatch: '+entry.input);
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
      assert.ok(inputText.includes(entry.source.path),'Tracked candidate must be named by checked input');
    }else if(entry.source.url!==undefined){
      shape(entry.source,['repository','revision','path','sha256','url','trackedCandidate'],[],'Historical source');
      assert.equal(entry.source.repository,solkeyRepository,'Historical source repository must be Solkey');
      const raw='https://raw.githubusercontent.com/SolidiKeY/solkey/'+entry.source.revision+'/'+entry.source.path;
      const blob=entry.source.repository+'/blob/'+entry.source.revision+'/'+entry.source.path;
      assert.equal(entry.source.url,raw,'Historical URL must canonically bind immutable repository/revision/path');
      assert.ok(inputText.includes(blob)||inputText.includes(raw),'Historical source must match an actual checked-input citation');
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
          assert.ok(inputText.includes(row.text),'Narrative provenance must occur in checked input');
        }else if(['input-citation','cited-url-unverified'].includes(row.kind)){
          shape(row,['kind','url'],row.kind==='input-citation'?['inputLine']:[],'Citation provenance');text(row.url,'Citation URL');
          assert.ok(/^https?:\/\//.test(row.url)&&inputText.includes(row.url),'Citation must occur in checked input');
          if(row.inputLine!==undefined){assert.ok(Number.isSafeInteger(row.inputLine)&&row.inputLine>0,'Citation line must be positive');assert.ok(inputText.split('\n')[row.inputLine-1]?.includes(row.url),'Citation line must contain its URL');}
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
          assert.ok(inputText.includes('solc_import "'+path.posix.basename(row.path)+'"'),'Checked input must import adjacent AST');
          const header=JSON.parse(bytes).header;assert.equal(header?.sourceSha256,entry.source.sha256,'Adjacent AST must identify source bytes');assert.equal(header?.source,entry.source.path,'Adjacent AST must identify source path');
        }else assert.fail('Unsupported provenance kind: '+row.kind);
      }
    }else{
      shape(entry.provenance,['basis','urls','moduleNarrative'],[],'Local provenance');
      text(entry.provenance.basis,'Provenance basis');text(entry.provenance.moduleNarrative,'Module narrative');
      assert.ok(inputText.includes(entry.provenance.moduleNarrative),'Module narrative must occur in checked input');
      assert.ok(Array.isArray(entry.provenance.urls),'Provenance URLs must be an array');
      for(const url of entry.provenance.urls)assert.ok(typeof url==='string'&&/^https?:\/\//.test(url)&&inputText.includes(url),'Provenance URL must occur in checked input');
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
  assert.deepEqual([...fixtureNames].sort(),physical,'Physical Solidity fixtures must exactly match declared workload mappings');
  return {inputs:manifest.inputs.length,physicalFixtures:fixtureNames.size,unresolved,openObligations,externalRetrievalClaims,originalCoverageComplete:unresolved.length===0};
}
function loadManifest(fixtureRoot){
  const manifest=JSON.parse(fs.readFileSync(inside(fixtureRoot,'corpus-manifest.json'),'utf8'));
  shape(manifest,['schemaVersion','corpusRevision','disposition','fragments','gitProof'],[],'Corpus index');
  text(manifest.disposition,'Corpus disposition');
  assert.ok(Array.isArray(manifest.fragments)&&manifest.fragments.length,'Corpus index needs fragments');
  assert.equal(new Set(manifest.fragments).size,manifest.fragments.length,'Duplicate corpus fragment');
  const inputs=[];
  for(const file of manifest.fragments){
    relativeFile(file,'Corpus fragment path');
    assert.ok(file.startsWith('corpus/')&&file.endsWith('.json'),'Corpus fragment must stay in corpus directory');
    const rows=JSON.parse(fs.readFileSync(inside(fixtureRoot,file),'utf8'));
    assert.ok(Array.isArray(rows)&&rows.length,'Corpus fragment must contain inputs');
    inputs.push(...rows);
  }
  const physical=files(path.join(fixtureRoot,'corpus'),'.json').map(f=>path.relative(fixtureRoot,f).split(path.sep).join('/')).sort();
  assert.deepEqual([...manifest.fragments].sort(),physical,'Corpus fragments must exactly match declared index');
  return {...manifest,inputs};
}
function requireOriginals(result){
  assert.equal(result.unresolved.length,0,'Original corpus equivalence remains UNVERIFIABLE; reconstruction is not acceptance');
  assert.equal(result.physicalFixtures,result.inputs,'Every original input requires a physical workload');
}
if(require.main===module){
  try{
    const root=path.resolve(__dirname,'../../..');
    const result=validate(loadManifest(__dirname),root,__dirname);
    console.log(JSON.stringify(result,null,2));
    if(process.argv.includes('--require-originals'))requireOriginals(result);
  }catch(error){console.error(error.message);process.exitCode=1;}
}
module.exports={sha256,validate,requireOriginals,loadManifest};
