// SPDX-License-Identifier: 0BSD
'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const repo='https://github.com/Svyable/EnergyLib';
const blobHash=content=>crypto.createHash('sha1').update('blob '+Buffer.byteLength(content)+'\0').update(content).digest('hex');
function stripComments(input){
 let out='',depth=0,line=false;
 for(let i=0;i<input.length;i++){
  const c=input[i],n=input[i+1];
  if(c==='\n'){out+='\n';line=false;continue}
  if(line){out+=' ';continue}
  if(c==='/'&&n==='-'){depth++;out+='  ';i++;continue}
  if(depth&&c==='-'&&n==='/'){depth--;out+='  ';i++;continue}
  if(depth){out+=' ';continue}
  if(c==='-'&&n==='-'){line=true;out+='  ';i++;continue}
  out+=c;
 }
 return out;
}
function declarations(source){
 const scopes=[],out=[];
 stripComments(source).split('\n').forEach((line,i)=>{
  const s=line.trim();
  let m=s.match(/^namespace\s+([\w.'\u0080-\uFFFF]+)/u);
  if(m){scopes.push({name:m[1],namespace:true});return}
  if(/^(?:noncomputable\s+)?section(?:\s|$)/.test(s)){scopes.push({name:'',namespace:false});return}
  if(/^end(?:\s|$)/.test(s)){scopes.pop();return}
  const t=s.replace(/^(?:@\[[^\]]*\]\s*)+/,'');
  m=t.match(/^(?:public\s+|protected\s+)?(?:theorem|lemma)\s+([^\s:(\[{]+)/u);
  if(m){
   const prefix=scopes.filter(x=>x.namespace).map(x=>x.name).join('.');
   out.push({name:prefix?prefix+'.'+m[1]:m[1],line:i+1});
  }
 });
 return out;
}
// Record the repository's one-import-per-line Lean headers, including
// imports in dependencies. Return null on missing inputs, never a partial map.
function replayInputs(sources,pins,root){
 const sourceBlobs={},pinBlobs={};
 for(const file of ['lean-toolchain','lakefile.toml']){
  if(!Object.hasOwn(pins,file))return null;
  pinBlobs[file]=blobHash(pins[file]);
 }
 const todo=[root];
 while(todo.length){
  const file=todo.pop();
  if(Object.hasOwn(sourceBlobs,file))continue;
  if(!Object.hasOwn(sources,file))return null;
  sourceBlobs[file]=blobHash(sources[file]);
  const imports=stripComments(sources[file]).matchAll(/^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?(EnergyLib(?:\.\w+)*)\b/gm);
  for(const m of imports)todo.push(m[1].replaceAll('.','/')+'.lean');
 }
 return {sourceBlobs,pinBlobs};
}

function matchesInputs(receipt,sources,pins){
 if(!Object.hasOwn(receipt,'replayInputs'))return true;
 const expected=receipt.replayInputs,actual=replayInputs(sources,pins,receipt.source);
 if(!expected?.sourceBlobs||!expected.pinBlobs||!actual)return false;
 return ['sourceBlobs','pinBlobs'].every(group=>
  Object.keys(expected[group]).length===Object.keys(actual[group]).length&&
  Object.entries(actual[group]).every(([file,sha])=>expected[group][file]===sha));
}
function buildCatalog(sources,receipts,meta,sourceCommit,pins={}){
 // Once a source blob has a dependency-bound record, a stale import must
 // not silently fall back to an older record for that same blob.
 const key=r=>r.source+'@'+r.blobSha;
 const bound=new Set(receipts.filter(r=>Object.hasOwn(r,'replayInputs')).map(key));
 const current=receipts.filter(r=>(Object.hasOwn(r,'replayInputs')||!bound.has(key(r)))&&matchesInputs(r,sources,pins));
 const theorems=[];
 for(const file of Object.keys(sources).sort()){
  const hash=blobHash(sources[file]);
  for(const d of declarations(sources[file])){
   const m=meta[d.name]||{};
   const receipt=current.find(r=>r.source===file&&r.blobSha===hash&&
       r.theoremNames.includes(d.name)&&r.status==='kernel-replay-passed');
   if(receipt?.workflowRepo && (receipt.workflowRepo!=='Svyable/matheconlib' ||
      !/^[0-9a-f]{40}$/.test(receipt.workflowCommit||''))) throw Error('Invalid external replay provenance');
   const evidence=receipt?{...(receipt.workflowRepo?{workflowRepo:receipt.workflowRepo,workflowCommit:receipt.workflowCommit}:{}),proofCommit:receipt.proofCommit,workflowRun:receipt.workflowRun,
       leanJob:receipt.leanJob,demoJob:receipt.demoJob,sourceBlob:hash}:null;
   const ref=evidence?evidence.proofCommit:sourceCommit;
   theorems.push({...d,source:file,sourceUrl:repo+'/blob/'+ref+'/'+file+'#L'+d.line,
       family:m.family||'Unclassified',statement:m.statement||'Discovered public theorem; no authored summary yet.',
       status:receipt?'kernel-replay-passed':'discovered',evidence});
  }
 }
 return {schemaVersion:1,sourceCommit,counts:{discovered:theorems.length,
   verified:theorems.filter(t=>t.evidence).length},theorems};
}
function buildDefinitionInventory(sources,tasks,receipt,pinFiles,sourceCommit){
 const seen=new Set(), out=[];
 let closure=receipt?.status==='kernel-checked-definition'&&/^[0-9a-f]{40}$/.test(receipt?.proofCommit??'')&&Object.keys(receipt?.sourceBlobs??{}).length>0&&Object.keys(receipt?.pinBlobs??{}).length>0;
 if(closure) for(const [file,hash] of Object.entries(receipt.sourceBlobs)) if(!(file in sources)||blobHash(sources[file])!==hash)closure=false;
 if(closure) for(const [file,hash] of Object.entries(receipt.pinBlobs)) if(!(file in pinFiles)||blobHash(pinFiles[file])!==hash)closure=false;
 for(const t of tasks){
   const file=t.module.replaceAll('.','/')+'.lean';
   if(seen.has(t.declaration))throw Error('Duplicate definition: '+t.declaration);seen.add(t.declaration);
   const source=sources[file];if(!source||!t.declaration.startsWith(t.module+'.'))throw Error('Missing definition module: '+file);
   const local=t.declaration.slice(t.module.length+1);
   const lines=stripComments(source).split('\n');
   if(!lines.some(l=>l.trim()==='namespace '+t.module))throw Error('Missing declaration namespace: '+t.declaration);
   const hits=lines.map((l,i)=>({l,i})).filter(({l})=>l.trim().split(/\s+/)[0]==='def'&&l.trim().split(/\s+/)[1]===local);
   if(hits.length!==1)throw Error('Missing/ambiguous task declaration: '+t.declaration);
   const line=hits[0].i+1;
   const checked=Boolean(closure&&receipt.names.includes(t.declaration)&&receipt.sourceBlobs[file]===blobHash(source));
   out.push({name:t.declaration,module:t.module,kind:'def',source:file,line,taskId:t.id,sourceUrl:repo+'/blob/'+sourceCommit+'/'+file+'#L'+line,status:checked?'kernel-checked-definition':'source-only',evidence:checked?{proofCommit:receipt.proofCommit,workflowRun:receipt.workflowRun,leanJob:receipt.leanJob,sourceBlob:receipt.sourceBlobs[file],scope:'definition'}:null});
 }
 return out;
}
function walk(dir){
 return fs.readdirSync(dir,{withFileTypes:true}).flatMap(e=>{
  const p=path.join(dir,e.name);return e.isDirectory()?walk(p):e.isFile()&&p.endsWith('.lean')?[p]:[];
 });
}
function main(){
 const out=process.argv[2];const sourceCommit=process.argv[3]||process.env.GITHUB_SHA;
 if(!out||!sourceCommit||!(/^[0-9a-f]{40}$/.test(sourceCommit)))throw Error('Usage: generate-catalog.js OUTPUT SOURCE_COMMIT');
 const sources=Object.fromEntries(walk('EnergyLib').map(file=>[file.replaceAll(path.sep,'/'),fs.readFileSync(file,'utf8')]));
 const receipts=JSON.parse(fs.readFileSync('proof-receipts.json','utf8'));
 const meta=JSON.parse(fs.readFileSync('docs/theorem-metadata.json','utf8'));
 const tasks=JSON.parse(fs.readFileSync('docs/tasks.json','utf8')).tasks;
 const definitionReceipt=JSON.parse(fs.readFileSync('docs/definition-receipts.json','utf8'));
 const pinFiles=Object.fromEntries(Object.keys(definitionReceipt.pinBlobs).flatMap(p=>fs.existsSync(p)?[[p,fs.readFileSync(p,'utf8')]]:[]));
 const catalog=buildCatalog(sources,receipts,meta,sourceCommit,pinFiles);
 catalog.definitions=buildDefinitionInventory(sources,tasks,definitionReceipt,pinFiles,sourceCommit);
 catalog.definitionCounts={discovered:catalog.definitions.length,checked:catalog.definitions.filter(d=>d.evidence).length};
 fs.writeFileSync(out,JSON.stringify(catalog,null,2)+'\n');
 console.log('Catalog:',catalog.counts.discovered,'discovered,',catalog.counts.verified,'exact-receipt verified');
}
if(require.main===module)main();
module.exports={blobHash,stripComments,declarations,buildCatalog,buildDefinitionInventory,replayInputs};
