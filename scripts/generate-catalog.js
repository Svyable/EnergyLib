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
function buildCatalog(sources,receipts,meta,sourceCommit){
 const theorems=[];
 for(const file of Object.keys(sources).sort()){
  const hash=blobHash(sources[file]);
  for(const d of declarations(sources[file])){
   const m=meta[d.name]||{};
   const receipt=receipts.find(r=>r.source===file&&r.blobSha===hash&&
       r.theoremNames.includes(d.name)&&r.status==='kernel-replay-passed');
   const evidence=receipt?{proofCommit:receipt.proofCommit,workflowRun:receipt.workflowRun,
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
 const catalog=buildCatalog(sources,receipts,meta,sourceCommit);
 fs.writeFileSync(out,JSON.stringify(catalog,null,2)+'\n');
 console.log('Catalog:',catalog.counts.discovered,'discovered,',catalog.counts.verified,'exact-receipt verified');
}
if(require.main===module)main();
module.exports={blobHash,stripComments,declarations,buildCatalog};
