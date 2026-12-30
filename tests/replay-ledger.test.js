// SPDX-License-Identifier: 0BSD
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {blobHash,buildCatalog}=require('../scripts/generate-catalog');

test('published replay inputs cover the full local closure when their source and pins match',()=>{
 const receipts=JSON.parse(fs.readFileSync('proof-receipts.json','utf8')).filter(r=>r.replayInputs);
 assert.ok(receipts.length>0);
 for(const receipt of receipts){
  const {sourceBlobs,pinBlobs}=receipt.replayInputs;
  assert.equal(sourceBlobs[receipt.source],receipt.blobSha);
  const read=hashes=>Object.fromEntries(Object.keys(hashes).filter(p=>fs.existsSync(p)).map(p=>[p,fs.readFileSync(p,'utf8')]));
  const files=read(sourceBlobs),pins=read(pinBlobs);
  const same=(hashes,actual)=>Object.entries(hashes).every(([p,h])=>p in actual&&blobHash(actual[p])===h);
  const current=same(sourceBlobs,files)&&same(pinBlobs,pins);
  const out=buildCatalog(files,[receipt],{},'c'.repeat(40),pins);
  const checked=out.theorems.filter(t=>t.evidence).map(t=>t.name).sort();
  assert.deepEqual(checked,current?[...receipt.theoremNames].sort():[],receipt.source);
 }
});

test('changing a shared import invalidates every dependent receipt across the real catalog',()=>{
 const receipts=JSON.parse(fs.readFileSync('proof-receipts.json','utf8'));
 const entries=receipts.filter(r=>r.replayInputs);
 const files={},pins={};
 for(const r of entries)for(const [kind,dict] of [['sourceBlobs',files],['pinBlobs',pins]]){
  for(const path of Object.keys(r.replayInputs[kind])){
   if(!(path in dict)&&fs.existsSync(path))dict[path]=fs.readFileSync(path,'utf8');
  }
 }
 const checked=(src,pin)=>buildCatalog(src,receipts,{},'a'.repeat(40),pin).theorems.filter(t=>t.evidence);
 const baseline=checked(files,pins);
 const key=t=>t.source+'@'+t.evidence.sourceBlob+'@'+t.evidence.proofCommit;
 const lookup=new Map(entries.map(r=>[r.source+'@'+r.blobSha+'@'+r.proofCommit,r]));
 const boundRows=baseline.filter(t=>lookup.has(key(t)));
 for(const input of [...Object.keys(files),...Object.keys(pins)]){
  const change=dict=>({...dict,[input]:dict[input]+'\n'});
  const after=checked(input in files?change(files):files,input in pins?change(pins):pins);
  const visible=new Set(after.map(t=>t.name));
  for(const t of boundRows){
   const {sourceBlobs,pinBlobs}=lookup.get(key(t)).replayInputs;
   const affected=input in sourceBlobs||input in pinBlobs;
   assert.equal(visible.has(t.name),!affected,input+' → '+t.name);
  }
 }
});
