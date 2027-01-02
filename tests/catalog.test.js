// SPDX-License-Identifier: 0BSD
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {blobHash,declarations,buildCatalog}=require('../scripts/generate-catalog');
const original='namespace EnergyLib.X\n/- theorem hidden : True := by trivial -/\nnoncomputable section\n@[simp] theorem first : True := by trivial\nprivate theorem internal : True := by trivial\nend\nend EnergyLib.X\n';
const file='EnergyLib/X.lean';
const sha='1111111111111111111111111111111111111111';
const receipt={source:file,blobSha:blobHash(original),proofCommit:sha,workflowRun:1,leanJob:2,
 theoremNames:['EnergyLib.X.first'],status:'kernel-replay-passed'};
test('exact declaration discovery ignores comments and private declarations',()=>{
 assert.deepEqual(declarations(original),[{name:'EnergyLib.X.first',line:4}]);
});
test('an exact content-bound receipt is shown with its proof pin',()=>{
 const c=buildCatalog({[file]:original},[receipt],{},sha);
 assert.deepEqual(c.counts,{discovered:1,verified:1});assert.equal(c.theorems[0].evidence.proofCommit,sha);
});
test('new theorem and all stale same-file receipts are discovered, not silently verified',()=>{
 const changed=original.replace('end EnergyLib.X','theorem second : True := by trivial\nend EnergyLib.X');
 const c=buildCatalog({[file]:changed},[receipt],{},sha);
 assert.deepEqual(c.counts,{discovered:2,verified:0});assert.ok(c.theorems.every(t=>t.status==='discovered'));
});
test('another file can be new while unchanged receipt remains exact',()=>{
 const c=buildCatalog({[file]:original,'EnergyLib/Y.lean':'namespace EnergyLib.Y\ntheorem other : True := by trivial\nend EnergyLib.Y\n'},[receipt],{},sha);
 assert.deepEqual(c.counts,{discovered:2,verified:1});
});
test('external replay preserves the donor source, pins the client and rejects stale evidence',()=>{
 const r={...receipt,workflowRepo:'Svyable/matheconlib',workflowCommit:'a'.repeat(40)};
 const generate=(source,entry)=>buildCatalog({[file]:source},[entry],{},'b'.repeat(40)).theorems[0];
 const t=generate(original,r);
 assert.equal(t.evidence.workflowRepo,r.workflowRepo);
 assert.equal(t.evidence.workflowCommit,r.workflowCommit);
 assert.ok(t.sourceUrl.startsWith('https://github.com/Svyable/EnergyLib/blob/'+sha+'/'));
 assert.equal(generate(original+'\n',r).evidence,null);
 assert.throws(()=>generate(original,{...r,workflowCommit:''}),/Invalid external/);
 assert.throws(()=>generate(original,{...r,workflowRepo:'other/project'}),/Invalid external/);
});


test('landed carbon and heat-pump receipt overlays are bound to exact theorem-only source',()=>{
 const fs=require('node:fs');
 const files=['EnergyLib/Storage/CarbonShift.lean','EnergyLib/Storage/HeatPump.lean'];
 const ledger=JSON.parse(fs.readFileSync('proof-receipts.json','utf8'));
 // Check the original standalone evidence in isolation, then replay the
 // same assertions with the current input-bound records and all dependencies.
 const records=ledger.filter(r=>!Object.hasOwn(r,'replayInputs'));
 const metadata=JSON.parse(fs.readFileSync('docs/theorem-metadata.json','utf8'));
 const source=Object.fromEntries(files.map(p=>[p,fs.readFileSync(p,'utf8')]));
 const expected=[12,10];
 for(const [i,p] of files.entries()){
  const rs=records.filter(r=>r.source===p&&r.blobSha===blobHash(source[p]));
  assert.equal(rs.length,1,p);
  assert.equal(rs[0].theoremNames.length,expected[i],p);
  assert.deepEqual(rs[0].theoremNames.slice().sort(),declarations(source[p]).map(d=>d.name).sort(),p);
  for(const n of rs[0].theoremNames)assert.ok(metadata[n]?.statement,n);
 }
 const c=buildCatalog(source,records,metadata,sha);
 assert.deepEqual(c.counts,{discovered:22,verified:22});
 assert.ok(c.theorems.every(t=>t.status==='kernel-replay-passed'));
 const stale=buildCatalog({...source,[files[0]]:source[files[0]]+'\n'},records,metadata,sha);
 assert.deepEqual(stale.counts,{discovered:22,verified:10});

 const inputs={...source},pins={};
 for(const [i,p] of files.entries()){
  const rs=ledger.filter(r=>r.source===p&&r.blobSha===blobHash(source[p])&&r.replayInputs);
  assert.ok(rs.length>0,p);
  assert.equal(new Set(rs.map(r=>r.proofCommit)).size,rs.length,p);
  for(const entry of rs){
   assert.equal(entry.theoremNames.length,expected[i],p);
   assert.deepEqual([...entry.theoremNames].sort(),declarations(source[p]).map(d=>d.name).sort(),p);
   for(const path of Object.keys(entry.replayInputs.sourceBlobs))inputs[path]=fs.readFileSync(path,'utf8');
   for(const path of Object.keys(entry.replayInputs.pinBlobs))pins[path]=fs.readFileSync(path,'utf8');
  }
 }
 const active=src=>buildCatalog(src,ledger,metadata,sha,pins).theorems
  .filter(t=>files.includes(t.source)&&t.evidence);
 const current=active(inputs);
 assert.equal(current.length,22);
 assert.ok(current.every(t=>ledger.some(r=>r.source===t.source&&r.replayInputs&&
   r.proofCommit===t.evidence.proofCommit)));
 assert.equal(active({...inputs,[files[0]]:inputs[files[0]]+'\n'}).length,10);
 assert.equal(buildCatalog(inputs,ledger,metadata,sha,{}).theorems
   .filter(t=>files.includes(t.source)&&t.evidence).length,0);
});

test('firm supply evidence follows all local imports and both pins',()=>{
 const fs=require('node:fs');
 const read=p=>fs.readFileSync(p,'utf8');
 const files=['FirmSurplus','SplitSurplus','SurplusLP'].map(f=>'EnergyLib/Storage/'+f+'.lean');
 const ledger=JSON.parse(read('proof-receipts.json'));
 const meta=JSON.parse(read('docs/theorem-metadata.json'));
 const sources={},pins={};
 for(const path of files){
  const row=ledger.find(r=>r.source===path && r.blobSha===blobHash(read(path)) && r.replayInputs);
  assert.ok(row,path);
  for(const p of Object.keys(row.replayInputs.sourceBlobs))sources[p]=read(p);
  for(const p of Object.keys(row.replayInputs.pinBlobs))pins[p]=read(p);
 }
 const active=(src,env)=>buildCatalog(src,ledger,meta,sha,env).theorems
  .filter(t=>files.includes(t.source)&&t.evidence);
 const current=active(sources,pins);
 assert.equal(current.length,24);
 assert.ok(current.every(t=>meta[t.name]?.statement));
 for(const p of Object.keys(sources)){
  const rest=p===files[1]?17:p===files[2]?20:0;
  assert.equal(active({...sources,[p]:sources[p]+'\n'},pins).length,rest,p);
 }
 for(const p of ['lean-toolchain','lakefile.toml']){
  assert.equal(active(sources,{...pins,[p]:pins[p]+'\n'}).length,0,p);
 }
});
