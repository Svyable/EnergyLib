// SPDX-License-Identifier: 0BSD
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {blobHash,buildCatalog,replayInputs}=require('../scripts/generate-catalog');

test('a replay depends on all local imports including indirect ones and both pins',()=>{
 const a='EnergyLib/A.lean',b='EnergyLib/B.lean',c='EnergyLib/C.lean';
 const files={
  [a]:'module\npublic import EnergyLib.B\nnamespace Demo\ntheorem result : True := by trivial\nend Demo\n',
  [b]:'module\nimport EnergyLib.C\n',
  [c]:'module\n/- import EnergyLib.NoSuchImport -/\n'
 };
 const pins={'lean-toolchain':'toolchain','lakefile.toml':'deps'};
 const hashes=obj=>Object.fromEntries(Object.entries(obj).map(([k,v])=>[k,blobHash(v)]));
 const entry={source:a,blobSha:blobHash(files[a]),status:'kernel-replay-passed',
   theoremNames:['Demo.result'],proofCommit:'a'.repeat(40),
   replayInputs:{sourceBlobs:hashes(files),pinBlobs:hashes(pins)}};
 const count=(src=files,pin=pins,r=entry)=>buildCatalog(src,[r],{},'b'.repeat(40),pin).counts.verified;
 assert.equal(count(),1);
 for(const file of [a,b,c])assert.equal(count({...files,[file]:files[file]+' '}),0);
 for(const file in pins)assert.equal(count(files,{...pins,[file]:'edited'}),0);
 assert.equal(count({[a]:files[a],[b]:files[b]}),0);
 assert.equal(count(files,{}),0);
 assert.equal(count(files,pins,{...entry,replayInputs:null}),0);
 const legacy={...entry};
 delete legacy.replayInputs;
 assert.equal(buildCatalog(files,[legacy],{},'a'.repeat(40)).counts.verified,1);
 assert.equal(buildCatalog(files,[legacy,entry],{},'a'.repeat(40),{}).counts.verified,0);
 const incomplete=structuredClone(entry);
 delete incomplete.replayInputs.sourceBlobs[c];
 assert.equal(count(files,pins,incomplete),0);
 assert.equal(count({...files,'EnergyLib/Unrelated.lean':'module\n'}),1);
});

test('the public import reaches every catalog source under EnergyLib',()=>{
 const paths=['EnergyLib.lean',...fs.readdirSync('EnergyLib',{recursive:true})
   .filter(p=>p.endsWith('.lean')).map(p=>'EnergyLib/'+p.replaceAll('\\','/'))];
 const read=names=>Object.fromEntries(names.map(p=>[p,fs.readFileSync(p,'utf8')]));
 const sources=read(paths),pins=read(['lean-toolchain','lakefile.toml']);
 const inputs=replayInputs(sources,pins,'EnergyLib.lean');
 assert.ok(inputs);
 assert.deepEqual(Object.keys(inputs.sourceBlobs).sort(),paths.sort());
 assert.equal(replayInputs(sources,{},'EnergyLib.lean'),null);
 assert.equal(replayInputs(sources,pins,'EnergyLib/Missing.lean'),null);
});
