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

test('local replay receipt is distinguished from hosted build and bound to source, pins and audit',()=>{
 const evidencePath='docs/receipts/local-replay.md',pins={'lean-toolchain':'leanprover/lean4:v4.36.0\n',[evidencePath]:'Local named audit and replay output'};
 const local={...receipt,localEvidence:{kind:'local-kernel-replay',status:'kernel-replay-passed',path:evidencePath,blobSha:blobHash(pins[evidencePath])},
  pinBlobs:{'lean-toolchain':blobHash(pins['lean-toolchain'])}};
 const good=buildCatalog({[file]:original},[local],{},sha,pins);
 assert.equal(good.counts.verified,1);
 assert.equal(good.theorems[0].evidence.localReplayUrl,'https://github.com/Svyable/EnergyLib/blob/'+sha+'/'+evidencePath);
 assert.equal(good.theorems[0].evidence.workflowRun,1);
 for(const bad of [{}, {...pins,'lean-toolchain':'changed'}, {...pins,[evidencePath]:'changed'}])
  assert.equal(buildCatalog({[file]:original},[local],{},sha,bad).counts.verified,0);
 assert.equal(buildCatalog({[file]:original+'\n'},[local],{},sha,pins).counts.verified,0);
});
