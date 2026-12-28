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
