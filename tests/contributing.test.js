// SPDX-License-Identifier: 0BSD
'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const tasks=JSON.parse(fs.readFileSync('docs/tasks.json','utf8')).tasks;
test('contributor guide points at real starter tasks',()=>{
 const guide=fs.readFileSync('CONTRIBUTING.md','utf8');
 const page=fs.readFileSync('docs/tasks/index.html','utf8');
 const existing=new Map(tasks.map(t=>[t.id,t]));
 for(const id of ['E041','E054','E056','E093']){
  assert.equal(existing.get(id)?.difficulty,'starter',id);
  assert.deepEqual(existing.get(id)?.dependencies,[],id);
  assert.ok(guide.includes('tasks/#'+id),id);
  assert.ok(page.includes('href="#'+id+'"'),id);
 }
 assert.equal(new Set(tasks.map(t=>t.id)).size,100);
 assert.ok(page.includes('CONTRIBUTING.md'));
});
test('proof and documentation paths are explicitly separate',()=>{
 const guide=fs.readFileSync('CONTRIBUTING.md','utf8');
 assert.match(guide,/Contribute without installing Lean/);
 assert.match(guide,/definition receipt is\s+not a theorem receipt/i);
 assert.match(guide,/leanchecker --fresh/);
 assert.match(guide,/proof-receipts\.json/);
 assert.match(guide,/A claim\s+is advisory coordination/);
 assert.ok(fs.existsSync('.github/pull_request_template.md'));
 assert.ok(fs.existsSync('.github/ISSUE_TEMPLATE/task-proposal.md'));
});
