// SPDX-License-Identifier: 0BSD
'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const { schemaVersion, library, tasks }=require('../docs/tasks.json');
test('100 unique open community tasks mapped to actual source definitions',()=>{
  assert.equal(schemaVersion,1); assert.equal(library,'EnergyLib'); assert.equal(tasks.length,100);
  const ids=new Set(),names=new Set(), families=new Map();
  for(const [i,t] of tasks.entries()){
    assert.equal(t.id,'E'+String(i+1).padStart(3,'0')); assert(!ids.has(t.id)); ids.add(t.id);
    assert(!names.has(t.declaration)); names.add(t.declaration);
    assert.equal(t.status,'open');assert(['starter','intermediate','advanced'].includes(t.difficulty));
    assert(t.title&&t.description&&t.statement&&t.acceptance.length>=3);assert(Array.isArray(t.dependencies));
    const source=fs.readFileSync(t.module.replaceAll('.','/')+'.lean','utf8');
    const local=t.declaration.slice(t.module.length+1);
    assert(t.declaration.startsWith(t.module+'.'));
    assert(source.includes('namespace '+t.module));
    assert(new RegExp('^def '+local+'\\s','m').test(source),t.declaration);
    assert(fs.readFileSync('EnergyLib/Foundations.lean','utf8').includes('public import '+t.module));
    families.set(t.family,(families.get(t.family)||0)+1);
    for(const d of t.dependencies) assert(ids.has(d)&&d!==t.id,'missing or forward dependency '+d);
  }
  assert(fs.readFileSync('EnergyLib.lean','utf8').includes('import EnergyLib.Foundations'));assert.equal(families.size,10);assert([...families.values()].every(n=>n===10));
  for(const [f,n] of families){const source=fs.readFileSync('EnergyLib/Foundations/'+f+'.lean','utf8');assert.equal((source.match(/^def /gm)||[]).length,n);}
});
test('home, task page and data links exist',()=>{
  assert(fs.readFileSync('docs/index.html','utf8').includes('href="tasks/"'));
  const page=fs.readFileSync('docs/tasks/index.html','utf8');
  assert(page.includes('../tasks.json'));assert(page.includes('tasks.v1.js'));assert(fs.existsSync('docs/tasks/tasks.v1.js'));
});
