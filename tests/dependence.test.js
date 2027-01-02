// SPDX-License-Identifier: 0BSD
'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {study,mass,reserve}=require('../docs/dependence/solve.js');
const near=(a,b)=>assert.ok(Math.abs(a-b)<1e-9,a+' vs '+b);
const sum=v=>v.reduce((x,y)=>x+y,0);
test('the displayed joint laws keep both marginals and attain the range',()=>{
  const A=[[.3,0,.2,.5],[.25,.25,.25,.25],[1,0,0,0],[.05,.15,.5,.3]];
  for(const a of A)for(const b of A)for(let D=-1;D<9;D++){
    const w=[0,1,1,4],s=[0,2,3,3],r=study(a,b,w,s,D);
    for(const P of [r.ind,r.bad,r.good]){
      P.forEach((row,i)=>{assert.ok(row.every(v=>v>=0));near(sum(row),a[i]);});
      b.forEach((y,j)=>near(sum(P.map(row=>row[j])),y));
    }
    near(mass(r.bad,r.short),r.worst);near(mass(r.good,r.short),r.best);
    assert.ok(r.best<=r.independent+1e-9&&r.independent<=r.worst+1e-9);
    assert.ok(r.worst<=r.rule+1e-9);assert.ok(r.eue<=r.split+1e-9);
  }
});
test('one hundred equal levels give 0.91 percent, 13 percent and the rule',()=>{
  const e=Array(100).fill(.01),l=e.map((_,i)=>i),r=study(e,e,l,l,13);
  near(r.independent,.0091);near(r.worst,.13);assert.ok(r.rule<.135);
  assert.deepEqual(reserve(e,e,l,l,13,.01),{independent:0,sure:12});
  assert.deepEqual(reserve(e,e,l,l,0,.01),{independent:0,sure:0});
});
test('the Lean audit and catalog cover every dependence declaration',()=>{
  const {declarations,stripComments}=require('../scripts/generate-catalog');
  const metadata=JSON.parse(fs.readFileSync('docs/theorem-metadata.json','utf8'));
  const audit=fs.readFileSync('tests/DependenceAudit.lean','utf8');
  const checked=Array.from(audit.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]);
  const expected=[],dir='EnergyLib/Reliability/Dependence/';
  for(const file of fs.readdirSync(dir)){
    const code=fs.readFileSync(dir+file,'utf8');
    for(const {name} of declarations(code)){expected.push(name);assert.ok(metadata[name]?.statement,name);}
    for(const [,name] of stripComments(code).matchAll(/^(?:@\[reducible\] )?(?:def|abbrev|structure) (\S+)/gm))
      expected.push('EnergyLib.Reliability.Dependence.'+name);
  }
  assert.deepEqual(checked.sort(),expected.sort());
});
