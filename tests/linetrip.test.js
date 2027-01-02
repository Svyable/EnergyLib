// SPDX-License-Identifier: 0BSD
'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {flow,redundancy,energy}=require('../docs/linetrip/solve.js');
const near=(a,b)=>assert.ok(Math.abs(a-b)<1e-8,a+' vs '+b);
const ends=[[0,1],[1,3],[0,2],[2,3],[1,2]];
test('redundancy always totals the loop count and sets the outage stress',()=>{
  for(let c=0;c<4**5;c++){
    const lines=ends.map(([i,j],k)=>[i,j,[.5,1,2,4][Math.floor(c/4**k)%4]]);
    const inj=[100,0,0,-100],base=flow(4,lines,inj),red=redundancy(4,lines);
    near(red.reduce((s,r)=>s+r,0),2);
    assert.ok(Math.min(...red)<=2/5+1e-9);
    lines.forEach(([, ,x],k)=>{
      const after=flow(4,lines,inj,k);
      near(after[k],0);
      near(energy(lines,after)-energy(lines,base),x*base[k]**2/red[k]);
    });
  }
});
test('a new line cuts delivery from 10 to 6, and a bridge has no alternative',()=>{
  const tri=[[0,1,1],[1,2,1],[0,2,1]];
  flow(3,tri,[6,0,-6]).forEach((v,k)=>near(v,[2,2,4][k]));
  flow(3,tri,[10,0,-10],2).forEach((v,k)=>near(v,[10,10,0][k]));
  assert.equal(flow(2,[[0,1,1]],[1,-1],0),null);
});
test('the named Lean audit and catalog cover every line outage declaration',()=>{
  const fs=require('node:fs');
  const {declarations,stripComments}=require('../scripts/generate-catalog');
  const metadata=JSON.parse(fs.readFileSync('docs/theorem-metadata.json','utf8'));
  const audit=fs.readFileSync('tests/KirchhoffAudit.lean','utf8');
  const checked=Array.from(audit.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]);
  const expected=[],dir='EnergyLib/Grid/Kirchhoff/';
  for(const file of fs.readdirSync(dir)){
    const code=fs.readFileSync(dir+file,'utf8'),source=stripComments(code);
    const scope=source.match(/^namespace (\S+)$/m)[1];
    for(const {name} of declarations(code)){expected.push(name);assert.ok(metadata[name]?.statement,name);}
    for(const [,name] of source.matchAll(/^(?:def|abbrev|structure) (\S+)/gm))expected.push(scope+'.'+name);
  }
  assert.deepEqual(checked.sort(),expected.sort());
});
