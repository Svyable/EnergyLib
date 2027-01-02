// SPDX-License-Identifier: 0BSD
'use strict';
const {test}=require('node:test');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {miss,operate,certify,hedge}=require('../docs/foresight/solve.js');
test('thresholds are the first lengths that pass the exact tests',()=>{
  for(let G=1;G<=12;G++)for(let p=0;p<=5;p++)for(let q=0;q<=5;q++){
    const H=operate(G,p,q),W=certify(G,p,q);
    if(p+q===0)assert.equal(H,Infinity);
    else{assert.equal(miss(G,p,q,H),0);if(H>0)assert.ok(miss(G,p,q,H-1)>0);}
    if(Math.min(p,q)===0)assert.equal(W,Infinity);
    else{assert.ok(G<=Math.min(p,q)*(W+1));if(W>0)assert.ok(G>Math.min(p,q)*W);assert.ok(H<=W);}
  }
  assert.equal(operate(8,2,2),1);assert.equal(certify(8,2,2),3);
  assert.equal(operate(0.6,0.1,0.2),1);
});
test('the hedge level leaves each future at most the price',()=>{
  for(let G=1;G<=12;G++)for(let p=0;p<=5;p++)for(let q=0;q<=5;q++)for(let H=0;H<6;H++){
    const x=hedge(G,p,q,H),e=miss(G,p,q,H);
    assert.ok(G-Math.min(G,x+p*(H+1))<=e+1e-9);
    assert.ok(Math.max(0,x-q*(H+1))<=e+1e-9);
  }
});
test('the Lean audit and catalog cover every foresight declaration',()=>{
  const {declarations,stripComments}=require('../scripts/generate-catalog');
  const metadata=JSON.parse(fs.readFileSync('docs/theorem-metadata.json','utf8'));
  const audit=fs.readFileSync('tests/ForesightAudit.lean','utf8');
  const checked=Array.from(audit.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]);
  const expected=[],dir='EnergyLib/Dispatch/Foresight/';
  for(const file of fs.readdirSync(dir)){
    const code=fs.readFileSync(dir+file,'utf8');
    for(const {name} of declarations(code)){expected.push(name);assert.ok(metadata[name]?.statement,name);}
    for(const [,name] of stripComments(code).matchAll(/^(?:def|abbrev|structure) (\S+)/gm))
      expected.push('EnergyLib.Dispatch.Foresight.'+name);
  }
  assert.deepEqual(checked.sort(),expected.sort());
});
