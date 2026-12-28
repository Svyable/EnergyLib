// SPDX-License-Identifier: 0BSD
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {solve,parse}=require('../docs/storage.js');
test('sharp three-period capacity and cyclic closure',()=>{
  assert.deepEqual(solve([2n,-5n,3n],0n),{
    prefixes:[0n,2n,-3n,0n],lo:-3n,hi:2n,capacity:5n,initial:3n,
    states:[3n,5n,0n,3n],total:0n
  });
});
test('reserve shifts both capacity and initial energy',()=>{
  const x=solve([2n,-5n,3n],7n);
  assert.equal(x.capacity,12n);assert.equal(x.initial,10n);
  assert.deepEqual(x.states,[10n,12n,7n,10n]);
});
test('zero and noncyclic cases',()=>{
  assert.deepEqual(solve([0n],2n).states,[2n,2n]);
  assert.equal(solve([1n,2n],0n).total,3n);
  assert.equal(solve([-1n,-2n],0n).initial,3n);
});
test('input controls',()=>{
  assert.deepEqual(parse('2, -5; +3','7'),{net:[2n,-5n,3n],reserve:7n});
  for (const bad of ['','1.2','nan','1e3','9999999999999']) assert.throws(()=>parse(bad,'0'));
  assert.throws(()=>parse('1','-1'));
});
test('exhaustive finite optimum using brute feasible state checks',()=>{
  let count=0;
  for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)for(let d=-2;d<=2;d++){
    const net=[a,b,c,d].map(BigInt);const reserve=1n;const x=solve(net,reserve);
    assert.ok(x.states.every(v=>v>=reserve&&v<=x.capacity));
    let brute=null;
    for(let cap=reserve;cap<=reserve+8n;cap++){
      let ok=false;
      for(let initial=reserve;initial<=cap;initial++){
        let s=initial; let feasible=true;
        for(const inc of net){s+=inc;if(s<reserve||s>cap)feasible=false;}
        if(feasible){ok=true;break;}
      }
      if(ok){brute=cap;break;}
    }
    assert.equal(x.capacity,brute);count++;
  }
  assert.equal(count,625);
});
