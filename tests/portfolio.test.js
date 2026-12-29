// SPDX-License-Identifier: 0BSD
const fs=require('node:fs'),assert=require('node:assert/strict')
const src=fs.readFileSync('docs/portfolio/index.html','utf8')
const solve=require('node:vm').runInNewContext('('+src.slice(src.indexOf('function solve'),src.indexOf('const $='))+')')
const base=[480,8,6,6,20,30,100,120,100]
let seed=101
const pick=n=>(seed=seed*16807%2147483647)%n
for(let k=0;k<2000;k++){
 const a=k?[pick(2000),pick(20),...Array.from({length:2},()=>1+pick(12)),...Array.from({length:4},()=>1+pick(180)),pick(101)]:base
 const [B,H,W,E,L,R,P,Q,s]=a,r=solve(a)
 if(!k)console.log(r.z,r.p,r.spent)
 // Independent knapsack at fixed service. Import the higher saving first.
 function cost(t){
  let h=H,c=t*(W*P+E*Q)
  for(const [v,w] of [[P-L,t*W],[s?Q-100*R/s:0,t*E]].sort((x,y)=>y[0]-x[0])){
   const u=Math.min(h,w);c-=Math.max(v,0)*u;h-=u
  }
  return c
 }
 let lo=0,hi=1
 for(let i=0;i<55;i++){let t=(lo+hi)/2;if(cost(t)<=B)lo=t;else hi=t}
 assert.ok(Math.abs(lo-r.z[0])<1e-7)
 const alt=solve([B+100,...a.slice(1)])
 assert.ok(alt.z[0]<=r.z[0]+100*r.p[0]+1e-7)
}
console.log('2000 independent dispatch comparisons and sensitivity checks passed')
