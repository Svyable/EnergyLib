// SPDX-License-Identifier: 0BSD
const assert=require('node:assert/strict')
const html=require('node:fs').readFileSync('docs/noisy/index.html','utf8')
const solve=require('node:vm').runInNewContext('('+html.slice(html.indexOf('function solve'),html.indexOf('const $='))+')')
let cases=0
for(let D=1;D<=5;D++)for(let K=0;K<=D;K++)for(let c of [0,3,6,12])for(let b of [0,10,30,50])for(let s of [0,20,40]){
 const p=5,V=20
 const out=solve([D,K,p,V,c,b,s,5,2,1])
 for(const offer of out.offers){
  let best=Infinity,hard=Infinity
  for(let h=0;h<=K;h++)for(let x=0;x<=D;x++)for(let y=0;y<=D;y++)for(let u=0;u<=h;u++)for(let v=0;v<=h;v++){
   const a=Math.max(0,D-x-u)+Math.max(0,D-y-h+v)
   const z=Math.max(0,D-x-v)+Math.max(0,D-y-h+u)
   const bill=p*(x+y)+c*h+offer.fee
   const q=(1-offer.e)*a+offer.e*z
   best=Math.min(best,bill+V*q/2)
   if(!q)hard=Math.min(hard,bill)
  }
  assert.ok(Math.abs(best-offer.total)<1e-7)
  assert.equal(hard,out.safe.find(o=>o.label===offer.label).total)
  cases++
 }
}
console.log(cases,'independent expected and guaranteed allocation comparisons passed')
console.log(solve([8,8,100,500,30,10,2,0,150,25]).best)
