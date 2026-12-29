// SPDX-License-Identifier: 0BSD
const assert=require('node:assert/strict'),fs=require('node:fs')
const html=fs.readFileSync('docs/correlated/index.html','utf8')
const analyze=require('node:vm').runInNewContext('('+html.slice(html.indexOf('function analyze'),html.indexOf('const $='))+')')
const near=(x,y)=>assert.ok(Math.abs(x-y)<1e-8)
let n=0
// Enumerate eight-outcome histograms of twelve equally weighted observations.
function visit(left,k,B,Q,V){
 if(k<8){
  const u=k.toString(2).split('1').length-1
  for(let i=0;i<=left;i++)visit(left-i,k+1,B+i*u,Q+i*u*(u-1)/2,V+i*(u>=2))
 }else if(!left&&B<=18){
  const a=analyze([100*B/36,100*Q/36,5,8,8,100,500,25],.5)
  assert.ok(a.best.vote<=V/12+1e-9&&V/12<=a.worst.vote+1e-9)
  for(const {mass:[z,x,y,t],vote} of [a.best,a.worst]){
   near(z+x+y+t,1);near(x+2*y+3*t,B/12);near(y+3*t,Q/12);near(vote,y+t)
  }
  n++
 }
}
visit(12,0,0,0,0)
const a=analyze([10,6,0,8,8,100,500,25],0)
near(a.single,425);near(a.best.total,315);near(a.worst.total,635)
assert.throws(()=>analyze([10,11,0,8,8,100,500,25],0))
console.log(n,'joint histograms and endpoint witnesses passed')
