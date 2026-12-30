// SPDX-License-Identifier: 0BSD
const assert=require('node:assert/strict')
const html=require('node:fs').readFileSync('docs/warningcapital/index.html','utf8')
const solve=require('node:vm').runInNewContext('('+html.slice(html.indexOf('function solve'),html.indexOf('const $='))+')')
let cases=0
for(let a=0;a<=10;a++)for(let b=0;b<=10;b++)for(let h=0;h<=21;h++)for(const p of [0,1,5,9])for(const r of [0,1,5,9]){
 const z=solve([a,b,h,p,r,1])
 let blind=Infinity,told=Infinity
 for(let x=0;x<=a;x++)for(let y=0;y<=b;y++){
  if(a-x<=h&&b-y<=h)told=Math.min(told,p*x+r*y)
  for(let u=0;u<=h;u++)if(x+u>=a&&y+h-u>=b)blind=Math.min(blind,p*x+r*y)
 }
 assert.equal(z.early,told);assert.equal(z.late,blind)
 assert.equal(z.premium,Math.min(p,r)*Math.max(0,Math.min(a,b,h,a+b-h)))
 assert.ok(z.blindRoute[0]+z.blindRoute[1]<=h)
 assert.equal(z.blindBackup[0]+z.blindRoute[0],a)
 assert.equal(z.blindBackup[1]+z.blindRoute[1],b)
 cases++
}
console.log(cases,'independent allocation comparisons passed')
