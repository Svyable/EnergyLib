// SPDX-License-Identifier: 0BSD
const fs=require('node:fs'), vm=require('node:vm'), assert=require('node:assert/strict')
const page=fs.readFileSync('docs/corridor/index.html','utf8')
const solve=vm.runInNewContext('('+page.slice(page.indexOf('function solve('),page.indexOf('function add('))+')')
function feasible([w,e,k],x,y){
 for(let f=-k;f<=k;f++) if(w+f<=x&&e-f<=y)return true
 return false
}
const rows=[]
for(let w=-2;w<=4;w++)for(let e=-2;e<=4;e++)for(let k=0;k<=3;k++)rows.push([w,e,k])
for(const a of rows)for(const b of rows){
 const s=solve([a,b])
 assert.equal(s.x+s.y,s.total)
 for(const c of s.cases){
  const f=c.westToEast
  assert.ok(Math.abs(f)<=c.lineLimit&&c.westNet+f<=s.x&&c.eastNet-f<=s.y)
  for(let g=1-Math.abs(f);g<Math.abs(f);g++)
   assert.ok(c.westNet+g>s.x||c.eastNet-g>s.y)
 }
 for(let t=0;t<=9;t++)for(let x=0;x<=t;x++){
  const brute=feasible(a,x,t-x)&&feasible(b,x,t-x)
  assert.equal(brute,t>=s.total&&x>=s.west&&t-x>=s.east)
 }
}
assert.equal(solve([[-20,20,5]]).total,15)
assert.equal(solve([[40,0,5],[0,40,5]]).total,70)
console.log(rows.length**2,'paired outages, 55 placements each')
