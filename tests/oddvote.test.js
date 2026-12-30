// SPDX-License-Identifier: 0BSD
const assert=require('node:assert/strict'),fs=require('node:fs')
const html=fs.readFileSync('docs/oddvote/index.html','utf8')
const solve=require('node:vm').runInNewContext('('+html.slice(html.indexOf('function optimize'),html.indexOf('const $='))+')')
let count=0,seed=82
const random=n=>(seed=seed*16807%2147483647)%n
for(let i=0;i<600;i++){
 const b=random(2501),q=random(b+1)
 const a=i===0?[20,4,0,8,8,100,500,10]:[b/100,q/100,random(51),8,8,100,500,5+random(26)],r=solve(a)
 for(const z of r.rows){
  const [A,L,C,J]=z.poly
  for(let j=0n;j<=BigInt(z.n);j++)assert.ok(A+L*j+C*j*j>=(2n*j>BigInt(z.n)?J:0n))
  assert.ok(r.best.cost<=z.cost+1e-7)
  count++
 }
 assert.ok(r.lowerBound>r.best.cost)
 if(process.argv.includes('--lp')&&i<60)console.log(JSON.stringify([a,r.stop,r.rows.map(z=>[z.n,z.vote,z.cost]),r.best.n]))
}
assert.equal(solve([20,4,0,8,8,100,500,10]).best.n,19)
console.log(count,'quadratic price checks passed')
