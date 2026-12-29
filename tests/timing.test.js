// SPDX-License-Identifier: 0BSD
const assert=require('node:assert/strict')
const optimize=Function(require('node:fs').readFileSync('docs/timing/index.html','utf8').split('<script>')[1].split('const $=')[0]+';return optimize')()
module.exports=optimize
if(require.main===module){
let count=0
for(const [b,q] of [[0,0],[10,6],[20,4],[25,0],[25,25],[21,4.42],[20,0],[25,6.25]])
for(const N of [1,6,8,24,60,120])for(const H of [0,5,8]){
 const z=optimize([b,q,10,8,H,100,500,10,N,Math.min(N-1,5),0,2])
 for(const r of z.rows){
  assert.ok(r.num*z.best.den>=z.best.num*r.den)
  assert.ok(Math.abs((r.x+r.y)*100+r.fee+r.emergency-r.cost)<1e-7)
  assert.ok(r.delay<=N && r.x>=0 && r.y>=0)
  count++
 }
}
const a=optimize([20,4,10,8,8,100,500,10,24,5,0,2])
assert.equal(a.best.n,3)
assert.equal(a.best.listen,5)
assert.equal(a.rows.find(r=>r.listen===5&&r.n===19).cost,1000)
console.log(count,'schedule checks passed')
}
