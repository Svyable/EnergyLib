// SPDX-License-Identifier: 0BSD
const assert=require('node:assert/strict')
const html=require('node:fs').readFileSync('docs/line/index.html','utf8')
const analyze=require('node:vm').runInNewContext('(()=>{'+html.slice(html.indexOf('function analyze('),html.indexOf('const $='))+';return analyze})()')
// Independent three-site feasibility test. Enumerate integer edge flows directly,
// with no invocation of the cut formula or the calculator's routing routine.
function local({d,L},t){
 let best=Infinity
 for(let f=-L[1][0];f<=L[0][1]+t;f++)
 for(let g=-L[2][0];g<=L[0][2];g++)
 for(let h=-L[2][1];h<=L[1][2];h++)
  if(d[0]+f+g<=0 && d[2]-g-h<=0)best=Math.min(best,Math.max(0,d[1]-f+h))
 return best
}
let seed=82
function rand(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return Math.floor(n*seed/4294967296)}
let blocked=0,feasible=0
for(let run=0;run<3000;run++){
 const states=Array.from({length:1+rand(3)},()=>({
  d:[rand(9)-5,rand(10)-2,rand(9)-5],
  L:[0,1,2].map(i=>[0,1,2].map(j=>i===j?0:rand(4)))
 }))
 const p=rand(11),q=rand(11),F=rand(15),K=rand(8),trial=rand(9)
 const z=analyze(states,0,1,p,q,F,K,trial)
 const needs=Array.from({length:10},(_,t)=>Math.max(...states.map(s=>local(s,t))))
 if(!Number.isFinite(needs[0])){
  assert.ok(z.blocked);assert.ok(needs.every(s=>s===Infinity));blocked++;continue
 }
 feasible++
 assert.ok(!z.blocked)
 assert.equal(z.base,needs[0]);assert.equal(z.quote.storage,needs[trial])
 const bills=needs.slice(0,K+1).map((s,t)=>p*s+q*t+(t?F:0))
 assert.equal(z.choice.bill,Math.min(...bills))
 assert.equal(z.choice.storage,needs[z.choice.add])
 for(let t=0;t<needs.length;t++){
  assert.equal(needs[0]-needs[t],Math.min(t,z.expiry))
  if(p>0)assert.equal(p*(needs[0]-needs[t])===p*t,t<=z.expiry)
 }
 assert.equal(z.choice.saving>0,q<p&&F<(p-q)*Math.min(K,z.expiry))
}
console.log({blocked,feasible})
