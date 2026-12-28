// SPDX-License-Identifier: 0BSD
const assert=require('node:assert/strict')
const html=require('node:fs').readFileSync('docs/grid/index.html','utf8')
const plan=require('node:vm').runInNewContext('(()=>{'+html.slice(html.indexOf('function plan('),html.indexOf('const $='))+';return plan})()')
function test(plan,assert){
 const cases=[]
 for(let a=-2;a<=4;a++)for(let b=-2;b<=4;b++)for(let k=0;k<=3;k++)cases.push({d:[a,b],L:[[0,k],[k,0]]})
 for(const s of cases)for(const t of cases){
  const p=plan([s,t],[1,1])
  let best=Infinity,equal=Infinity
  for(let x=0;x<=8;x++)for(let y=0;y<=8;y++){
   if([s,t].every(({d:[a,b],L})=>{
    for(let f=-L[0][1];f<=L[0][1];f++)if(a+f<=x&&b-f<=y)return true
    return false
   })){
    best=Math.min(best,x+y)
    equal=Math.min(equal,Math.max(x,y))
   }
  }
  assert.equal(p.bill,best*p.den)
  let half=0
  while(![s,t].every(({d:[a,b],L})=>{
   for(let f=-2*L[0][1];f<=2*L[0][1];f++)if(2*a+f<=half&&2*b-f<=half)return true
   return false
  }))half++
  assert.equal(2*p.worst.gap,half*p.worst.size)
  assert.equal(Math.ceil(half/2),equal)
 }
 const fraction=[0,1,2].map(i=>{
  const d=[0,0,0],L=d.map(()=>[0,0,0]);d[i]=1;d[(i+2)%3]=-1
  L[(i+1)%3][i]=1;return {d,L}
 })
 const half=plan(fraction,[1,1,1])
 assert.equal(half.bill/half.den,1.5)
 const cut=plan([{d:[-12,0,6,6],L:[[0,12,0,0],[0,0,4,0],[0,0,0,12],[0,0,12,0]]}],[1,1,1,2])
 assert.equal(cut.worst.mask,12)
 assert.equal(cut.bill/cut.den,8)
 let seed=82
 const rnd=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return Math.floor(n*seed/4294967296)}
 for(let run=0;run<350;run++){
  const n=2+run%7,c=Array.from({length:n},()=>rnd(10000))
  const states=Array.from({length:1+run%12},()=>({d:c.map(()=>rnd(19999)-9999),L:c.map((_,i)=>c.map((_,j)=>i===j||rnd(3)?0:rnd(10000)))}))
  const {den,x,flows,priced,bill,worst}=plan(states,c)
  let lower=0
  for(const cut of priced){
   const {d,L}=states[cut.w],G=cut.group
   const gap=G.reduce((s,i)=>s+d[i]-L.reduce((u,row,j)=>u+(G.includes(j)?0:row[i]),0),0)
   lower+=cut.price*gap
  }
  assert.equal(lower,bill)
  assert.equal(bill,c.reduce((s,v,i)=>s+v*x[i],0))
  assert.equal(bill*worst.size<=worst.gap*den*c.reduce((a,b)=>a+b,0),true)
  for(let i=0;i<n;i++){
   assert.equal(priced.reduce((s,g)=>s+(g.group.includes(i)?g.price:0),0)<=den*c[i],true)
   for(let w=0;w<states.length;w++){
    const f=flows[w],{L,d}=states[w]
    let supply=x[i]
    for(let j=0;j<n;j++){
     assert.equal(f[i][j]>=0&&f[i][j]<=den*L[i][j],true)
     supply+=f[j][i]-f[i][j]
    }
    assert.equal(supply>=d[i]*den,true)
   }
  }
 }
}
test(plan,assert)
console.log('38416 two-site comparisons, fractional and hidden-cut examples, 350 network certificates passed')
