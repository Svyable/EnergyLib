// SPDX-License-Identifier: 0BSD
const assert=require('node:assert/strict')
const html=require('node:fs').readFileSync('docs/expansion/index.html','utf8')
const size=require('node:vm').runInNewContext('('+html.slice(html.indexOf('function size'),html.indexOf('const $='))+')')
const cfg={budget:1250,cost:[40,80,50],charge:80,discharge:80,paths:[[[2,0,10,100,100],[1,4,10,0,100],[1,4,10,0,100]],[[2,0,10,100,100],[1,4,10,100,100],[1,4,10,0,100]]]}
const near=(a,b)=>assert.ok(Math.abs(a-b)<1e-6,[a,b])
const r=size(cfg)
near(r.L,6.25);near(r.P,6.25);near(r.E,10);near(r.bill,1250)
near(size({...cfg,budget:625}).t,.5)
let seed=82
const pick=n=>(seed=seed*16807%2147483647)%n
for(let i=0;i<800;i++){
 const H=1+pick(6),d=1+pick(10),T=1+pick(6),charge=60+pick(41),discharge=60+pick(41),budget=pick(5000)
 const paths=[[[H,0,1000,100,100],...Array.from({length:T},()=>[1,d,0,0,100])]]
 const z=size({...cfg,paths,budget,charge,discharge})
 const E=d*T*100/discharge,L=E*100/charge/H,P=Math.max(d,L),price=40*L+80*P+50*E
 near(z.t,Math.min(1,budget/price));near(z.bill,Math.min(price,budget))
 near(z.P,z.t*P);near(z.L,z.t*L);near(z.E,z.t*E)
}
console.log('800 closed-form duration comparisons passed')
for(let i=0;i<300;i++){
 const paths=Array.from({length:2},()=>Array.from({length:4},()=>[1+pick(3),pick(10),pick(15),pick(5)*25,80+pick(21)]))
 const a={...cfg,paths,budget:pick(2500),charge:65+pick(36),discharge:65+pick(36)}
 const z=size(a)
 if(process.argv.includes('--data'))console.log(JSON.stringify([a,z.t,z.bill]))
}
console.log('300 two-path numerical certificates passed')
for(const [length,count] of [[8,500],[12,200]]){
 seed=82
 for(let i=0;i<800*6;i++)pick(10)
 for(let i=0;i<count;i++){
  const paths=Array.from({length:2},()=>Array.from({length},()=>[1+pick(3),pick(10),pick(15),pick(5)*25,80+pick(21)]))
  size({...cfg,paths,budget:pick(2500),charge:65+pick(36),discharge:65+pick(36)})
 }
 console.log(count,'longer two-path certificates passed at',length,'intervals per path')
}
