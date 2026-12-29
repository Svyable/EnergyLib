// SPDX-License-Identifier: 0BSD
const assert=require('node:assert/strict')
const solve=Function(require('fs').readFileSync('docs/listen/index.html','utf8').split('<script>')[1].split('const $=')[0]+';return solve')()
const near=(a,b)=>assert.ok(Math.abs(a-b)<1e-7,[a,b])
const z=solve([8,1,100,40,2,50,50,0])
near(z.root.value,135);near(z.fixed,180);near(z.root.samples,1.5)
assert.equal(z.root.children[1].node.action,'Listen')
assert.equal(z.root.children[0].node.action,'Dispatch')
// Exhaustive two-sample strategies, using joint probabilities, no posterior recursion.
// At each first observation choose East, West, or wait and map each last sign to a site.
let count=0
for(const P of [0,10,25,50,73,100])for(const E of [0,20,50,100])
for(const B of [0,8,30,50])for(const C of [0,20,40,180,400]){
 const a=solve([8,1,100,C,2,P,E,B])
 const branches=[[],[],[]],both=[0,0]
 for(let site=0;site<2;site++){
  const prior=site?1-P/100:P/100
  both[site]=800*(1-prior)
  for(let first=0;first<3;first++)for(let last=0;last<2;last++){
   const mass=prior*(first===2?E/100:(1-E/100)*(site===first?1-B/100:B/100))*(site===last?1-B/100:B/100)
   for(let action=0;action<6;action++){
    const dest=action<2?action:((action-2)>>last)&1
    const t=action<2?1:2
    branches[first][action]=(branches[first][action]||0)+mass*(t*C+100*(t/2+(dest===site?0:8-t)))
   }
  }
 }
 let opt=Math.min(...both),fixed=[opt,Infinity,Infinity]
 for(let i=0;i<6;i++)for(let j=0;j<6;j++)for(let k=0;k<6;k++){
  const v=branches[0][i]+branches[1][j]+branches[2][k]
  opt=Math.min(opt,v)
  if(Math.max(i,j,k)<2)fixed[1]=Math.min(fixed[1],v)
  if(Math.min(i,j,k)>=2)fixed[2]=Math.min(fixed[2],v)
  count++
 }
 near(opt,a.root.value)
 fixed.forEach((f,i)=>near(f,a.root.fixed[i]))
}
console.log(count,'contingent strategies passed across 480 scenarios')
