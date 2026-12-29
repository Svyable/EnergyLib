// SPDX-License-Identifier: 0BSD
// Exercise the actual inline script with a minimal in-memory table.
const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict')
const html=fs.readFileSync('docs/reserve/index.html','utf8')
const fields={},table={rows:[],replaceChildren(){this.rows=[]},get children(){return this.rows},
 insertRow(){const row={cells:Array.from({length:5},()=>({firstChild:{}}))};this.rows.push(row);return row}}
const document={getElementById:id=>fields[id]??={},querySelector:q=>q==='tbody'?table:{},
 querySelectorAll:()=>[fields.extra,...table.rows.flatMap(r=>r.cells.slice(1,4).map(c=>c.firstChild))]}
const env={document}
vm.runInNewContext(html.split('<script>')[1].split('</script>')[0],env)
function check(v){env.calc();assert.equal(fields.result.textContent,v)}
check('15 kW')
fields.extra.value=5;check('20 kW')
env.preset(1);check('0 kW');assert.match(fields.bound.textContent,/50 kW/)
fields.extra.value=71;check('—');assert.equal(fields.save.disabled,true)
let count=0
for(let z=0;z<=10;z++)for(let d=0;d<=10;d++)for(let a=0;a<=10;a++)for(let c=0;c<=a;c++)for(let e=0;e<=a-c;e++){
 table.replaceChildren();fields.extra.value=e;env.add(d,a,c);env.add(z,10,10-e)
 let r=0
 while(!(d<=a-c-e+r && z<=r))r++
 check(r+' kW');count++
}
console.log(count,'paired scenarios passed')

let file,clicked=false
env.Blob=Blob
env.URL={createObjectURL:b=>{file=b;return 'blob:local'},revokeObjectURL:()=>{}}
env.setTimeout=f=>f()
document.createElement=()=>({click(){clicked=true}})
env.preset(0)
fields.save.onclick()
assert.ok(clicked)
file.text().then(s=>{
 const report=JSON.parse(s)
 assert.equal(report.minimumReserve,15)
 assert.deepEqual(report.cases.map(x=>x.reserve),[15,11,0])
 assert.equal(report.extraLoss,0)
 console.log('Brief payload passed')
})
