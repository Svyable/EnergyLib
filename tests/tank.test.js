// SPDX-License-Identifier: 0BSD
// Exact checks of the Tank Desk model, including the examples proved in Lean.
const assert=require('node:assert/strict')
const script=require('node:fs').readFileSync('docs/tank/index.html','utf8').split('<script>')[1].split('/* ---- page ---- */')[0]
const {frac,mul,UNITS,size,plan,farm,sunCurve}=Function(script+';return {frac,mul,UNITS,size,plan,farm,sunCurve}')()
const big=xs=>xs.map(BigInt)

// EnergyLib.Storage.one_day_misses_midnight and midday_forever_iff: one day says 1, the answer is 2.
const mid=size(big([1,1,1]),big([0,3,0]))
assert.deepEqual([mid.works,mid.oneDay,mid.gap,mid.from,mid.to],[true,1n,2n,2,4])
// EnergyLib.SolarLift.acre_inch_eq_gallons and gallonsPerKwh_anchor.
assert.deepEqual(UNITS.us.field,[6272640n,231n])
assert.ok(318165n*UNITS.us.lift[1]<UNITS.us.lift[0]&&UNITS.us.lift[0]<318166n*UNITS.us.lift[1])
// SolarTank.example_sunLift: 36 m, 50 % pump, 2.941995 m² of 20 % panel at 1 kW/m² for one hour lifts exactly 3 m³.
const lift=mul([2941995n,1000000n],[1n,5n],UNITS.metric.lift,[1n,2n],[1n,36n])
assert.equal(lift[0],3n*lift[1])
// SolarTank.example_tankDraw: 0.8 m³ of crop need at 80 % is a draw of 1 m³ (0.08 mm on 1 ha).
const v={need:frac('1.92'),area:frac('1'),apply:frac('80'),head:frac('36'),pump:frac('50'),array:frac('1'),hours:24,start:0,sun:Array(24).fill([1n,1n])}
const f=farm(v,'metric');assert.equal(f.draw[7],f.den)

// Every plan is legal and repeats, and the two-day answer matches 6-day brute force on random days.
let seed=7;const rnd=n=>(seed=(seed*48271)%2147483647)%n
let checked=0,misses=0
for(let t=0;t<20000;t++){
 const day=1+rnd(6),draw=Array.from({length:day},()=>BigInt(rnd(5))),lift=Array.from({length:day},()=>BigInt(rnd(3)*rnd(5)))
 const z=size(draw,lift)
 let worst=0n
 for(let i=0;i<day;i++){let s=0n;for(let k=i;k<6*day;k++){s+=draw[k%day]-lift[k%day];if(s>worst)worst=s}}
 if(!z.works){let s=0n;for(let k=0;k<day;k++)s+=draw[k]-lift[k];assert.ok(s>0n);continue}
 assert.equal(z.gap,worst)
 let run=0n;for(let k=z.from;k<z.to;k++)run+=draw[k%day]-lift[k%day]
 assert.equal(run,z.gap);assert.ok(z.to-z.from<=day&&z.from<=day)
 const rows=plan(draw,lift,z.gap)
 assert.equal(rows[0].start,rows[day-1].end)
 for(const r of rows){assert.ok(r.pumped>=0n&&r.pumped<=r.lift&&r.end>=0n&&r.end<=z.gap);assert.equal(r.start+r.pumped-r.draw,r.end)}
 if(z.gap>0n)assert.ok(rows.some(r=>r.end===0n))   // the bound is attained
 if(z.oneDay<z.gap)misses++
 checked++
}
assert.ok(misses>100)
// The generated sun curve adds up exactly.
for(const [a,b,t] of [[6,19,5500],[5,21,7250],[8,16,2000],[6,7,333]])assert.equal(sunCurve(a,b,t).reduce((x,y)=>x+y,0),t)
for(const bad of ['','-1','1e3','.5','1.2345678','NaN','1,000'])assert.equal(frac(bad),null)
console.log('Tank Desk:',checked,'repeating days checked,',misses,'where one day alone undersizes the tank')
