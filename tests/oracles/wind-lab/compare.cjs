// SPDX-License-Identifier: 0BSD
'use strict';
const {reference,withinRound}=require('./reference.cjs');
const assert=require('node:assert/strict');
const fs=require('node:fs');
const vm=require('node:vm');
function check(view,j,mode){
  const r=reference(j,mode), t=id=>view[id].textContent;
  withinRound(t('power'),r.raw,100,1,'%');
  withinRound(t('energy'),r.raw,24,3,' MWh per day for a 1 MW turbine');
  withinRound(t('est'),r.estimate,100,3,'%');
  withinRound(t('actual'),r.actual,100,3,'%');
  withinRound(t('error'),r.error,100,3,' points');
  const match=t('record').match(/m = (\d+\.\d{4}) · s = (\d+\.\d{4})$/);
  assert.ok(match,'missing recorded moments');
  withinRound(match[1],r.m,1,4);withinRound(match[2],r.s,1,4);
  const bars=[...view.chart.innerHTML.matchAll(/class="bar">(\d+\.\d)%/g)];
  assert.equal(bars.length,4);
  bars.forEach((b,i)=>withinRound(b[1],r.weights[i],100,1));
  for(const id of ['live','a','b'])assert.equal(view[id].attrs['aria-pressed'],String(id===mode));
}
function boot(code){
  const els={};
  const document={getElementById(id){
    return els[id]??=( {value:id==='mix'?'0':'',textContent:'',innerHTML:'',attrs:{},style:{},
      setAttribute(k,v){this.attrs[k]=v}});
  }};
  vm.runInNewContext(code,{document});
  return els;
}
function run(html){
  const scripts=[...html.matchAll(/<script>([\s\S]*?)<\/script>/g)];
  assert.equal(scripts.length,1);
  const code=scripts[0][1], view=boot(code);
  check(view,0,'live');
  for(let j=0;j<=100;j++){
    view.mix.value=String(j);view.mix.oninput();check(view,j,'live');
    for(const mode of ['a','b']){view[mode].onclick();check(view,j,mode);}
    view.live.onclick(); check(view,j,'live');
  }
  for(const [id,j] of [['low',0],['high',100]]){
    view[id].onclick();assert.equal(Number(view.mix.value),j);check(view,j,'live');
  }
  const same=(a,b)=>a[0]*b[1]===b[0]*a[1];
  const a=reference(0,'a'),b=reference(0,'b');
  assert.ok(same(a.m,b.m)&&same(a.s,b.s)&&same(a.estimate,b.estimate));
  assert.ok(same(a.actual,[9n,32n])&&same(b.actual,[11n,32n]));
  assert.ok(same(a.error,a.radius)&&same(b.error,b.radius));
  for(const [needle,replacement,caseId] of [
    ['1.5*s','1.4*s','coefficient'],
    ['Math.min(1,x/12)','x/12','clipping'],
    ['.5+.3*a','.5+.2*a','raw-range'],
  ]){
    assert.equal(code.split(needle).length,2,'mutation site moved');
    const bad=boot(code.replace(needle,replacement));
    bad.high.onclick();
    assert.throws(()=>check(bad,100,'live'),/rounded mismatch/,caseId);
  }
  console.log('303 distinct exact slider/mode states; all controls; 3 deliberate mutations caught');
}
if(require.main===module)run(fs.readFileSync('docs/wind-lab/index.html','utf8'));
module.exports={run,check};
