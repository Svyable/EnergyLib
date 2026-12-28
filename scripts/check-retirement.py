# SPDX-License-Identifier: 0BSD
import os
from pathlib import Path
from playwright.sync_api import sync_playwright
with sync_playwright() as t:
 b=t.chromium.launch(**({'executable_path': os.environ['CHROMIUM']} if 'CHROMIUM' in os.environ else {}))
 for w in (360,1100):
  p=b.new_page(viewport=dict(width=w,height=840))
  p.goto(Path('docs/retirement/index.html').resolve().as_uri())
  def check(x):
   assert p.inner_text('#answer')==x,p.inner_text('#answer')
   assert p.evaluate('document.documentElement.scrollWidth<=innerWidth')
  check('12 kW')
  p.click('#cap');check('25 kW')
  p.click('#fail');check('1 kW shortfall')
  p.fill('#firm','5');check('0 kW')
  p.fill('#firm','5.001');check('0.001 kW')
  p.click('#add');p.fill('[aria-label="Demand S2"]','5')
  assert 'S1, S2' in p.inner_text('#note')
  p.fill('[aria-label="Demand S2"]','6');check('0.999 kW shortfall')
  p.click('[aria-label="Remove S2"]');check('0.001 kW')
  for v in ['','-1','0.0001','999999.001','1e3']:
   p.fill('#firm',v);check('—')
  print('PASS',w)
 count = p.evaluate("""() => {
 let count=0
 for(let f=0;f<=4;f++) for(let d=0;d<=5;d++) for(let p=0;p<=3;p++)
 for(let e=0;e<=5;e++) for(let q=0;q<=3;q++){
  preset(f,[[d,p],[e,q]])
  let best=-1
  for(let r=0;r<=f;r++)if(f-r+p>=d && f-r+q>=e)best=r
  if(best<0 ? get('tag').textContent!=='NO FEASIBLE RETIREMENT' : get('answer').textContent!==best+' kW') throw Error([f,d,p,e,q])
  count++
 }
 return count
}""")
 assert count == 2880
 print(count, "direct comparisons passed")
 b.close()
