# SPDX-License-Identifier: 0BSD
import os
from pathlib import Path
from playwright.sync_api import sync_playwright

with sync_playwright() as t:
    b = t.chromium.launch(**({'executable_path': os.environ['CHROMIUM']} if 'CHROMIUM' in os.environ else {}))
    for w in (360, 1100):
        p = b.new_page(viewport=dict(width=w, height=850))
        p.goto(Path('docs/outage/index.html').resolve().as_uri())

        def check(x):
            assert p.inner_text('#answer') == x, p.inner_text('#answer')
            assert p.evaluate('document.documentElement.scrollWidth<=innerWidth')

        check('4 kW')
        assert p.locator('output').all_text_contents() == ['10','17.500','5','5.000']
        p.click('#peak')
        check('12 kW')
        p.click('#short')
        check('Short at zero retirement')
        p.fill('[aria-label="Hours 1"]', '0')
        check('—')
        p.fill('[aria-label="Hours 1"]', '3')
        check('0.666 kW')
        p.click('#add')
        check('0.5 kW')
        p.click('[aria-label="Remove 2"]')
        check('0.666 kW')
        p.fill('label:has-text("Eff.") input','0')
        check('—')
        p.click('#demo')
        p.fill('label:has-text("Reserve") input','30')
        check('Short at zero retirement')
        p.fill('label:has-text("Reserve") input','31')
        check('—')
        p.evaluate("preset([0,0,0,0,0,100],[[0,1]])")
        check('0 kW')
        print('PASS',w)
    count = p.evaluate("""() => {
      let count=0
      for(let f=0n;f<=5n;f++)for(let p=0n;p<=3n;p++)
      for(let d=0n;d<=7n;d++)for(let j=0n;j<=7n;j++)
      for(let e=0n;e<=12n;e++) {
        const {a,b}=solve(f,p,e,[[d,1n],[j,2n]])
        let best=-1n
        for(let r=0n;r<=10n*f;r++) {
          const q=[d,j].map(v=>{let x=(v-f)*10n+r;return x>0n?x:0n})
          if(q[0]<=10n*p && q[1]<=10n*p && q[0]+2n*q[1]<=10n*e)best=r
        }
        if((a<0n?-1n:a*10n/b)!==best)throw Error([f,p,d,j,e])
        count++
      }
      return count
    }""")
    assert count == 19968
    print('PASS',count)
    b.close()
