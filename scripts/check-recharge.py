# SPDX-License-Identifier: 0BSD
import os
from pathlib import Path
from playwright.sync_api import sync_playwright

with sync_playwright() as t:
    b = t.chromium.launch(**({'executable_path': os.environ['CHROMIUM']} if 'CHROMIUM' in os.environ else {}))
    for width in (360, 1100):
        p = b.new_page(viewport=dict(width=width, height=880))
        p.goto(Path("docs/recharge/index.html").resolve().as_uri())
        def check(expected):
            assert p.inner_text("#answer") == expected, p.inner_text("#answer")
            assert p.evaluate("document.documentElement.scrollWidth<=innerWidth")
        check("2 kW")
        assert "13.333 kWh" in p.locator("article").first.inner_text()
        assert "4.667 kWh" in p.inner_text("#limits")
        p.click("#reverse")
        check("Short at zero retirement")
        p.click("#loss")
        check("6 kW")
        p.fill('[aria-label="Hours 2"]', "2")
        check("1 kW")
        p.fill('[aria-label="Kept 2"]', "0")
        check("Short at zero retirement")
        p.click("#demo")
        p.fill('[aria-label="Hours 1"]', "0")
        check("—")
        p.click("#demo")
        p.click("#add")
        check("0.888 kW")
        p.click('[aria-label="Remove 3"]')
        check("2 kW")
        p.fill('label:has-text("Start") input', "11")
        check("—")
        p.evaluate("preset([0,0,0,0,0,0,100,100],[[0,0,1,0]])")
        check("0 kW")
        print("PASS",width)
    count = p.evaluate("""() => {
      // Independent enumeration in W and Wh. All fractional factors are binary-exact.
      let count=0
      for(let f=0;f<=3;f++)for(let d=0;d<=4;d++)for(let g=0;g<=4;g++)
      for(let start=0;start<=2;start++)for(const keep of [0,.5,1])
      for(const ec of [.5,1])for(const ed of [.5,1])for(const rev of [false,true]){
        const cfg=[f,2,2,2,start,0,100*ec,100*ed].map(BigInt)
        const rows=[[2,g,1,1],[d,0,2,keep]]
        if(rev)rows.reverse()
        const v=solve(cfg,rows.map(([l,a,h,k])=>[l,a,h*100,k*100].map(BigInt)))
        let best=-1
        for(let r=0;r<=10*f;r++){
          let x=10*start,ok=true
          for(const [l,a,h,k] of rows){
            const gap=10*l-(10*f-r+10*a)
            x=x*k
            if(gap>20){ok=false;break}
            if(gap>0)x-=gap*h/ed
            else x=Math.min(20,x+Math.min(20,-gap)*h*ec)
            if(x<0){ok=false;break}
          }
          if(ok)best=r
        }
        if(best!==(v.fail?-1:Number(v.r)))throw Error([best,v.r,f,d,g,start,keep,ec,ed,rev])
        count++
      }
      return count
    }""")
    assert count == 7200
    print("PASS",count)
    b.close()
