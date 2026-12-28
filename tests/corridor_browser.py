# SPDX-License-Identifier: 0BSD
import json, os
from pathlib import Path
from playwright.sync_api import sync_playwright
with sync_playwright() as p:
    b=p.chromium.launch(args=['--no-zygote','--disable-dev-shm-usage','--disable-gpu'],executable_path=os.getenv('CHROMIUM'))
    t=b.new_page(viewport={'width':375,'height':830})
    t.goto(Path(os.getenv('PAGE','docs/corridor/index.html')).resolve().as_uri())
    def check(value):
        assert t.inner_text('#total') == value, t.inner_text('#total')
        assert t.evaluate('document.body.scrollWidth<=innerWidth')
    check('70 kW')
    assert t.inner_text('#premium') == '30 kW'
    t.get_by_text('Stranded surplus',exact=True).click()
    check('15 kW')
    t.get_by_label('Limit 1').fill('-1')
    check('—')
    assert t.locator('#save').is_disabled()
    t.get_by_label('Limit 1').fill('20')
    check('0 kW')
    t.get_by_text('+ Add case').click()
    t.get_by_label('West 2').fill('82')
    check('82 kW')
    t.get_by_text('Remove last').click()
    check('0 kW')
    t.get_by_text('Strong line',exact=True).click()
    check('40 kW')
    with t.expect_download() as dl:
        t.locator('#save').click()
    s=json.loads(dl.value.path().read_text())
    assert s['installedTotal']==40 and s['cases'][0]['westToEast']==-40
    t.set_viewport_size({'width':1150,'height':850})
    check('40 kW')
    t.get_by_text('Alternating peaks',exact=True).click()
    check('70 kW')
    t.screenshot(path='../corridor.png',full_page=True)
    print('Nine checks and transfer export passed')
