# SPDX-License-Identifier: 0BSD
from playwright.sync_api import sync_playwright
from pathlib import Path
import os
with sync_playwright() as p:
    b=p.chromium.launch(args=['--no-zygote','--disable-dev-shm-usage','--disable-gpu'],executable_path=os.getenv('CHROMIUM'))
    t=b.new_page(viewport={'width':375,'height':800})
    t.goto(Path('docs/reserve/index.html').resolve().as_uri())
    def check(value):
        assert t.inner_text('#result')==value,t.inner_text('#result')
        assert t.evaluate('document.body.scrollWidth<=innerWidth')
    check('15 kW')
    t.fill('#extra','5')
    check('20 kW')
    t.get_by_role('button',name='Try split peaks').click()
    check('0 kW')
    assert '50 kW' in t.inner_text('#bound')
    t.fill('#extra','71')
    check('—')
    t.fill('#extra','')
    check('—')
    t.fill('#extra','0')
    t.get_by_text('+ Add case').click()
    t.get_by_label('Demand 3').fill('82')
    check('82 kW')
    t.get_by_text('Remove last').click()
    check('0 kW')
    t.get_by_text('Reset').click()
    t.get_by_label('Loss 1').fill('0')
    check('11 kW')
    t.set_viewport_size({'width':1200,'height':900})
    check('11 kW')
    with t.expect_download() as dl:
        t.locator('#save').click()
    import json
    report=json.loads(dl.value.path().read_text())
    assert report['minimumReserve']==11 and len(report['cases'])==3
    print('9 checks and JSON export passed')

