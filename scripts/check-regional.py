# SPDX-License-Identifier: 0BSD
import os
from pathlib import Path
from playwright.sync_api import sync_playwright

with sync_playwright() as t:
    browser = t.chromium.launch(**({'executable_path': os.environ['CHROMIUM']} if 'CHROMIUM' in os.environ else {}))
    for width in [360, 1120]:
        p = browser.new_page(viewport={'width':width,'height':880})
        errors = []
        p.on('pageerror',lambda e: errors.append(str(e)))
        p.goto(Path('docs/regional/index.html').resolve().as_uri())
        def check(value):
            assert not errors, errors
            assert p.inner_text('#result') == value, p.inner_text('body')
            assert p.evaluate('document.documentElement.scrollWidth <= innerWidth'), 'horizontal overflow'
        check('4 kW')
        assert '15.333' in p.inner_text('#schedule')
        p.click('#early')
        check('Short at zero')
        assert p.locator('#schedule').is_hidden()
        p.click('#weak')
        check('2.345 kW')
        p.click('#both')
        check('2.345 kW')
        assert p.locator('table').count()==2
        p.fill('[aria-label="Line B 1"]','0')
        check('Short at zero')
        p.click('#second')
        check('4 kW')
        p.fill('[aria-label="Hours 1"]','0')
        check('—')
        p.click('#sun')
        p.click('#add')
        assert p.locator('#rows .row').count()==3
        p.click('[aria-label="Remove 3"]')
        check('4 kW')
        p.fill('[aria-label="East Start kWh"]','11')
        check('—')
        p.click('#sun')
        p.fill('[aria-label="East Kept %"]','0')
        check('Short at zero')
        print('PASS',width)
    browser.close()
