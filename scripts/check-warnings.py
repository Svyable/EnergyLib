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
        p.goto(Path('docs/warnings/index.html').resolve().as_uri())
        def check(value):
            assert not errors, errors
            assert p.inner_text('#result') == value, p.inner_text('body')
            assert p.evaluate('document.documentElement.scrollWidth <= innerWidth'), 'horizontal overflow'
        check('2 kW')
        assert p.inner_text('#fee')=='$240'
        assert '90' in p.inner_text('#net')
        p.click('#east')
        assert 'East feeder' in p.inner_text('#network')
        p.click('#abundant')
        check('0 kW')
        p.click('#scarce')
        check('1.667 kW')
        p.fill('#x0','3')
        check('Service restored')
        p.fill('#x0','0')
        check('Infeasible')
        p.fill('#x0','')
        check('Check inputs')
        p.click('#demo')
        p.fill('#x14','240')
        check('2 kW')
        assert 'breaks even' in p.inner_text('#net')
        p.close()
    browser.close()
print('PASS Warning Desk, mobile and desktop')
