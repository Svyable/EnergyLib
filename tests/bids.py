# SPDX-License-Identifier: 0BSD
from pathlib import Path
from playwright.sync_api import sync_playwright
import shutil
with sync_playwright() as p:
    br = p.chromium.launch(executable_path=shutil.which("chromium"))
    page = br.new_page(viewport={"width":375,"height":820})
    page.goto((Path(__file__).resolve().parents[1]/"docs/bids/index.html").as_uri())
    def check(action, values):
        assert page.locator("h2").inner_text()==action
        assert page.locator("article b").all_text_contents()==values
        assert page.evaluate("document.documentElement.scrollWidth<=innerWidth")
    check("0 MWh",["$81.00/MWh","$−400.00","$0.00","$400.00"])
    page.get_by_text("Break-even",exact=True).click()
    check("0 to 100.00 MWh",["$81.00/MWh","$0.00","$0.00","$0.00"])
    page.get_by_text("Price cut").click()
    check("100.00 MWh",["$81.00/MWh","$440.00","$1100.00","$660.00"])
    page.get_by_text("Negative prices").click()
    check("100.00 MWh",["$−8.10/MWh","$892.50","$1190.00","$297.50"])
    for index,val in [(5,"101"),(2,"100.01"),(0,""),(1,"0.123")]:
        page.locator("button").first.click()
        page.locator("input").nth(index).fill(val)
        assert not page.locator("output").is_visible()
    page.locator("button").first.click()
    for i,v in enumerate(["0.01","0.04","50","50","0","0"]):
        page.locator("input").nth(i).fill(v)
    check("0 MWh",["$0.01/MWh","$0.00","$0.00","$0.00"])
    page.set_viewport_size({"width":1200,"height":900})
    page.locator("input").nth(4).fill("1")
    check("0 to 1.00 MWh",["$0.01/MWh","$0.00","$0.00","$0.00"])
    print("PASS: four presets, four invalid inputs, zero cap, decimal tie, mobile overflow")
    br.close()
