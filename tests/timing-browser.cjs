// SPDX-License-Identifier: 0BSD
const {chromium}=require('playwright'),assert=require('node:assert/strict')
;(async()=>{
 const browser=await chromium.launch()
 try{
  const page=await browser.newPage({viewport:{width:360,height:840}})
  page.setDefaultTimeout(15000)
  await page.goto(require('node:url').pathToFileURL('docs/timing/index.html').href)
  async function check(v){
   assert.equal(await page.innerText('#total'),v)
   assert.ok(await page.evaluate(()=>document.body.scrollWidth<=innerWidth))
  }
  await check('$626.67')
  assert.match(await page.innerText('#choice'),/5 min sensing · 3 copies/)
  await page.selectOption('#pick','0')
  assert.match(await page.innerText('#allocation'),/fixed route/)
  await page.click('#rush')
  await check('$782.40')
  await page.fill('#u1','21')
  assert.ok(await page.isDisabled('#save'))
  await page.setViewportSize({width:1200,height:950})
  await page.click('#base')
  await check('$626.67')
  const d=page.waitForEvent('download')
  await page.click('#save')
  const z=JSON.parse(require('node:fs').readFileSync(await (await d).path(),'utf8'))
  assert.equal(z.best.n,3)
  assert.equal(z.schedule[7].ifEast,'West')
  assert.equal(z.schedule[8].ifEast,'East')
  console.log('Timing Desk mobile, desktop, JSON passed')
  if(process.argv.includes('--live')){
   await page.goto('https://svyable.github.io/lightcone/libs/field/',{waitUntil:'domcontentloaded'})
   const link=await page.locator('a[href*="/EnergyLib/oddvote/"]').first().getAttribute('href')
   assert.equal(link,'https://svyable.github.io/EnergyLib/oddvote/')
   await page.goto(link)
   assert.equal(await page.innerText('#total'),'19 copies')
   await page.click('#burst')
   assert.equal(await page.innerText('#total'),'1 copy')
   console.log('Live Lightcone to Copy Desk and burst recalculation passed')
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
