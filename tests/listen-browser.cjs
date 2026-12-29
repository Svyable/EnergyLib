// SPDX-License-Identifier: 0BSD
const {chromium}=require('playwright'),assert=require('node:assert/strict')
;(async()=>{
 const browser=await chromium.launch()
 try{
  const page=await browser.newPage({viewport:{width:360,height:840}})
  page.setDefaultTimeout(15000)
  await page.goto(require('node:url').pathToFileURL('docs/listen/index.html').href)
  async function check(v){
   assert.equal(await page.innerText('#total'),v)
   assert.ok(await page.evaluate(()=>document.body.scrollWidth<=innerWidth))
  }
  await check('$135.00')
  await page.click('#moves button:first-child')
  assert.match(await page.innerText('#act'),/7 kWh to West/)
  await page.click('#back')
  await page.click('#moves button:nth-child(2)')
  assert.match(await page.innerText('#act'),/Listen/)
  await page.click('#high')
  await check('$400.00')
  await page.fill('#u4','8')
  assert.ok(await page.isDisabled('#save'))
  await page.setViewportSize({width:1200,height:950})
  await page.click('#base')
  await check('$135.00')
  const d=page.waitForEvent('download')
  await page.click('#save')
  const z=JSON.parse(require('node:fs').readFileSync(await (await d).path(),'utf8'))
  assert.equal(z.saving,45)
  assert.equal(z.root.samples,1.5)
  console.log('Listen Desk mobile, desktop, JSON and branch selection passed')
  if(process.argv.includes('--live')){
   await page.goto('https://svyable.github.io/lightcone/libs/field/',{waitUntil:'domcontentloaded'})
   const link=await page.locator('a[href*="/EnergyLib/timing/"]').first().getAttribute('href')
   assert.equal(link,'https://svyable.github.io/EnergyLib/timing/')
   await page.goto(link)
   await check('$626.67')
   await page.click('#rush')
   await check('$782.40')
   console.log('Live Lightcone to Timing Desk and rush recalculation passed')
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
