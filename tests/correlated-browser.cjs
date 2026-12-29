// SPDX-License-Identifier: 0BSD
const {chromium}=require('playwright'),assert=require('node:assert/strict')
;(async()=>{
 const browser=await chromium.launch()
 try{
  const page=await browser.newPage({viewport:{width:360,height:840}})
  page.setDefaultTimeout(15000)
  await page.goto(require('node:url').pathToFileURL('docs/correlated/index.html').href)
  async function check(v){
   assert.equal(await page.innerText('#range'),v)
   assert.ok(await page.evaluate(()=>document.body.scrollWidth<=innerWidth))
  }
  await check('6% – 14%')
  await page.locator('#slider').press('End')
  assert.match(await page.innerText('#selected'),/315/)
  await page.click('#pairs')
  await check('1% – 3%')
  await page.fill('#u1','11')
  assert.ok(await page.isDisabled('#save'))
  await page.setViewportSize({width:1200,height:950})
  await page.click('#burst')
  await check('10% – 10%')
  const d=page.waitForEvent('download')
  await page.click('#save')
  const z=JSON.parse(require('node:fs').readFileSync(await (await d).path(),'utf8'))
  assert.ok(Math.abs(z.best.t-.1)<1e-8)
  console.log('Controls, widths, invalid pairs and export passed')
  if(process.argv.includes('--live')){
   await page.goto('https://svyable.github.io/lightcone/libs/field/')
   await page.getByRole('link',{name:/Open Signal Budget/}).click()
   await page.waitForURL('https://svyable.github.io/EnergyLib/noisy/')
   assert.equal(await page.innerText('#total'),'$502.52')
   await page.click('#bad')
   assert.equal(await page.innerText('#total'),'$1,040')
   console.log('Live Lightcone → Signal Budget passed')
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
