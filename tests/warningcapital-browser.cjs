// SPDX-License-Identifier: 0BSD
const {chromium}=require('playwright'),assert=require('node:assert/strict')
;(async()=>{
 const browser=await chromium.launch()
 try{
  const page=await browser.newPage({viewport:{width:360,height:840}})
  page.setDefaultTimeout(15000)
  await page.goto(require('node:url').pathToFileURL('docs/warningcapital/index.html').href)
  async function check(v){
   assert.equal(await page.innerText('#value'),v)
   assert.ok(await page.evaluate(()=>document.body.scrollWidth<=innerWidth))
  }
  await check('$800')
  await page.fill('#u5','800')
  assert.match(await page.innerText('#decision'),/same/)
  await page.click('#full')
  await check('$0')
  await page.fill('#u0','-1')
  assert.ok(await page.isDisabled('#save'))
  await page.setViewportSize({width:1200,height:950})
  await page.click('#unequal')
  await check('$480')
  const d=page.waitForEvent('download')
  await page.click('#save')
  const z=JSON.parse(require('node:fs').readFileSync(await (await d).path(),'utf8'))
  assert.equal(z.net,180)
  console.log('Warning controls, widths and export passed')
  if(process.argv.includes('--live')){
   await page.goto('https://svyable.github.io/lightcone/libs/field/')
   await page.getByRole('link',{name:/Open Outage Sizing Desk/}).click()
   await page.waitForURL('https://svyable.github.io/EnergyLib/expansion/')
   assert.equal(await page.innerText('#score'),'100%')
   await page.click('#half')
   assert.equal(await page.innerText('#score'),'50%')
   await page.click('#early')
   assert.equal(await page.innerText('#score'),'0%')
   console.log('Live Lightcone → Outage Sizing Desk passed')
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
