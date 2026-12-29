// SPDX-License-Identifier: 0BSD
const {chromium}=require('playwright'),assert=require('node:assert/strict')
;(async()=>{
 const browser=await chromium.launch()
 try{
  const page=await browser.newPage({viewport:{width:360,height:840}})
  const errors=[]
  page.on('pageerror',e=>errors.push(e.message))
  page.setDefaultTimeout(14000)
  await page.goto(require('node:url').pathToFileURL('docs/expansion/index.html').href)
  async function check(expected){
   assert.equal(await page.innerText('#score'),expected)
   assert.ok(await page.evaluate(()=>document.body.scrollWidth<=innerWidth))
  }
  await check('100%')
  assert.match(await page.innerText('#parts'),/6.25 kW/)
  await page.click('#half')
  await check('50%')
  await page.click('#early')
  await check('0%')
  await page.click('#base')
  await page.click('#add')
  assert.notEqual(await page.innerText('#score'),'100%')
  await page.click('#remove')
  await page.selectOption('#path','1')
  await page.fill('#u0','-1')
  assert.ok(await page.isDisabled('#save'))
  await page.setViewportSize({width:1200,height:950})
  await page.fill('#u0','2000')
  await check('100%')
  const download=page.waitForEvent('download')
  await page.click('#save')
  const cert=JSON.parse(require('node:fs').readFileSync(await (await download).path(),'utf8'))
  assert.ok(Math.abs(cert.bill-1250)<1e-6)
  assert.deepEqual(errors,[])
  console.log('Expansion controls, paths, widths and export passed')
  if(process.argv.includes('--live')){
   await page.goto('https://svyable.github.io/lightcone/libs/field/')
   const url='https://svyable.github.io/EnergyLib/portfolio/'
   const link=page.getByRole('link',{name:/Open Portfolio Desk/})
   assert.equal(await link.getAttribute('href'),url)
   await link.click()
   await page.waitForURL(url)
   await check('88.889%')
   await page.click('#fail')
   await check('57.143%')
   console.log('Live Lightcone → Portfolio, base and east outage passed')
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
