// SPDX-License-Identifier: 0BSD
const {chromium}=require('playwright'),assert=require('node:assert/strict')
;(async()=>{
 const browser=await chromium.launch(process.env.CHROMIUM?{executablePath:process.env.CHROMIUM,args:['--no-zygote','--disable-gpu']}: {})
 try{
  const page=await browser.newPage({viewport:{width:360,height:840}})
  const errors=[]
  page.on('pageerror',e=>errors.push(e.message))
  page.setDefaultTimeout(12000)
  await page.goto(require('node:url').pathToFileURL(process.env.PAGE||'docs/portfolio/index.html').href)
  async function check(expected){
   assert.equal(await page.innerText('#score'),expected)
   assert.ok(await page.evaluate(()=>document.body.scrollWidth<=innerWidth))
  }
  await check('88.889%')
  await page.click('#fail')
  await check('57.143%')
  await page.click('#island')
  await check('36.364%')
  await page.fill('#u0','-1')
  assert.ok(await page.isDisabled('#save'))
  await page.click('#base')
  await page.setViewportSize({width:1200,height:950})
  await page.fill('#u0','620')
  await check('100%')
  const download=page.waitForEvent('download')
  await page.click('#save')
  const cert=JSON.parse(require('node:fs').readFileSync(await (await download).path(),'utf8'))
  assert.ok(Math.abs(cert.upper-1)<1e-7)
  assert.deepEqual(errors,[])
  console.log('Portfolio controls, outage, width and export passed')
  if(process.argv.includes('--live')){
   await page.goto('https://svyable.github.io/lightcone/libs/field/')
   const url='https://svyable.github.io/EnergyLib/line/'
   const link=page.getByRole('link',{name:/Open Line Value Desk/})
   assert.equal(await link.getAttribute('href'),url)
   await link.click()
   await page.waitForURL(url)
   assert.equal(await page.innerText('#bill'),'$700')
   assert.equal(await page.innerText('#expiry'),'5 kW')
   await page.fill('#v2','300')
   assert.equal(await page.innerText('#bill'),'$800')
   console.log('Live Lightcone → Line Value, expiry and break-even passed')
  }
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
