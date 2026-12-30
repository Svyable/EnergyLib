// SPDX-License-Identifier: 0BSD
const {chromium}=require('playwright'),assert=require('node:assert/strict')
;(async()=>{
 const browser=await chromium.launch()
 try{
  const page=await browser.newPage({viewport:{width:360,height:840}})
  page.setDefaultTimeout(12000)
  await page.goto(require('node:url').pathToFileURL('docs/noisy/index.html').href)
  async function check(v){
   assert.equal(await page.innerText('#total'),v)
   assert.ok(await page.evaluate(()=>document.body.scrollWidth<=innerWidth))
  }
  await check('$502.52')
  await page.click('#bad')
  await check('$1,040')
  await page.fill('#u3','10')
  assert.ok(await page.isDisabled('#save'))
  await page.setViewportSize({width:1200,height:950})
  await page.click('#perfect')
  await check('$345')
  await page.click('#base')
  const d=page.waitForEvent('download')
  await page.click('#save')
  const z=JSON.parse(require('node:fs').readFileSync(await (await d).path(),'utf8'))
  assert.equal(z.guaranteed.total,1040)
  console.log('Controls, threshold, guarantee and JSON passed')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
