// SPDX-License-Identifier: 0BSD
const {chromium}=require('playwright'),assert=require('node:assert/strict')
;(async()=>{
 const browser=await chromium.launch()
 try{
  const page=await browser.newPage({viewport:{width:360,height:840}})
  page.setDefaultTimeout(15000)
  await page.goto(require('node:url').pathToFileURL('docs/oddvote/index.html').href)
  async function check(v){
   assert.equal(await page.innerText('#total'),v)
   assert.ok(await page.evaluate(()=>document.body.scrollWidth<=innerWidth))
  }
  await check('19 copies')
  assert.match(await page.innerText('#choice'),/464.29/)
  await page.selectOption('#pick','1')
  assert.match(await page.innerText('#allocation'),/12.000%/)
  await page.click('#burst')
  await check('1 copy')
  await page.fill('#u1','11')
  assert.ok(await page.isDisabled('#save'))
  await page.setViewportSize({width:1200,height:950})
  await page.click('#base')
  await check('19 copies')
  const d=page.waitForEvent('download')
  await page.click('#save')
  const z=JSON.parse(require('node:fs').readFileSync(await (await d).path(),'utf8'))
  assert.equal(z.stop,47)
  assert.equal(z.best.mass[2][0],'10')
  console.log('Copy Desk controls, mobile, desktop and JSON passed')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
