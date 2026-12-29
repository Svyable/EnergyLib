// SPDX-License-Identifier: 0BSD
// Usage: node tests/tank-browser.cjs [folder for screenshots]
const {chromium}=require('playwright'),assert=require('node:assert/strict'),fs=require('node:fs')
;(async()=>{
 const shots=process.argv[2]
 const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||undefined,args:['--no-sandbox']})
 try{
  const page=await browser.newPage({viewport:{width:360,height:840}}),errors=[]
  page.on('pageerror',e=>errors.push(e.message));page.setDefaultTimeout(15000)
  await page.goto(require('node:url').pathToFileURL('docs/tank/index.html').href)
  const text=id=>page.innerText('#'+id)
  const shot=async name=>{if(shots)await page.screenshot({path:shots+'/'+name+'.jpg',type:'jpeg',quality:60,fullPage:true})}
  const fits=async()=>assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
  // 2 acres at 0.25 in/day and 80 %: 27154.2857 * 0.625 = 16971.4 gal, all of it used at night.
  assert.match(await text('dayline'),/draws 16,971 gal a day/)
  const first=await text('answer');assert.match(first,/^[\d,]+ gal$/)
  assert.match(await text('why'),/worst stretch is 8 PM to 4 AM|worst stretch is 8 PM to 6 AM|worst stretch is 6 PM to/)
  assert.match(await text('limits'),/which is too small/)
  assert.equal(await page.locator('#rows tr').count(),24)
  await fits();await shot('phone')
  // A smaller tank cannot come from the same farm in other units.
  await page.click('#units');const metric=parseFloat((await text('answer')).replaceAll(',',''))
  const gal=parseFloat(first.replaceAll(',',''))
  assert.ok(Math.abs(metric/0.003785411784-gal)/gal<0.005,metric+' m³ against '+gal+' gal')
  await page.click('#units');await page.click('#night');assert.equal(await text('answer'),first)
  // Daytime watering needs a smaller tank; too little sun is refused with the array it needs.
  await page.click('#drip');assert.ok(parseFloat((await text('answer')).replaceAll(',',''))<gal)
  await page.click('#small');assert.equal(await text('answer'),'No tank is big enough')
  assert.match(await text('why'),/at least \d+\.\d\d kW/);assert.ok(await page.locator('#results').isHidden());await shot('short')
  // The suggested array works.
  const kw=(await text('why')).match(/[\d.]+(?= kW)/)[0];await page.fill('#array',kw);assert.match(await text('answer'),/ gal$/)
  // Bad input clears the answer and says why.
  await page.click('#night');await page.fill('#head','-5');assert.match(await text('error'),/Pumping lift/)
  assert.equal(await text('answer'),'No answer yet')
  // Reserve is added gallon for gallon.
  await page.click('#night');await page.fill('#reserve','1000');assert.equal(parseFloat((await text('answer')).replaceAll(',','')),gal+1000)
  // The Lean example: three equal parts of a day, sun only in the middle, daily balance exact.
  await page.click('#units');await page.click('#night')
  for(const [k,v] of Object.entries({need:'1.92',area:'1',apply:'80',head:'36',pump:'50',array:'2.941995',reserve:'0'}))await page.fill('#'+k,v)
  await page.selectOption('#hours','24')
  await page.locator('details:has(#sun) summary').click()
  for(let h=0;h<24;h++)await page.fill('#s'+h,h>=8&&h<16?'0.2':'0')
  assert.match(await text('dayline'),/could lift 24\.00 m³/)
  assert.equal(await text('answer'),'16.00 m³')
  assert.match(await text('limits'),/would suggest 8\.00 m³, which is too small/)
  await page.setViewportSize({width:1200,height:950});await page.click('#units');await page.click('#night')
  assert.equal(await text('answer'),first)
  await page.locator('#level').scrollIntoViewIfNeeded()
  const box=await page.locator('#level').boundingBox();await page.mouse.move(box.x+box.width/2,box.y+box.height/2)
  assert.match(await text('read'),/pump [\d,]+ gal of the/);await fits();await shot('desktop')
  const d=page.waitForEvent('download');await page.locator('details:has(#save) summary').click();await page.click('#save')
  const csv=fs.readFileSync(await (await d).path(),'utf8').split('\n');assert.equal(csv.length,26)
  assert.deepEqual(errors,[])
  console.log('Tank Desk phone, desktop, units, Lean example and CSV passed:',first)
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
