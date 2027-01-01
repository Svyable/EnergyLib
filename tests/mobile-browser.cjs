// SPDX-License-Identifier: 0BSD
// Run against the actual generated Pages artifact using a local HTTP origin.
const assert=require('node:assert/strict')
const fs=require('node:fs')
const path=require('node:path')
const http=require('node:http')
const {chromium}=require('playwright')
const site=path.resolve(process.argv[2]),lib=process.argv[3]
const wave=lib==='WaveLib'
const files=fs.readdirSync(site,{recursive:true}).filter(p=>p==='index.html'||p.endsWith('/index.html')).sort()
assert.ok(files.length>=2)
const mime={'.html':'text/html','.css':'text/css','.js':'text/javascript','.mjs':'text/javascript','.svg':'image/svg+xml','.json':'application/json'}
const server=http.createServer((req,res)=>{
 const u=new URL(req.url,'http://localhost'), prefix='/'+lib+'/'
 if(!u.pathname.startsWith(prefix)){res.writeHead(404).end();return}
 let f=path.resolve(site,decodeURIComponent(u.pathname.slice(prefix.length)))
 if(!f.startsWith(site+path.sep)&&f!==site){res.writeHead(404).end();return}
 if(fs.existsSync(f)&&fs.statSync(f).isDirectory())f=path.join(f,'index.html')
 if(!fs.existsSync(f)){res.writeHead(404).end();return}
 res.setHeader('Content-Type',mime[path.extname(f)]||'application/octet-stream')
 fs.createReadStream(f).pipe(res)
})

// One-shot decorative motion; computed style avoids timing-sensitive waits.
const checkOnce=async (loc,expected)=>{
 const css=await loc.evaluate(e=>{const c=getComputedStyle(e);return {name:c.animationName,duration:c.animationDuration,iterations:c.animationIterationCount}})
 assert.equal(css.name,expected)
 assert.equal(css.iterations,'1')
 assert.ok(parseFloat(css.duration)>0&&parseFloat(css.duration)<5,JSON.stringify(css))
}
const checkOff=async loc=>assert.equal(await loc.evaluate(e=>getComputedStyle(e).animationName),'none')
async function checkHomeMotion(page,width){
 const mark=page.locator('.brand .mark')
 assert.ok(await mark.isVisible())
 assert.ok(await mark.evaluate(e=>e.complete&&e.naturalWidth>0))
 const art=page.locator(wave?'.intro-signal':'.hero-flow')
 const trace=page.locator(wave?'.signal-trace':'.hero-flow-trace')
 assert.equal(await art.isVisible(),!wave||width>=1100)
 if(!wave||width>=1100)await checkOnce(trace,wave?'signal-sweep':'energy-flow-trace')
 await page.emulateMedia({reducedMotion:'reduce'})
 await checkOff(trace)
 assert.equal(await art.isVisible(),!wave||width>=1100)
 assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
 await page.emulateMedia({reducedMotion:'no-preference'})
}
async function checkMarkMotion(browser,origin){
 const markPage=await browser.newPage()
 try{
  await markPage.emulateMedia({reducedMotion:'no-preference'})
  await markPage.goto(origin+'mark.svg',{waitUntil:'load'})
  const trace=markPage.locator(wave?'.crest':'.flow-light')
  await checkOnce(trace,wave?'crest-signal':'flow-trace')
  await markPage.emulateMedia({reducedMotion:'reduce'})
  await checkOff(trace)
  assert.equal(await markPage.locator('svg').count(),1)
 }finally{await markPage.close()}
}
;(async()=>{
 await new Promise(resolve=>server.listen(0,'127.0.0.1',resolve))
 const origin='http://127.0.0.1:'+server.address().port+'/'+lib+'/'
 const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||undefined,args:['--no-sandbox']})
 const failures=[]
 try{
 await checkMarkMotion(browser,origin)
 const page=await browser.newPage({viewport:{width:320,height:900},reducedMotion:'no-preference'})
 await page.route('**/*',route=>route.request().url().startsWith(origin)?route.continue():route.abort())
 const catalog=wave?'#catalog-grid .theorem-card':'#catalogGrid .proof-card'
 const tasks=wave?'#tasks .task':'#cards .card'
 for(const width of [320,390,1200]){
  await page.setViewportSize({width,height:900})
  for(const file of files){
   const name=file.replace(/index\.html$/,'')
   const errors=[], onerror=e=>errors.push(e.message)
   page.on('pageerror',onerror)
   try{
    await page.goto(origin+name,{waitUntil:'load'})
    if(name===''){await page.locator(catalog).first().waitFor();await checkHomeMotion(page,width)}
    if(name==='tasks/')await page.locator(tasks).first().waitFor()
    const result=await page.evaluate(()=>{
     const foot=document.querySelector('footer .project-links a[href="https://svyable.github.io/LibLib/galaxy/"]')||document.querySelector('footer a.liblib-link'),r=foot?.getBoundingClientRect()
     const overflow=document.documentElement.scrollWidth
     const offenders=[...document.querySelectorAll('body *')].filter(e=>{
      const b=e.getBoundingClientRect()
      return b.width>0&&b.right>innerWidth+1&&!e.closest('svg,.mobile-scroll,pre')&&getComputedStyle(e).position!=='absolute'
     }).slice(0,10).map(e=>[e.tagName,e.id,String(e.className),Math.round(e.getBoundingClientRect().right)])
     return {overflow,offenders,footer:foot?.textContent.trim(),href:foot?.href,width:r?.width,height:r?.height}
    })
    if(name===''){
     assert.equal(result.footer,'Explore the Svyable galaxy')
     assert.equal(result.href,'https://svyable.github.io/LibLib/galaxy/')
     const links=page.locator('footer .project-links a')
     assert.deepEqual(await links.allTextContents(),['Source','Sven Hardy Benson','Explore the Svyable galaxy'])
     assert.deepEqual(await links.evaluateAll(nodes=>nodes.map(a=>a.href)),['https://github.com/Svyable/'+lib,'https://github.com/Svyable','https://svyable.github.io/LibLib/galaxy/'])
     assert.ok(await links.evaluateAll(nodes=>nodes.every(a=>a.getBoundingClientRect().height>=44)))
    }else{
     assert.equal(result.footer,'Explore LibLib')
     assert.equal(result.href,'https://svyable.github.io/LibLib/')
    }
    assert.ok(result.width>0&&result.height>=44)
    assert.ok(result.overflow<=width+1,JSON.stringify(result))
    assert.deepEqual(errors,[])
    // Catalog and community task controls must work with the generated JSON.
    if(name===''){
     const input=page.locator(wave?'#catalog-search':'#catalogSearch')
     const count=await page.locator(catalog).count()
     assert.ok(count>0)
     await input.fill('__mobile_control_no_match__');assert.equal(await page.locator(catalog).count(),0)
     await input.fill('');assert.equal(await page.locator(catalog).count(),count)
    }
    if(name==='tasks/'){
     const input=page.locator(wave?'#search':'#query')
     assert.equal(await page.locator(tasks).count(),100)
     await input.fill(wave?'W100':'E065')
     assert.ok(await page.locator(wave?'#W100':'#E065').isVisible())
     await page.locator('#clear').click()
     assert.equal(await page.locator(tasks).count(),100)
    }
    // Real instrument interaction, not just navigation.
    if(wave&&name==='chain/'){
     const peak=page.locator('#peak'),before=await peak.innerText()
     await page.getByRole('button',{name:'Rail overshoot'}).click()
     assert.notEqual(await peak.innerText(),before)
    }
    if(!wave&&name==='noisy/'){
     assert.equal(await page.locator('#total').innerText(),'$502.52')
     await page.locator('#bad').click();assert.equal(await page.locator('#total').innerText(),'$1,040')
    }
    if(!wave&&name==='storage-floor/'){
     const battery=page.locator('#battery')
     assert.equal(await battery.textContent(),'2.00 kWh')
     await page.locator('[data-x="75"]').click()
     assert.equal(await battery.textContent(),'2.50 kWh')
     await page.locator('#scale').press('End')
     assert.equal(await battery.textContent(),'2.00 kWh')
     assert.equal(await page.locator('#rows tr').count(),6)
     assert.equal(await page.locator('#rows tr').nth(3).locator('td').last().textContent(),'0.00')
     await page.locator('summary').click()
     assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
    }
    if(!wave&&name==='fleet/'){
     const resultText=()=>page.locator('#chosen').innerText()
     assert.equal(await resultText(),'55 kW')
     assert.equal(await page.locator('#opt').innerText(),'21.50')
     assert.equal(await page.locator('#rows tr').count(),5)
     const [download]=await Promise.all([page.waitForEvent('download'),page.locator('#save').click()])
     const cert=JSON.parse(fs.readFileSync(await download.path(),'utf8'))
     assert.equal(cert.result.optimum,2150)
     assert.equal(cert.result.chosen,55)
     await page.locator('#gap').click()
     assert.equal(await resultText(),'Infeasible')
     await page.locator('#tie').click()
     assert.equal(await resultText(),'40 kW')
     await page.locator('#price').fill('21')
     assert.equal(await resultText(),'10 kW')
     await page.locator('#price').fill('101')
     assert.ok(await page.locator('#save').isDisabled())
     assert.equal(await page.locator('#results').isVisible(),false)
     await page.locator('#demo').click()
     await page.locator('#add').click()
     assert.equal(await page.locator('#units .unit').count(),5)
     await page.getByRole('button',{name:'Remove Unit 5'}).click()
     assert.equal(await resultText(),'55 kW')
     assert.deepEqual(errors,[])
    }
    if(!wave&&name==='outage-panel/'){
     const total=()=>page.locator('#total').innerText()
     assert.equal(await total(),'3')
     await page.locator('[data-b="3.5"]').click()
     assert.equal(await total(),'0.5')
     await page.locator('#budget').press('Home')
     await page.locator('#apply').click()
     assert.equal(await total(),'0')
     assert.equal(await page.locator('#bout').innerText(),'4 kW')
     await page.locator('summary').click()
     assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1))
     assert.deepEqual(errors,[])
    }
    if(!wave&&name==='dispatch/'){
     const shortage=()=>page.locator('#minimum').textContent()
     assert.equal(await shortage(),'3')
     const [json]=await Promise.all([page.waitForEvent('download'),page.locator('#download').click()])
     const cert=JSON.parse(fs.readFileSync(await json.path(),'utf8'))
     assert.deepEqual([cert.cutNeed,cert.imports,cert.shortage],[8,5,3])
     const [proof]=await Promise.all([page.waitForEvent('download'),page.locator('#lean').click()])
     assert.equal(fs.readFileSync(await proof.path(),'utf8'),fs.readFileSync('tests/DispatchExample.lean','utf8'))
     await page.locator('#stress summary').click()
     await page.locator('#check-outages').click()
     assert.match(await page.locator('#outcome').textContent(),/8 kWh, an increase of 5 kWh/)
     const [affected]=await Promise.all([page.waitForEvent('download'),page.locator('#save-outage').click()])
     assert.equal(JSON.parse(fs.readFileSync(await affected.path(),'utf8')).shortage,8)
     await page.locator('#budget').fill('0')
     await page.locator('#check-outages').click()
     assert.match(await page.locator('#outcome').textContent(),/3 kWh, an increase of 0 kWh/)
     await page.locator('#knob-0').press('End')
     assert.equal(await page.locator('#outcome').textContent(),'')
     assert.equal(await page.locator('#save-outage').isVisible(),false)
     assert.equal(await shortage(),'0')
     await page.locator('[data-example="1"]').click()
     assert.equal(await shortage(),'4')
     await page.locator('[data-example="2"]').click()
     assert.equal(await shortage(),'8')
     await page.locator('[data-example="3"]').click()
     assert.equal(await shortage(),'0')
     assert.match(await page.locator('#outcome').textContent(),/0 kWh, an increase of 0 kWh/)
     await page.locator('#knob-0').press('ArrowLeft')
     assert.equal(await shortage(),'0')
     assert.match(await page.locator('#outcome').textContent(),/1 kWh, an increase of 1 kWh/)
     await page.locator('#budget').fill('2')
     await page.locator('#check-outages').click()
     assert.match(await page.locator('#outcome').textContent(),/8 kWh, an increase of 8 kWh/)
     await page.locator('[data-example="2"]').click()
     await page.locator('#editor summary').click()
     await page.locator('#json').fill(JSON.stringify({...cert,shortage:2}))
     await page.locator('#apply').click()
     assert.match(await page.locator('#error').textContent(),/Wrong shortage/)
     assert.equal(await shortage(),'8')
     await page.locator('#json').fill(JSON.stringify(cert))
     await page.locator('#apply').click()
     assert.equal(await shortage(),'3')
     assert.deepEqual(errors,[])
    }
    if(name==='wind-lab/'){
     for(const [button,value] of [['low','50.0%'],['high','80.0%'],['a','28.125%'],['b','34.375%']]){
      await page.locator('#'+button).click()
      assert.equal(await page.locator(button.length>1?'#power':'#actual').textContent(),value)
      if(button.length===1)assert.equal(await page.locator('#error').textContent(),'3.125 points')
     }
     await page.locator('#mix').fill('50')
     assert.equal(await page.locator('#power').textContent(),'65.0%')
     assert.equal(await page.locator('#actual').textContent(),'65.000%')
     assert.deepEqual(errors,[])
    }
    // Footer is actually reachable and its visible target retains the exact URL.
    await page.getByRole('link',{name:name===''?'Explore the Svyable galaxy':'Explore LibLib',exact:true}).scrollIntoViewIfNeeded()
    assert.ok(await page.getByRole('link',{name:name===''?'Explore the Svyable galaxy':'Explore LibLib',exact:true}).isVisible())
    console.log('PASS',lib,name||'home',width,'CSS px',result.overflow)
   }catch(err){failures.push([name,width,err.message]);console.error('FAIL',lib,name,width,err.message)}
   finally{page.off('pageerror',onerror)}
  }
 }
 }finally{await browser.close();server.close()}
 assert.deepEqual(failures,[]);console.log('MOBILE_PAGES_PASS',lib,files.length,'routes',files.length*3,'viewport checks')
})().catch(e=>{console.error(e);server.close();process.exitCode=1})
