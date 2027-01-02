// SPDX-License-Identifier: 0BSD
'use strict';
const {chromium}=require('playwright');
const {pathToFileURL}=require('node:url');
const path=require('node:path');
const assert=require('node:assert/strict');
const {check}=require('./compare.cjs');
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||undefined,args:['--no-sandbox']});
 try{
  for(const width of [320,390,1280]){
   const page=await browser.newPage({viewport:{width,height:900},reducedMotion:'reduce'});
   const errors=[];page.on('pageerror',e=>errors.push(e.message));
   await page.goto(pathToFileURL(path.resolve('docs/wind-lab/index.html')).href);
   async function read(){
    return page.evaluate(()=>Object.fromEntries(['power','energy','est','actual','error','record','chart','a','b','live'].map(id=>{
      const e=document.getElementById(id);
      return [id,{textContent:e.textContent,innerHTML:e.innerHTML,attrs:{'aria-pressed':e.getAttribute('aria-pressed')}}];
    })));
   }
   check(await read(),0,'live');
   await page.locator('#high').click();check(await read(),100,'live');
   await page.locator('#a').click();check(await read(),100,'a');
   await page.locator('#b').click();check(await read(),100,'b');
   await page.locator('#live').click();check(await read(),100,'live');
   await page.locator('#mix').focus();await page.keyboard.press('Home');check(await read(),0,'live');
   await page.keyboard.press('ArrowRight');check(await read(),1,'live');
   await page.locator('#low').click();check(await read(),0,'live');
   assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),'overflow '+width);
   assert.deepEqual(errors,[]);
   await page.close();
   console.log('Wind Lab actual browser controls passed at '+width);
  }
 }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1});
