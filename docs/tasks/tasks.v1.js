// SPDX-License-Identifier: 0BSD
'use strict';
const byId = id => document.getElementById(id);
const el = (tag,text,cls) => {const node=document.createElement(tag);node.textContent=text;if(cls)node.className=cls;return node;};
const link = (text,url) => {const node=el('a',text);node.href=url;return node;};
function mount(tasks){
  [...new Set(tasks.map(t=>t.family))].sort().forEach(f=>{const opt=el('option',f.replace(/([a-z])([A-Z])/g,'$1 $2'));opt.value=f;byId('family').append(opt);});
  function render(){
    const q=byId('query').value.toLowerCase().trim(), family=byId('family').value, difficulty=byId('difficulty').value;
    const selected=tasks.filter(t=>(!family||family===t.family)&&(!difficulty||difficulty===t.difficulty)&&JSON.stringify(t).toLowerCase().includes(q));
    byId('count').textContent=selected.length+' of '+tasks.length+' open proof tasks';
    byId('cards').replaceChildren(...selected.map(t=>{
      const card=el('article','','card');card.id=t.id;
      card.append(el('div',t.id+' · '+t.family.replace(/([a-z])([A-Z])/g,'$1 $2'),'label'),el('h2',t.title),el('span',t.difficulty+' · '+t.status,'pill'),el('p',t.description),el('p',t.statement,'statement'),el('h3','Acceptance criteria'));
      const ul=el('ul','');t.acceptance.forEach(a=>ul.append(el('li',a)));card.append(ul);
      const deps=el('p','Dependencies: ','muted');if(!t.dependencies.length)deps.append('none');else t.dependencies.forEach((d,i)=>{if(i)deps.append(' · ');const a=link(d,'#'+d);a.addEventListener('click',()=>{byId('query').value=d;byId('family').value='';byId('difficulty').value='';render();});deps.append(a);});card.append(deps);
      const source=link(t.declaration,'https://github.com/Svyable/EnergyLib/blob/main/'+t.module.replaceAll('.','/')+'.lean');source.className='decl';card.append(source);return card;
    }));
  }
  ['query','family','difficulty'].forEach(id=>byId(id).addEventListener(id==='query'?'input':'change',render));render();
}
fetch('../tasks.json?view='+Date.now(),{cache:'no-store'}).then(r=>{if(!r.ok)throw Error('unavailable');return r.json();}).then(x=>{if(x.schemaVersion!==1||!Array.isArray(x.tasks))throw Error('invalid');mount(x.tasks);}).catch(()=>byId('count').textContent='Task inventory unavailable. Use the JSON link above.');
