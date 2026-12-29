// SPDX-License-Identifier: 0BSD
'use strict';
const byId = id => document.getElementById(id);
const el = (tag,text,cls) => {const node=document.createElement(tag);node.textContent=text;if(cls)node.className=cls;return node;};
const link = (text,url) => {const node=el('a',text);node.href=url;return node;};
function mount(tasks, inventory){
  [...new Set(tasks.map(t=>t.family))].sort().forEach(f=>{const opt=el('option',f.replace(/([a-z])([A-Z])/g,'$1 $2'));opt.value=f;byId('family').append(opt);});
  function render(){
    const q=byId('query').value.toLowerCase().trim(), family=byId('family').value, difficulty=byId('difficulty').value;
    const selected=tasks.filter(t=>(!family||family===t.family)&&(!difficulty||difficulty===t.difficulty)&&JSON.stringify(t).toLowerCase().includes(q));
    byId('count').textContent=selected.length+' of '+tasks.length+' proposed proof tasks';
    byId('cards').replaceChildren(...selected.map(t=>{
      const card=el('article','','card');card.id=t.id;
      card.append(el('div',t.id+' · '+t.family.replace(/([a-z])([A-Z])/g,'$1 $2'),'label'),el('h2',t.title),el('span',t.difficulty+' · '+t.status,'pill'),el('p',t.description),el('p',t.statement,'statement'),el('h3','Acceptance criteria'));
      const ul=el('ul','');t.acceptance.forEach(a=>ul.append(el('li',a)));card.append(ul);
      const deps=el('p','Dependencies: ','muted');if(!t.dependencies.length)deps.append('none');else t.dependencies.forEach((d,i)=>{if(i)deps.append(' · ');const a=link(d,'#'+d);a.addEventListener('click',event=>{event.preventDefault();history.pushState(null,'','#'+d);focusTask(d);});deps.append(a);});card.append(deps);
      const row=inventory?.definitions?.find(d=>d.name===t.declaration&&d.module===t.module);
      const source=link(t.declaration,row?.sourceUrl||'https://github.com/Svyable/EnergyLib/blob/main/'+t.module.replaceAll('.','/')+'.lean');source.className='decl';card.append(source);
      const evidence=el('p',row?.status==='kernel-checked-definition'?'Kernel-checked definition · theorem remains open':'Source definition · theorem remains open','muted');
      if(row?.evidence?.workflowRun&&row?.evidence?.leanJob){evidence.append(' · ',link('Exact audit/replay receipt ↗','https://github.com/Svyable/EnergyLib/actions/runs/'+row.evidence.workflowRun+'/job/'+row.evidence.leanJob));}
      card.append(evidence);card.tabIndex=-1;return card;
    }));
  }
  function focusTask(id){
    if(!tasks.some(t=>t.id===id))return;
    byId('query').value=id;byId('family').value='';byId('difficulty').value='';render();
    const card=byId(id);if(card){card.focus({preventScroll:true});card.scrollIntoView({block:'nearest'});}
  }
  ['query','family','difficulty'].forEach(id=>byId(id).addEventListener(id==='query'?'input':'change',render));
  byId('clear').addEventListener('click',()=>{byId('query').value='';byId('family').value='';byId('difficulty').value='';render();byId('query').focus();});
  window.addEventListener('hashchange',()=>focusTask(location.hash.slice(1)));render();focusTask(location.hash.slice(1));
}
Promise.all([fetch('../tasks.json',{cache:'no-store'}).then(r=>{if(!r.ok)throw Error('unavailable');return r.json();}),fetch('../catalog.json',{cache:'no-store'}).then(r=>r.ok?r.json():null).catch(()=>null)]).then(([x,inventory])=>{if(x.schemaVersion!==1||x.library!=='EnergyLib'||!Array.isArray(x.tasks))throw Error('invalid');mount(x.tasks,inventory);}).catch(()=>byId('count').textContent='Task inventory unavailable. Use the JSON link above.');
