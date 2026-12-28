// SPDX-License-Identifier: 0BSD
(async function(){
'use strict';
const $=id=>document.getElementById(id);
const repo='https://github.com/Svyable/EnergyLib';
function el(tag,text,cls){const a=document.createElement(tag);if(text!==undefined)a.textContent=text;if(cls)a.className=cls;return a;}
function link(text,href){const a=el('a',text);a.href=href;return a;}
try{
 const res=await fetch('catalog.json?view='+Date.now(),{cache:'no-store'});if(!res.ok)throw Error('Catalog artifact unavailable');
 const data=await res.json();
 $('heroTheoremCount').textContent=data.counts.verified;
 $('heroProofText').textContent=data.counts.verified+' of '+data.counts.discovered+' discovered theorem declarations have exact matching independent kernel-replay receipts. No imported engineering certificate is claimed.';
 const families=[...new Set(data.theorems.map(t=>t.family))].sort();
 for(const family of families){const o=el('option',family);o.value=family;$('catalogFamily').append(o);}
 function render(){
  const q=$('catalogSearch').value.trim().toLowerCase(),family=$('catalogFamily').value;
  const selected=data.theorems.filter(t=>(!family||t.family===family)&&(!q||
    (t.name+' '+t.statement+' '+t.family+' '+t.status).toLowerCase().includes(q)));
  $('catalogCount').textContent=selected.length+' of '+data.theorems.length+' declarations · '+selected.filter(t=>t.evidence).length+' exact-receipt verified';
  const grid=$('catalogGrid');grid.replaceChildren();
  if(!selected.length){grid.append(el('p','No matching theorems. Try another family or search term.','muted'));return}
  for(const t of selected){
   const card=el('article',undefined,'proof-card');card.append(el('span',t.family,'family'),el('h3',t.name),el('p',t.statement));
   const badge=el('span',t.evidence?'Kernel replay passed':'Discovered · not verified',t.evidence?'pill':'pill planned');badge.style.alignSelf='start';badge.style.marginBottom='.65rem';card.append(badge,link('Exact source ↗',t.sourceUrl));
   if(t.evidence){card.append(link(t.evidence.localReplayUrl?'Hosted Lean build ↗':'CI and independent replay ↗',repo+'/actions/runs/'+t.evidence.workflowRun+'/job/'+t.evidence.leanJob));if(t.evidence.localReplayUrl)card.append(link('Local named audit and independent replay ↗',t.evidence.localReplayUrl));}
   grid.append(card);
  }
 }
 const ev=$('proofEvidence');ev.replaceChildren(el('strong','Evidence policy'));
 ev.append(el('p','Catalog generated from source at '+data.sourceCommit.slice(0,12)+'. A theorem is marked verified only if its exact source-file Git blob matches a pinned receipt. New or edited declarations are discovered, not silently inheritors of older verification.'));
 const list=el('ul');
 const batches=new Map(data.theorems.filter(t=>t.evidence).map(t=>[t.evidence.proofCommit,t.evidence]));
 for(const [commit,e] of batches){const li=el('li');li.append(link('Proof source '+commit.slice(0,12),repo+'/tree/'+commit),document.createTextNode(' · '),link(e.localReplayUrl?'Hosted Lean build':'Lean build, axiom audit and fresh replay',repo+'/actions/runs/'+e.workflowRun+'/job/'+e.leanJob));if(e.localReplayUrl)li.append(document.createTextNode(' · '),link('Local named audit and independent replay',e.localReplayUrl));if(e.demoJob)li.append(document.createTextNode(' · '),link('Exact demo tests',repo+'/actions/runs/'+e.workflowRun+'/job/'+e.demoJob));list.append(li);}
 if(batches.size)ev.append(list);
 $('catalogSearch').addEventListener('input',render);$('catalogFamily').addEventListener('change',render);render();
}catch(e){
 $('heroTheoremCount').textContent='—';$('heroProofText').textContent='The generated proof inventory is not available. See the repository for exact verification receipts.';
 $('catalogCount').textContent='Catalog artifact unavailable.';$('proofEvidence').replaceChildren(el('p','No proof status can be inferred from a missing inventory.'),link('Repository verification status',repo+'/actions'));
}
})();
