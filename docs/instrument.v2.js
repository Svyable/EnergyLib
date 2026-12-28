// SPDX-License-Identifier: 0BSD
(function(){
'use strict';
const $=id=>document.getElementById(id);
const ns='http://www.w3.org/2000/svg';
function renderPlot(result,reserve){
 const {states,capacity}=result,svg=$('plot'),width=470,height=250;
 svg.replaceChildren();
 function el(tag,attrs={},text){const a=document.createElementNS(ns,tag);for(const [k,v] of Object.entries(attrs))a.setAttribute(k,String(v));if(text!==undefined)a.textContent=text;svg.append(a);return a;}
 el('title',{id:'plotTitle'},'Ideal storage trajectory');
 el('desc',{id:'plotDesc'},'Boundary states range from '+reserve+' to '+capacity+' energy units.');
 const range=capacity-reserve,x=i=>52+i*(width-72)/(states.length-1);
 const y=v=>range===0n?116:198-154*Number(v-reserve)/Number(range);
 el('line',{x1:52,y1:198,x2:width-20,y2:198,stroke:'#c9deda'});
 el('line',{x1:52,y1:32,x2:52,y2:198,stroke:'#c9deda'});
 const limits=range===0n?[[reserve,'Reserve = capacity']]:[[reserve,'Reserve'],[capacity,'Capacity']];
 for(const [v,label] of limits){
   el('line',{x1:52,y1:y(v),x2:width-20,y2:y(v),stroke:'#74aaa8','stroke-dasharray':'5 5'});
   el('text',{x:54,y:y(v)-8,fill:'#40666a','font-size':11},label);
 }
 const textStyle={fill:'#42626d','font-size':11,'text-anchor':'middle'};
 const ticks=states.length<=7?Array.from(states.keys()):[0,Math.floor((states.length-1)/2),states.length-1];
 for(const i of ticks){el('line',{x1:x(i),x2:x(i),y1:198,y2:204,stroke:'#a8c2c1'});el('text',{x:x(i),y:218,...textStyle},String(i));}
 el('text',{x:width/2,y:240,...textStyle},'Discrete boundary');
 el('text',{x:13,y:116,fill:'#42626d','font-size':11,'text-anchor':'middle',transform:'rotate(-90 13 116)'},'Stored energy');
 el('polyline',{points:states.map((v,i)=>x(i)+','+y(v)).join(' '),fill:'none',stroke:'#15658a','stroke-width':3,'stroke-linejoin':'round','vector-effect':'non-scaling-stroke'});
 states.forEach((v,i)=>el('circle',{cx:x(i),cy:y(v),r:states.length>30?2:4,fill:'#08795d'}));
}
function calculate(){
 try{
  const {net,reserve}=EnergyStorage.parse($('net').value,$('reserve').value);
  const r=EnergyStorage.solve(net,reserve);
  $('error').textContent='';$('cap').textContent=String(r.capacity);$('init').textContent=String(r.initial);
  $('netTotal').textContent=String(r.total);$('cyclic').textContent=r.total===0n?'Yes':'No';
  $('summary').textContent='All '+r.states.length+' boundaries fit reserve '+reserve+' through capacity '+r.capacity+'.';
  renderPlot(r,reserve);
  const rows=$('rows');rows.replaceChildren();
  r.states.forEach((v,i)=>{const tr=document.createElement('tr');for(const text of [i,r.prefixes[i],v]){const td=document.createElement('td');td.textContent=String(text);tr.append(td)}rows.append(tr)});
 }catch(e){$('error').textContent=e.message}
}
$('scheduleForm').addEventListener('submit',e=>{e.preventDefault();calculate()});
document.querySelectorAll('button[data-net]').forEach(button=>button.addEventListener('click',()=>{$('net').value=button.dataset.net;calculate()}));
calculate();
})();
