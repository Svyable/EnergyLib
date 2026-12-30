// SPDX-License-Identifier: 0BSD
'use strict';
const $ = id => document.getElementById(id);
const show = (id,s) => { $(id).textContent = s; };
const money = n => (n/100).toFixed(2);
const fields = ['price','k','demand','low','high','up','down'];
const demo = {units:[[40,10],[25,45],[25,20],[10,70]],
  price:30,k:2,demand:90,low:40,high:80,up:35,down:25};
const tie = {...demo,units:[[10,60],[30,20]],price:20,k:0,demand:40,low:0,high:40,up:40,down:40};
const gap = {...demo,units:[[4,20],[6,60]],price:50,k:0,demand:10,low:0,high:10,up:4,down:4};
let certificate;
function chart(z) {
  const sx = n => 50 + (n/Math.max(1,z.total))*490;
  const peak = Math.max(1,...z.curve.map(row=>row[1]));
  const sy = n => 191-157*n/peak;
  const path = z.curve.map(([r,c])=>sx(r)+','+sy(c)).join(' ');
  // Coordinates and text in this SVG come only from the checked integer model.
  let svg = '<svg role="img" aria-label="Worst total cost against reserve in kilowatts" viewBox="0 0 590 240" xmlns="http://www.w3.org/2000/svg" font-family="system-ui" font-size="19" fill="#385d59">';
  if (z.feasible) svg += '<rect x="'+sx(z.lo)+'" y="22" width="'+Math.max(2,sx(z.hi)-sx(z.lo))+'" height="169" fill="#c8f3db"/>';
  for(const n of [0,peak/2,peak]) {
    svg += '<path d="M50 '+sy(n)+' H540" stroke="#a5bdb3" stroke-dasharray="4 5"/>';
  }
  svg += '<polyline points="'+path+'" fill="none" stroke="#0a6255" stroke-width="4" stroke-linejoin="round"/>';
  svg += '<circle cx="'+sx(z.reserve)+'" cy="'+sy(z.value)+'" r="10" stroke="#102f34" stroke-width="3" fill="white"/>';
  if (z.feasible) svg += '<circle cx="'+sx(z.chosen)+'" cy="'+sy(z.optimum)+'" r="7" stroke="#102f34" stroke-width="2" fill="#ffc169"/>';
  svg += '<text x="48" y="14">'+money(peak)+' cost units</text><text x="25" y="197">0</text><text x="48" y="223">0 kW</text><text x="544" y="223" text-anchor="end">'+z.total+' kW</text></svg>';
  $('chart').innerHTML = svg;
}
function refresh() {
  certificate = null;
  const data = Object.fromEntries(fields.map(key=>[key,$(key).valueAsNumber]));
  data.units = Array.from($('units').children, row=>({
    kw:row.children[1].valueAsNumber, q:row.children[2].valueAsNumber
  }));
  $('save').disabled = true;
  $('results').hidden = true;
  try {
    const z = fleetPlan(data);
    show('error','');
    const {chosen,lo,hi,feasible,rows} = z;
    show('chosen',feasible?chosen+' kW':'Infeasible');
    show('opt',feasible?money(z.optimum):'—');
    show('reason',feasible?
      'Reserve costs '+money(z.payment)+' and worst residual shortage costs '+money(z.optimum-z.payment)+'. The constraints add '+money(z.optimum-z.value)+' to the minimum.':
      'The minimum required setpoint is '+lo+' kW, but the maximum is '+hi+' kW. The gap is '+(lo-hi)+' kW.');
    show('band',feasible?lo+'–'+hi+' kW feasible':'Empty interval');
    show('legend',feasible?'Green shading marks feasible contracts. The open circle is the unconstrained optimum and the amber dot is the chosen contract.':'The open circle marks the economic optimum before either requirement. No contract passes both tests.');
    chart(z);
    show('security',(z.lostUnits.length?'Losing units '+z.lostUnits.join(', '):'No outage')+
      ' removes '+z.removed+' of '+z.total+' kW. To meet '+data.demand+' kW, reserve at least '+z.floor+' kW. A cutoff of '+z.cutoff+' gives the same worst loss, '+data.k+' × '+z.cutoff+' plus '+(z.dual-data.k*z.cutoff)+' kW above the cutoff.');
    show('ramp',z.left>z.right?'No starting point reaches both targets. The higher target requires at least '+z.left+' kW. The lower allows at most '+z.right+' kW.':
      'From any starting value in ['+z.left+', '+z.right+'] kW, the next move can reach either '+data.low+' or '+data.high+' kW.');
    show('economic','Units with outage probability at least '+data.price+'% account for '+z.reserve+' kW. Buying this amount before imposing either test costs '+money(z.value)+' in the worst case. This convention includes ties.');
    $('rows').replaceChildren();
    for(const row of rows) {
      const tr = document.createElement('tr');
      for(const cell of [row.failed.join(', ')||'None',row.probability+'%',row.loss,feasible?Math.max(0,row.loss-chosen):'—']) {
        const td=document.createElement('td'); td.textContent=cell; tr.append(td);
      }
      $('rows').append(tr);
    }
    show('sum','Total probability 100%. Each unit’s probability equals the sum of the rows where it is out.');
    certificate = {model:'EnergyLib Fleet Desk v1',units:'kW, integer percentages, costs in hundredths of a penalty unit',input:data,result:z};
    $('save').disabled = false;
    $('results').hidden = false;
  } catch(err) {
    show('error',err.message);
  }
}
function labelRows() {
  const rows=Array.from($('units').children);
  rows.forEach((row,i)=>{
    const label='Unit '+(i+1);
    row.children[0].textContent=i+1;
    row.children[1].setAttribute('aria-label',label+' capacity in kW');
    row.children[2].setAttribute('aria-label',label+' outage probability in percent');
    row.children[3].setAttribute('aria-label','Remove '+label);
    row.children[3].disabled=rows.length===1;
  });
  $('add').disabled=rows.length>=100;
}
function addUnit(kw,q) {
  const row=document.createElement('div');
  row.className='unit';
  row.innerHTML='<small></small><input type="number" min="0" max="1000000"><input type="number" min="0" max="100"><button>×</button>';
  row.children[1].value=kw; row.children[2].value=q;
  row.children[3].onclick=()=>{row.remove();labelRows();refresh()};
  $('units').append(row);
}
function loadCase(data) {
  $('units').replaceChildren();
  for(const pair of data.units) addUnit(...pair);
  for(const key of fields) $(key).value=data[key];
  labelRows();
  refresh();
}
$('inputs').addEventListener('input',refresh);
for (const [name,data] of Object.entries({demo,tie,gap})) $(name).onclick=()=>loadCase(data);
$('add').onclick=()=>{addUnit(10,10);labelRows();refresh();$('units').lastElementChild.children[1].focus()};
$('save').onclick=()=>{
  if (!certificate) return;
  const link=document.createElement('a');
  link.href=URL.createObjectURL(new Blob([JSON.stringify(certificate,null,2)],{type:'application/json'}));
  link.download='fleet-certificate.json';
  link.click();
  setTimeout(()=>URL.revokeObjectURL(link.href),1000);
};
loadCase(demo);
