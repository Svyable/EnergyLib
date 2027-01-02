// SPDX-License-Identifier: 0BSD
'use strict';
(function(root){
const sum=a=>a.reduce((x,y)=>x+y,0);
// Cheapest cut for a downward event on sources with masses a, b and outputs w.
function worst(a,b,w,event){
  let best=1;
  a.forEach((_,i)=>{best=Math.min(best,sum(a.filter((_,k)=>w[k]<w[i]))+sum(b.filter((_,j)=>event(i,j))));});
  return best;
}
// The explicit joint law of the proof. Outcomes must be listed by rising output.
function twoBlock(a,b,M){
  const C=(x,y)=>Math.max(0,Math.min(x,M)+Math.min(y,M)-M)+Math.max(0,Math.max(x,M)+Math.max(y,M)-1-M);
  const acc=v=>v.reduce((r,x)=>[...r,r[r.length-1]+x],[0]),X=acc(a),Y=acc(b);
  return a.map((_,i)=>b.map((_,j)=>Math.max(0,C(X[i+1],Y[j+1])-C(X[i],Y[j+1])-C(X[i+1],Y[j])+C(X[i],Y[j]))));
}
const mass=(P,event)=>sum(P.map((r,i)=>sum(r.filter((_,j)=>event(i,j)))));
const rev=v=>[...v].reverse();
function study(a,b,w,s,D){
  const short=(i,j)=>w[i]+s[j]<D-1e-9,n=a.length-1,m=b.length-1;
  const ind=a.map(x=>b.map(y=>x*y)),hi=worst(a,b,w,short);
  const gone=worst(rev(a),rev(b),rev(w).map(x=>-x),(i,j)=>!short(n-i,m-j));
  const bad=twoBlock(a,b,hi),good=rev(twoBlock(rev(a),rev(b),gone)).map(rev);
  let split=Infinity;
  for(const t of [...w,...s.map(x=>D-x)])
    split=Math.min(split,sum(a.map((x,i)=>x*Math.max(0,t-w[i])))+sum(b.map((x,j)=>x*Math.max(0,D-t-s[j]))));
  const eue=sum(ind.map((r,i)=>sum(r.map((p,j)=>p*Math.max(0,D-w[i]-s[j])))));
  return {ind,bad,good,independent:mass(ind,short),worst:hi,best:1-gone,rule:Math.min(1,Math.sqrt(2*mass(ind,short))),split,eue,short};
}
// Least whole-unit reserve that keeps shortfall within target, when outputs are whole units.
function reserve(a,b,w,s,D,target){
  const least=f=>{let R=0;while(R<D&&f(D-R)>target+1e-9)R++;return Math.max(0,R);};
  return {independent:least(d=>study(a,b,w,s,d).independent),sure:least(d=>study(a,b,w,s,d).worst)};
}
const api={worst,twoBlock,mass,study,reserve};
if(typeof module!=='undefined')module.exports=api;else root.Dependence=api;
})(typeof window==='undefined'?globalThis:window);
