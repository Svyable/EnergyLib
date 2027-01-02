// SPDX-License-Identifier: 0BSD
'use strict';
// DC power flow on a small labelled grid. lines: [from, to, reactance].
(function(root){
function flow(n,lines,inj,out=-1){
  const a=Array.from({length:n-1},(_,i)=>[...Array(n-1).fill(0),inj[i]]);
  lines.forEach(([i,j,x],k)=>{
    if(k===out||i===j)return;
    for(const [p,q,s] of [[i,i,1],[j,j,1],[i,j,-1],[j,i,-1]])if(p<n-1&&q<n-1)a[p][q]+=s/x;
  });
  for(let c=0;c<n-1;c++){
    let p=c;for(let r=c;r<n-1;r++)if(Math.abs(a[r][c])>Math.abs(a[p][c]))p=r;
    if(Math.abs(a[p][c])<1e-10)return null;
    [a[c],a[p]]=[a[p],a[c]];
    const d=a[c][c];a[c]=a[c].map(v=>v/d);
    for(let r=0;r<n-1;r++)if(r!==c){const k=a[r][c];a[r]=a[r].map((v,i)=>v-k*a[c][i]);}
  }
  const th=[...a.map(r=>r[n-1]),0];
  return lines.map(([i,j,x],k)=>k===out?0:(th[i]-th[j])/x);
}
function redundancy(n,lines){
  return lines.map(([i,j],k)=>{const u=Array(n).fill(0);u[i]+=1;u[j]-=1;return 1-flow(n,lines,u)[k];});
}
const energy=(lines,f)=>lines.reduce((s,[, ,x],k)=>s+x*f[k]*f[k],0);
const api={flow,redundancy,energy};
if(typeof module!=='undefined')module.exports=api;else root.LineTrip=api;
})(typeof window==='undefined'?globalThis:window);
