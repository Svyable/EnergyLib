// SPDX-License-Identifier: 0BSD
function check(c,msg){if(!c)throw Error(msg);}
let traces=0,tailChecks=0,robustChecks=0,envelopeSums=0,strictWitnesses=0;
function fits(q,C) {
 let state=C;
 for(const x of q) { state=Math.min(C,state-x); if(state<0)return false; }
 return true;
}
function go(U,q){
 if(q.length===U.length){
  traces++;
  let sum=U.reduce((a,b)=>a+b,0);
  check(fits(q,sum),"cell bound did not suffice");
  for(let i=0;i<=q.length;i++)for(let j=i;j<=q.length;j++){
   check(q.slice(i,j).reduce((a,b)=>a+b,0)<=U.slice(i,j).reduce((a,b)=>a+b,0),"interval");
   tailChecks++;
  }
  return;
 }
 for(let x=-2;x<=U[q.length];x++)go(U,q.concat(x));
}
for(let n=1;n<=4;n++){
 let U=Array.from({length:n},(_,i)=>2*i+1);
 go(U,[]);
 let sum=U.reduce((a,b)=>a+b,0);
 for(let c=0;c<=sum+1;c++){
  check(fits(U,c)===(c>=sum),"attained envelope obstruction");
  robustChecks++;
 }
}
// Integer-scaled exact ramp sums: cell numerator = L*step^2*(2k+1).
for(let n=0;n<=32;n++)for(let L=0;L<=12;L++)for(let step=0;step<=16;step++){
 let sum=0n;for(let k=0;k<n;k++)sum+=BigInt(L)*BigInt(step)**2n*BigInt(2*k+1);
 check(sum===BigInt(L)*BigInt(n*step)**2n,"triangular identity");envelopeSums++;
}
// Synthetic strict scaled family with q=(a,3a). Every rational c<4
// on the grid has a strictly larger realized total, though total<4.
for(let den=1;den<=32;den++)for(let num=-2*den;num<4*den;num++){
 let aNum=BigInt(Math.max(0,num)+4*den),aDen=BigInt(8*den);
 check(0n<=aNum&&aNum<aDen,"coefficient");
 check(4n*aNum*BigInt(den)>BigInt(num)*aDen,"near witness");
 strictWitnesses++;
}
check(!fits([2,-2],0) && [2,-2].reduce((x,y)=>x+y,0)===0,"total-only negative control");
console.log(JSON.stringify({traces,tailChecks,robustChecks,envelopeSums,strictWitnesses}));
