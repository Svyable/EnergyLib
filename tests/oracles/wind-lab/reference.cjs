// SPDX-License-Identifier: 0BSD
// Independent exact integer oracle. WindLab speed unit is 1 m/s.
'use strict';
const abs=x=>x<0n?-x:x;
const assert=(p,m)=>{if(!p)throw Error(m)};
function reference(j,mode='live'){
  assert(Number.isInteger(j)&&j>=0&&j<=100,'slider');
  assert(['live','a','b'].includes(mode),'mode');
  const k=BigInt(j);
  const rw=[14n*k,40n*(100n-k),35n*k,30n*(100n-k)+21n*k];
  const rv=[0n,6n,12n,20n], rd=7000n;
  const sum=(a,b,p)=>a.reduce((s,w,i)=>s+w*b[i]**BigInt(p),0n);
  assert(sum(rw,rv,0)===rd && rw.every(w=>w>=0n),'mass');
  assert(sum(rw,rv,1)===12n*rd && sum(rw,rv,2)===192n*rd,'raw statistics');
  assert(rw[3]>0n,'positive maximum');
  const raw=rw.reduce((s,w,i)=>s+w*(rv[i]>12n?12n:rv[i])**3n,0n);
  assert(10n*raw===(5n*100n+3n*k)*rd*12n**3n/100n,'raw power');
  const w=mode==='live'?rw:[1n,2n], d=mode==='live'?rd:3n;
  const v=mode==='live'?rv:mode==='a'?[0n,9n]:[12n,3n];
  const z=v.map(x=>(x>12n?12n:x)/3n); // exact quarter units
  assert(v.every(x=>x>=0n&&(x>=12n||x%3n===0n)),'supported speeds');
  const m=sum(w,z,1), s=sum(w,z,2), p=sum(w,z,3);
  // common denominator 64d: (3/2)s/16d -(9/16)m/4d +1/32.
  const e=6n*s-9n*m+2n*d, err=abs(e-p);
  assert(err<=2n*d,'native error certificate');
  return {raw:[raw,rd*12n**3n],m:[m,4n*d],s:[s,16n*d],
    estimate:[e,64n*d],actual:[p,64n*d],error:[err,64n*d],
    weights:rw.map(n=>[n,rd]),radius:[1n,32n]};
}
function withinRound(text,ratio,scale,places,suffix=''){
  assert(text.endsWith(suffix),'suffix '+text);
  const str=suffix?text.slice(0,-suffix.length):text;
  assert(new RegExp('^-?\\d+\\.\\d{'+places+'}$').test(str),'digits '+text);
  const n=BigInt(str.replace('.','')), [a,b]=ratio;
  // Inclusive half-last-digit to allow either IEEE rounding on an exact tie.
  assert(2n*abs(n*b-a*BigInt(scale)*10n**BigInt(places))<=b,
    'rounded mismatch '+text+' vs '+a+'/'+b+' scale '+scale);
}
module.exports={reference,withinRound};
