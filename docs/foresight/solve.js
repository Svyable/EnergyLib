// SPDX-License-Identifier: 0BSD
'use strict';
(function(root){
const near=v=>Math.round(v*1e9)/1e9;
const miss=(G,p,q,H)=>Math.max(0,near((G-(p+q)*(H+1))/2));
// Fewest periods ahead that match perfect foresight. Infinity if none do.
const operate=(G,p,q)=>G<=0?0:p+q>0?Math.max(0,Math.ceil(near(G/(p+q)))-1):Infinity;
// Shortest rolling window, in steps, that certifies every plan.
const certify=(G,p,q)=>G<=0?0:Math.min(p,q)>0?Math.max(0,Math.ceil(near(G/Math.min(p,q)))-1):Infinity;
// Level at time 0 that splits the worst miss evenly between the two futures.
const hedge=(G,p,q,H)=>{
  const low=G-p*(H+1),high=q*(H+1);
  return Math.min(G,Math.max(0,(low+high)/2));
};
const api={miss,operate,certify,hedge};
if(typeof module!=='undefined')module.exports=api;else root.Foresight=api;
})(typeof window==='undefined'?globalThis:window);
