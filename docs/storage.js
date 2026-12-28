// SPDX-License-Identifier: 0BSD
(function (root) {
  'use strict';
  function solve(net, reserve=0n) {
    if (!Array.isArray(net) || net.length < 1 || net.length > 96 ||
        net.some(x=>typeof x !== 'bigint') || typeof reserve !== 'bigint' || reserve < 0n) {
      throw Error('Expected 1–96 integer increments and a nonnegative integer reserve.');
    }
    const prefixes=[0n];
    for (const x of net) prefixes.push(prefixes[prefixes.length-1]+x);
    const lo=prefixes.reduce((a,b)=>a<b?a:b);
    const hi=prefixes.reduce((a,b)=>a>b?a:b);
    const capacity=reserve+hi-lo;
    const initial=reserve-lo;
    const states=prefixes.map(x=>initial+x);
    return {prefixes, lo, hi, capacity, initial, states, total:prefixes[prefixes.length-1]};
  }
  function parse(text,reserveText) {
    const tokens=text.trim().split(/[\s,;]+/).filter(Boolean);
    if (!tokens.length || tokens.length>96 || tokens.some(t=>!/^[-+]?\d{1,12}$/.test(t)))
      throw Error('Enter 1–96 signed integers, each at most 12 digits.');
    if (!/^\d{1,12}$/.test(reserveText)) throw Error('Enter a nonnegative integer reserve.');
    return {net:tokens.map(t=>BigInt(t)), reserve:BigInt(reserveText)};
  }
  const api={solve,parse};
  if (typeof module !== 'undefined' && module.exports) module.exports=api;
  else root.EnergyStorage=api;
})(globalThis);
