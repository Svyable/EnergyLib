// SPDX-License-Identifier: 0BSD
// Exhaustive, integer-arithmetic cross-check of the Lean model. This does
// not import the desk solver. One unit of energy is represented by 6 ticks.
'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');

test('balanced residuals, cut attainment, worst-k sums and forecast stability on three nodes', () => {
  const arcs = [[0,1],[0,2],[1,0],[1,2],[2,0],[2,1]];
  const loads = [];
  for (const a of [-6,0,6]) for (const b of [-6,0,6]) for (const c of [-6,0,6])
    loads.push([a,b,c]);
  let grids = 0, comparisons = 0, balanced = 0, multiple = 0;
  let thresholds = 0, pairs = 0, incomplete = 0;
  function distance(a, b) {
    return Math.max(...a.map((x,i) => Math.abs(x - b[i])));
  }
  function le(a, b) { return a.every((x, i) => x <= b[i]); }

  for (let mask = 0; mask < 64; mask++) {
    const cap = arcs.map((_,i) => mask & (1 << i) ? 6 : 0);
    const results = [];
    for (const d of loads) {
      grids++;
      const f = Array(6).fill(0), r = d.slice();
      const least = [Infinity,Infinity,Infinity];
      let vector, count = 0, worstForwardOnly = 0;
      function visit(edge) {
        if (edge < arcs.length) {
          const [i,j] = arcs[edge];
          for (let x = 0; x <= cap[edge]; x++) {
            f[edge] = x;
            r[i] += x;
            r[j] -= x;
            visit(edge + 1);
            r[i] -= x;
            r[j] += x;
          }
          return;
        }
        comparisons++;
        const a = Math.max(0,r[0]), b = Math.max(0,r[1]), c = Math.max(0,r[2]);
        const total = a+b+c;
        least[0] = Math.min(least[0], Math.max(a,b,c));
        least[1] = Math.min(least[1], total - Math.min(a,b,c));
        least[2] = Math.min(least[2], total);
        let reverseOK = true;
        for (let e = 0; e < arcs.length; e++) {
          const [i,j] = arcs[e];
          if (r[i] < r[j] && f[e] < cap[e]) return;
          if (r[i] > r[j] && f[e] > 0) reverseOK = false;
        }
        worstForwardOnly = Math.max(worstForwardOnly, total);
        if (!reverseOK) return;
        if (vector) assert.deepEqual(r, vector);
        else vector = r.slice();
        count++;
      }
      visit(0);
      assert.ok(count > 0);
      balanced += count;
      if (count > 1) multiple++;
      if (worstForwardOnly > least[2]) incomplete++;
      const [p,q,s] = vector.map(x => Math.max(0,x)).sort((a,b) => b-a);
      assert.deepEqual([p,p+q,p+q+s], least);
      results.push(vector);

      for (let b = -6; b <= 6; b++) {
        thresholds++;
        const value = vector.reduce((sum,x) => sum + Math.max(0,x-b),0);
        const island = vector.reduce((set,x,i) => x > b ? set | (1 << i) : set,0);
        for (let set = 0; set < 8; set++) {
          const inside = i => set & (1 << i);
          let gap = d.reduce((v,x,i) => v + (inside(i) ? x-b : 0),0);
          arcs.forEach(([i,j],e) => { if (!inside(i) && inside(j)) gap -= cap[e]; });
          assert.ok(gap <= value);
          if (set === island) assert.equal(gap, value);
        }
      }
    }
    for (const [i,x] of loads.entries()) for (const [j,y] of loads.entries()) {
      pairs++;
      assert.ok(distance(results[i],results[j]) <= distance(x,y));
      if (le(x,y)) assert.ok(le(results[i],results[j]));
    }
  }
  assert.deepEqual({grids,comparisons,balanced,multiple,thresholds,pairs,incomplete}, {
    grids:1728, comparisons:7077888, balanced:37128, multiple:915,
    thresholds:22464, pairs:46656, incomplete:1092
  });
});
