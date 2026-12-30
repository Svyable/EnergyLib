// SPDX-License-Identifier: 0BSD
const {test} = require('node:test');
const assert = require('node:assert/strict');
const {fleetPlan} = require('../docs/fleet/solve.js');

const demo = {units:[{kw:40,q:10},{kw:25,q:45},{kw:25,q:20},{kw:10,q:70}],
  price:30, k:2, demand:90, low:40, high:80, up:35, down:25};

test('binding security floor costs two extra penalty units', () => {
  const z = fleetPlan(demo);
  assert.deepEqual([z.removed,z.cutoff,z.floor,z.left,z.right,z.reserve,z.chosen,z.value,z.optimum],
    [65,25,55,45,65,35,55,1950,2150]);
  assert.deepEqual(z.rows.map(r => [r.probability,r.loss]),
    [[10,100],[10,60],[25,35],[25,10],[30,0]]);
  assert.equal(fleetPlan({...demo, low:0, high:10, up:4, down:4, k:0}).chosen, null);
  assert.equal(fleetPlan({...demo, k:4}).feasible, false);
  assert.throws(() => fleetPlan({...demo, price:1.2}), RangeError);
  assert.throws(() => fleetPlan({...demo, high:101}), RangeError);
  assert.throws(() => fleetPlan({...demo, units:[]}), RangeError);
  assert.equal(fleetPlan({...demo, units:[{kw:0,q:0}], high:0, low:0, demand:0}).chosen,0);
});

test('constrained minimax purchase agrees with direct outage and decision enumeration', () => {
  // Exhaust all joint assignments on four equiprobable rows. Group by the
  // marginal counts and independently maximize the shortfall for every reserve.
  const caps = [2,3,4], worst = new Map();
  for (let assignment = 0; assignment < 4096; assignment++) {
    const counts = [0,0,0], losses = [0,0,0,0];
    for (let i = 0; i < 3; i++) for (let j = 0; j < 4; j++) {
      if ((assignment >> (4*i+j)) & 1) { counts[i]++; losses[j]+=caps[i]; }
    }
    if (!worst.has(counts.join())) worst.set(counts.join(), Array(10).fill(0));
    const row = worst.get(counts.join());
    for (let r = 0; r <= 9; r++) {
      const excess = losses.reduce((s,l) => s + 25 * Math.max(0,l-r),0);
      row[r] = Math.max(row[r],excess);
    }
  }
  let checked = 0;
  for (const [key, risks] of worst) {
    const units = key.split(',').map((q,i) => ({kw:caps[i],q:Number(q)*25}));
    for (const price of [0,17,25,43,50,75,100]) for (const k of [0,1,2,3,4]) {
      for (const [low,high,up,down,demand] of [[1,7,3,3,5],[2,6,2,4,7],[1,9,1,1,0],[0,9,9,9,9]]) {
        const z = fleetPlan({units,k,demand,low,high,up,down,price});
        const scores = [];
        for (let r=0;r<=9;r++) {
          if ([low,high].some(y => y-r>up || r-y>down)) continue;
          let works = true;
          for (let mask=0;mask<8;mask++) {
            const lost = caps.filter((_,i) => (mask>>i)&1);
            if (lost.length<=k && 9-lost.reduce((s,x)=>s+x,0)+r<demand) works=false;
          }
          if (works) scores.push([r,price*r+risks[r]]);
        }
        assert.equal(z.feasible, scores.length>0);
        if (scores.length) {
          assert.equal(z.optimum, Math.min(...scores.map(row=>row[1])));
          assert.ok(scores.some(([r,c])=>z.chosen===r && z.optimum===c));
        }
        checked++;
      }
    }
  }
  assert.equal(checked,17500);
});
