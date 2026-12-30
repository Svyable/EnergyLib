// SPDX-License-Identifier: 0BSD
// Independent finite checks of the formulas. All arithmetic is integral.
// These checks exercise examples, while the Lean modules handle general inputs.
const { test } = require('node:test');
const assert = require('node:assert/strict');

function tuples(values, length) {
  let rows = [[]];
  for (let i = 0; i < length; i++) {
    rows = rows.flatMap(row => values.map(v => [...row, v]));
  }
  return rows;
}

const limits = tuples([0, 1, 2], 2);
const levels = [0, 1, 2, 3];

function canFinish(branch, y) {
  for (let z = branch.lo; z <= branch.hi; z++) {
    if (z - y <= branch.up && y - z <= branch.down) return true;
  }
  return false;
}

function forwardStep(branch, y) {
  const z = Math.max(branch.lo, y - branch.down);
  return z <= branch.hi && z - y <= branch.up && y - z <= branch.down;
}

test('causal ramp intervals and least commands agree with integer dispatch enumeration', () => {
  // Include empty terminal windows to exercise the backward validity guard.
  const branches = tuples(levels, 2).flatMap(([lo, hi]) =>
    limits.map(([up, down]) => ({ lo, hi, up, down })));
  let count = 0, causal = 0, informed = 0;
  for (const a of branches) for (const b of branches) {
    const lo = Math.max(a.lo - a.up, b.lo - b.up);
    const hi = Math.min(a.hi + a.down, b.hi + b.down);
    const valid = a.lo <= a.hi && b.lo <= b.hi && lo <= hi;
    for (const [up, down] of limits) for (const x of levels) {
      let shared = false, left = false, right = false;
      for (let y = x - down; y <= x + up; y++) {
        const first = canFinish(a, y), second = canFinish(b, y);
        left ||= first;
        right ||= second;
        shared ||= first && second;
      }
      const backward = valid && lo - up <= x && x <= hi + down;
      const y = Math.max(lo, x - down);
      const forward = y - x <= up && x - y <= down && forwardStep(a, y) && forwardStep(b, y);
      if (forward !== shared || backward !== shared) {
        assert.fail(JSON.stringify({ a, b, x, up, down, forward, backward, shared }));
      }
      count++;
      if (shared) causal++;
      if (left && right) informed++;
    }
  }
  assert.deepEqual([count, causal, informed, informed - causal], [746496, 223722, 231030, 7308]);
});

function popcount(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}

test('worst outage subset matches the best nonnegative threshold, including unused slots', () => {
  let count = 0;
  for (let n = 0; n <= 5; n++) for (const fleet of tuples([-1, 0, 1, 3], n)) {
    for (let k = 0; k <= n + 1; k++) {
      let worst = 0;
      for (let mask = 0; mask < 1 << n; mask++) {
        if (popcount(mask) > k) continue;
        const loss = fleet.reduce((s, a, i) => s + (mask & (1 << i) ? a : 0), 0);
        worst = Math.max(worst, loss);
      }
      const costs = [0, ...fleet].filter(t => t >= 0).map(t =>
        fleet.reduce((s, a) => s + Math.max(0, a - t), k * t));
      assert.equal(Math.min(...costs), worst, JSON.stringify({ fleet, k }));
      count++;
    }
  }
  assert.equal(count, 9102);
});

test('weighted strict and inclusive tails identify all capped minimizers on a half-unit grid', () => {
  // Double the losses, caps and reserve to check flat segments between knots.
  const weights = tuples([0, 1, 2], 3);
  let count = 0;
  for (const loss of tuples([-2, 0, 2, 6], 3)) for (const w of weights) {
    for (const cap of [0, 2, 4, 6, 8]) for (let price = -1; price <= 7; price++) {
      const costs = [];
      for (let r = 0; r <= cap; r++) {
        costs.push(loss.reduce((s, v, i) => s + w[i] * Math.max(0, v - r), price * r));
      }
      const best = Math.min(...costs);
      const knots = [0, cap, ...loss.filter(v => 0 <= v && v <= cap)];
      assert.equal(Math.min(...knots.map(r => costs[r])), best);
      for (let r = 0; r <= cap; r++) {
        let strict = 0, inclusive = 0;
        for (let i = 0; i < loss.length; i++) {
          if (r < loss[i]) strict += w[i];
          if (r <= loss[i]) inclusive += w[i];
        }
        const optimal = (r === cap || strict <= price) && (r === 0 || price <= inclusive);
        if (optimal !== (costs[r] === best)) {
          assert.fail(JSON.stringify({ w, loss, price, cap, r, costs }));
        }
        count++;
      }
    }
  }
  assert.equal(count, 388800);
});

test('four equal-weight scenarios admit a common worst coupling and an optimal reserve', () => {
  // Each unit has a four-bit outage mask. Prices and marginal probabilities
  // are in quarters, so objective and value below are four times actual cost.
  const capacity = [2, 3, 4];
  const total = capacity.reduce((s, a) => s + a, 0);
  const masks = Array.from({ length: 16 }, (_, i) => i);
  const assignments = tuples(masks, capacity.length);
  const maxima = new Map();
  let upperChecks = 0, lowerChecks = 0;
  for (const assignment of assignments) {
    const q = assignment.map(popcount);
    const deficits = levels.map(row => capacity.reduce((s, a, i) =>
      s + (assignment[i] & (1 << row) ? a : 0), 0));
    const key = q.join();
    if (!maxima.has(key)) maxima.set(key, Array(total + 1).fill(0));
    const worst = maxima.get(key);
    const excess = [];
    for (let r = 0; r <= total; r++) {
      excess[r] = deficits.reduce((s, v) => s + Math.max(0, v - r), 0);
      worst[r] = Math.max(worst[r], excess[r]);
    }
    for (let p = 0; p <= 4; p++) {
      const rStar = capacity.reduce((s, a, i) => s + (q[i] >= p ? a : 0), 0);
      const value = capacity.reduce((s, a, i) => s + a * Math.min(q[i], p), 0);
      assert.ok(p * rStar + excess[rStar] <= value);
      upperChecks++;
    }
  }
  assert.equal(maxima.size, 125);
  for (const q of tuples([0, 1, 2, 3, 4], capacity.length)) {
    // Independently construct the nested coupling. It maximizes residual
    // loss for every reserve, including r = 0 and r = total capacity.
    const nested = levels.map(row => capacity.reduce((s, a, i) =>
      s + (row < q[i] ? a : 0), 0));
    for (let r = 0; r <= total; r++) {
      const residual = nested.reduce((s, v) => s + Math.max(0, v - r), 0);
      assert.equal(residual, maxima.get(q.join())[r]);
      for (let p = 0; p <= 4; p++) {
        const value = capacity.reduce((s, a, i) => s + a * Math.min(q[i], p), 0);
        assert.ok(p * r + residual >= value);
        // At a tie either common convention (all or no tied units) attains.
        const excludeTies = p === 4 ? 0 : nested[p];
        const includeTies = p === 0 ? total : nested[p - 1];
        if (excludeTies <= r && r <= includeTies) assert.equal(p * r + residual, value);
        lowerChecks++;
      }
    }
  }
  assert.deepEqual([upperChecks, lowerChecks], [20480, 6250]);
});
