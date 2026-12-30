// SPDX-License-Identifier: 0BSD
// Integer kW and whole percentages. Monetary numerators use hundredths.
// The hard contingency and economic uncertainty sets are distinct.
function fleetPlan(input) {
  const {units, k, demand, low, high, up, down, price} = input;
  function integer(x, max) {
    if (!Number.isSafeInteger(x) || x < 0 || x > max) {
      throw new RangeError('Use whole numbers from 0 to ' + max.toLocaleString('en-US') + '.');
    }
  }
  if (!Array.isArray(units) || !units.length || units.length > 100) {
    throw new RangeError('Enter between 1 and 100 units.');
  }
  for (const {kw, q} of units) {
    integer(kw, 1000000);
    integer(q, 100);
  }
  integer(k, 100);
  integer(price, 100);
  for (const x of [demand, low, high, up, down]) integer(x, 100000000);
  const sum = f => units.reduce((s, row) => s + f(row), 0);
  const total = sum(u => u.kw);
  if (Math.max(low, high) > total) throw new RangeError('Each test target must fit the fleet rating.');
  const sorted = units.map((u, i) => ({...u, i})).sort((a, b) => b.kw - a.kw || a.i - b.i);
  const outage = sorted.slice(0, k);
  const removed = outage.reduce((s, u) => s + u.kw, 0);
  const cutoff = sorted[k]?.kw ?? 0;
  const dual = cutoff * k + sum(u => Math.max(0, u.kw - cutoff));
  const floor = Math.max(0, demand - total + removed);
  const left = Math.max(0, Math.max(low, high) - up);
  const right = Math.min(total, Math.min(low, high) + down);
  const lo = Math.max(floor, left);
  const hi = right;
  const feasible = lo <= hi;
  const reserve = sum(u => u.q >= price ? u.kw : 0);
  const value = sum(u => u.kw * Math.min(price, u.q));
  const chosen = feasible ? Math.max(lo, Math.min(hi, reserve)) : null;
  // One atom for each positive interval between distinct marginal probabilities.
  const grid = [...new Set([0, ...units.map(u => u.q), 100])].sort((a, b) => a - b);
  const rows = grid.slice(1).map((t, i) => ({
    probability: t - grid[i],
    loss: sum(u => u.q >= t ? u.kw : 0),
    failed: units.flatMap((u, j) => u.q >= t ? [j + 1] : [])
  }));
  function cost(r) {
    return price * r + rows.reduce((s, u) => s + u.probability * Math.max(0, u.loss - r), 0);
  }
  const amounts = [0, total, reserve, ...rows.map(u => u.loss)];
  if (feasible) amounts.push(lo, hi, chosen);
  const curve = [...new Set(amounts)].sort((a, b) => a - b).map(r => [r, cost(r)]);
  const payment = feasible ? chosen * price : null;
  const optimum = feasible ? cost(chosen) : null;
  if (dual !== removed || cost(reserve) !== value ||
      (feasible && curve.some(([r, c]) => lo <= r && r <= hi && c < optimum))) {
    throw Error('The numeric certificate could not be reconciled.');
  }
  return {total, removed, cutoff, dual, lostUnits: outage.map(u => u.i + 1), floor,
    left, right, lo, hi, feasible, reserve, value, chosen, rows, curve, payment, optimum};
}

if (typeof module !== 'undefined') module.exports = {fleetPlan};
