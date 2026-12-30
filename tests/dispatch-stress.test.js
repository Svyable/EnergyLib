// SPDX-License-Identifier: 0BSD
'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const {solveGrid, verifyCertificate} = require('../docs/dispatch/solve.js');
const {worstOutages} = require('../docs/dispatch/stress.js');

function outage(input, failed) {
  const copy = structuredClone(input);
  copy.lines.forEach((line, j) => {
    if (failed.includes(j)) line.limits = Array(copy.hours).fill(0);
  });
  copy.storage = copy.storage.map((c, i) => failed.includes(copy.lines.length + i) ? 0 : c);
  return copy;
}

// Oracle enumerates subsets of assets and reoptimizes after each event.
// No cut enumeration or exposure ranking is used here.
function compare(input) {
  const saved = structuredClone(input);
  const count = input.lines.length + input.regions.length;
  const worst = new Array(count + 1).fill(0);
  for (let mask = 0; mask < 2 ** count; mask++) {
    const event = [];
    for (let i = 0; i < count; i++) if (mask & (1 << i)) event.push(i);
    const value = solveGrid(outage(input, event)).shortage;
    for (let k = event.length; k <= count; k++) worst[k] = Math.max(worst[k], value);
  }
  for (let k = 0; k <= count + 1; k++) {
    const r = worstOutages(input, k);
    assert.deepEqual(input, saved);
    assert.equal(r.shortage, worst[Math.min(k, count)]);
    assert.equal(r.shortage, r.result.shortage);
    assert.ok(r.failed.length <= k);
    assert.deepEqual([...new Set(r.failed)].sort((a, b) => a - b), r.failed);
    assert.ok(r.failed.every(i => Number.isInteger(i) && i >= 0 && i < count));
    assert.equal(verifyCertificate(outage(input, r.failed), r.result), true);
    const needs = input.needs.flat();
    let gap = r.cut.reduce((s, i) => s + needs[i], 0);
    for (const a of r.result.arcs) {
      if (r.cut.includes(a.to) && !r.cut.includes(a.from)) gap -= a.capacity;
    }
    assert.equal(gap, r.shortage);
  }
}

const parallel = {
  regions: ['A', 'B'], hours: 2, needs: [[-8, 8], [-3, 3]], storage: [0, 0],
  lines: [
    {from: 0, to: 1, limits: [3, 3]}, {from: 0, to: 1, limits: [5, 0]},
    {from: 1, to: 0, limits: [9, 9]}, {from: 1, to: 1, limits: [9, 9]}
  ]
};

test('one correlated line loss beats a larger single-hour exposure', () => {
  compare(parallel);
  const r = worstOutages(parallel, 1);
  assert.deepEqual([r.shortage, r.failed, r.cut], [6, [0], [1, 3]]);
  assert.deepEqual(worstOutages(parallel, 100).failed, [0, 1]);
  assert.deepEqual(worstOutages(parallel, 0).failed, []);
});

test('one store loss removes every carry, including disjoint charging cycles', () => {
  const grid = {regions: ['A'], hours: 4, needs: [[-4], [4], [-4], [4]], storage: [4],
    lines: [{from: 0, to: 0, limits: [1, 1, 1, 1]}]};
  compare(grid);
  const r = worstOutages(grid, 1);
  assert.deepEqual([r.shortage, r.failed], [8, [1]]);
});

test('all 512 events on a 12-vertex network agree across every outage budget', () => {
  compare({
    regions: ['A', 'B', 'C'], hours: 4, storage: [3, 1, 5],
    needs: [[-7, 2, 0], [5, -4, 3], [-5, 2, -4], [4, 1, 6]],
    lines: [
      {from: 0, to: 1, limits: [2, 0, 5, 0]}, {from: 2, to: 1, limits: [2, 1, 0, 3]},
      {from: 1, to: 0, limits: [1, 4, 2, 1]}, {from: 1, to: 2, limits: [2, 3, 1, 4]},
      {from: 0, to: 2, limits: [4, 1, 0, 3]}, {from: 2, to: 0, limits: [0, 2, 0, 3]}
    ]
  });
});

test('exact capacity sums above safe Number range and browser API', () => {
  const browser = {};
  for (const file of ['solve', 'stress']) {
    vm.runInNewContext(fs.readFileSync(require.resolve('../docs/dispatch/' + file + '.js'), 'utf8'), browser);
  }
  const big = Number.MAX_SAFE_INTEGER;
  const grid = {...parallel, needs: [[-big, big], [0, 0]], lines: [
    {from: 0, to: 1, limits: [big, 0]}, {from: 0, to: 1, limits: [2, 0]}
  ]};
  const r = browser.worstOutages(grid, 1);
  assert.equal(r.shortage, big - 2);
  assert.equal(browser.verifyCertificate(r.result.input, r.result), true);
});

test('empty and zero assets, invalid budgets, size bounds and invalid data', () => {
  compare({regions: [], hours: 0, needs: [], storage: [], lines: []});
  const zero = {...parallel, lines: Array(62).fill({from: 0, to: 1, limits: [0, 0]})};
  assert.deepEqual(worstOutages(zero, 64).failed, []);
  for (const k of [-1, 0.1, Infinity, NaN, '1', 2 ** 53]) assert.throws(() => worstOutages(parallel, k));
  assert.throws(() => worstOutages({...parallel, hours: 7}, 1), /12 region-hours/);
  assert.throws(() => worstOutages({...zero, lines: zero.lines.concat(parallel.lines)}, 1), /64 assets/);
  assert.throws(() => worstOutages({...parallel, storage: [-1, 0]}, 1));
});
