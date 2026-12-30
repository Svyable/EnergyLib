// SPDX-License-Identifier: 0BSD
'use strict';
const {test} = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const script = require.resolve('../docs/dispatch/solve.js');
const {solveGrid, verifyCertificate} = require(script);
const example = {
  regions: ['West', 'East'], hours: 2, needs: [[-8, 0], [0, 8]], storage: [3, 2],
  lines: [{from: 0, to: 1, limits: [2, 0]}]
};
function snapshot(needs, edges = []) {
  return {
    regions: needs.map((_, i) => String(i)), hours: 1, needs: [needs],
    storage: needs.map(() => 0),
    lines: edges.map(([from, to, cap]) => ({from, to, limits: [cap]}))
  };
}

test('offline browser globals, kWh schedule and JSON certificate round trip', () => {
  const browser = {};
  vm.runInNewContext(fs.readFileSync(script, 'utf8'), browser);
  const raw = structuredClone(example);
  const copy = JSON.parse(JSON.stringify(browser.solveGrid(raw)));
  assert.equal(browser.verifyCertificate(example, copy), true);
  assert.deepEqual(solveGrid(example), copy);
  assert.deepEqual(copy.residual, [-6, 0, 0, 6]);
  assert.deepEqual(copy.cut, [3]);
  assert.deepEqual([copy.cutNeed, copy.imports, copy.shortage], [8, 2, 6]);
  assert.deepEqual(copy.arcs.map(a => a.flow), [2, 0, 2, 0]);
  assert.deepEqual(raw, example);
  raw.storage[1] = 0;
  assert.throws(() => verifyCertificate(raw, copy));
});

test('routing needs cancellation, supports parallel lines, loops and unequal reverse limits', () => {
  const reroute = snapshot([-1, -1, 1, 1], [[0, 2, 1], [0, 3, 1], [1, 2, 1]]);
  assert.deepEqual(solveGrid(reroute).arcs.map(a => a.flow), [0, 1, 1]);
  const multi = snapshot([-8, 0, 8], [[0, 0, 9], [0, 1, 3], [0, 1, 2], [1, 0, 8], [1, 2, 7]]);
  const r = solveGrid(multi);
  assert.deepEqual([r.cut, r.shortage], [[1, 2], 3]);
  // A different optimal circulation is accepted without solving again.
  r.arcs[0].flow = 4;
  assert.equal(verifyCertificate(multi, r), true);
  assert.equal(solveGrid(snapshot([5, -5], [[0, 1, 6]])).shortage, 5);
});

test('empty grids, zero limits, no initial energy, no backward storage', () => {
  const empty = {regions: [], hours: 0, needs: [], storage: [], lines: []};
  for (const grid of [empty, snapshot([]), snapshot([0, 0]), {...example, hours: 0, needs: [], lines: []}]) {
    const r = solveGrid(grid);
    assert.deepEqual([r.shortage, r.cut], [0, []]);
  }
  assert.equal(solveGrid({...example, storage: [0, 0]}).shortage, 8);
  const early = {regions: ['East'], hours: 2, needs: [[3], [-3]], storage: [8], lines: []};
  assert.equal(solveGrid(early).shortage, 3);
  assert.equal(solveGrid({...early, needs: [[-3], [3]]}).shortage, 0);
});

test('long storage chain needs no recursive calls', () => {
  const hours = 12000;
  const needs = Array.from({length: hours}, () => [0]);
  needs[0][0] = -3;
  needs[hours - 1][0] = 4;
  const r = solveGrid({regions: ['A'], hours, storage: [2], lines: [], needs});
  assert.equal(r.shortage, 2);
  assert.ok(r.arcs.every(a => a.flow === 2));
});

test('rejects unsafe arithmetic, nonintegers and malformed networks', () => {
  const max = Number.MAX_SAFE_INTEGER;
  for (const x of [NaN, Infinity, -Infinity, undefined, null, 0.25, '1', max + 1, -max - 1]) {
    assert.throws(() => solveGrid(snapshot([x])));
    assert.throws(() => solveGrid({...example, storage: [x, 0]}));
  }
  for (const changes of [
    {hours: -1}, {hours: 1.5}, {needs: [[1], [2]]}, {needs: new Array(2)},
    {regions: [0, 'East']}, {storage: [-1, 0]}, {storage: []}, {lines: null},
    {lines: [{from: -1, to: 1, limits: [1, 1]}]},
    {lines: [{from: 0, to: 2, limits: [1, 1]}]},
    {lines: [{from: 0, to: 1, limits: [-1, 1]}]},
    {lines: [{from: 0, to: 1, limits: [1]}]}
  ]) assert.throws(() => solveGrid({...example, ...changes}));
  assert.throws(() => solveGrid(snapshot([max, 1])), /overflow/);
  assert.equal(solveGrid(snapshot([-max, max], [[0, 1, max]])).shortage, 0);
});

test('rejects forged schedules, structure, cuts and consistent but suboptimal dispatch', () => {
  for (const edit of [
    r => r.input.needs[0][0]++, r => r.cut.push(r.cut[0]), r => r.cut.push(4),
    r => r.cut[0] = 1.5, r => r.cut = [], r => r.cutNeed++, r => r.imports++,
    r => r.shortage--, r => r.arcs.pop(), r => r.arcs.push(r.arcs[0]),
    r => r.arcs[1].to = 0, r => r.arcs[2].from = 2, r => r.arcs[3].capacity++,
    r => r.arcs[0].flow++, r => r.arcs[1].flow = -1, r => r.arcs[1].flow = NaN,
    r => r.residual.pop(), r => r.residual[1] = 0.25, r => r.residual[0]--
  ]) {
    const r = solveGrid(example);
    edit(r);
    assert.throws(() => verifyCertificate(example, r), String(edit));
  }
  const r = solveGrid(example);
  for (const a of r.arcs) a.flow = 0;
  r.residual = [-8, 0, 0, 8];
  r.shortage = 8;
  assert.throws(() => verifyCertificate(example, r), /same value/);
});

// Independent oracle. Hard-code the six possible arcs, enumerate every feasible
// binary flow and every vertex subset. Never use the solver's network builder.
test('5,184 two-region, two-interval grids match exhaustive dispatch and cut optima', () => {
  const edges = [[0, 1], [2, 3], [1, 0], [3, 2], [0, 2], [1, 3]];
  for (let cap = 0; cap < 64; cap++) {
    const [a, b, c, d, e, f] = edges.map((_, i) => (cap >> i) & 1);
    for (let scenario = 0; scenario < 81; scenario++) {
      const need = [1, 3, 9, 27].map(k => Math.floor(scenario / k) % 3 - 1);
      let best = Infinity, worst = -Infinity;
      for (let flow = cap; ; flow = (flow - 1) & cap) {
        const net = need.slice();
        edges.forEach(([u, v], i) => {
          if (flow & (1 << i)) { net[u]++; net[v]--; }
        });
        best = Math.min(best, net.reduce((s, x) => s + Math.max(0, x), 0));
        if (flow === 0) break;
      }
      for (let cut = 0; cut < 16; cut++) {
        const inside = u => cut & (1 << u);
        let gap = need.reduce((s, x, u) => s + (inside(u) ? x : 0), 0);
        edges.forEach(([u, v], i) => {
          if ((cap & (1 << i)) && !inside(u) && inside(v)) gap--;
        });
        worst = Math.max(worst, gap);
      }
      const r = solveGrid({
        regions: ['A', 'B'], hours: 2, storage: [e, f], needs: [need.slice(0, 2), need.slice(2)],
        lines: [{from: 0, to: 1, limits: [a, b]}, {from: 1, to: 0, limits: [c, d]}]
      });
      assert.equal(r.shortage, best);
      assert.equal(r.cutNeed - r.imports, worst);
    }
  }
});

test('Lean export matches the kernel fixture and includes only checked integer data', () => {
  const {leanWitness} = require('../docs/dispatch/export');
  const small = {...example, lines: [{from: 0, to: 1, limits: [8, 8]}]};
  const result = solveGrid(small);
  const fixture = fs.readFileSync('tests/DispatchExample.lean', 'utf8');
  assert.equal(leanWitness(result), fixture);
  assert.throws(() => leanWitness({...result, shortage: 2}), /Wrong shortage/);
  assert.equal(leanWitness(solveGrid({...small, regions: ['\n#eval 1', 'East']})), fixture);
  assert.match(leanWitness(solveGrid(snapshot([0]))), /:= ∅/);
  const max = Number.MAX_SAFE_INTEGER;
  const parallel = solveGrid(snapshot([-2,2], [[0,1,max],[0,1,max]]));
  assert.match(leanWitness(parallel), /18014398509481982/);
  assert.throws(() => leanWitness(solveGrid(snapshot(Array(13).fill(0)))), /1–12/);
});

test('the named Lean audit and catalog cover the exported grid API', () => {
  const {declarations, stripComments} = require('../scripts/generate-catalog');
  const metadata = JSON.parse(fs.readFileSync('docs/theorem-metadata.json', 'utf8'));
  const audit = fs.readFileSync('tests/DirectedGridAudit.lean', 'utf8');
  const checked = Array.from(audit.matchAll(/^#print axioms (\S+)$/gm), m => m[1]);
  const expected = [];
  for (const file of fs.readdirSync('EnergyLib/Grid').filter(p => p.endsWith('.lean'))) {
    const code = fs.readFileSync('EnergyLib/Grid/' + file, 'utf8');
    const source = stripComments(code);
    const scopes = Array.from(source.matchAll(/^namespace (\S+)$/gm), m => m[1]);
    assert.equal(scopes.length, 1, 'Update grid audit discovery for multiple namespaces');
    for (const {name} of declarations(code)) {
      expected.push(name);
      assert.ok(metadata[name]?.statement, name);
    }
    for (const [, name] of source.matchAll(/^(?:noncomputable )?(?:def|abbrev|structure) (\S+)/gm))
      expected.push(scopes[0] + '.' + name);
  }
  assert.deepEqual(checked.sort(), expected.sort());
});
