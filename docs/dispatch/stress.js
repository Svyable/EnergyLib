// SPDX-License-Identifier: 0BSD
// Full-information outage stress. Each failed asset is out for every interval.
(function () {
  'use strict';
  const node = typeof module !== 'undefined' && module.exports;
  const {solveGrid, verifyCertificate} = node ? require('./solve.js') : globalThis;

  function worstOutages(input, k) {
    if (!Number.isSafeInteger(k) || k < 0) throw new Error('Invalid outage budget');
    if (!input || !Array.isArray(input.regions) || !Array.isArray(input.lines) ||
        !Number.isSafeInteger(input.hours) || input.hours < 0) throw new Error('Invalid grid');
    const n = input.regions.length;
    const m = input.lines.length;
    if (n * input.hours > 12 || m + n > 64) {
      throw new Error('Outage stress supports up to 12 region-hours and 64 assets');
    }
    // Reuse the solver's validation and deep snapshot. Asset IDs are line indices
    // followed by m + region index for a store, even if its capacity is zero.
    const grid = solveGrid(input).input;
    const needs = grid.needs.flat().map(x => BigInt(x));
    const edges = [];
    for (let t = 0; t < grid.hours; t++) {
      const base = n * t;
      grid.lines.forEach((line, id) => {
        edges.push([id, 1 << (base + line.from), 1 << (base + line.to), BigInt(line.limits[t])]);
      });
      if (t + 1 < grid.hours) {
        grid.storage.forEach((c, i) => {
          edges.push([m + i, 1 << (base + i), 1 << (base + n + i), BigInt(c)]);
        });
      }
    }

    // Both the event and the cut are maximized. For a fixed cut, losing an
    // asset removes the sum of ALL its incoming capacities. Pick the k largest.
    let best = 0n, mask = 0, failed = [];
    for (let s = 1; s < (1 << needs.length); s++) {
      let gap = 0n;
      for (let u = 0; u < needs.length; u++) if (s & (1 << u)) gap += needs[u];
      const exposure = new Array(m + n).fill(0n);
      for (const [id, from, to, cap] of edges) {
        if (!(s & from) && (s & to)) {
          exposure[id] += cap;
          gap -= cap;
        }
      }
      const ids = [];
      for (let id = 0; id < exposure.length; id++) if (exposure[id] > 0n) ids.push(id);
      ids.sort((a, b) => exposure[a] === exposure[b] ? a - b : exposure[a] > exposure[b] ? -1 : 1);
      const event = ids.slice(0, k);
      for (const id of event) gap += exposure[id];
      if (gap > best || (gap === best && event.length < failed.length)) {
        best = gap;
        mask = s;
        failed = event;
      }
    }

    failed.sort((a, b) => a - b);
    for (const id of failed) {
      if (id < m) grid.lines[id].limits.fill(0);
      else grid.storage[id - m] = 0;
    }
    const cut = [];
    for (let u = 0; u < needs.length; u++) if (mask & (1 << u)) cut.push(u);
    const result = solveGrid(grid);
    verifyCertificate(grid, result);
    // The solver may return another tight cut. Check our own witness as well.
    let witness = cut.reduce((sum, u) => sum + needs[u], 0n);
    for (const arc of result.arcs) {
      if (!(mask & (1 << arc.from)) && (mask & (1 << arc.to))) witness -= BigInt(arc.capacity);
    }
    if (best !== BigInt(result.shortage) || witness !== best) {
      throw new Error('Outage bound disagrees with the dispatch certificate');
    }
    return {shortage: result.shortage, failed, cut, result};
  }

  if (node) module.exports = {worstOutages};
  else globalThis.worstOutages = worstOutages;
})();
