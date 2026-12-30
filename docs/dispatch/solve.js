// SPDX-License-Identifier: 0BSD
// One kWh per unit. Vertex t*n+i is region i in interval t.
// Lossless directed transfers, empty initial stores and no terminal credit.
(function () {
  'use strict';

  function check(ok, message) {
    if (!ok) throw new Error(message);
  }

  function integer(x, label, min = Number.MIN_SAFE_INTEGER) {
    check(Number.isSafeInteger(x) && x >= min, 'Invalid integer or overflow in ' + label);
    return x === 0 ? 0 : x;
  }

  function list(xs, label, size) {
    check(Array.isArray(xs) && (size === undefined || xs.length === size),
      'Invalid array or length in ' + label);
    return xs;
  }

  // Snapshot every scalar, including entries in sparse arrays. No numeric coercion.
  function read(input) {
    check(input && typeof input === 'object', 'Missing grid');
    const regions = Array.from(list(input.regions, 'regions'), name => {
      check(typeof name === 'string' && name.trim().length > 0, 'Invalid region label');
      return name;
    });
    const n = regions.length;
    const hours = integer(input.hours, 'hours', 0);
    check(n * hours + 2 <= 0xffffffff, 'Too many vertices');
    const needs = Array.from(list(input.needs, 'needs', hours), row =>
      Array.from(list(row, 'needs row', n), d => integer(d, 'net need')));
    const storage = Array.from(list(input.storage, 'storage', n),
      c => integer(c, 'storage', 0));
    const lines = Array.from(list(input.lines, 'lines'), line => {
      check(line && typeof line === 'object', 'Missing line');
      const from = integer(line.from, 'line origin', 0);
      const to = integer(line.to, 'line destination', 0);
      check(from < n && to < n, 'Unknown line endpoint');
      const limits = Array.from(list(line.limits, 'limits', hours),
        c => integer(c, 'transfer capacity', 0));
      return {from, to, limits};
    });
    return {regions, hours, needs, storage, lines};
  }

  // Dinic blocking flows, using an explicit path for long storage chains.
  // Each residual pair sums to its original safe integer capacity.
  function maximize(graph, source, sink) {
    const level = new Array(graph.length);
    const cursor = new Array(graph.length);
    for (;;) {
      level.fill(-1);
      level[source] = 0;
      const queue = [source];
      for (const u of queue) {
        for (const e of graph[u]) {
          if (e.free > 0 && level[e.to] < 0) {
            level[e.to] = level[u] + 1;
            queue.push(e.to);
          }
        }
      }
      if (level[sink] < 0) return;
      cursor.fill(0);
      const path = [];
      let u = source;
      for (;;) {
        if (u === sink) {
          let amount = Number.MAX_SAFE_INTEGER;
          for (const e of path) amount = Math.min(amount, e.free);
          for (const e of path) {
            e.free -= amount;
            e.reverse.free += amount;
          }
          path.length = 0;
          u = source;
        } else if (cursor[u] === graph[u].length) {
          if (u === source) break;
          u = path.pop().reverse.to;
          cursor[u]++;
        } else {
          const e = graph[u][cursor[u]];
          if (e.free > 0 && level[e.to] === level[u] + 1) {
            path.push(e);
            u = e.to;
          } else {
            cursor[u]++;
          }
        }
      }
    }
  }

  function solveGrid(raw) {
    const input = read(raw);
    const {regions, hours, needs, storage, lines} = input;
    const n = regions.length;
    const net = needs.flat();
    const source = net.length;
    const sink = source + 1;
    const graph = Array.from({length: sink + 1}, () => []);
    function edge(from, to, capacity) {
      const e = {to, free: capacity};
      e.reverse = {to: from, free: 0, reverse: e};
      graph[from].push(e);
      graph[to].push(e.reverse);
      return e;
    }
    const terminals = net.map((d, u) => d < 0 ? edge(source, u, -d) : edge(u, sink, d));
    const arcs = [];
    function add(from, to, capacity) {
      arcs.push({from, to, capacity, edge: edge(from, to, capacity)});
    }
    // Canonical arc order within each interval: input lines, then storage by region.
    for (let t = 0; t < hours; t++) {
      for (const l of lines) add(t * n + l.from, t * n + l.to, l.limits[t]);
      if (t + 1 < hours) {
        for (let i = 0; i < n; i++) add(t * n + i, (t + 1) * n + i, storage[i]);
      }
    }
    maximize(graph, source, sink);

    // Vertices that can still reach the sink form a tight demand-side cut.
    const reached = new Set([sink]);
    for (const u of reached) {
      for (const e of graph[u]) if (e.reverse.free > 0) reached.add(e.to);
    }
    const cut = [];
    let cutNeed = 0n, imports = 0n, shortage = 0n;
    const residual = terminals.map((e, u) => {
      if (reached.has(u)) {
        cut.push(u);
        cutNeed += BigInt(net[u]);
      }
      if (net[u] > 0) shortage += BigInt(e.free);
      return net[u] < 0 && e.free > 0 ? -e.free : e.free;
    });
    const schedule = arcs.map(({from, to, capacity, edge}) => {
      if (!reached.has(from) && reached.has(to)) imports += BigInt(capacity);
      return {from, to, capacity, flow: edge.reverse.free};
    });
    const result = {
      input, shortage: integer(Number(shortage), 'shortage'),
      cut, cutNeed: integer(Number(cutNeed), 'cut need'),
      imports: integer(Number(imports), 'imports'), arcs: schedule, residual
    };
    verifyCertificate(input, result);
    return result;
  }

  // Independent primal/dual check. For ANY dispatch, sum of positive
  // residuals >= residual inside the cut >= cut need - incoming capacity.
  // Equality certifies the global optimum without rerunning max flow.
  function verifyCertificate(raw, result) {
    const grid = read(raw);
    check(result && typeof result === 'object', 'Missing certificate');
    check(JSON.stringify(read(result.input)) === JSON.stringify(grid), 'Grid mismatch');
    const n = grid.regions.length;
    const count = n * grid.hours;
    const inside = new Set();
    const cut = list(result.cut, 'cut');
    for (const u of cut) {
      integer(u, 'cut vertex', 0);
      check(u < count && !inside.has(u), 'Unknown or repeated cut vertex');
      inside.add(u);
    }
    // BigInt keeps even temporarily large transit sums exact.
    const balance = grid.needs.flat().map(d => BigInt(d));
    let demand = 0n, inbound = 0n, achieved = 0n;
    for (const u of inside) demand += balance[u];
    const arcs = list(result.arcs, 'arcs');
    let index = 0;
    function account(from, to, capacity) {
      const a = arcs[index++];
      check(a && a.from === from && a.to === to && a.capacity === capacity,
        'Missing or altered network arc');
      const flow = integer(a.flow, 'flow', 0);
      check(flow <= capacity, 'Flow exceeds capacity');
      balance[from] += BigInt(flow);
      balance[to] -= BigInt(flow);
      if (!inside.has(from) && inside.has(to)) inbound += BigInt(capacity);
    }
    for (let t = 0; t < grid.hours; t++) {
      const base = t * n;
      for (const line of grid.lines) account(base + line.from, base + line.to, line.limits[t]);
      if (t + 1 < grid.hours) {
        for (let i = 0; i < n; i++) account(base + i, base + i + n, grid.storage[i]);
      }
    }
    check(index === arcs.length, 'Unexpected network arc');
    const residual = list(result.residual, 'residual', count);
    for (let u = 0; u < count; u++) {
      check(BigInt(integer(residual[u], 'residual')) === balance[u], 'Wrong nodal residual');
      if (balance[u] > 0n) achieved += balance[u];
    }
    check(BigInt(integer(result.cutNeed, 'cut need')) === demand, 'Wrong cut need');
    check(BigInt(integer(result.imports, 'imports', 0)) === inbound, 'Wrong import capacity');
    check(BigInt(integer(result.shortage, 'shortage', 0)) === achieved, 'Wrong shortage');
    check(achieved === demand - inbound, 'Schedule and cut do not certify the same value');
    return true;
  }

  const api = {solveGrid, verifyCertificate};
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else Object.assign(globalThis, api);
})();
