// SPDX-License-Identifier: 0BSD
// Independent finite oracle for EnergyLib.Storage.SwitchingDays.
// Signed integer increments can be realized by nonnegative demand and refill limits.
'use strict'
const assert = require('node:assert/strict')
const test = require('node:test')

function summaries(day) {
  let net = 0, high = 0, within = 0, prefix = 0
  for (const x of day) {
    net += x
    high = Math.max(high, net)
    within = Math.max(within, high - net)
    prefix = Math.max(prefix, -net)
  }
  return {net, within, prefix, suffix: high - net}
}

function bound(menu) {
  const days = menu.map(summaries)
  if (days.some(d => d.net < 0)) return Infinity
  return Math.max(Math.max(...days.map(d => d.within)),
    Math.max(...days.map(d => d.suffix)) + Math.max(...days.map(d => d.prefix)))
}

// Direct search over all contiguous intervals, without the three summary statistics.
function oracle(trace) {
  let worst = 0
  for (let i = 0; i < trace.length; ++i) {
    let loss = 0
    for (let j = i; j < trace.length; ++j) {
      loss -= trace[j]
      worst = Math.max(worst, loss)
    }
  }
  return worst
}

test('switching can double capacity and net deficits cannot be ignored', () => {
  const early = [1, -1], late = [-1, 1]
  assert.equal(bound([early]), 1)
  assert.equal(bound([late]), 1)
  assert.equal(bound([early, late]), 2)
  assert.equal(bound([early, [-1, 0]]), Infinity)
  assert.equal(bound([[0, 0]]), 0)
})

test('all balanced pairs of three-period days against every four-day order', () => {
  const days = []
  for (let x = -2; x <= 2; ++x)
    for (let y = -2; y <= 2; ++y)
      for (let z = -2; z <= 2; ++z)
        if (x + y + z >= 0) days.push([x, y, z])
  let menus = 0, orders = 0
  for (const [i, a] of days.entries()) {
    for (const b of days.slice(i)) {
      const menu = [a, b], C = bound(menu)
      ++menus
      assert.ok(C <= 2 * Math.max(bound([a]), bound([b])))
      let worst = 0
      for (let mask = 0; mask < 16; ++mask) {
        const trace = [0, 1, 2, 3].flatMap(j => menu[(mask >> j) & 1])
        ++orders
        worst = Math.max(worst, oracle(trace))
        let level = C
        for (const x of trace) {
          const draw = Math.max(0, -x), limit = Math.max(0, x)
          const add = Math.min(limit, C - level + draw)
          level += add - draw
          assert.ok(0 <= level && level <= C)
        }
      }
      assert.equal(worst, C)
    }
  }
  assert.equal(menus, 2628)
  assert.equal(orders, 42048)
})
