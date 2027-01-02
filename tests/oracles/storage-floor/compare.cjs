// SPDX-License-Identifier: 0BSD
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');

// The TSV-free CSV comes from the independent executable Lean reference.
const csv = fs.readFileSync(process.argv[2], 'utf8').trim().split('\n');
assert.equal(csv.length, 126);
const oracle = new Map();
for (const [i, row] of csv.entries()) {
  assert.match(row, /^\d+,\d+,\d+$/);
  const [x,b,c] = row.split(',').map(Number);
  assert.equal(x, 75+i);
  assert.equal(c, x+b);
  assert.ok(4*x >= 300 && b >= 200 && 2*x+b >= 400);
  // Strictly lower size violates a stated constraint, independently of runtime.
  assert.ok(b-1 < 200 || 2*x+b-1 < 400);
  oracle.set(x, {b,c});
}

const html = fs.readFileSync('docs/storage-floor/index.html', 'utf8');
const scripts = [...html.matchAll(/<script>([\s\S]*?)<\/script>/g)];
assert.equal(scripts.length, 1);
const source = scripts[0][1];

function boot(script) {
  const els = new Map();
  const element = id => {
    if (!els.has(id)) els.set(id, {
      value: id === 'scale' ? '100' : '', textContent: '', innerHTML: '',
      attrs: {}, events: {},
      setAttribute(k,v) { this.attrs[k] = v; },
      addEventListener(k,h) { this.events[k] = h; }
    });
    return els.get(id);
  };
  const buttons = [75,100,200].map(x => ({
    dataset: {x: String(x)}, attrs: {},
    setAttribute(k,v) { this.attrs[k] = v; }
  }));
  const document = {
    getElementById: element,
    querySelectorAll(query) {
      assert.equal(query, 'button[data-x]');
      return buttons;
    }
  };
  // Executes the exact shipped inline renderer and its event handlers.
  vm.runInNewContext(script, {document});
  return {
    element, buttons,
    select(x) {
      element('scale').value = String(x);
      element('scale').events.input();
    }
  };
}

function hundredths(text, suffix) {
  assert.ok(text.endsWith(suffix), text);
  const amount = text.slice(0, -suffix.length);
  assert.match(amount, /^\d+\.\d{2}$/);
  return Number(amount.replace('.', ''));
}

function displayed(view) {
  const b = hundredths(view.element('battery').value, ' kWh');
  const match = view.element('cost').innerHTML.match(/([0-9]+\.[0-9]{2}) units\./);
  assert.ok(match, 'missing displayed cost');
  return {b, c: hundredths(match[0], ' units.')};
}
function exactOptimal(view, x) {
  const actual = displayed(view), expected = oracle.get(x);
  assert.deepEqual(actual, expected, `suboptimal display at ${x}`);
  assert.equal(hundredths(view.element('x').value, '×'), x);
  for (const btn of view.buttons)
    assert.equal(btn.attrs['aria-pressed'], String(Number(btn.dataset.x) === x));
}

const view = boot(source);
exactOptimal(view,100);
for (let x=75; x<=200; x++) {
  view.select(x);
  exactOptimal(view,x);
}
for (const btn of view.buttons) {
  btn.onclick();
  const x = Number(btn.dataset.x);
  assert.equal(String(view.element('scale').value), btn.dataset.x);
  exactOptimal(view,x);
}

// Controlled mutation: every reported design stays feasible but uses
// one hundredth more battery and cost than the proved least size.
const needle = 'Math.max(200,400-2*x)';
assert.equal(source.split(needle).length, 2, 'mutation site moved');
const bad = boot(source.replace(needle, '(' + needle + '+1)'));
for (let x=75; x<=200; x++) {
  bad.select(x);
  const {b,c} = displayed(bad);
  assert.ok(4*x >= 300 && b >= 200 && 2*x+b >= 400);
  assert.equal(c,x+b);
  assert.equal(b,oracle.get(x).b+1);
  assert.throws(() => exactOptimal(bad,x), /suboptimal display/);
}
console.log('126 exact runtime rows; 3 presets; 126 feasible suboptimal mutations rejected');
