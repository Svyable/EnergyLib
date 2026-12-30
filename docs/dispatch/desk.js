// SPDX-License-Identifier: 0BSD
(() => {
  'use strict';
  const byId = id => document.getElementById(id);
  function el(tag, value, css) {
    const e = document.createElement(tag);
    if (value !== undefined) e.textContent = value;
    if (css) e.className = css;
    return e;
  }
  const examples = [
    {
      title: 'Can today’s surplus cover the next hour?',
      story: 'West has 8 kWh now. East needs 8 kWh an hour later. The line can carry all 8 in either hour, but every route must pass through storage.',
      needs: [[-8, 0], [0, 8]], storage: [3, 2], limits: [8, 8],
      knobs: ['West storage', 'East storage'],
      update(grid, values) { grid.storage = values; }
    },
    {
      title: 'A narrow link between two regions',
      story: 'West produces 14 kWh over two hours. East needs the same total, with a later peak. Raise the line limit and see how much East needs to store.',
      needs: [[-9, 5], [-5, 9]], storage: [0, 4], limits: [5, 5],
      knobs: ['Line limit each hour', 'East storage'],
      update(grid, [line, store]) { grid.lines[0].limits = [line, line]; grid.storage[1] = store; }
    },
    {
      title: 'What if the generator comes online late?',
      story: 'East needs 8 kWh in hour 1. Move part of West’s 8 kWh of generation earlier. Storage only works forward in time.',
      needs: [[0, 8], [-8, 0]], storage: [8, 8], limits: [8, 8],
      knobs: ['Generation in hour 1', 'Line limit each hour'],
      update(grid, [early, line]) {
        grid.needs = [[-early, 8], [early - 8, 0]];
        grid.lines[0].limits = [line, line];
      }
    },
    {
      title: 'Could either line serve Central alone?',
      story: 'Each source has 8 kWh in hour 1. Central needs 8 in hour 2. Each line can send 3 now and 5 later. Try the outage test below, then reduce storage at both sources by 1.',
      regions: ['West', 'East', 'Central'],
      needs: [[-8, -8, 0], [0, 0, 8]], storage: [5, 5, 3],
      lines: [{from: 0, to: 2, limits: [3, 5]}, {from: 1, to: 2, limits: [3, 5]}],
      knobs: ['Storage at each source', 'Central storage'],
      update(grid, [source, central]) { grid.storage = [source, source, central]; }
    }
  ];
  const pretty = v => JSON.stringify(v, null, 2);
  const fmt = v => v.toLocaleString('en-US');
  const signed = v => v > 0 ? '+' + fmt(v) : fmt(v);
  let current, worst;
  function clearOutage() {
    worst = null;
    byId('save-outage').hidden = true;
    byId('outcome').textContent = '';
  }
  byId('budget').addEventListener('input', clearOutage);
  byId('check-outages').addEventListener('click', () => {
    clearOutage();
    if (!current) return;
    try {
      const input = byId('budget');
      if (!input.validity.valid) throw new Error('Choose a whole number from 0 to 64.');
      const {regions, lines} = current.input;
      const w = worstOutages(current.input, input.valueAsNumber);
      const names = w.failed.map(i => {
        if (i >= lines.length) return regions[i - lines.length] + ' storage';
        const l = lines[i];
        return 'line ' + (i + 1) + ' (' + regions[l.from] + ' → ' + regions[l.to] + ')';
      });
      byId('outcome').textContent = 'Worst unmet energy is ' + fmt(w.shortage) +
        ' kWh, an increase of ' + fmt(w.shortage - current.shortage) + ' kWh. ' +
        (names.length ? 'One worst case loses ' + names.join(', ') + '.' :
          'No failure is needed to attain this value.');
      worst = w.result;
      byId('save-outage').hidden = false;
    } catch (e) {
      byId('outcome').textContent = e.message;
    }
  });
  byId('save-outage').addEventListener('click', () => {
    if (worst) download('affected-grid.json', pretty(worst), 'application/json');
  });
  const choices = document.querySelectorAll('[data-example]');
  function describe(index) {
    choices.forEach((button, i) => button.setAttribute('aria-pressed', String(i === index)));
    byId('title').textContent = examples[index]?.title ?? 'Custom grid';
    byId('story').textContent = examples[index]?.story ?? 'Use the grid editor below to change the inputs or choose an example to start over.';
    byId('knobs').replaceChildren();
  }

  function table(id, title, headers, rows) {
    const t = el('table');
    t.createCaption().textContent = title;
    const tr = t.createTHead().insertRow();
    headers.forEach(text => tr.append(el('th', text)));
    const body = t.createTBody();
    for (const [highlight, ...cells] of rows) {
      const row = body.insertRow();
      if (highlight) row.className = 'hot';
      cells.forEach(text => row.insertCell().textContent = text);
    }
    byId(id).replaceChildren(t);
  }

  function show(r) {
    const {regions, needs, hours, lines} = r.input;
    const n = regions.length;
    const data = needs.flat();
    const label = u => regions[u % n] + ' · H' + (1 + Math.floor(u / n));
    const cut = new Set(r.cut);
    const inbound = a => !cut.has(a.from) && cut.has(a.to);
    const total = data.reduce((s, x) => s + BigInt(x), 0n);
    byId('total').textContent = total === 0n ? 'Supply = demand' : fmt(total < 0n ? -total : total) +
      (total < 0n ? ' kWh net surplus' : ' kWh net demand');
    byId('minimum').textContent = fmt(r.shortage);
    byId('need').textContent = fmt(r.cutNeed) + ' kWh';
    byId('imports').textContent = '− ' + fmt(r.imports) + ' kWh';
    byId('gap').textContent = fmt(r.cutNeed - r.imports) + ' kWh';
    const group = r.cut.length <= 4 ? r.cut.map(label).join(', ') : fmt(r.cut.length) + ' region-hours';
    byId('explain').textContent = r.shortage === 0 ?
      'All demand can be served. No cut forces a positive shortage.' :
      'The cut covers ' + group + '. ' + (r.imports === 0 ?
        'No energy can enter this group.' : 'Every route into this group is full.');
    const chart = n <= 2 && hours <= 2 && lines.length <= 1 && lines.every(a => a.from !== a.to);
    const map = el('div', undefined, chart ? 'diagram' : 'cards');
    if (chart) map.style.gridTemplateColumns = hours === 2 ? '1fr minmax(54px,20%) 1fr' : '1fr';
    for (const [u, d] of data.entries()) {
      const cell = el('div', undefined, 'node' + (cut.has(u) ? ' inside' : ''));
      cell.append(el('span', label(u)), el('b', d === 0 ? 'Neutral' :
        (d > 0 ? 'Need ' : 'Supply ') + fmt(Math.abs(d))));
      const x = r.residual[u];
      cell.append(el('small', x === 0 ? 'Balanced' : (x > 0 ? 'Unmet ' : 'Unused ') + fmt(Math.abs(x))));
      if (cut.has(u)) cell.append(el('small', 'In cut'));
      if (chart) cell.style.gridArea = (u % n * 2 + 1) + ' / ' + (Math.floor(u / n) * 2 + 1);
      map.append(cell);
    }
    if (chart) for (const a of r.arcs) {
      const line = a.from % n !== a.to % n;
      const edge = el('div', undefined, 'edge' + (line ? ' v' : '') + (inbound(a) ? ' cross' : ''));
      edge.style.gridArea = line ? '2 / ' + (Math.floor(a.from / n) * 2 + 1) : (a.from % n * 2 + 1) + ' / 2';
      const word = line ? 'Line' : 'Store';
      const arrow = line ? (a.from < a.to ? '↓' : '↑') : '→';
      edge.append(el('strong', arrow), el('span', (inbound(a) ? '↘ ' : '') + word),
        el('span', fmt(a.flow) + ' / ' + fmt(a.capacity)));
      map.append(edge);
    }
    byId('map').replaceChildren(map);
    if (!chart) byId('map').append(el('p', 'See the route table below for individual transfers.'));
    table('nodes', 'Regional balance · kWh', ['Region / hour', 'Need', 'Residual', 'In cut'], data.map((d, u) =>
      [cut.has(u), label(u), signed(d), signed(r.residual[u]), cut.has(u) ? 'Yes' : 'No']));
    table('routes', 'Transfers and storage · kWh', ['From → to', 'Flow', 'Limit', 'Into cut'], r.arcs.map(a =>
      [inbound(a), label(a.from) + ' → ' + label(a.to), fmt(a.flow), fmt(a.capacity), inbound(a) ? 'Yes' : 'No']));
    byId('json').value = pretty(r.input);
    byId('error').textContent = '';
    byId('issue').hidden = true;
    byId('results').hidden = false;
    byId('lean').disabled = data.length > 12;
    clearOutage();
    current = r;
  }

  function parseGrid(text) {
    if (text.length > 6000000) throw new Error('Choose a smaller JSON document (up to 6 MB).');
    const obj = JSON.parse(text);
    const grid = obj?.input ?? obj;
    if (!Array.isArray(grid?.regions) || !Array.isArray(grid?.lines) || !Number.isInteger(grid.hours) ||
        grid.hours < 1 || !grid.regions.length) throw new Error('Provide regions, a positive number of hours and a lines array.');
    if (grid.hours * grid.regions.length > 2000 || grid.hours * grid.lines.length > 10000)
      throw new Error('The display supports 2,000 region-hours and 10,000 line-hours.');
    if (grid.regions.some(name => typeof name !== 'string' || name.length > 60) ||
        new Set(grid.regions.map(s => s.trim())).size !== grid.regions.length)
      throw new Error('Use distinct region names of up to 60 characters.');
    if (obj.input) verifyCertificate(grid, obj);
    return grid;
  }

  function solve(grid) {
    const r = solveGrid(grid);
    if (verifyCertificate(grid, r) !== true) throw new Error('Certificate verification failed.');
    show(r);
  }

  function load(index) {
    describe(index);
    const e = examples[index];
    const grid = {regions: e.regions ?? ['West', 'East'], hours: 2, needs: e.needs, storage: e.storage,
      lines: e.lines ?? [{from: 0, to: 1, limits: e.limits}]};
    const values = [[3, 2], [5, 4], [0, 8], [5, 3]][index];
    byId('stress').open = index === 3;
    byId('budget').value = '1';
    function refresh() {
      e.update(grid, values);
      try {
        solve(grid);
        if (index === 3) byId('check-outages').click();
      }
      catch (error) {
        byId('issue').textContent = error.message;
        byId('issue').hidden = false;
        byId('results').hidden = true;
      }
    }
    e.knobs.forEach((name, i) => {
      const input = el('input');
      input.type = 'range';
      input.id = 'knob-' + i;
      input.min = 0;
      input.max = index === 1 ? 9 : 8;
      input.value = values[i];
      const label = el('label', name);
      label.htmlFor = input.id;
      const output = el('output', values[i] + ' kWh');
      label.append(output);
      const box = el('div');
      box.append(label, input);
      input.addEventListener('input', () => {
        values[i] = input.valueAsNumber;
        output.value = values[i] + ' kWh';
        refresh();
      });
      byId('knobs').append(box);
    });
    refresh();
  }
  choices.forEach((b, i) => b.addEventListener('click', () => load(i)));
  function download(filename, content, type) {
    const a = el('a');
    a.href = URL.createObjectURL(new Blob([content], {type}));
    a.download = filename;
    document.body.append(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
  }
  byId('download').addEventListener('click', () => {
    if (current) download('dispatch-certificate.json', pretty(current), 'application/json');
  });
  byId('lean').addEventListener('click', () => {
    if (current) download('DispatchExample.lean', leanWitness(current), 'text/plain');
  });
  byId('upload').addEventListener('change', async event => {
    const file = event.target.files[0];
    if (!file) return;
    try {
      if (file.size > 6000000) throw new Error('Choose a JSON file up to 6 MB.');
      byId('json').value = pretty(parseGrid(await file.text()));
      byId('error').textContent = 'Loaded. Select Solve grid to update the results.';
    } catch (err) { byId('error').textContent = err.message; }
    event.target.value = '';
  });
  byId('restore').addEventListener('click', () => {
    if (current) byId('json').value = pretty(current.input);
    byId('error').textContent = '';
  });
  byId('apply').addEventListener('click', () => {
    try {
      solve(parseGrid(byId('json').value));
      describe(-1);
      byId('results').scrollIntoView({block: 'start'});
    } catch (err) { byId('error').textContent = 'Could not solve. ' + err.message; }
  });
  load(0);
})();
