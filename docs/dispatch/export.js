// SPDX-License-Identifier: 0BSD
// Emit only validated integer literals. Never interpolate user-controlled labels.
(function () {
  'use strict';
  const check = typeof module !== 'undefined' && module.exports
    ? require('./solve.js').verifyCertificate : globalThis.verifyCertificate;
  function leanWitness(result) {
    check(result.input, result);
    const d = result.input.needs.flat();
    const n = d.length;
    if (n === 0 || n > 12) throw new Error('Lean export supports 1–12 region-hours.');
    // Parallel arcs become one entry per ordered pair. Self-loops cancel.
    const matrix = key => {
      const rows = d.map(() => d.map(() => 0n));
      for (const a of result.arcs) rows[a.from][a.to] += BigInt(a[key]);
      return '![' + rows.map(row => '![' + row.join(', ') + ']').join(',\n    ') + ']';
    };
    return [
      '-- SPDX-License-Identifier: 0BSD',
      'module',
      '',
      'import EnergyLib.Grid.IntegerWitness',
      '',
      '-- Flattened in time-major order, with regions in input order. Units are kWh.',
      'namespace DispatchExample',
      'open EnergyLib.Grid.IntegerWitness',
      '',
      'def need : Fin ' + n + ' → ℤ := ![' + d.join(', ') + ']',
      'def capacity : Fin ' + n + ' → Fin ' + n + ' → ℤ :=',
      '  ' + matrix('capacity'),
      'def flow : Fin ' + n + ' → Fin ' + n + ' → ℤ :=',
      '  ' + matrix('flow'),
      'def cut : Finset (Fin ' + n + ') := ' + (result.cut.length ? '{' + result.cut.join(', ') + '}' : '∅'),
      '',
      'set_option maxHeartbeats 4000000 in',
      'theorem witness : Valid need capacity flow cut ' + result.shortage + ' := by decide +kernel',
      '',
      '#check sound witness',
      'end DispatchExample',
      '#print axioms DispatchExample.witness',
      ''
    ].join('\n');
  }
  if (typeof module !== 'undefined' && module.exports) module.exports = {leanWitness};
  else globalThis.leanWitness = leanWitness;
})();
