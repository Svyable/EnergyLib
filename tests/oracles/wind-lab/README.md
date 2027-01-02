# Wind Lab runtime differential

Historical native mathematical proof: [EnergyLib #70](https://github.com/Svyable/EnergyLib/pull/70), exact [native CI](https://github.com/Svyable/EnergyLib/actions/runs/53210597691/job/164778320342) (18 named standard-only audits and independent replay). The donor proof and its audit file are unchanged. No new Lean theorem or proof of the renderer is claimed.

Here the independent executable reference is exact BigInt rational arithmetic. The finite comparison executes the actual inline script from the authored Pages document, including slider and button event handlers, without rewriting its runtime. It compares exact expected raw output, energy, clipped moments, estimate, modeled power, error, weight bars, and mode selection across all 303 distinct slider/mode states. A precision of half the last display digit is allowed, including either tie rounding. The two same-moment tests attain the 1/32 error exactly, with outputs 9/32 and 11/32. The raw endpoints have the same mean, variance and positive mass at maximum, and yield 1/2 and 4/5.

Run `node tests/oracles/wind-lab/compare.cjs`. The three destructive variants exist only in memory and must fail. The companion browser fixture exercises actual controls at 320/390/1280 pixels, including keyboard and overflow. Use the existing project browser convention (Playwright 1.56.1 and system Chrome), then `node tests/oracles/wind-lab/browser.cjs`.

Evidence status in the manifest is intentionally pending until this exact checked-out candidate runs. These are ideal synthetic wind records, not physical turbine performance, field validation, forecasts, or a general browser-program correctness proof.
