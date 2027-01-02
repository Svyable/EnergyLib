# Proof-backed runtime oracle: Storage Floor

This is a small release-check pilot for the actual [Storage Floor calculator](https://svyable.github.io/EnergyLib/storage-floor/), not a new grid theorem or site feature.

The exact native source `EnergyLib.Storage.twilight_iff` at `a4f38e0bf522aac9fa40eeb740fb190ffbf92c90` already proves the three real all-orders feasibility constraints. See [the proof](https://github.com/Svyable/EnergyLib/blob/a4f38e0bf522aac9fa40eeb740fb190ffbf92c90/EnergyLib/Storage/RenewableExample.lean). Multiplying by 100 gives the integer constraints in statement-lock.json; no approximation is needed for supported slider values. The existing native source gate passed at that revision. The new core file does **not** import or replay Mathlib; it proves the arithmetic lower bound for the exact hundredths model and checks the enumerated reference table by kernel reduction.

Run from the repo root with Lean 4.36.0 and Node:

```sh
lean -DwarningAsError=true tests/oracles/storage-floor/StorageFloorOracle.lean
lean --run tests/oracles/storage-floor/StorageFloorOracle.lean > /tmp/storage-floor.csv
node tests/oracles/storage-floor/compare.cjs /tmp/storage-floor.csv
```

The reference scans candidate battery sizes 0 through 400 hundredths instead of copying the site's maximum formula. For each of the 126 slider values, the regression runs the *actual shipped inline renderer* via a small DOM API mock, checks its displayed battery and illustrative cost against Lean's emitted CSV, and calls all three preset handlers. This is runtime arithmetic and event wiring, not real browser layout or device coverage. The comparison allows a controlled transient mutation changing the displayed battery by +1 hundredth: it still satisfies all feasibility constraints, yet the exact-optimum comparison rejects every mutated row. Real pages and native proofs are unchanged.

Independent staging check: an integer enumeration and isolated JavaScript execution of those exact renderer bytes and the comparator logic (with lightweight equivalents of Node stdlib calls) passed 126 rows, 3 presets and 126 feasible-but-suboptimal mutations. The Lean binary and complete Node workflow have **not** run on this candidate yet. evidence.json explicitly distinguishes pending new oracle gates from the prior native proof receipt, and contains no deployment or adoption claim. The scoped CI installs core Lean only, verifies source/runtime pins, audits eight declarations, independently replays the core module, runs the executable and executes the differential comparison.
