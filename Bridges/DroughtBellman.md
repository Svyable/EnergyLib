# Drought-run Bellman bridge (held source)

This optional bridge combines native EnergyLib full-reset storage with the
independently verified MathEconLib finite-horizon stress-run model.  A list of
positive run lengths with total n and count r realizes peak M exactly when the
Bellman continuation of r−1 runs after taking M has value one.  The actual
native finite trace is feasible at reserve + M·loss, precisely.  For a
summary-only predictor, the exact capacity minimax error is

`loss · (n−r+1−ceil(n/r))/2`.

The abstract repeated block has a common padded length, a bright separator and
enough bright-slot input to repay the entire longest dark run. It is not a
claim that an arbitrary real weather profile has a full reset, or a probability
model. Native finite examples distinguish [2,2] from [1,3] even with identical
padded cyclic pair counts.

## Exact donor and reproduction

- MEL [verified focused gate](https://github.com/Svyable/matheconlib/actions/runs/53236407885/job/164861330520),
  head e977393ebf6032f60a334d9379b3d100f4216635, semantic source f2400b73dbe49af424aeb624bc5e22496d420c84,
  StressRunReserve blob d6fc6f8368aeac8436edce654d9c1989aa1d03c2.
  Source author Sven Benson (Apache-2.0), AI-assisted formalization, classical
  finite episode ambiguity and MIT CEEPR WP2026-03 inspiration.
- Energy native draft source originally da7a26c193f403bd31aec1ac3cd1fab1b7d66a3f,
  exact bytes retained. Its native proof and this bridge remain unverified;
  no new integration, public shipment or empirical result is asserted.

After checkout of the exact donor, outside the default EnergyLib import graph:

```sh
lake update
lake exe cache get
lake build +EnergyLib.Storage.DroughtRunSpectrum
lake env lean -DautoImplicit=false -DwarningAsError=true tests/DroughtRunAudit.lean
lake env bash Bridges/check-drought-bellman.sh /absolute/path/to/exact/matheconlib
```

The bridge check compares the complete native Mathlib closure, exact donor
source hashes and toolchain, compiles temporary donor files with no copied
repository source, and requires actual proof failures when the two donor
theorems are removed by name. It restores the unchanged source and verifies
the bridge again, checks eight named standard-only axioms, and fresh-replays
the actual bridge. These checks are a staged protocol, not executed receipts.
