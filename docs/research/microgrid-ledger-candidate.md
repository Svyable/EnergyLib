# Microgrid energy ledger — verification history

**Initial checkpoint (historical): UNVERIFIED.** The Lean toolchain and shared artifact cache are absent in the current executor. Compilation, named axiom audit and kernel replay have not been performed. This source must not be reported as a verified theorem, credited as an accepted external contribution, or merged until its exact source passes the appropriate checks. The ordinary draft PR workflow is configured to check the exact source, 17 named declarations and a fresh module replay; its result remains pending. No additional cold local toolchain restore.

## Source provenance

Vladimir Kulanov (flakeman), [Microgrid Power Balance and Battery Storage Library](https://github.com/flakeman/energy-systems-microgrid/tree/04cd9360c4ee9ab82564578b60a67fc87e3c02c4), pinned commit `04cd9360c4ee9ab82564578b60a67fc87e3c02c4`; [README](https://github.com/flakeman/energy-systems-microgrid/blob/04cd9360c4ee9ab82564578b60a67fc87e3c02c4/README.md) identifies author and DOI 10.5281/zenodo.25655565. Actual `EnergySystemsLibrary.lean` and `Module/Proof.lean` both blob `0ad5697db47927f1d5e5f4ef44795d940cd65183`. The README states Apache-2.0, but linked LICENSE file returned 404; therefore **no donor source text or code was copied**, no external dependency or adoption permission is presumed. This is an independent mathematical extension using native EnergyLib definitions.

EnergyLib exact base `404cbc289b06ef82919df35aa9a4745b1ac7a9d2`: native `Foundations.Dispatch` blob27a5ddf5, `Foundations.Units` blob3a8d0b37, `Foundations.StorageOperations` blobdbec2a32 and `Foundations.Efficiency` blob8575bbee. Existing native Lean4.36/Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` unchanged. Donor uses 4.38.0-rc2; no cross-version source import.

## Mathematical scope

For balanced grid-side power inputs and outputs over duration h hours, with actual opening state S and retention r, native stored increment is charging efficiency times charged kWh minus discharged kWh divided by discharge efficiency. The dissipated energy is intended to be

```
loss = charging kWh − delivered stored charge
       + withdrawn stored kWh − delivered discharge
       + (1 − retention) × opening stored kWh
```

The proposed finite trace equality is cumulative generation and imports less served demand and exports = change in stored energy + all dissipated energy. For a cyclic trace, net external surplus is exactly the accounted loss. Under nonnegative flows, opening state and periods, valid positive discharge efficiency at most 1, charge efficiency and retention at most 1, a zero external net for a cyclic trace is equivalent to zero loss in every interval. Physical interpretation also presumes efficiencies and retention are nonnegative fractions. No simultaneous cycling prohibition, power-limit optimization, controller, physical battery safety or calibrated performance claim.

Two-interval control: opening 1 kWh, first interval 2 h with supply 5 kW, demand 3 kW, charge 2 kW at charge efficiency 3/4. Stored state reaches 4 kWh. Second interval 1 h with demand/discharge 2 kW and no generation, discharge efficiency 2/3, resulting state 1 kWh. Net external surplus and losses both 2 kWh. A 4 kWh idle battery at 75% retention closes at 3 kWh with 1 kWh loss. This is not the renewable recharge optimal retirement, spill/running-drawdown, arbitrary-network reserve or outage-duration theorem.

## Checks

- Local independent exact rational arithmetic checked 1,458 one-period identities and nonnegative-loss cases, including the two-interval and idle-retention examples. This checks arithmetic of the specification only, not Lean proofs or empirical feasibility.
- Lean draft has eight theorem statements and nine definitions; no passed proof count is asserted. Use `lake build EnergyLib`, `lake env lean -DwarningAsError=true tests/MicrogridLedgerAudit.lean` and `lake env leanchecker -v EnergyLib.Storage.MicrogridLedger` under the exact pinned Lean environment. Audit all 17 named declarations and reject any nonstandard axiom.
- No task status, proof-receipt catalog, or dependency changes. One focused step in the existing native workflow checks the proposed port. No external contact or donor-repository PR.

Original code 0BSD, documentation CC0. AI-assisted.

## Subsequent hosted verification

The candidate at `5768d6c8134ca7da87261ed0a84f68122632dc80` passed [exact-head hosted CI](https://github.com/Svyable/EnergyLib/actions/runs/52385950800/job/162038074559), including the 17 named standard-only audits and independent fresh target replay. These receipts apply to that revision; integration with current main requires a fresh exact-head run. The proof and audit source are unchanged by that integration.
