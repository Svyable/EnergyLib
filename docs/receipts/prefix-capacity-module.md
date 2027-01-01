<!-- SPDX-License-Identifier: CC0-1.0 -->

> **Historical verification archive — superseded source, not a current proof receipt.**
> PR [#2](https://github.com/Svyable/EnergyLib/pull/2) originally migrated the old module
> blob `2335cf1fb480e729c0425ddc72d1fe4774c08816`. At the integration base `4b88124db74f3715659bd88ad273df5440abecf5`, the current native module
> is blob `85f1f3403c54d3a76807c43746d6f7726e7593bf`, using narrower tactic imports with identical theorem
> statements and proof bodies. The historical note below is preserved as evidence of
> the old source only. The hosted ordinary build succeeded, but hosted manual audit
> and replay steps were skipped; the named audit and replay described below were local.
> No current verification badge or receipt is inferred from this archived evidence.
> The current source, catalog generator, catalog UI and receipt schema are retained.

# PrefixCapacity module migration — local verification

Source commit: `7d317968162754851bcf97e0fe983de24638e4c4`  
Source blob: `2335cf1fb480e729c0425ddc72d1fe4774c08816`  
Lean: `leanprover/lean4:v4.36.0`  
Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
Exact dependency closure: [joint client Lake manifest](https://github.com/Svyable/lightcone/blob/f9f605b028d054741199c175f4b12bf8f7225263/experiments/irrigation-pump-bridge/lake-manifest.json).

The sole Lean change is the module/public-import header and public section, replacing a deprecated import with its supported equivalent. Every existing theorem statement/proof body is unchanged. The warning-fatal direct compile, focused 6,371-job module build, and separate `lake env leanchecker --verbose EnergyLib.Storage.PrefixCapacity` replay returned exit 0 on the migrated source (checker output: `replaying EnergyLib.Storage.PrefixCapacity`). The replay rechecks this source module in the imported kernel environment; this is not a replay of every dependency nor an external proof kernel. The temporary migrated source was byte-checked against the published Git blob before clean published checkout. At clean pin, the existing 6,398-job EnergyLib umbrella build returned exit 0.

All 15 original receipt declarations were re-audited in an actual public Lean module at the clean published pin: `lake env lean -DwarningAsError=true EnergyMigrationAudit.lean` returned exit 0. Actual stdout below. The separate [hosted ordinary build](https://github.com/Svyable/EnergyLib/actions/runs/52361898651/job/161955718850) succeeded with exact head 7d317968162754851bcf97e0fe983de24638e4c4, 6,398 jobs and the same Mathlib/transitive revisions. Its manual audit/replay steps were skipped by design; it is not credited with running this local axiom audit or replay.

```
'EnergyLib.Storage.prefix_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.prefix_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.state_eq_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.exists_feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.prefixValues_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.prefix_mem_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.minPrefix_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.maxPrefix_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.fixed_initial_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.free_initial_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.requiredInitial_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.minimum_capacity_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.cyclic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.example_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.example_capacity_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Joint actual consumer and separate independent replay: [Lightcone verification receipt](https://github.com/Svyable/lightcone/blob/f9f605b028d054741199c175f4b12bf8f7225263/experiments/irrigation-pump-bridge/CHECKS.md).
