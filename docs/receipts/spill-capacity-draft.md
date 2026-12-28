# Chronological drawdown and optional spill — held verified source

**Locally verified exact Lean source.** Warning-fatal source builds, actual public umbrella check, all 20 named axiom audits and independent module kernel replay succeeded after the shared exact Mathlib cache became available. No hosted CI, upstream publication or merge was performed.

## Scope

Prescribed signed increments `net k`, lossless discrete boundaries, reserve (R), capacity (C), opening (I). Permit voluntary spill only up to positive inflow: (0\le s_k\le\max(0,\mathrm{net}_k)). Negative withdrawals must be fully served. No cyclic return, conversion losses, power, tariff or device guarantees.

Write (p_k=\sum_{t<k}\mathrm{net}_t). At fixed initialization define (H_0=C-I) and (H_{k+1}=\max(H_k,p_{k+1})). Then
$
x_k=C+p_k-H_k,\qquad s_k=\max(0,p_{k+1}-H_k).
$
The same mechanism proves the clipping rule (x_{k+1}=\min(C,x_k+\mathrm{net}_k)) and (s_k\le\max(0,\mathrm{net}_k)) because (p_k\le H_k). Every high-water value is either the initial offset or an attained chronological prefix.

Necessity: for any feasible trajectory, (x_j\le x_i+p_j-p_i) for (i\le j), because spill is nonnegative. Taking (i=0) gives (R\le I+p_j); using (x_i\le C) gives (p_i-p_j\le C-R). These inequalities are sufficient by the explicit formula for (x_j). The greedy retained state dominates every feasible state pointwise, for the fixed initial volume and also when starting full.

For free opening, choose (I=C). Exact capacity is (R+\max_{0\le i\le j\le n}(p_i-p_j)), not the unordered prefix range. The module defines and proves the ordered maximum is attained, using a recursive running high-water mark and the native `PrefixCapacity.cumEnergy` recurrence. It also consumes native prefix-extrema facts to compare the earlier full range criterion.

## Sharp controls

- Positive unit inflow at each of (n) periods: optional spill allows zero usable capacity; without spill, the required usable capacity is (n).
- Increments (3,−2,3): prefixes (0,3,1,4), chronological drawdown 2; no-spill range 4. Starting full at 2, greedily spill 3, 0, 1 and retain states (2,2,0,2).
- Fixed-opening condition explicitly requires the reserve at every boundary and includes an ordered bound, not just a feasible terminal total.

An independent exhaustive integer-state enumerator checked all 3,906 sequences of lengths 0 through 5 with increments in {−2,−1,0,1,2}, capacities 0 through 10, reserve 0 and each integer initial state. It enumerated every allowed integer spill and compared the reachable set to the fixed/free criteria, clipping, opening-offset formula and maximal-state property: 257,796 fixed-initial cases, 42,966 free-initial cases, 1,224,630 clipping/ledger controls and 983,106 nonempty reachable-set maxima checks passed. These are finite numerical controls, not a universal Lean proof.

## Exact local verification

Frozen base EnergyLib #2 `fb75282f4e6dfb4475e4a4faa1429d9eb987a134` (module-compatible PrefixCapacity). Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, exact native migrated PrefixCapacity blob 2335cf1fb480e729c0425ddc72d1fe4774c08816. Shared official Mathlib cache verified by the cache owner; this check consumed it read-only. No external submission.

Exact checked source commit: `df0bbd551bf1c1c53b35485655791c1872dc36b2`; source blob `302ecbcad2a6d445f8c76313676886bc2bf82e8a`; SHA256 `e1d7d9a476f7f1d9d37d7647b8e2d199991b71e8fca3ee2d0e88363bade6b1d5`. No source drift between checked local file and this commit. Both native PrefixCapacity and new SpillCapacity compiled from their checked source with `lean -DwarningAsError=true -o ...` at shared exact dependency pin. The unchanged Energy foundation children and public EnergyLib umbrella with new import also compiled warning-fatal exit 0. The following actual public importer check succeeded warning-fatal:

```lean
import EnergyLib

open EnergyLib.Storage

example : ∃ initial spill state,
    SpillFeasible 3 0 2 initial spillExampleNet spill state :=
  (spill_example_capacity 2).mpr le_rfl

example : requiredCapacity 3 0 spillExampleNet = 4 :=
  spill_example_no_spill_capacity

example (n : ℕ) (R : ℝ) :
    ∃ initial spill state, SpillFeasible n R R initial (fun _ => 1) spill state :=
  positive_schedule_zero_spare n R
```

A separate module importer containing all 20 named #print axioms returned exit 0; every declaration uses precisely [propext, Classical.choice, Quot.sound]. Actual stdout:

```
'EnergyLib.Storage.prefix_le_runningHigh' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.runningHigh_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.greedySpill_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.spillState_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.spillState_clip' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.spill_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.spill_interval_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.spill_fixed_initial_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.spill_free_initial_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.spillState_maximal_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.spillState_maximal' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.maxDrawdown_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.maxDrawdown_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.spill_capacity_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.spill_minimum_capacity_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.positive_schedule_zero_spare' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.positive_schedule_no_spill_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.spill_example_drawdown' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.spill_example_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'EnergyLib.Storage.spill_example_no_spill_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The separately launched `leanchecker --verbose EnergyLib.Storage.SpillCapacity` printed `replaying EnergyLib.Storage.SpillCapacity` and returned exit 0. This independently rechecks this module in its imported kernel environment, not all dependency declarations or an external kernel. The full 20-name audit passed a standard-axiom allowlist. No sorry, admit, native_decide, unsafe, or custom axiom text in the new module. No additional CI was triggered. Keep the source branch held pending integration review.
