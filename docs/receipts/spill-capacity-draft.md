# Chronological drawdown and optional spill — held draft

**Lean source staged, not yet compiled or kernel replayed.** The local cloud reconnected without its prior Lean toolchain/cache; no new broad hosted CI was triggered. This file is a proof outline and exact finite numerical check, not a proof receipt.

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

## Pending gate

Frozen base EnergyLib #2 `fb75282f4e6dfb4475e4a4faa1429d9eb987a134` (module-compatible PrefixCapacity). Before promotion, compile the new module and actual umbrella with warning-fatal Lean 4.36.0, audit named axioms, and replay the exact new module independently. No proof status is assigned until those checks pass. No external submission.
