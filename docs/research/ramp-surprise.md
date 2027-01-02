# Sharp additional firm-energy budget with an indistinguishable past

**Source candidate; no new Lean receipt yet.** This is a reusable decision
application, not a physical grid prediction.

Motivation: OpenAI math [family 390](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/CONTENTS.md#family-390),
*Vacuum gravitational collapse I*, reports distinct smooth extensions
with tidal readings agreeing to all orders at a horizon. The mathematical
analogy here is only smooth nonidentifiability of future data. No theorem
about general relativity, cosmic censorship or that paper's validity is
imported or inferred. Classical elementary ingredients are the mean value
theorem, smooth flat cutoffs and exact finite storage accounting.

## Native EnergyLib result (conditional)

At time zero a deterministic baseline already covers ordinary obligations.
For a signed additional surprise q_k in energy units at cell k, its native
net stored-energy increment is −q_k. Positive q serves extra demand; negative
q can be spilled. The storage opens full at capacity C and must never go
below protected reserve r. Assume ideal lossless energy storage and no
separate rate limit. There are n cells (no implicit extra generation).

For a class A of traces q, suppose there is a common nonnegative per-cell
upper envelope U and:
- q_k≤U_k for every q∈A and k<n;
- for every b<ΣU_k, some q∈A satisfies Σq_k>b.

Then the exact robust capacity test is C≥r+ΣU_k, even if no trace attains
the envelope. Every trace is serviced by the existing native
`SpillFeasible` fixed-full-opening-stock criterion. Sufficiency uses
every chronological interval, not just the full total, because q may
be signed. Necessity uses the near-maximal total as the final prefix
deficit. The native greedy spill policy depends on past prefixes only;
we do not claim advance knowledge of each realization is required.

For equal time-cell width Δ≥0 and Lipschitz ramp L≥0, the exact integrated
linear envelope is U_k=LΔ²(k+1/2). Its sum is L(nΔ)²/2. If extra capacity
can be bought for nonnegative price per unit, the least feasible purchase
is max(0,r+L(nΔ)²/2−C). This is a simple robust resource-sizing client,
not the distinct EnergyLib #73 foresight-price theorem for rate-constrained
control actions under moving bands.

## Actual optional WaveLib bridge (source draft)

The verified WaveLib donor is [SmoothHorizon.lean](https://github.com/Svyable/WaveLib/blob/c23af2242f9ad407b8c7c67e2b91689c511cf1d8/WaveLib/Forecasting/SmoothHorizon.lean), blob `ea1fa8e6ddf5a7b20d05ac1e62b498ec613bb5a7` (PR #68). The optional client `Bridges/SmoothReserve.lean` imports it, without changing EnergyLib's native lake dependencies. It calls its actual `admissible_secant_bound`, `admissible_future_bound`, and `admissible_pair_near` results.

Let `Admissible L f` mean C∞, entire zero past, and global derivative bound L, as in the donor. Set h=nΔ and let q_k be the exact interval integral of f over cell [kΔ,(k+1)Δ]. The secant bound gives f(t)≤Lt and thus q_k≤U_k. For L,h>0, choose positive e=(Lh²/2−b)/(2h). The actual near-extreme pair at h implies f(h)>Lh−e by the bound on g. Secant control yields f(t)≥Lt−e throughout [0,h]. Integrating gives Σq_k≥Lh²/2−eh>b. The actual same path approaches the total bound jointly. When L=0 or h=0, the zero profile is a witness. All of this is in the new Lean candidate, pending compilation.

The native result `smooth_reserve_iff` therefore has no unproved envelope or joint near-attainment hypotheses: it uses the donor `Admissible` class and exact integrated cells. `smooth_purchase_iff` gives the least additional purchase and `two_cells` checks L=2,Δ=1,n=2 gives capacity r+4. The mathematical guarantee is only at discrete cell boundaries with full initialization and ideal spill; it does not establish continuous within-cell capacity, discharge-power limits, or a real grid forecast.

Nonattainment of the positive triangular integral bound is a separate written consequence: equality would make the continuous nonnegative error Lt−f(t) vanish on [0,h], inconsistent with the derivative zero at the observation boundary for L,h>0. This nonattainment claim is not part of the new Lean theorem set.

## Controls and scope

For L=2,Δ=1,n=2 the integrated envelope is (1,3), total 4. A synthetic
strict-scale family q=a·U, 0≤a<1, never attains total 4 yet requires exactly
r+4 capacity. It is explicitly NOT asserted to be the set of smooth
profiles. A total-only rule fails on q=(2,−2): final sum zero, but the
first cell requires 2 energy units. Sampling only right endpoints and
multiplying by cell width would produce a different upper Riemann bound,
not this exact integrated-load budget.

Independent exact checker `node scripts/check-ramp-surprise.mjs`:
2,140 signed traces, 30,876 interval tests, 38 sharp attained-envelope
capacity tests, 7,293 integer-scaled triangular sums, 3,168 strict-family
witnesses; negative total-only control passed.

Native closure rechecked byte-identical on EnergyLib main 51da270c40ca00b2a8c29ed366847fb9086f7c89:
`EnergyLib/Storage/SpillCapacity.lean` 302ecbcad2a6d445f8c76313676886bc2bf82e8a,
`EnergyLib/Storage/PrefixCapacity.lean` 85f1f3403c54d3a76807c43746d6f7726e7593bf.
The actual EnergyLib #73, #74 and #75 contributions are preserved.
The optional bridge follows the existing PhasorPlacement pattern with a pinned donor in a temporary workspace; normal EnergyLib dependencies and existing modules/registry remain unchanged. All new EnergyLib source remains uncompiled at this checkpoint. The separate verifier includes warning-fatal compilation, named axiom audits, donor withdrawal/restoration and independent fresh replay.
