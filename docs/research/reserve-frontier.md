<!-- SPDX-License-Identifier: CC0-1.0 -->
# The reserve decision under dependence, outages and ramp limits

[Open Fleet Desk](https://svyable.github.io/EnergyLib/fleet/) · [Offline files](../fleet/)

## Worked decision

Suppose a buyer considers four units rated 40, 25, 25 and 10 kW with one-hour outage probabilities 10%, 45%, 20% and 70% respectively. One cost unit is the penalty for one unserved kWh. Firm reserve costs 0.30 per kW over the hour. The example is hypothetical.

| Test | Calculation | Result |
|---|---|---|
| Economic choice | Cover the second and fourth units at their full ratings | 35 kW |
| Unconstrained worst cost | 40 × 0.10 + 25 × 0.30 + 25 × 0.20 + 10 × 0.30 | 19.50 |
| Hard requirement | Demand 90, baseline 100, any two failures. The largest loss is 65 | At least 55 kW |
| Ramp requirement | Start at the contracted amount. Reach 40 or 80 next, with up 35 and down 25 | 45 through 65 kW |
| Joint feasible band | Intersect the last two requirements | 55 through 65 kW |
| Chosen amount | Move 35 to the nearest point in the band | **55 kW** |

A worst case places each rarer outage entirely inside all more frequent outages. The following finite law works unchanged at any purchase and any price.

| Probability | Units out | Loss (kW) | Residual after 55 kW |
|---|---|---:|---:|
| 10% | 1, 2, 3, 4 | 100 | 45 |
| 10% | 2, 3, 4 | 60 | 5 |
| 25% | 2, 4 | 35 | 0 |
| 25% | 4 | 10 | 0 |
| 30% | None | 0 | 0 |

Expected residual shortage is 5 kWh. Add 16.50 for reserve to obtain **21.50**, exactly 2 above the unconstrained minimum. The first row is intentional. The two-failure rule is a minimum procurement requirement. The economic test allows any dependence, including all four units failing.

## How the proofs fit together

1. [FleetSecurity](../../EnergyLib/Reliability/FleetSecurity.lean) proves the largest loss under at most k failures equals the minimum of `k t + ∑ max(0, aᵢ − t)` over nonnegative thresholds. A subset and one cutoff certify both sides. Fractional failures under the same total budget cannot do better. The bound also covers an empty fleet or a budget exceeding its size.
2. [RampTree](../../EnergyLib/Dispatch/RampTree.lean) propagates feasible intervals backward, then chooses the least feasible next command. Forks require one shared current output. For next targets 0 and L, a common preparation with up u and down d exists exactly when L ≤ u + d, for nonnegative parameters and the specified preparation stage. At equality the shared setpoint is uniquely d. With L = 10 and u = d = 4 each path works if disclosed in advance, yet the two requirements on a shared output conflict.
3. [ReserveQuantile](../../EnergyLib/Reliability/ReserveQuantile.lean) takes a known finite distribution. For an interior optimum the total weight strictly above the purchase cannot exceed the price, and the price cannot exceed the total weight at or above the purchase. The full theorem covers endpoints and ties. The E070 normalized bound gives a drop between zero and the change in reserve.
4. [OutageSaddle](../../EnergyLib/Reliability/OutageSaddle.lean) takes only marginals qᵢ and nonnegative capacities aᵢ. For normalized price p in [0,1], reserve `∑_{qᵢ ≥ p} aᵢ` attains worst total cost `∑ aᵢ min(qᵢ,p)`. Construct a law with masses given by successive gaps in the sorted distinct marginal probabilities, including the endpoints 0 and 1. For the interval ending at x, fail exactly those units with qᵢ ≥ x. The marginal for each unit telescopes to qᵢ. For a competing joint law, select its shortage event of probability b. Each unit can contribute on at most min(qᵢ,b) mass. The first b mass of the nested law realizes all these overlaps together, even when only part of an atom is needed. This proves the fixed-purchase comparison for every real reserve.
5. [SecureDispatch](../../EnergyLib/Reliability/SecureDispatch.lean) places a single contract in both hard tests. The worst-case objective has a supporting line at every point, including ties. If the guarded interval is nonempty, clipping the economic optimum into it remains optimal against all finite joint laws. If the test fails, no contract passes both hard requirements.

The ramp tree is a test of setpoints. It does not derive post-outage dispatch from the economic law. The hard adequacy test assumes callable reserve is firm and deliverable. There is no grid flow, restoration time, fuel inventory, weather calibration or real equipment certification. The results give a mathematical stress test.

## Replay

Use the pinned Lean toolchain and Mathlib revision in this repository.

```sh
lake update
lake exe cache get
lake build EnergyLib
for name in RampTree FleetSecurity ReserveQuantile OutageSaddle SecureDispatch
do
  lake env lean -DwarningAsError=true "tests/${name}Audit.lean" || exit 1
done
lake env leanchecker --fresh EnergyLib.Reliability.SecureDispatch
node --test tests/frontier.test.js tests/fleet.test.js
```

The final module imports the four earlier modules transitively. Named axiom audits cover definitions and theorem statements. Only propext, Classical.choice and Quot.sound are allowed. The integer comparisons and browser tests check the implementation separately. Fleet Desk accepts up to 100 units in whole kW and whole percentages. Its JSON export uses integer hundredths of a penalty unit. Use the displayed script commands on a checkout containing the desk and tests.

OpenAI Codex assisted with the formal proofs, calculator, examples and verification. No independent human review or priority claim is implied.
