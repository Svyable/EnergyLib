# Correlated ring-block reliability

This model concerns an abstract ring of n ≥ 3 blocks. Each block has one of three disjoint labels: intact C, single interruption S, or disconnection D. The model declares failure when at least one block is D or at least two blocks are S. Assume only identical marginal probabilities s = Pr(S) and d = Pr(D), with s,d ≥ 0 and s+d ≤ 1. Dependence across different blocks is unrestricted.

The sharp lower and upper failure probabilities are respectively

    L = max(0, d, (n(s+d)−1)/(n−1))
    U = min(1, n(d+s/2)).

`JointLaw.bounds` proves both inequalities for arbitrary finite joint laws. `joint_lower_attained` and `joint_upper_attained` produce actual finite joint laws, not merely relaxed moment vectors. Their construction rotates each of three count configurations uniformly over the ring.

## Worked example

For n=3, s=1/5, d=1/10, the exact lower and upper probabilities are 1/10 and 3/5. A hypothetical independent-block formula gives 1−(7/10)^3−3(1/5)(7/10)^2=363/1000, strictly inside this interval. Marginal measurements alone therefore cannot determine the value of the independent formula. The separate regression module proves the endpoint existence and this arithmetic comparison.

These are abstract event probabilities, not physical network reliability, dispatch, flow feasibility, or a claim that real electrical grids reduce to this failure rule. Use a separate engineering proof or model to establish any such connection.

## Provenance and reproducibility

Motivation: Pjotr Buys, [arXiv:2604.07541](https://arxiv.org/abs/2604.07541), with the independent ring-block mechanism in [ReliabilityRoots at 494bca0856e200a8698687a11067931a6aed230b](https://github.com/Pjotr5/ReliabilityRoots/tree/494bca0856e200a8698687a11067931a6aed230b), `cycleSubst_reliabilityFun`. The native abstract correlated count construction was independently developed, without copying donor source or adding a dependency. AI-assisted Lean development.

Lean 4.36.0; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

[Focal verification receipt](https://github.com/Svyable/EnergyLib/actions/runs/52623030100): exact head `06bd22fc06eebf68c53f5e3d2c35ecf29274c84d`, 2,583 native build jobs, 26 named standard-only axiom audits, direct warning-fatal compilation of all three modules, and independent fresh transitive kernel replay. All three source blobs are carried forward unchanged:

- `EnergyLib/Reliability/RingBlockBounds.lean`: `f131ac023859f95c174c96e4cfc308d308056813`
- `EnergyLib/Reliability/RingBlockRotation.lean`: `43cd8c0c687871e930183a0c101a2b327fafe685`
- `EnergyLib/Reliability/RingBlockRegression.lean`: `9497af2fa946d3d449d2fdaf69cb53e84db5319a`

To reproduce locally:

```sh
lake build EnergyLib
lake env lean -DwarningAsError=true EnergyLib/Reliability/RingBlockBounds.lean
lake env lean -DwarningAsError=true EnergyLib/Reliability/RingBlockRotation.lean
lake env lean -DwarningAsError=true EnergyLib/Reliability/RingBlockRegression.lean
lake env leanchecker --fresh EnergyLib.Reliability.RingBlockRegression
```
