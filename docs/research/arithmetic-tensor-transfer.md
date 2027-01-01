<!-- SPDX-License-Identifier: CC0-1.0 -->
# Arithmetic tensor curve: transfer ledger for EnergyLib

Source inspected: OpenAI Math Release, December 30, 2026, family 389,
[reading guide at c2ab1aac](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/guide/README.md),
[guide source](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/guide/guide.tex).
The guide and all 39 individual paper README abstracts were inspected, with
selected guide passages on the quadratic pairing, self-adjoint time operator,
and alternating determinant/trace. This is mechanism-level research inspired
by those manuscripts, not review or independent reproduction of their
number-theory proofs. In particular no GRH, Ramanujan, Langlands, or
Bloch–Kato claim is a hypothesis or dependency of EnergyLib.

The table is a research map, not a theorem inventory. Different arithmetic
objects can suggest the same finite engineering question; that does not
establish mathematical equivalence or historical priority.

| Papers | What the authors use or announce | EnergyLib translation and precise boundary |
| --- | --- | --- |
| I, VII.A, VII.B, XXIX | Tensor rank, refinement-compatible section products, comparison under different price or measurement choices | Composable boundary response maps and representation invariance. Require an explicitly proved finite map preserving each terminal observable, not just equal ranks or dimensions. |
| II, IV, XIV, XVIII | Quadratic height pairing, self-adjoint spectral operators, cyclic traces, orthogonal spectral components | Finite symmetric grid quadratic forms, weighted energy decomposition, and eventually trace/moment identification of modes. The latter requires a finite dimension bound and a separate observability proof; no Hilbert–Pólya construction is imported. |
| III, V, VI, VII, XXI | Local return operators, ramification, coefficient-prime transport, and spectral constraints | Separate local disturbance and global network response certificates. A global bound from a local test is permitted only under a stated matrix or connectivity hypothesis. A single saturated edge or eigenvalue does not certify an arbitrary grid. |
| VIII, X, X.A, XIX, XXII, XXIII, XXIV | Transfer of structured objects, compatibility across covers, positivity tests, and reductions to smaller verification targets | Preserve terminal flows under network elimination; retain constraints that do not transfer. Check explicit homomorphism identities and an omitted-constraint falsifier. Paper XXIV itself leaves two E8 assertions outstanding: its reduction is not a resolution. |
| IX, XI, XII, XIII, XVI, XVI.A, XVI.B, XVI.C, XVI.D, XVII | Connections, cancellation of affine translations, extensions, support, rank and minimal realization | Identify gauge degrees of freedom, minimal sensor/actuator coordinates, residual-to-flow recovery, and which hidden junctions can be eliminated. All rank and identifiability claims need a finite native statement and an actual nullspace witness; no Galois or Selmer claim transfers. |
| XV, XV.A, XV.B, XX | Determinant orientation, signed leading coefficients, and recovery from aggregate observations | Signed sensitivity and conditioning of reduced response maps; trace or determinant summaries must be tested against networks with equal summaries but different feasible boundary responses. A leading spectral statistic alone cannot certify line ratings. |
| XXV, XXVI, XXVI.A, XXVII, XXVIII | Integral precision, local packets, boundary maps, multiplicity weights and comparison at finite levels | Rational/integer dispatch certificate replay with explicit precision and failure controls. Do not infer real-valued physical feasibility from a finite precision or a discrete invariant without a sound rounding/error theorem. |

## First native target: exact elimination of one zero-injection junction

Classical reference: Florian Dörfler and Francesco Bullo,
[Kron Reduction of Graphs with Applications to Electrical Networks](https://arxiv.org/abs/1102.2950).
EnergyLib already defines the linearized proxy
`Foundations.Transmission.dcLineFlow` and symmetric `edgeFeasible`
(task [E076](https://svyable.github.io/EnergyLib/tasks/#E076)). The new target extends those primitives
to a finite star; it does not replace the existing directed, lossless
transport model or claim full AC feasibility.

Let terminal phases be x_i, weights g_i ≥ 0, and G = Σ g_i > 0.
Zero injection at the hidden junction uniquely determines
z* = Σ(g_i x_i)/G. Define E(z) = Σ g_i(x_i-z)^2.
The elementary square decomposition is

    E(z) = E(z*) + G(z-z*)²,
    E(z*) = (1/(2G)) Σ_i Σ_j g_i g_j (x_i-x_j)².

The reduced symmetric pair coefficients are g_i g_j/G.
Their signed sum at terminal i is exactly g_i(x_i-z*).
This proves the transfer identity for the ideal linear model and
preserves the nonnegative quadratic form.

**Critical semantic control:** the star's branch ratings are constraints on
the *aggregate* reduced terminal flows, not independent pairwise mesh ratings.
Three unit weights, terminal phases (0,0,3), and branch ratings 3/2 give z*=1,
star terminal flows (-1,-1,2), and reduced pair magnitudes at most 1.
An erroneous pairwise-only rating check passes even though the original
third branch fails. This is a model-fidelity counterexample, not a physical
grid operating recommendation.

Independent exact-integer enumeration (n=1..4, each g in 0..3, each terminal
phase and trial z in -2..2, G>0) checked 838,200 energy identities after
clearing 2G and 661,890 terminal-flow identities after clearing G.
Zero-total-weight cases were excluded explicitly. These checks are arithmetic
controls, not Lean proof receipts.

### Next gates

1. Certify the exact star transfer and rating boundary in native Lean, named
   standard-only axiom audits and fresh replay; preserve the public import
   and exact source pin. No theorem count before these pass.
2. Generalize to successive interior eliminations using an explicit invertible
   positive interior block; prove compositional boundary equivalence and
   reconstruct all original ratings. Do not equate two reduced networks
   without a witness preserving the original constraint set.
3. Develop finite spectral/moment observability on this validated operator,
   separately from dispatch: equal trace or determinant data alone may miss
   topology and individual line constraints. A finite exact prototype and
   counterexample must precede any rank or spectral claim.
4. Design a comparison instrument with original versus reduced topology,
   terminal injection and original-limit residual checks, clearly labelled
   an ideal mathematical model.

No source from the arithmetic tensor curve project is vendored. No physical
measurements, AC engineering certification or costless generation claim is made.
The paper-derived ideas are credited as inspiration; the finite algebra is
self-contained and the classical circuit reduction is separately attributed.

## Cohort 1: ten distinct native theorem families

The IDs here identify mechanisms, not individual theorem names. Each family can have several named Lean declarations and one boundary control. No family earns certified status before strict build, exact named axiom audit, and independent fresh replay.

| ID | Mechanism | Manuscript inspiration | Exact target | Falsifier / boundary |
| --- | --- | --- | --- | --- |
| ATC-E001 | Kron star transfer | II, IV, VII.B, XXIII | Eliminate zero-injection junction; preserve terminal flows, quadratic form and original aggregate ratings | PAIR LIMITS alone: 3-terminal cap 1.5 fails original row2 |
| ATC-E002 | Laplacian positivity and gauge | II, XIV, XVIII | Symmetric finite weights yield reciprocity, Dirichlet identity and positive-edge kernel | Negative conductance breaks nonnegativity |
| ATC-E003 | Spectral moment certificate | IV, XX, XXI | Supplied nonnegative modes satisfy sharp trace-square rank and individual deviation bounds | Same low moments need not determine spectrum |
| ATC-E004 | Shared-bias sensor contrast | XI, XV.A, XXIX | Common phase offset cancels; independent bounded errors attain exact line-flow radius | Independent rather than shared offsets do not cancel |
| ATC-E005 | Boundary potential and cycles | X, X.A, VIII, XVI | Complete edge difference law equivalent to potential modulo gauge, with reconstruction | Nonzero triangle circulation obstructs representation |
| ATC-E006 | Parallel corridor ratings | XXIII, XIX, VII.A | Common phase drop gives exact min(F_i/g_i) and aggregate firm transfer | Weights 1,3 and ratings 2,2: 8/3 not 4 |
| ATC-E007 | Rank-one edge update | VII.B, XVIII, XXVI | At fixed phase one conductance change has exact local injection and quadratic increment | Do not assume solved phases remain fixed |
| ATC-E008 | Conserved meter errors | XI, XIII, XV.B | Known total gives sharp min(local error, other errors sum), with attaining residual | Without conservation second cap invalid |
| ATC-E009 | Reversible averaging dissipation | II, IV, XVIII | Stationary row weights preserve mean and have exact nonnegative variance dissipation | Row stochastic alone fails stationarity |
| ATC-E010 | Separable product operator | I, VII.A, VIII, XXIII | Product kernels preserve separable response and composition identities | Equal marginals do not imply product response |

All ten exact source families are kernel-verified in isolated native gates. E001, E004 and E007 passed their individual stages of [initial gate 53101206638](https://github.com/Svyable/EnergyLib/actions/runs/53101206638/job/164434389946); that composite run did not pass every stage. The revised E002, E003, E005, E006, E008, E009 and E010 all passed [repair gate 53112488803](https://github.com/Svyable/EnergyLib/actions/runs/53112488803/job/164469314798), including warning-fatal compilation, named standard-only audits and fresh replay. The 119 named source audit targets are not 119 distinct mathematical theorems. Exact integrated native CI remains a separate check. The remaining 90 rows are candidates, not verified results; scale to 50 and 100 after distinctness checks and a real consumer per mechanism.

### Exact kernel-verified source manifest

| ID | Module | Git blob | Named source audit targets |
| --- | --- | --- | ---: |
| ATC-E001 | `EnergyLib/Grid/KronStar.lean` | `dcf157509088954e5519429a04b881e3de9032f3` | 19 |
| ATC-E002 | `EnergyLib/Grid/LaplacianForm.lean` | `417c724244cee461907eb9aef79dc02f50fe6fff` | 10 |
| ATC-E003 | `EnergyLib/Grid/SpectralMoments.lean` | `b8fa13da08e1c8108d462fe615a15a42396604f4` | 9 |
| ATC-E004 | `EnergyLib/Grid/GaugeSensor.lean` | `c23d937df32bf15345008c03fc1e7ac2b613bda9` | 9 |
| ATC-E005 | `EnergyLib/Grid/BoundaryPotential.lean` | `6988ade583a9052e5a82fbf222986263aed2f3f8` | 15 |
| ATC-E006 | `EnergyLib/Grid/ParallelRating.lean` | `58246efabe4cc1ceed238123dbd5bee448a391e4` | 16 |
| ATC-E007 | `EnergyLib/Grid/EdgeUpdate.lean` | `85e769c9690be1813170b4445efeae5d1abdfc27` | 19 |
| ATC-E008 | `EnergyLib/Grid/ConservedMeter.lean` | `39142d076f8c469888bbb812cf6b5ac2b73e9eab` | 5 |
| ATC-E009 | `EnergyLib/Grid/DiffusionDissipation.lean` | `e32a024c135967eaad439fdbf6be93b905793ed9` | 13 |
| ATC-E010 | `EnergyLib/Grid/SeparableResponse.lean` | `ea4f4eb1b12486c07776fec4f2914d6165f76e17` | 4 |

The linked gates certify the exact source blobs listed, not other project revisions, historical priority, empirical grid performance or independent adoption.

## Cohorts 2 and 3 (proposed, not ported)

These candidates support a 50/100 mechanism program. Each needs live overlap review, ownership, exact native verification, and a real consumer; retire or consolidate duplicates rather than inflate counts.

### Kron boundary transfer

- ATC-E011 — **Two independent interior eliminations commute.** disconnected interiors.
- ATC-E012 — **Coupled two-junction exact elimination.** positive 2×2 pivot, singular control.
- ATC-E013 — **Finite Schur reduction.** positive invertible interior block.
- ATC-E014 — **Boundary reciprocity after elimination.** asymmetric input falsifier.
- ATC-E015 — **Boundary current balance.** interior injection needs correction.
- ATC-E016 — **Effective terminal resistance invariant.** isolated terminal control.
- ATC-E017 — **Original line reconstruction.** keep eliminated phase map.
- ATC-E018 — **Exact eliminated rating polytope.** pull back original ratings.
- ATC-E019 — **Order-independent compositional transfer.** both pivots valid.

### Grid quadratic form

- ATC-E020 — **Bilinear polarization identity.** signed form only.
- ATC-E021 — **Connected positive-edge kernel.** disconnected control.
- ATC-E022 — **Component-wise gauge basis.** one gauge per component.
- ATC-E023 — **Grounded positive definiteness.** ungrounded null vector.
- ATC-E024 — **Path-resistance Poincare bound.** positive weighted path.
- ATC-E025 — **Rayleigh monotonicity under additions.** removed edge reverses inequality.
- ATC-E026 — **Mass-weighted Laplacian reciprocity.** positive node masses.
- ATC-E027 — **Discrete maximum principle.** isolated node control.
- ATC-E028 — **Grounding criterion from zero form.** anchor every component.

### Finite spectral moments

- ATC-E029 — **Support-sensitive effective rank.** positive support cardinality.
- ATC-E030 — **Equality in effective rank.** zero modes explicit.
- ATC-E031 — **Maximum-mode bound from two moments.** one exceptional coordinate.
- ATC-E032 — **Number of modes above threshold.** positive threshold.
- ATC-E033 — **Two-mode reconstruction.** nonnegative discriminant.
- ATC-E034 — **Three-mode Newton identities.** exact three powers.
- ATC-E035 — **Same low moments different maximum.** explicit witness.
- ATC-E036 — **Trace powers as closed walks.** finite matrix identity.
- ATC-E037 — **Equal spectrum not equal labelled ratings.** permutation counterexample.

### Sensor and calibration

- ATC-E038 — **Asymmetric sensor-error contrast.** attaining endpoints.
- ATC-E039 — **Bounded mismatched common biases.** relative rather than absolute bias.
- ATC-E040 — **Repeated reference with adversarial errors.** no averaging gain.
- ATC-E041 — **Known reference with uncertain common gain.** native metering consumer.
- ATC-E042 — **Two-exposure calibration design.** endpoint separation.
- ATC-E043 — **Drift-canceling ABBA measurement.** stated drift and curvature.
- ATC-E044 — **One hidden invalid sensor.** reliable coordinates intersection.
- ATC-E045 — **Path contrast error budget.** aligned errors attain.
- ATC-E046 — **Cycle closure residual interval.** outside budget infeasible.

### Potential consistency

- ATC-E047 — **Path telescoping differences.** repeated vertices.
- ATC-E048 — **Spanning-tree potential reconstruction.** root anchor.
- ATC-E049 — **Chord cycles suffice on tree.** non-tree chord violation.
- ATC-E050 — **Component-wise potential uniqueness.** constant per component.
- ATC-E051 — **Disconnected observation nonidentification.** one unmeasured component shifts.
- ATC-E052 — **Weighted potential least-squares normal equation.** existence explicit.
- ATC-E053 — **Unique anchored least-squares minimizer.** singular graph boundary.
- ATC-E054 — **Measured-path reconstruction sensitivity.** path error sum.
- ATC-E055 — **Finite independent cycle test.** explicit reconstructing witness.

### Parallel corridor

- ATC-E056 — **Zero coefficient and empty corridor.** ratio only for positive weights.
- ATC-E057 — **Asymmetric forward/reverse ratings.** two binding ends.
- ATC-E058 — **Firm bidirectional transfer.** exact asymmetric interval.
- ATC-E059 — **Uniform conductance scaling invariance.** fixed ratings.
- ATC-E060 — **Optimal rating allocation for fixed budget.** proportional capacities.
- ATC-E061 — **Series corridor equivalent coefficient.** positive harmonic coefficient.
- ATC-E062 — **Series corridor bottleneck rating.** same current on both lines.
- ATC-E063 — **Series-parallel composition.** retain original ratings.
- ATC-E064 — **One new line sensitivity.** new line may shift binding constraint.

### Local edge update

- ATC-E065 — **Two independent edge updates add.** fixed phase only.
- ATC-E066 — **Rank-one matrix perturbation identity.** incidence vector.
- ATC-E067 — **Positive edge update preserves PSD.** negative change caveat.
- ATC-E068 — **Exact energy sensitivity equality.** zero endpoint drop.
- ATC-E069 — **Rank-one determinant identity.** invertible interior matrix.
- ATC-E070 — **Rank-one inverse response.** nonzero denominator.
- ATC-E071 — **Effective-resistance change formula.** grounded inverse.
- ATC-E072 — **Edge deletion cut obstruction.** bridge disconnects.
- ATC-E073 — **Multiple update error budget.** finite absolute sum.

### Conserved meters

- ATC-E074 — **Asymmetric coordinate error intervals.** attain both bounds.
- ATC-E075 — **Feasible prescribed total.** sum of interval endpoints.
- ATC-E076 — **Subset aggregate error bound.** inside vs outside allowance.
- ATC-E077 — **One missing meter reconstruction.** known total.
- ATC-E078 — **Bounded total noise.** own allowance or others+total.
- ATC-E079 — **Positive weighted conservation.** zero-weight case separate.
- ATC-E080 — **Disjoint conserved islands.** global balance weaker.
- ATC-E081 — **Meter fault inconsistent total.** outside aggregate error.
- ATC-E082 — **Two independent balance constraints.** explicit finite feasibility, no assumed dual.

### Reversible diffusion

- ATC-E083 — **Constant signals fixed.** row sum one.
- ATC-E084 — **Maximum and minimum principle.** negative weight fails.
- ATC-E085 — **Uniform stationary mean specialization.** column sums exactly.
- ATC-E086 — **Detailed-balance reciprocity.** weighted self-adjoint finite map.
- ATC-E087 — **Iterated variance monotonicity.** finite iterations only.
- ATC-E088 — **Zero dissipation row support.** disconnected supports.
- ATC-E089 — **Lazy averaging quadratic positivity.** half identity plus reversible contraction.
- ATC-E090 — **Shared row overlap contraction.** sharp minorization.
- ATC-E091 — **Quantified multistep rate.** no asserted rate without overlap.

### Separable subsystem response

- ATC-E092 — **Kronecker action on basis products.** one-hot vectors.
- ATC-E093 — **Identity and zero tensor response.** empty index cases.
- ATC-E094 — **Transpose compatibility.** exact product transpose.
- ATC-E095 — **Product row stochasticity.** nonnegative entries.
- ATC-E096 — **Product stationary measure.** factor stationarity.
- ATC-E097 — **Product detailed balance.** both factors reversible.
- ATC-E098 — **Tensor quadratic spectral moments.** explicit trace dimensions.
- ATC-E099 — **Sharp bounds for joint response given binary marginals.** Fréchet interval, attain both corners; unlike the E010 nonfactorization witness.
- ATC-E100 — **Perturbed product response bound.** two-factor telescoping.

