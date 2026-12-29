# Carbon-aware time shifting (candidate)

A storage dispatch can make money while increasing operational carbon, even
when charging energy is cheaper. Conversely, operational abatement can
justify an otherwise unprofitable shift at a positive carbon price. This
module makes both conditions explicit and connects the existing storage bid
certificate to the existing carbon mass and cost primitives.

## Mathematical scope

A prescribed feasible grid-side purchased-energy cap \(C\ge0\), effective
delivered fraction \(r=\eta_c\eta_d\rho\), charging and displaced-generation
marginal intensities \(c_i,c_o\), prices \(b,s\), carbon price \(\tau\),
nonnegative incremental carbon allowance \(H\). Actual two-step native
storage balance yields \(d=q r\) from zero opening/closing state.
No claim about chronological dispatch beyond this cycle.

The new certificate uses slope \(e=c_i-r c_o\). Net carbon is \(q e\),
and adjusted margin is \(q(sr-b-\tau e)\). The feasible interval is
\([0,C']\), where \(C'=\min(C,H/e)\) if \(e>0\), else \(C\).
The native Bids theorem yields the attained optimum
\(C'\max(0,sr-b-\tau e)\). The exact optimizer is the upper cap for
strictly positive adjusted spread and zero for strictly negative spread,
with the whole interval tying at zero.

Positive charge breaks even iff \(\tau\le(sr-b)/e\) when \(e>0\),
and iff \(\tau\ge(b-sr)/(-e)\) when \(e<0\).

Example: charge cost 0.10, displaced revenue 0.30, effective fraction 0.8,
charging intensity 0.6 and displaced intensity 0.5. A 10 kWh cap emits
2 kg more even though its financial margin is positive. A 1 kg incremental
allowance permits exactly 5 kWh; carbon price 0.70 is a tie. A separate
abating example loses money without a carbon charge and gains at 0.50.

All quantities in consistent currency, kWh and kgCO₂e. Marginal intensities,
prices, effective efficiencies and feasible caps are supplied assumptions;
this is neither empirical carbon measurement, lifecycle accounting, investment
advice nor engineering safety/feasibility certification.

## Verification status

Candidate source has 12 theorem declarations and 6 definitions. Independent
scaled integer arithmetic controls: 9,375 feasible interval checks, 562,500
price threshold cases and 562,500 finite grid objective comparisons. These
are model checks, not proof verification. Exact Lean warning-fatal,
named standard-axiom audit, and independent replay are required by the
draft PR's native branch-scoped workflow. No kernel claim before that receipt.
