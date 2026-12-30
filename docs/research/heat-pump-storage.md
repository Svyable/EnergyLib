# Heat-pump demand from a retained thermal store — candidate

This is an exact one-interval service certificate. Thermal inventory \(S\),
closing reserve floor \(R\), and useful heat demand \(D\) are kWh thermal;
electric input \(e\) is kWh electric. The retained fraction \(\rho\) and
thermal discharge fraction \(\eta_d\) are supplied, with \(\eta_d>0\).
The heat pump has prescribed positive COP \(c\), thermal discharge power
cap \(P_t\), electric power cap \(P_e\), and duration \(h\) hours.

The exact feasible useful-thermal withdrawal interval is
\[
L=\max(0,D-cP_eh),\qquad
U=\min(D,P_th,\eta_d(\rho S-R)),\qquad e=(D-q)/c.
\]
If the physical assumptions give \(U\ge0\), full service is possible iff
\(D\le U+cP_eh\). The endpoint \(q=U\) attains the minimum electricity
\(e^*=(D-U)/c\). The avoided electricity is \(U/c\) relative to the specified
all-direct baseline (hypothetical when its power limit fails).

The native reserve floor also matters: if \(\rho S<R\), no nonnegative
thermal withdrawal is feasible even when demand is zero. Clamping negative
headroom to zero conceals this infeasibility.

## Matched-input storage comparison

For the same early electrical energy \(Q>0\), thermal storage charged via
an early heat pump delivers \(Q c_{early}f_t\) useful heat later, whereas
electric storage followed by a later heat pump delivers \(Q c_{late}f_e\).
The thermal route wins precisely when \(c_{early} f_t\ge c_{late} f_e\).
At matched input 10 kWh, early/later COP 4/2 and fractions 0.7/0.9 yield
28 vs 18 kWh thermal. Reversing the COPs yields 14 vs 36, reversing preference.
This comparison holds at supplied feasible input and does not establish
that both routes have sufficient capacities/power or equal cost.

## Boundary control

Stock 12 kWh thermal, retention 1/2, floor 2, discharge fraction 1/2:
available useful heat is 2 kWh. One hour at 1 kW thermal discharge limits it
to 1 kWh. At COP 2, electric power 3 kW cannot serve 10 kWh heat; power 5 kW
can, with minimum electric input 4.5 kWh and 1 kWh thermal withdrawal.

Core source reuses native `thermalCOPInput`, `storageStep`,
`storedIncrement`, `dischargeLimit`, `energyFromPower`, and
`conversionOutput`. This is not a dynamic building simulation, a measured
COP or engineering safety claim.

## Verification

10 candidate theorem declarations, 8 definitions. Independent scaled-integer
arithmetic: 410,400 nonnegative-headroom feasibility-envelope cases, 399,600
negative-floor obstruction cases, 10,624,800 interval/optimality controls,
and 7,200 matched-route comparisons passed. Lean exact-head warning-fatal
build, 18 named standard-only axiom audits, and independent fresh replay are
pending at draft opening; see the PR receipt, not the numerical check count,
for kernel-verification status.
