<!-- SPDX-License-Identifier: CC0-1.0 -->
# EnergyLib

EnergyLib is a public research repository for reusable, auditable mathematical foundations of
energy systems and energy economics. The goal is to connect ideal models, exact certificates,
and existing verification libraries, while clearly separating proved mathematics from empirical
engineering claims.

## First contribution: ideal finite-period storage sizing

For prescribed signed energy increments `net(k)`, let `P(k)` be their cumulative sum before
boundary `k`. Every feasible trajectory has state `initial + P(k)`. A free initial state makes
the minimum total storage capacity exactly

\[
\boxed{C_{\min}=r+\max_k P(k)-\min_k P(k)}
\]

where `r` is the reserve. The unique initial state at that minimum is `r−min P`.
The final state equals the initial state precisely when the cumulative net change is zero.
For example, increments (2, −5, 3) require capacity 5 and initial energy 3 when reserve is zero.

This is an ideal fixed-schedule certificate. No efficiency losses, power caps, dispatch
optimization, grid transactions, curtailment, safety or empirical forecasts are modeled.
[Englib's storage certificate](https://github.com/englib-community/Englib/blob/main/docs/kinds/storage.md)
is complementary: it checks actual per-step limits and efficiency. We do not duplicate that checker.

## Start

```sh
lake update
lake exe cache get
lake build EnergyLib
lake env lean -DwarningAsError=true EnergyLib/Storage/PrefixCapacity.lean
lake env leanchecker --fresh EnergyLib.Storage.PrefixCapacity
```

The formal source uses Mathlib. CI reports warning-fatal build, named axiom dependencies,
and fresh kernel replay independently. A planned or queued check is not a verified result.
No application or downstream library interoperability is claimed until the actual imports and
client theorem pass verification.

## Explore

The static `docs/index.html` demonstrates the exact integer prefix calculation. Its
visualization is illustrative and not a dispatch or device safety tool.

## Contributing

Read [START.md](START.md) and [ROADMAP.md](ROADMAP.md). Prefer one reusable theorem with a
real consumer, an attaining example or dropped-premise test, and independently reviewable scope.
Original code is licensed under 0BSD. Original documentation and data are dedicated under CC0-1.0. See [LIBLICENSE.md](LIBLICENSE.md) for the nonbinding covenant, applicable grants, and third-party rights.
