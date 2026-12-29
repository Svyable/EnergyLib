<!-- SPDX-License-Identifier: CC0-1.0 -->
# Contributor start

For precise setup, task coordination, good-first proposals and contribution paths without Lean,
read [CONTRIBUTING.md](CONTRIBUTING.md). The live task directory is [here](https://svyable.github.io/EnergyLib/tasks/).

1. Browse the [open community tasks](docs/tasks.json), check the roadmap and open issues for overlap, and ask about scope before large changes.
2. Use the native Mathlib definitions and existing energy/economics/engineering APIs where
   appropriate. Do not copy another project's source without verified permission.
3. State the theorem, physical regime, limitations, units, and non-vacuity example.
4. Run warning-fatal Lean, inspect named axiom dependencies, and independently replay the
   proof with `leanchecker --fresh`. The repository's manual Lean workflow can run these checks. Keep source and CI receipts pinned to the exact commit and source-file Git blob; the generated Pages inventory distinguishes stale receipts and uncovered discoveries.
5. Self-referee correctness, model fidelity, reuse, scope, and attribution. Independent
   review remains separate from a successful build.
6. Open a focused PR only for a verified and useful contribution. Avoid claiming physical,
   empirical, policy or safety conclusions that are not in the theorem.

Contributions must respect the applicable 0BSD code and CC0-1.0 documentation/data grants, with third-party rights preserved. See LIBLICENSE.md.
