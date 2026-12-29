<!-- SPDX-License-Identifier: CC0-1.0 -->
# Contributing to EnergyLib

EnergyLib welcomes scientists, engineers, economists, students, programmers and
mathematicians. You do not need Lean installed to help. The project develops
reusable finite mathematical certificates, not device certification or empirical
engineering advice.

## Choose a task

1. Browse the [community task directory](https://svyable.github.io/EnergyLib/tasks/)
   and [machine-readable proposals](docs/tasks.json). The seed contains 100
   explicit proposals, 85 starter and 15 intermediate. A definition receipt is
   not a theorem receipt. A task labelled open is a proposal, not a live claim
   that no related proof exists.
2. Check [open issues](https://github.com/Svyable/EnergyLib/issues),
   [all open PRs including drafts](https://github.com/Svyable/EnergyLib/pulls?q=is%3Apr+is%3Aopen),
   [research branches](https://github.com/Svyable/EnergyLib/branches),
   the native source and [proof inventory](https://svyable.github.io/EnergyLib/catalog.json).
   Look for the task ID, declaration, and model, not only the title.
3. For a substantial change, leave a short *proposed* scope in an existing
   issue or use the task proposal template: task ID, Lean file, precise theorem,
   useful client, and whether you are starting or looking for a partner. A claim
   is advisory coordination, not a permanent assignment or approval.
   If another person is active, offer help or select a different task. Do not
   start the same model merely because its branch is not merged.
4. For a tiny clear fix or proof, a focused draft PR with the task ID may be
   sufficient. Mark it as verification pending until checks pass. Never inflate
   PR count with aliases or duplicate proof copies.

### Good first picks

These are examples of existing starter proposals, not new assignments. At the
last source review, they were not the focus of open EnergyLib PRs; recheck before
claiming. All have no declared prerequisite task.

| Task | Small real contribution | Useful regression |
|---|---|---|
| [E041](https://svyable.github.io/EnergyLib/tasks/#E041) | Area additivity for ideal solar output, using `Renewables.solarEnergy` | Two adjacent panels, fixed irradiance and conversion fraction |
| [E054](https://svyable.github.io/EnergyLib/tasks/#E054) | Reverse power transitions swap up/down ramp limits, using `Dispatch.rampFeasible` | Asymmetric ramp bounds distinguish forward/reverse |
| [E056](https://svyable.github.io/EnergyLib/tasks/#E056) | Nonnegative startup fees and exact zero cost for unchanged commitment, using `Dispatch.startupCost` | One off-to-on and one unchanged unit |
| [E093](https://svyable.github.io/EnergyLib/tasks/#E093) | Positive-energy levelized-cost inequality, using `Planning.levelizedCost` | Zero-denominator control: physical interpretation needs positive discounted energy |

The existing numerical solar example does not itself prove the general
additivity theorem. Start with a native theorem and add only meaningful
boundary tests; no need to open four issues at once.

### Current or recently completed work to avoid duplicating

- [#2](https://github.com/Svyable/EnergyLib/pull/2): module exposure of PrefixCapacity.
- [#14](https://github.com/Svyable/EnergyLib/pull/14): nonanticipative firm retirement, warning value and native network/storage clients.
- [#17](https://github.com/Svyable/EnergyLib/pull/17): retained thermal reserve and heat-pump service (landed).

These links describe the scope, not permanent ownership; use live PR status.
The carbon-aware storage theorem is [#16](https://github.com/Svyable/EnergyLib/pull/16)
and has already landed. Existing reserve, dispatch and battery instruments
must not be duplicated by a new model unless the hypotheses or client differ
in a mathematically meaningful way.

## Contribute without installing Lean

- Open an existing calculator from [EnergyLib](https://svyable.github.io/EnergyLib/)
  or [Lightcone Field Desk](https://svyable.github.io/lightcone/libs/field/).
- Pick a units ambiguity, unclear assumption, missing boundary case, keyboard or
  mobile accessibility issue, or real professional use case.
- Supply a tiny reproducible input and exact expected output, preferably with
  rational quantities and units. Say whether it is a hypothetical scenario,
  a published dataset with permitted provenance, or an observed UI bug.
- Do not paste proprietary project files or sensitive personal information.
  Do not turn a model example into a safety or policy recommendation.
- A documentation-only PR or reproducible issue is valuable even without a
  Lean theorem. Browser/demo tests are separate from kernel verification.

## Native proof workflow

Install the pinned Lean toolchain through Elan. Use the checked-in
`lean-toolchain` and `lake-manifest.json`; do not upgrade them just to prove
one lemma. At this revision the toolchain is Lean 4.36.0 and Mathlib is pinned
to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

From the repository root:

```sh
lake update
lake exe cache get
# Example existing module; replace with the exact module touched.
lake build EnergyLib.Storage.PrefixCapacity
lake env lean -DwarningAsError=true EnergyLib/Storage/PrefixCapacity.lean
lake env leanchecker --fresh EnergyLib.Storage.PrefixCapacity
# Public umbrella and regression check before review.
lake build EnergyLib
node --test tests/*.test.js scripts/impact-receipts.test.mjs
```

`lake update` should resolve the same pinned manifest; inspect `git diff`
afterwards and do not include unrelated dependency changes. A full fresh replay
can take time; start with the focused source check, then use the native manual
workflow or a targeted replay if appropriate. Do not run many unrelated full
cache builds simultaneously.

For every new declaration, use a small audit file importing the exact module
and `#print axioms Fully.Qualified.Declaration`. Permitted standard axiom
dependencies are `propext`, `Classical.choice`, `Quot.sound`. No
`sorry`, `admit`, `native_decide`, custom axioms, disabled kernel checking,
or warning suppressions that hide a genuine problem. A normal build is not a
substitute for the independent kernel replay. See the existing
[CarbonShift audit](tests/CarbonShiftAudit.lean) as an example of named checks.

Write a module under `EnergyLib/` using the existing native carriers and
unit conventions. Include the public import if the theorem is meant to be a
shared foundation. Cross-library adapters should live in the existing optional
bridge layout rather than silently adding new core dependencies. Check the
actual donor's license, exact revision, compatible API and mathematical
hypotheses; credit the source without copying incompatible code.

## Evidence and review

A PR should state the result, units, hypotheses, what is not modeled, a concrete
attaining instance or falsifier, and the intended consumer. Include the exact
head, source file/blob, successful CI link, named axiom audit and replay command
with its actual result; use "pending" for anything unrun. A passing source
receipt does not certify empirical data, UI behavior or a human review.

The [proof receipts](proof-receipts.json) and
[definition receipts](docs/definition-receipts.json) feed the generated
catalog. Receipts are content-bound; do not alter historical receipt pins to
make stale evidence appear current. Maintainers can add verified overlays after
checking the exact source and CI. Proposed tasks stay distinct from compiled
definitions and kernel-replayed theorems.

Self-referee correctness, physical/model fidelity, reuse, scope, provenance
and user-facing caveats. Disclose material AI assistance; do not describe a
self-referee as independent human review. A draft is welcome for coordination
but not counted as verified until its actual proof gates pass.

Original code uses [0BSD](LICENSE); original documentation/data are dedicated
under CC0-1.0. The [LibLicense covenant](LIBLICENSE.md) encourages scholarly
credit without adding restrictions; preserve relevant third-party notices.
