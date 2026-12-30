<!-- SPDX-License-Identifier: CC0-1.0 -->
# Native theorem inventory and kernel replay

This snapshot covers the public theorem and lemma names discovered under `EnergyLib/`. The counted source includes storage, reliability and dispatch. Optional projects under `Bridges/` have separate dependencies and are outside this count.

| Evidence | Scope |
|---|---|
| [Checked tree](https://github.com/Svyable/EnergyLib/tree/a76a1e8260869b8e25f2d510fa1b4ef5e2078996) | 36 local module files and the public umbrella |
| [Named audit input](https://github.com/Svyable/EnergyLib/blob/a76a1e8260869b8e25f2d510fa1b4ef5e2078996/CatalogAudit.lean) | 250 distinct native theorems and 100 foundation definitions |
| [Verification job](https://github.com/Svyable/EnergyLib/actions/runs/52694425294/job/163078689869) | Warning-fatal native build, standard-axiom checks and fresh replay of EnergyLib |
| [Public index](https://svyable.github.io/EnergyLib/catalog.json) | The generated index reports discovered and verified counts separately |

The five reserve audit files check another 97 names, including all 52 new theorems already counted in the inventory. Their 45 additional names include definitions, constructors and projections. The combined checks cover 395 distinct declarations. A definition check establishes no proposed task theorem by itself.

The native project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The permitted axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. The workflow rejects placeholders and checks the audit text before starting a separate kernel replay.

## Reproduce the snapshot

Run in a clean checkout of the verification commit linked above. Its temporary workflow and audit list are retained on that branch.

```sh
set -eu
lake update
lake exe cache get
lake build EnergyLib
lake env lean -DwarningAsError=true CatalogAudit.lean
for name in RampTree FleetSecurity ReserveQuantile OutageSaddle SecureDispatch
do
  lake env lean -DwarningAsError=true "tests/${name}Audit.lean"
done
lake env leanchecker --fresh EnergyLib
```

For a current checkout run `node --test tests/*.test.js scripts/impact-receipts.test.mjs` and `node scripts/generate-catalog.js /tmp/energy-catalog.json "$(git rev-parse HEAD)"`. The repository's manual Lean workflow regenerates the list of native theorem names before checking them. A successful ordinary build alone does not authorize a replay receipt.

## When proof status changes

Each new record in [proof-receipts.json](../../proof-receipts.json) lists the theorem names from one checked file. It pins that file and its transitive local imports, the toolchain and the lakefile. The generator follows the repository's one-module-per-line import headers. Each group has its own dependency set. An edit to one unrelated branch of the import tree leaves independent records active.

A more recent dependency-bound record takes precedence over an earlier source-only record for the same file blob. Changing a dependency therefore cannot reveal an older verification badge for that blob. Missing, changed or extra dependency entries disable the affected receipt. The current importer is intended for the native module headers used here. Extend its parser and tests before adopting other header syntax.

All historical evidence remains in the ledger. The exact head of the verification run differs from the publication commit because the latter adds the receipts after successful replay. Every native source, the umbrella, both pins and the five detailed audit files match the checked snapshot. Browser behavior, provenance, model assumptions and human review remain separate from kernel acceptance.

OpenAI Codex assisted with implementation and verification.
