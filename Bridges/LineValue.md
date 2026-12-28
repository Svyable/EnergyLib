<!-- SPDX-License-Identifier: CC0-1.0 -->
# When does a transmission upgrade stop saving storage?

Open docs/line/index.html in a browser. The client imports [GridReserve](GridReserve.lean) and its pinned MathEconLib dependencies through check-grid.sh. This optional bridge adds no package to the default library build. Prepared with OpenAI Codex assistance.

## Contract

The same directed arc from a to b receives t ≥ 0 additional kW in every listed outage. Existing resources are fixed. Net demand includes all surviving supply. The only other investment is a divisible block of s ≥ 0 kW fully deliverable at b. Use comparable costs over one planning horizon. A storage kW here represents firm emergency power, with sufficient energy assumed. It says nothing about the duration, state of charge, recharge rate or a battery's nameplate capacity.

Let the gap of a group be its net demand less the capacity of lines entering it. Apply GridReserve.covers_iff, then partition the outage cuts.

* Groups outside b must already clear. If any fails, neither investment works.
* Groups containing a and b see no increase in import capacity. Let A be their largest positive gap or zero.
* Groups containing b without a see a gain of t. Let B be their largest positive gap or zero.

The statements gap_upgrade and investment_iff prove the reduction. When outside cuts clear, storage_least gives the attained minimum S(t) = max(A, B − t). The exact savings in local capacity are min(t, T), where T = max(0, B − A).

## Price and expiry

For price p > 0 per kW of storage, the full linear quote p·t is exact exactly on [0,T]. If T = 0 the line has no positive marginal value. The one-sided slopes differ at a positive T. This is a concrete cut-based calculation of a quote lifetime. It does not claim that every LP has a single kink. For the general affine LP question see [MathEconLib #1817](https://github.com/matheconlib/matheconlib/pull/1817), a conceptual reference only.

With nonnegative prices p and q, nonnegative setup F charged only for positive construction, and cap K ≥ 0, a strictly cheaper line-plus-storage plan exists exactly when

    q < p  and  F < (p − q) min(K,T).

Theorem best_size bounds the gain of every allowed size when q ≤ p. The proof of build_iff constructs the profitable size min(K,T) and excludes any profitable project when q ≥ p. With a tie the calculator picks zero expansion. The decision concerns this line and this receiving site only. Reoptimizing resources elsewhere, multiple simultaneous upgrades, uncertain upgrade survival or charging over time changes the model.

## Numerical controls

The initial network has gaps 8 and 3 kW. Storage costs $100/kW. The line costs $40/kW plus $200 setup. The best upgrade is 5 kW, leaving 3 kW storage and a $700 total bill. The 8 kW offer would cost $820, more than the $800 storage-only plan. The break-even setup charge is $300.

* Run `node tests/line.test.js` for 3,000 three-site direct enumerations. Signed flows are checked at each size, including 960 cases that cannot be repaired.
* Run `python tests/line_lp.py` with SciPy and Node installed for 420 independent HiGHS solves on 140 networks, using explicit line flows and no cut inequalities.
* With Playwright 1.56.1 and Chromium installed run `node tests/line-browser.cjs` for boundary cases, a second outage, invalid endpoints, mobile layout and JSON export. The optional --live check follows Lightcone to the deployed Grid Desk.
* Browser controls support 2–8 sites, 1–12 outages and whole kW and dollars up to 9999 per input. The proof uses real numbers and arbitrary finite networks with a nonempty outage list. Browser results are not themselves kernel checked.

## Replay

Follow [the bridge setup](README.md) at this revision. The same script compiles the two bridge modules, checks named declarations against the standard axioms and runs `leanchecker --fresh LineValue`. Logs print the head, module blobs and donor hashes. [Verification runs](https://github.com/Svyable/EnergyLib/actions/workflows/directed-grid.yml?query=branch%3Aresearch%2Fline-value).

[Original replay](https://github.com/Svyable/EnergyLib/actions/runs/52394319808/job/162066533877) on d3afecb52d8516a57ecc38bb72611598c905933b checked all 29 declarations across both modules. LineValue.lean blob f6fa128864ee0274b03d90a517b41ebe3e20aeaf, GridReserve.lean blob bb57aff63c222c2c53150c404204b3c3e3c4517f. The 18 new declarations use only propext, Classical.choice and Quot.sound. Lean v4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and MathEconLib be6aed147eeeaeef264c4805275f0115e3586110. Prepared with OpenAI Codex assistance. The replay checks mathematical correctness, not empirical validity or independent human review.
