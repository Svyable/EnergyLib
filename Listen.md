# Listen Desk · stop after seeing the signal

AI-assisted with OpenAI Codex. Based on EnergyLib 4eef663248b3e6a65dba928fa522406408575a17. Lean 4.36.0. The optional bridge uses unchanged source from Svyable/matheconlib aeb20b405adcb2c4cd15592a401380b142e36958 (Probability.FinDist.Basic and Expect) and Svyable/WaveLib b480015954b3ed723291df680c9cb786e75d9e8c (Seed.Sampling and Channels). No package changes. The pinned FinDist.Basic uses three deprecated simplex names. Its warnings are visible and nonfatal. The client is warning-fatal.

## Operating assumptions

One of two sites loses supply. Each needs D usable kWh and already has D−H dedicated kWh with 0 ≤ H ≤ D. The shared tranche is H. While listening, dispatch equally to both sites. When stopping, commit all F remaining kWh in any proportions. Emergency energy costs V ≥ 0 per kWh. The bill excludes the fixed batteries. Unlike Timing, the battery sizes cannot vary with the eventual stopping time. Equal interim routing is a restriction, not an optimality conclusion.

At posterior West probability w, the minimum conditional cost to stop is

    S = V [(H−F)/2 + F min(w,1−w)].

The rule sends the remainder to the more likely site. The confidence identity gives VH/2 − S = VF |w−1/2|. The recourse theorem identifies this bill with the two-message EnergyLib.NoisyWarning model at symmetric error e ≤ 1/2 and a balanced early split after removing sunk capital.

## Bellman proof and scope

A Feed specifies a finite predictive law at each observable state. State may include the entire observation history. Hidden outcomes enter the next state only through WaveLib.Channels.additiveChannel. Equal received samples induce identical updates. MathEconLib.FinDist.expect_mono transports the inductive lower bound through continuation. With n additional observations after the current one, a sample is worth taking exactly when

    fee < S − E[value(n, nextState)].

Stop on ties. At the deadline dispatch optimally. The lower bound quantifies over deterministic policies selecting any real dispatch share or another sample. The attaining policy works at every state and horizon. More optional observations cannot increase the bill. Feed is abstract. Calibration, Bayesian consistency of the supplied posteriors, nonnegative fees and the depletion schedule must be checked when interpreting a client. The theorem does not infer a channel law or validate empirical forecasts.

For two contingent bills X,Y, committing to one action before seeing the observation costs an extra

    min(E[(X−Y)⁺], E[(Y−X)⁺]).

This is a one-decision identity. In a longer tree the two bills may themselves include optimal continuation. It is not a sum of independent one-step gains.

## Reproduce the example

Open docs/listen/index.html offline. The desk uses a unit-gain signal ±1, with disturbance 0 for correct, minus the signal for erasure and minus twice the signal for reversal. Samples are independent given the hidden site. A sign has the given flip rate conditional on delivery. The last sample cannot be erased. The desk updates the posterior and enumerates the entire finite observation tree. It compares all fixed sample counts, still allowing posterior-dependent routing at the chosen time. Costs use floating point and a 1e-9 dollar tie tolerance.

For H = 8 kWh, V = $100/kWh, a 1 kWh/minute flow and $40 samples, the initial prior is balanced. The first sign is perfect with probability one half and erased otherwise. A second sign is perfect. Dispatching immediately costs $400. After a clear sign the stop bill is $50. After silence it is $400. Buying the second sign costs $140 including later emergency purchases. The adaptive expected cost is $40 + ($50 + $140)/2 = $135. Fixed choices cost $400, $265 and $180. The Lean numerical example checks this arithmetic separately from the general stopping proof.

## Verification

Check out the two pinned donors at .matheconlib and .wavelib. Run lake update and lake exe cache get, then

    lake build EnergyLib.Reliability.NoisyWarning
    lake env bash Bridges/check-listen.sh
    lake env bash -c 'LEAN_PATH="$PWD/.bridge:$LEAN_PATH" leanchecker --fresh Listen'
    node tests/listen.test.js
    node tests/listen-browser.cjs

The workflow records the source hash, Mathlib revision and named axiom audit. Browser tests require Playwright Chromium. The --live option checks production Timing Desk via Lightcone. The independent test enumerates 216 contingent first-report response maps for each of 480 input settings using joint event masses and explicit shortages, plus immediate dispatch. It checks adaptive and all fixed costs. These are software tests, not proofs of the JavaScript.
