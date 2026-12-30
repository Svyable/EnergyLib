# Optimal odd repetition

EnergyLib base 7b8eee49e26c0da1c26fb6c9fec01ab5268f3ba3. AI-assisted with OpenAI Codex. Optional bridge to Svyable/matheconlib be6aed147eeeaeef264c4805275f0115e3586110, using its Farkas and finite LP modules. This is a separate application of the three-copy idea in Correlated.lean at 4c3b470881803419265b76dc5638a9c8e4423cfa. It starts from count moments and does not require WaveLib traces.

## What is certified

Take n = 2k+1. For each length use the same mean marginal error b and mean joint failure q over distinct pairs. Length one has no pair constraint. Count laws are nonnegative mass vectors on 0 through n with moments 1, nb, n(n−1)q against 1, j, j(j−1). Such a law can be implemented by drawing j and choosing j positions uniformly. The adversary may choose a different law for each length. There is no assumption that a single infinite process generates all candidate lengths.

The theorem sharp attains the largest probability of j > k and a matching quadratic majorant. certificate checks an arbitrary primal/dual witness. The proof uses finite LP strong duality. A positive tariff forces the feasible optimizer into a finite range by comparison with one copy. optimum quantifies over all feasible odd counts. A zero tariff has no such general stopping rule.

With symmetric messages, independent sensor error s in [0,1/2], H in [0,D], nonnegative p, emergency price V ≥ 2p and b ≤ 1/4, the mean bound keeps every worst majority probability ≤ 1/2. Feed this into NoisyWarning.minimum. The cost increases weakly with link error. Either hedge or follow the report at the upper endpoint. The corresponding policy costs no more for smaller errors. NoisyWarning uses a one-period expected-cost model with emergency supply. No tail-risk guarantee is claimed.

## Calculator

The desk uses exact integer fractions on its input grid. It stops once even zero link error costs more than the incumbent. For mean μ and factorial moment F, with a=floor(μ), feasibility requires F≥2aμ−a(a+1) by consecutive-integer interpolation. Also F≤(n−1)μ. These are sufficient by mixing the adjacent-point law and the endpoints at fixed mean.

For threshold r=k+1 the calculator tests the polynomial through 0,r,n if F≥(r−1)μ. Otherwise it uses i=floor(((r−1)μ−F)/(r−μ)) and the polynomial (j−i)(j−i−1)/((r−i)(r−i−1)). In the first case the polynomial is 1−(j−r)(j−n)/(rn). These majorize the threshold on integers. The desk solves for masses on the contact points by quadratic interpolation, checks moments, signs and equality, and exports the fractions. The search implementation is not itself verified Lean code.

At b=20%, q=4%, s=0, D=H=8, p=100, V=500, τ=10, the winning 19-copy quadratic is (j−3)(j−4)/42. Contact probabilities on 3,4,10 are 107/175, 8/25 and 12/175. Cost is 3250/7 dollars. No count from 47 onward can improve. With a positive tariff, free choice among ties goes to the first count in the desk.

Run lake build EnergyLib.Reliability.NoisyWarning then lake env bash Bridges/check-oddvote.sh with the donor checkout at .matheconlib. Run lake env bash -c 'LEAN_PATH="$PWD/.bridge:$LEAN_PATH" leanchecker --fresh OddVote'. See the workflow for exact audits. Run node tests/oddvote.test.js, python tests/oddvote_lp.py with SciPy, and node tests/oddvote-browser.cjs with Playwright Chromium.
