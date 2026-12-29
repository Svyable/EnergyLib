# One budget, common firm service

Portfolio.lean imports LineValue and reuses the Grid and FiniteLP interfaces at Svyable/matheconlib be6aed147eeeaeef264c4805275f0115e3586110. No new package. EnergyLib base ab04b92ff84afebbd7e6e6ff7ad800ace733db51. AI-assisted by OpenAI Codex.

Given any feasible seed, maximize t in [0,1] with nonnegative project vector x and c·x ≤ B. Each outage must serve base net need plus t times a new demand profile. Use nonnegative profiles and costs for the planning interpretation. Projects can contribute storage and directed upgrades with different outage availability. Flows can change after the outage. The service guarantee is proportional, not a sum of served kW.

Grid.secure_iff turns each outage cut into weight*t − relief·x ≤ −deficit. Portfolio.encode proves both directions. FiniteLP.strong supplies an attaining plan and a price vector. budget_bound applies that price at every other budget. diminishing orders all matching budget prices at strictly ordered budgets, even when prices are nonunique.

Open docs/portfolio/index.html offline. Two lines compete for 8 kW of hub surplus. At $480, west and east line ratings 8/3 and 16/3 plus 8/3 west storage achieve 8/9 of both 6 kW requests. Pricing the two receiving cuts at 20 and 30, the whole-grid cut at 80 and using nonnegativity of east storage gives 1260t ≤ B + 640. Thus full service requires at least $620, attained with rated lines 2 and 6 plus 4 west storage. The two example lemmas check the reduced inequalities. The general theorem handles arbitrary finite networks.

Run node tests/portfolio.test.js and node tests/portfolio-browser.cjs with Playwright Chromium. The former independently allocates surplus in descending order of avoided cost and bisects over service. The page checks primal and dual residuals numerically. No formal claim about JavaScript, storage duration, AC physics or indivisible projects.

For verification run lake build EnergyLib.Foundations.Transmission then lake env bash Bridges/check-grid.sh /path/to/matheconlib with the pinned checkout. The directed-grid workflow records HEAD, source blobs, declaration audits and fresh replay.
