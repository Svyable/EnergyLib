# Signal Budget

AI-assisted with OpenAI Codex. EnergyLib base e9d1c4c5e7400694e8d0fe70ce8a71bac8f73c41. Import EnergyLib.Reliability.NoisyWarning. No new package.

Two equally probable isolated sites each need D usable kWh. Local energy costs p per kWh at either site, emergency energy costs V ≥ 2p and the shared energy H is capped at K ≤ D. This is a reduced one-hour model with an existing upstream stock and line cost c per transferable kWh. All assets and the service contract precede reports. Only routing adapts. There is no continuous-time channel, outage correlation, hardware failure guarantee or noisy general-network claim.

The two conditional allocations are arbitrary. Summed correct-report shortage R is at least 2D−2H−x−y. Adding the wrong-report shortage S gives at least 4D−2H−2x−2y. Price the first bound at p−m and the second at m/2 for m = min(p,eV). These weights fit the actual emergency prices. Attain with D−H batteries per site and follow the report if eV is cheaper. Otherwise buy D−H west and D east and always send H west. With full support and mandatory service without recourse, robust reduces feasibility to WarningCapital.Blind.

The minimized bill is affine in H on this interval. Compare zero and K, then minimize over finite contracts. No report is represented by a free fair random message. A contract rate is measured in bits per fixed warning window. The two independent flip model and repetition identities are arithmetic on supplied error rates. Sensor errors are shared by all copies. This module reuses EnergyLib directly. It does not import WaveLib or MathEconLib.

Run lake build EnergyLib.Reliability.NoisyWarning and lake env leanchecker --fresh EnergyLib.Reliability.NoisyWarning. See the noisy-warning workflow for the named audit. Run node tests/noisy.test.js and node tests/noisy-browser.cjs with Playwright Chromium. Open docs/noisy/index.html offline. The page compares floating point costs. Site capacity means usable kWh, with no separate power bottleneck.
