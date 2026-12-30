# Warning Desk

Open index.html locally. All calculations run offline. Use the two path buttons to see which town receives power before disconnection. Compare the ledger against a schedule that must work before the operator knows which feeder will fail.

## Timing and scope

EnergyLib.Warnings imports Regional, which already combines storage, retirement and transmission. The fleet decision is fixed across paths. The operator observes static equipment, demand, renewable power, duration and retention through the current interval across the grid. Directed ratings are known through the current interval plus a fixed number of intervals of accurate warning, truncated to the horizon. Lead zero includes the present outage. Observations are shared, with perfect recall. Longer line forecasts need not reveal future weather or demand.

The theorem uses finite regions, paths and horizon and real-valued quantities. It inherits Regional.Grid and Recharge.Valid, including common firm capacities, nonnegative power limits, positive durations and discharge efficiencies, nonnegative charge efficiencies and retention, initial stock at most capacity and retention preserving that upper bound. Storage reserves apply at boundaries. Pathwise feasibility includes the physical box constraints. The model permits spill and uses directed transport without electrical flow equations. It has no unit commitment or ramp constraints.

For each pair of indistinguishable paths impose equality of that interval's transfers. These closed constraints preserve compactness. The battery witness is important here. Pathwise existential battery schedules alone could exploit future information. Instead dispatch_agrees shows that the canonical feasible charge, stock and withdrawal agree whenever observations agree. Scaling down retirements preserves the common transfers and the canonical batteries can be recomputed. This yields every total from zero to the maximum whenever feasible.

Longer notice relaxes these equalities. Its gain vanishes exactly when the longer-notice optimum can be achieved with shorter notice. For two feasible systems and a common nonnegative capacity value per kW over one planning period, fee_iff compares the best warned plan after a fixed fee against every shorter-notice plan. This excludes location-specific values, probabilities, false alarms, operating costs and the value of preventing a service interruption.

## A binding first-hour decision

Both towns have 2 kW firm, loads 2 then 4 kW and empty lossless 4 kWh batteries. The solar hub has 8 then 4 kW. Each feeder can carry 6 kW initially. One fails in hour two and the other can carry 4 kW.

A town retiring r kW must receive at least 2 + 2r kWh before its line fails. With no warning both inequalities hold for the same first-hour allocation. Adding them against the 8 kWh budget gives a 2 kW total cap. Send 4 kW each, retire 1 kW each and send 3 kW to the surviving town in hour two. With warning send 6 kW toward the coming outage and 2 kW to the other town, then 4 kW on the surviving line. Both towns retire 2 kW. At $120/kW this increment is worth $240. A $150 warning costs $90 less than the gain.

The optimum need not be unique. The default simplex solution without warning retires 2 kW in West and zero in East, sending 6 and 2 kW respectively in both paths. Toggle to East fails to see the warned operator reverse the first-hour transfers. The symmetric Lean witness above attains the same total.

The calculator specializes to two one-hour steps with each battery capable of a full cycle of charge or discharge power in one hour. It enforces the second-hour gap against both the battery capacity and the first-hour surplus. This eliminates storage variables. The independent HiGHS comparison retains explicit storage states. The browser uses a BigInt simplex adapted from Regional Desk. The program and edited scenarios are tested separately from the Lean theorem.

## Reproduce

Run from the repository root with the pinned toolchain and dependency cache. Browser tests require Node, Python, SciPy, Playwright and Chromium. Set CHROMIUM to a Chrome executable or install the Playwright browser.

```sh
lake build EnergyLib
echo 'import EnergyLib.Reliability.Warnings' > AuditWarnings.lean
awk '/^(theorem|def) /{print "#print axioms EnergyLib.Warnings."$2}' EnergyLib/Reliability/Warnings.lean >> AuditWarnings.lean
lake env lean -DwarningAsError=true AuditWarnings.lean
lake env leanchecker -v --fresh EnergyLib.Reliability.Warnings
python scripts/check-warnings.py
python scripts/compare-warnings.py
```

OpenAI Codex assisted the Lean proofs, calculator, tests and documentation. Code is 0BSD and text is CC0-1.0. No additional Lean dependency.

[Lean verification](https://github.com/Svyable/EnergyLib/actions/runs/52400406458) at `301195661fed913e4defc3a5261588a002c19fa7` on parent baseline `fa8d0c18899ca1b23d73c969edb4a448be82e4e4`. Lean blob `5fd20afd738b4c96dda9add081b87f79174987e1`. [Browser and LP tests](https://github.com/Svyable/EnergyLib/actions/runs/52400340609) at `29eeabb24a9754e82483fb886a9d01f36604bb6a` on HTML blob `4ab3705159f98c2397ea48ce5045030fbfaaf009`.
