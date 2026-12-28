-- SPDX-License-Identifier: 0BSD
module

import EnergyLib.Foundations.Units
import EnergyLib.Foundations.DemandSupply
import EnergyLib.Foundations.StorageOperations
import EnergyLib.Foundations.Efficiency
import EnergyLib.Foundations.Renewables
import EnergyLib.Foundations.Dispatch
import EnergyLib.Foundations.Reliability
import EnergyLib.Foundations.Transmission
import EnergyLib.Foundations.Emissions
import EnergyLib.Foundations.Planning

import Mathlib.Tactic

/-! Small exact regression witnesses, not completed community task proofs. -/
namespace EnergyLib.Foundations

example : Units.energyFromPower 3 2 = 6 := by norm_num [Units.energyFromPower]
example : DemandSupply.powerShortfall 7 4 = 3 := by norm_num [DemandSupply.powerShortfall, DemandSupply.netDemand]
example : StorageOperations.storedIncrement 10 4 (1/2) 1 = 1 := by norm_num [StorageOperations.storedIncrement]
example : Efficiency.conversionLoss 10 (4/5) = 2 := by norm_num [Efficiency.conversionLoss, Efficiency.conversionOutput]
example : Renewables.solarEnergy 2 10 (1/2) 3 = 30 := by norm_num [Renewables.solarEnergy]
example : Dispatch.balance 10 2 1 11 1 1 := by norm_num [Dispatch.balance]
example : Reliability.reserveRequirement 12 10 3 = 5 := by norm_num [Reliability.reserveRequirement]
example : Transmission.dcLineFlow 2 4 1 = 6 := by norm_num [Transmission.dcLineFlow]
example : Emissions.replacementSavings 100 (1/2) (1/5) = 30 := by norm_num [Emissions.replacementSavings]
example : Planning.storageArbitrageMargin 10 2 5 (4/5) = 20 := by norm_num [Planning.storageArbitrageMargin]

end EnergyLib.Foundations
