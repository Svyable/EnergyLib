-- SPDX-License-Identifier: 0BSD
import EnergyLib.Storage.PriceRegret

open EnergyLib.Storage

#print axioms EnergyLib.Storage.RegretAt
#print axioms EnergyLib.Storage.regret_endpoints_iff
#print axioms EnergyLib.Storage.TwilightDesign
#print axioms EnergyLib.Storage.twilight_regret_iff
#print axioms EnergyLib.Storage.twilight_minimax_iff

example : TwilightDesign (11 / 12) (13 / 6) ∧
    ∀ p, 1 ≤ p → p ≤ 4 → RegretAt TwilightDesign (11 / 12) (13 / 6) (1 / 12) p := by
  constructor
  · exact ⟨by norm_num, (twilight_iff (11 / 12) (13 / 6) (by norm_num)).mpr (by norm_num)⟩
  · have h := (twilight_regret_iff (a := 1) (b := 2) (by norm_num) (by norm_num)
      (by norm_num) (11 / 12) (13 / 6) (1 / 12)).mpr (by norm_num)
    norm_num at h
    exact h

example : ¬ ∃ x B, TwilightDesign x B ∧
    ∀ p, 1 ≤ p → p ≤ 4 → RegretAt TwilightDesign x B (1 / 13) p := by
  have h := twilight_minimax_iff (a := 1) (b := 2) (by norm_num) (by norm_num)
    (by norm_num) (1 / 13)
  norm_num at h
  exact h
