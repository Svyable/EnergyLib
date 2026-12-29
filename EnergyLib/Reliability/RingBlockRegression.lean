-- SPDX-License-Identifier: 0BSD
module
public import EnergyLib.Reliability.RingBlockRotation
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace EnergyLib.RingBlockBounds.Regression

theorem endpoints :
    (∃ L : CountLaw 3 (Fin 3), L.Moments (1/5) (1/10) ∧ L.failure = 1/10) ∧
    (∃ L : CountLaw 3 (Fin 3), L.Moments (1/5) (1/10) ∧ L.failure = 3/5) := by
  constructor
  · obtain ⟨L,hm,hf⟩ := lower_attained 3 (by decide) (s:=1/5) (d:=1/10)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at hf
    exact ⟨L,hm,hf⟩
  · obtain ⟨L,hm,hf⟩ := upper_attained 3 (by decide) (s:=1/5) (d:=1/10)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at hf
    exact ⟨L,hm,hf⟩

theorem joint_endpoints :
    (∃ J : JointLaw 3 (Fin 3 × ZMod 3),
      (∀ i, J.marginal i .S = 1/5) ∧ (∀ i, J.marginal i .D = 1/10) ∧
        J.counts.failure = 1/10) ∧
    (∃ J : JointLaw 3 (Fin 3 × ZMod 3),
      (∀ i, J.marginal i .S = 1/5) ∧ (∀ i, J.marginal i .D = 1/10) ∧
        J.counts.failure = 3/5) := by
  constructor
  · obtain ⟨J,hs,hd,hf⟩ := joint_lower_attained (n:=3) (by decide) (s:=1/5) (d:=1/10)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at hf
    exact ⟨J,hs,hd,hf⟩
  · obtain ⟨J,hs,hd,hf⟩ := joint_upper_attained (n:=3) (by decide) (s:=1/5) (d:=1/10)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at hf
    exact ⟨J,hs,hd,hf⟩

/-- Independence is a particular model, not a consequence of the marginals.
The independent success probability is c^3+3sc^2 for three blocks. -/
theorem independent_inside :
    (1/10:ℝ) < 1 - (7/10:ℝ)^3 - 3*(1/5:ℝ)*(7/10:ℝ)^2 ∧
      1 - (7/10:ℝ)^3 - 3*(1/5:ℝ)*(7/10:ℝ)^2 < 3/5 ∧
      1 - (7/10:ℝ)^3 - 3*(1/5:ℝ)*(7/10:ℝ)^2 = 363/1000 := by norm_num

end EnergyLib.RingBlockBounds.Regression
