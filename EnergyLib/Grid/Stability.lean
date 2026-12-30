-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Islands

/-!
# Forecast stability of balanced dispatch

The flows can be nonunique. At fixed ratings the signed residuals are
unique and monotone in net need. A uniform error bound on every forecast
is inherited at every vertex, including on a time-expanded network.
-/

@[expose] public section
namespace EnergyLib.Grid

open Finset

variable {ι : Type*} [Fintype ι] {d e : ι → ℝ} {C f g : ι → ι → ℝ}

/-- A larger load cannot reduce any balanced residual. Compare the cut
of all vertices that would improve, allowing both flows to change. -/
theorem residual_mono (hf : Balanced d C f) (hg : Balanced e C g) (h : d ≤ e) :
    residual d f ≤ residual e g := by
  classical
  intro a
  by_contra! ha
  let S := univ.filter fun i => residual e g i < residual d f i
  have hlt : (∑ i ∈ S, (residual e g i - 0)) < ∑ i ∈ S, (residual d f i - 0) := by
    simp only [sub_zero]
    refine sum_lt_sum (fun i hi => ?_) ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, ha⟩
    exact (show residual e g i < residual d f i from (mem_filter.mp hi).2).le
  apply hlt.not_ge
  rw [cut_identity d C f, cut_identity e C g]
  apply add_le_add
  · unfold gap
    exact sub_le_sub (sum_le_sum fun i _ => sub_le_sub (h i) le_rfl) le_rfl
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have hi' : residual e g i < residual d f i := (mem_filter.mp hi).2
  have hj' : residual d f j ≤ residual e g j := le_of_not_gt fun he =>
    (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ j, he⟩)
  by_cases hji : residual d f j < residual d f i
  · obtain ⟨hin, hout⟩ := hf.2 j i hji
    rw [hin, hout]
    exact add_le_add (sub_le_sub (hg.1.1 i j) (hg.1.2 j i)) le_rfl
  · obtain ⟨hout, hin⟩ := hg.2 i j (hi'.trans_le ((le_of_not_gt hji).trans hj'))
    rw [hin, hout]
    exact add_le_add (sub_le_sub (hf.1.2 i j) (hf.1.1 j i)) le_rfl

theorem residual_unique (hf : Balanced d C f) (hg : Balanced d C g) :
    residual d f = residual d g :=
  le_antisymm (residual_mono hf hg le_rfl) (residual_mono hg hf le_rfl)

theorem residual_shift (d : ι → ℝ) (f : ι → ι → ℝ) (δ : ℝ) (i : ι) :
    residual (fun j => d j + δ) f i = residual d f i + δ := by
  unfold residual
  exact add_right_comm _ _ _

/-- Common-mode forecast errors attain the sensitivity bound exactly. -/
theorem balanced_shift (hf : Balanced d C f) (δ : ℝ) :
    Balanced (fun i => d i + δ) C f := by
  refine ⟨hf.1, fun i j h => hf.2 i j ?_⟩
  rw [residual_shift, residual_shift] at h
  linarith only [h]

theorem forecast_bound (hf : Balanced d C f) (hg : Balanced e C g)
    {ε : ℝ} (h : ∀ i, |d i - e i| ≤ ε) (i : ι) :
    |residual d f i - residual e g i| ≤ ε := by
  have h₁ : d ≤ fun j => e j + ε := by
    intro j
    linarith only [(abs_le.mp (h j)).2]
  have h₂ : e ≤ fun j => d j + ε := by
    intro j
    linarith only [(abs_le.mp (h j)).1]
  have hu := residual_mono hf (balanced_shift hg ε) h₁ i
  have hl := residual_mono hg (balanced_shift hf ε) h₂ i
  rw [residual_shift] at hu hl
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

end EnergyLib.Grid
