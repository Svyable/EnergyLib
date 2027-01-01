-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Islands

/-!
# Reading residual multiplicities from three optimal cut values

In the lossless directed transport model, probe the maximum gap at b-h, b and b+h.
Nodes strictly inside the window contribute a triangular weight. With an isolated
level this counts ties exactly, including when other nodes sit at the endpoints.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid

/-- Second difference of the shortfall of a single node. -/
theorem shortfall_triangle (x b h : ℝ) (hh : 0 ≤ h) :
    max 0 (x - (b - h)) - 2 * max 0 (x - b) + max 0 (x - (b + h)) =
      max 0 (h - |x - b|) := by
  rcases le_total x b with hx | hx
  · rw [abs_of_nonpos (by linarith : x - b ≤ 0),
      max_eq_left (by linarith : x - b ≤ 0),
      max_eq_left (by linarith : x - (b + h) ≤ 0),
      show h - -(x - b) = x - (b - h) by ring]
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - b),
      max_eq_right (by linarith : 0 ≤ x - (b - h)),
      max_eq_right (by linarith : 0 ≤ x - b)]
    rcases le_total x (b + h) with hy | hy
    · rw [max_eq_left (by linarith : x - (b + h) ≤ 0),
        max_eq_right (by linarith : 0 ≤ h - (x - b))]
      ring
    · rw [max_eq_right (by linarith : 0 ≤ x - (b + h)),
        max_eq_left (by linarith : h - (x - b) ≤ 0)]
      ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {d : ι → ℝ} {C f : ι → ι → ℝ}

/-- Maximum regional gap, evaluated at the canonical maximizing island. -/
def islandValue (d : ι → ℝ) (C f : ι → ι → ℝ) (b : ℝ) : ℝ :=
  gap d C b (island d f b)

/-- No node labels are needed in the three observed values. -/
theorem island_triangle (hf : Balanced d C f) (b h : ℝ) (hh : 0 ≤ h) :
    islandValue d C f (b - h) - 2 * islandValue d C f b + islandValue d C f (b + h) =
      ∑ i, max 0 (h - |residual d f i - b|) := by
  simp only [islandValue, island_eq hf, excess, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => shortfall_triangle _ _ _ hh

/-- At an isolated level, the second difference divided by the probe spacing
counts exactly the nodes at that level. The separation can be non-strict. -/
theorem island_multiplicity (hf : Balanced d C f) (b h : ℝ) (hh : 0 < h)
    (sep : ∀ i, residual d f i = b ∨ h ≤ |residual d f i - b|) :
    (islandValue d C f (b - h) - 2 * islandValue d C f b + islandValue d C f (b + h)) / h =
      ((Finset.univ.filter fun i => residual d f i = b).card : ℝ) := by
  rw [island_triangle hf b h hh.le, div_eq_iff hh.ne']
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => residual d f i = b), h := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : residual d f i = b
      · simp [hi, max_eq_right hh.le]
      · rw [if_neg hi, max_eq_left (sub_nonpos.mpr ((sep i).resolve_left hi))]
    _ = _ := by simp

end EnergyLib.Grid
