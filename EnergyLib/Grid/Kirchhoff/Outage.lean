-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Kirchhoff.Flow

/-!
# One line trips: exact rerouting and exact stress

Send one unit across a line from its own start bus to its own end bus. The
line itself carries `share`, and the rest takes other routes. That one number
decides whether the line is a bridge, gives every post-outage flow with fixed
injections, and gives the exact rise in reactance-weighted energy.

Ingredients: the line outage distribution factor of power engineering, a
rank-one update, and the orthogonality in `Flow`.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.Kirchhoff

open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (N : Network V E)

/-- One unit sent along line `e` alone. -/
def unit (e : E) : E → ℝ := Pi.single e 1

/-- The fraction of an end-to-end transfer that line `e` itself carries. -/
def share (e : E) : ℝ := settle N (unit e) e

/-- Rerouting loop created by moving one unit from `e` to the physical routes. -/
def detour (e : E) : E → ℝ := settle N (unit e) - unit e

omit [Fintype V] [DecidableEq V] in
theorem pairing_unit (f : E → ℝ) (e : E) : pairing N f (unit e) = N.x e * f e := by
  simp [pairing, unit, Pi.single_apply]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem pairing_sub_right (f g h : E → ℝ) :
    pairing N f (g - h) = pairing N f g - pairing N f h := by
  simp only [pairing, ← sum_sub_distrib, Pi.sub_apply]
  exact sum_congr rfl fun e _ => by ring

theorem detour_injection (e : E) : injection N (detour N e) = 0 := by
  rw [detour, injection_sub, settle_injection, sub_self]

omit [Fintype V] [DecidableEq V] in
theorem detour_self (e : E) : detour N e e = share N e - 1 := by
  simp [detour, share, unit]

theorem energy_settle_unit (e : E) :
    energy N (settle N (unit e)) = N.x e * share N e := by
  have h := pairing_loop N (settle_physical N (unit e)) (detour_injection N e) (by simp)
  rw [detour, pairing_sub_right, pairing_unit] at h
  exact sub_eq_zero.1 h

theorem energy_detour (e : E) : energy N (detour N e) = N.x e * (1 - share N e) := by
  have h := energy_split N (settle_physical N (unit e)) (settle_injection N (unit e)).symm
  have h1 : energy N (unit e) = N.x e := by
    rw [energy, pairing_unit]; simp [unit]
  have h2 : energy N (unit e - settle N (unit e)) = energy N (detour N e) := by
    rw [detour, ← neg_sub, ← neg_one_smul ℝ, energy_smul]; ring
  rw [h1, h2, energy_settle_unit] at h
  linarith

theorem share_nonneg (e : E) : 0 ≤ share N e :=
  nonneg_of_mul_nonneg_right (energy_settle_unit N e ▸ energy_nonneg N _) (N.x_pos e)

theorem share_le_one (e : E) : share N e ≤ 1 := by
  have := nonneg_of_mul_nonneg_right (energy_detour N e ▸ energy_nonneg N _) (N.x_pos e)
  linarith

/-- A line is a bridge exactly when it carries its whole end-to-end transfer.
Equivalently, no loop flow can use it. -/
theorem share_eq_one_iff (e : E) :
    share N e = 1 ↔ ∀ z, injection N z = 0 → z e = 0 := by
  constructor
  · intro h z hz
    have h0 : detour N e = 0 := by
      rw [← energy_eq_zero N, energy_detour, h, sub_self, mul_zero]
    have hp : Physical N (unit e) := by
      rw [← sub_eq_zero.1 h0]; exact settle_physical N _
    have := pairing_loop N hp hz (by simp)
    simpa [pairing, unit, Pi.single_apply, (N.x_pos e).ne'] using this
  · intro h
    have := h _ (detour_injection N e)
    rw [detour_self] at this
    linarith

/-- Flow after line `e` trips, with the same bus injections. -/
def afterTrip (f : E → ℝ) (e : E) : E → ℝ := f + (f e / (1 - share N e)) • detour N e

theorem afterTrip_injection (f : E → ℝ) (e : E) :
    injection N (afterTrip N f e) = injection N f := by
  rw [afterTrip, injection_add, injection_smul, detour_injection, smul_zero, add_zero]

omit [Fintype V] [DecidableEq V] in
theorem afterTrip_self (f : E → ℝ) {e : E} (h : share N e < 1) : afterTrip N f e e = 0 := by
  have : 1 - share N e ≠ 0 := by linarith
  simp only [afterTrip, Pi.add_apply, Pi.smul_apply, smul_eq_mul, detour_self]
  field_simp
  ring

omit [Fintype V] [DecidableEq V] in
theorem afterTrip_angleLaw {f : E → ℝ} (hf : Physical N f) (e : E) :
    AngleLaw N {e}ᶜ (afterTrip N f e) := by
  obtain ⟨θ, hθ⟩ := hf
  obtain ⟨φ, hφ⟩ := settle_physical N (unit e)
  refine ⟨fun v => θ v + f e / (1 - share N e) * φ v, fun a ha => ?_⟩
  have ha' : a ≠ e := ha
  have h1 := hθ a trivial
  have h2 := hφ a trivial
  have hu : unit e a = 0 := Pi.single_eq_of_ne ha' 1
  simp only [afterTrip, detour, hu, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    sub_zero]
  linear_combination h1 + f e / (1 - share N e) * h2

/-- **Exact line-outage flow.** For a non-bridge line, the formula is the only
flow with the same injections, zero flow on the tripped line, and the angle law
on every surviving line. -/
theorem outage_iff {f g : E → ℝ} {e : E} (hf : Physical N f) (h : share N e < 1) :
    (g e = 0 ∧ injection N g = injection N f ∧ AngleLaw N {e}ᶜ g) ↔ g = afterTrip N f e := by
  constructor
  · rintro ⟨h0, hi, ha⟩
    refine angleLaw_unique N ha (afterTrip_angleLaw N hf e) ?_ ?_
      (hi.trans (afterTrip_injection N f e).symm)
    · intro a ha'
      obtain rfl : a = e := by simpa using ha'
      exact h0
    · intro a ha'
      obtain rfl : a = e := by simpa using ha'
      exact afterTrip_self N f h
  · rintro rfl
    exact ⟨afterTrip_self N f h, afterTrip_injection N f e, afterTrip_angleLaw N hf e⟩

/-- **Exact outage stress.** The energy rise is the tripped line's own energy
divided by its redundancy `1 - share`. -/
theorem outage_energy {f : E → ℝ} (hf : Physical N f) {e : E} (h : share N e < 1) :
    energy N (afterTrip N f e) = energy N f + N.x e * f e ^ 2 / (1 - share N e) := by
  have hd : afterTrip N f e - f = (f e / (1 - share N e)) • detour N e := by
    rw [afterTrip, add_sub_cancel_left]
  rw [energy_split N hf (afterTrip_injection N f e), hd, energy_smul, energy_detour]
  have : 1 - share N e ≠ 0 := by linarith
  field_simp

/-- The same injections can be served without line `e` exactly when the line
was idle or is not a bridge. This is a flow-balance test, before line limits. -/
theorem servable_after_trip_iff (f : E → ℝ) (e : E) :
    (∃ g, g e = 0 ∧ injection N g = injection N f) ↔ f e = 0 ∨ share N e < 1 := by
  constructor
  · rintro ⟨g, h0, hi⟩
    by_contra! h
    have h1 := le_antisymm (share_le_one N e) h.2
    have := (share_eq_one_iff N e).1 h1 (g - f) (by rw [injection_sub, hi, sub_self])
    simp only [Pi.sub_apply, h0, zero_sub, neg_eq_zero] at this
    exact h.1 this
  · rintro (h | h)
    · exact ⟨f, h, rfl⟩
    · exact ⟨afterTrip N f e, afterTrip_self N f h, afterTrip_injection N f e⟩

end EnergyLib.Grid.Kirchhoff
