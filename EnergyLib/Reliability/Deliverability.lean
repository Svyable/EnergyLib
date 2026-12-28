-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.Contingency
public import EnergyLib.Foundations.Transmission

/-!
# Least installed reserve across two regions

Inputs are signed deficits (demand minus available power after the outage) in kW.
Positive flow goes left to right. Each scenario may redispatch, but the installed
blocks are fixed. Surplus may be curtailed. No ramp, duration, loss or AC model.
-/

@[expose] public section
namespace EnergyLib.Foundations.Reliability

open EnergyLib.Foundations.Transmission

/-- The two singleton cuts and the system cut are jointly sufficient. -/
theorem corridor_iff (l r k x y : ℝ) (hk : 0 ≤ k) :
    (∃ f, edgeFeasible f k ∧ l + f ≤ x ∧ r - f ≤ y) ↔
      l ≤ x + k ∧ r ≤ y + k ∧ l + r ≤ x + y := by
  constructor
  · rintro ⟨f, ⟨a, b⟩, c, d⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c⟩
    refine ⟨max (-k) (r - y), ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩, ?_, ?_⟩
    · have h : max (-k) (r - y) ≤ x - l := max_le (by linarith) (by linarith)
      linarith
    · linarith [le_max_right (-k) (r - y)]

variable {n : ℕ} [NeZero n] (l r k : Fin n → ℝ)

/-- A fixed pair of nonnegative blocks covers each case with a case-specific flow. -/
def deliverable (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ ∀ i, ∃ f, edgeFeasible f (k i) ∧ l i + f ≤ x ∧ r i - f ≤ y

/-- The E066 common block applied to net deficits after an import allowance. -/
theorem import_peak_iff (x : ℝ) :
    peakReserve l k 0 ≤ x ↔ 0 ≤ x ∧ ∀ i, l i ≤ x + k i := by
  rw [peakReserve_le_iff]
  simp only [adequateInAllScenarios, Pi.zero_apply, sub_zero, add_comm x]

theorem deliverable_iff (hk : ∀ i, 0 ≤ k i) (x y : ℝ) :
    deliverable l r k x y ↔
      peakReserve l k 0 ≤ x ∧ peakReserve r k 0 ≤ y ∧
      peakReserve (l + r) 0 0 ≤ x + y := by
  rw [import_peak_iff, import_peak_iff, import_peak_iff]
  simp only [Pi.add_apply, Pi.zero_apply, add_zero]
  constructor
  · rintro ⟨a, b, h⟩
    have cuts (i : Fin n) := (corridor_iff _ _ _ _ _ (hk i)).mp (h i)
    exact ⟨⟨a, fun i => (cuts i).1⟩, ⟨b, fun i => (cuts i).2.1⟩,
      add_nonneg a b, fun i => (cuts i).2.2⟩
  · rintro ⟨⟨a, u⟩, ⟨b, v⟩, _, w⟩
    exact ⟨a, b, fun i => (corridor_iff _ _ _ _ _ (hk i)).mpr ⟨u i, v i, w i⟩⟩

/-- The site minima may be driven by different outages. -/
noncomputable def networkReserve : ℝ :=
  max (peakReserve (l + r) 0 0) (peakReserve l k 0 + peakReserve r k 0)

/-- Every total above the threshold is attainable. Install the left minimum
and the entire remaining budget on the right. -/
theorem networkReserve_iff (hk : ∀ i, 0 ≤ k i) (b : ℝ) :
    networkReserve l r k ≤ b ↔ ∃ x y, deliverable l r k x y ∧ x + y = b := by
  rw [networkReserve, max_le_iff]
  constructor
  · rintro ⟨a, c⟩
    refine ⟨peakReserve l k 0, b - peakReserve l k 0, ?_, by ring⟩
    rw [deliverable_iff l r k hk]
    exact ⟨le_rfl, by linarith, by linarith⟩
  · rintro ⟨x, y, h, rfl⟩
    obtain ⟨u, v, w⟩ := (deliverable_iff l r k hk x y).mp h
    exact ⟨w, add_le_add u v⟩

theorem networkReserve_least (hk : ∀ i, 0 ≤ k i) :
    IsLeast {b | ∃ x y, deliverable l r k x y ∧ x + y = b} (networkReserve l r k) := by
  refine ⟨(networkReserve_iff l r k hk _).mp le_rfl, ?_⟩
  intro b hb
  exact (networkReserve_iff l r k hk b).mpr hb

/-- A balanced system with 20 kW spare on the left still has a 15 kW
right-hand requirement when only 5 kW can cross. -/
theorem stranded_surplus :
    (∀ y : ℝ, (∃ f, edgeFeasible f 5 ∧ -20 + f ≤ (0 : ℝ) ∧ 20 - f ≤ y) ↔ 15 ≤ y) := by
  intro y
  rw [corridor_iff _ _ _ _ _ (by norm_num)]
  constructor
  · rintro ⟨_, h, _⟩
    linarith
  · intro h
    exact ⟨by norm_num, by linarith, by linarith⟩

end EnergyLib.Foundations.Reliability
