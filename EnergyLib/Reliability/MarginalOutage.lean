-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.FleetSecurity

/-!
# The marginal cost of one more simultaneous outage

Use a cutoff certificate for k failures twice. When an unselected exposure
equals the cutoff, inserting it realizes the next worst loss. Spare supply
can absorb part or all of this increment before it reaches the reserve desk.
The same available power and demand apply at both security levels.
-/

@[expose] public section
namespace EnergyLib.Reliability.FleetSecurity

open EnergyLib.Foundations.Reliability

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {k : ℕ} {s : Finset ι} {t : ℝ}

/-- A support line for every integer outage budget, including unused slots. -/
theorem loss_support (h : Certificate p k s t) (u : Finset ι) (m : ℕ) (hu : u.card ≤ m) :
    (∑ i ∈ u, p i) ≤ (∑ i ∈ s, p i) + ((m : ℝ) - k) * t := by
  rw [loss_eq_threshold p k h]
  have bound := loss_le_threshold p m u hu h.2.1
  unfold thresholdCost at *
  linarith

/-- A single certificate gives both optima and their exact difference. -/
theorem marginal_reserve (h : Certificate p k s t) {j : ι} (hj : j ∉ s)
    (he : p j = t) (d a : ℝ) :
    ∃ r : ℝ, IsLeast {b | Secure p k d a b} r ∧
      IsLeast {b | Secure p (k + 1) d a b}
        (r + max 0 (t - max 0 (a - d - ∑ i ∈ s, p i))) := by
  classical
  have hn : Certificate p (k + 1) (insert j s) t := by
    refine ⟨by rw [Finset.card_insert_of_notMem hj]; exact Nat.succ_le_succ h.1,
      h.2.1, h.2.2.1.imp (fun e => by rw [Finset.card_insert_of_notMem hj, e]) id, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact he.ge
      · exact h.2.2.2.1 i hi
    · exact fun i hi => h.2.2.2.2 i (fun e => hi (Finset.mem_insert_of_mem e))
  refine ⟨_, least_reserve p k d a h, ?_⟩
  have hnext := least_reserve p (k + 1) d a hn
  rw [Finset.sum_insert hj, he] at hnext
  have ht := h.2.1
  convert hnext using 1
  unfold reserveRequirement
  grind

end EnergyLib.Reliability.FleetSecurity
