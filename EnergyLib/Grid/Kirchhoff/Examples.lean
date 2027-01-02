-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Kirchhoff.Redundancy

/-!
# Two small grids

Equal parallel circuits attain the redundancy bound. A three-bus grid shows a
new line cutting deliverable power from 10 to 6, while a transport model
reports 14.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.Kirchhoff.Examples

open Finset

/-- `m` identical circuits between two buses. -/
def parallel (m : ℕ) : Network Bool (Fin m) where
  src _ := false
  dst _ := true
  x _ := 1
  x_pos _ := one_pos

/-- Equal circuits all have redundancy `(m - 1) / m`, so the lower bound on the
worst outage multiplier is attained for every circuit count. -/
theorem parallel_redundancy {m : ℕ} (hm : 0 < m) (e : Fin m) :
    1 - share (parallel m) e = ((m : ℝ) - 1) / m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hp : Physical (parallel m) (fun _ => (m : ℝ)⁻¹) :=
    ⟨fun b => if b then 0 else (m : ℝ)⁻¹, fun _ _ => by simp [parallel]⟩
  have hi : injection (parallel m) (fun _ => (m : ℝ)⁻¹) = injection (parallel m) (unit e) := by
    funext b
    cases b <;> simp [injection, parallel, unit, hm']
  have := physical_unique _ hp (settle_physical _ (unit e))
    (hi.trans (settle_injection _ _).symm)
  rw [share, ← this]
  field_simp

/-- Source 0, middle 1, load 2. Lines 0 and 1 form the old path. Line 2 is the
new direct line. All reactances are equal. -/
def triangle : Network (Fin 3) (Fin 3) where
  src := ![0, 1, 0]
  dst := ![1, 2, 2]
  x _ := 1
  x_pos _ := one_pos

/-- Limits are 10 on the two old lines and 4 on the new line. -/
def limit : Fin 3 → ℝ := ![10, 10, 4]

/-- `p` units travel from the source to the load. -/
def delivery (p : ℝ) : Fin 3 → ℝ := ![p, 0, -p]

theorem triangle_flow {f : Fin 3 → ℝ} {p : ℝ} (hf : Physical triangle f)
    (hi : injection triangle f = delivery p) : f = ![p / 3, p / 3, 2 * p / 3] := by
  obtain ⟨θ, hθ⟩ := hf
  have h0 := hθ 0 trivial
  have h1 := hθ 1 trivial
  have h2 := hθ 2 trivial
  have i0 := congrFun hi 0
  have i1 := congrFun hi 1
  simp [triangle, injection, delivery, Fin.sum_univ_three] at h0 h1 h2 i0 i1
  funext e
  fin_cases e <;> simp <;> linarith

/-- With the new line closed, physical delivery is possible exactly up to 6. -/
theorem triangle_physical_iff {p : ℝ} (hp : 0 ≤ p) :
    (∃ f, Physical triangle f ∧ injection triangle f = delivery p ∧
      ∀ e, |f e| ≤ limit e) ↔ p ≤ 6 := by
  constructor
  · rintro ⟨f, hf, hi, hl⟩
    have := hl 2
    rw [triangle_flow hf hi] at this
    simp [limit] at this
    linarith [(abs_le.1 this).2]
  · intro h
    refine ⟨![p / 3, p / 3, 2 * p / 3],
      ⟨![2 * p / 3, p / 3, 0], fun e _ => ?_⟩, ?_, fun e => ?_⟩
    · fin_cases e <;> simp [triangle]; ring
    · funext v
      fin_cases v <;> simp [triangle, injection, delivery, Fin.sum_univ_three] <;> ring
    · fin_cases e <;> simp [limit] <;> rw [abs_of_nonneg (by linarith)] <;> linarith

/-- With the new line open, the old path delivers exactly up to 10. -/
theorem triangle_open_iff {p : ℝ} (hp : 0 ≤ p) :
    (∃ f, AngleLaw triangle {2}ᶜ f ∧ f 2 = 0 ∧ injection triangle f = delivery p ∧
      ∀ e, |f e| ≤ limit e) ↔ p ≤ 10 := by
  constructor
  · rintro ⟨f, -, h2, hi, hl⟩
    have i0 := congrFun hi 0
    simp [triangle, injection, delivery, Fin.sum_univ_three, h2] at i0
    have := (abs_le.1 (hl 0)).2
    simp [limit] at this
    linarith
  · intro h
    refine ⟨![p, p, 0], ⟨![2 * p, p, 0], fun e he => ?_⟩, rfl, ?_, fun e => ?_⟩
    · fin_cases e
      · simp [triangle]; ring
      · simp [triangle]
      · simp at he
    · funext v
      fin_cases v <;> simp [triangle, injection, delivery, Fin.sum_univ_three]
    · fin_cases e <;> simp [limit, abs_of_nonneg hp, h]

/-- Ignoring the angle law, the same three lines appear to deliver up to 14. -/
theorem triangle_transport_iff {p : ℝ} (hp : 0 ≤ p) :
    (∃ f, injection triangle f = delivery p ∧ ∀ e, |f e| ≤ limit e) ↔ p ≤ 14 := by
  constructor
  · rintro ⟨f, hi, hl⟩
    have i0 := congrFun hi 0
    simp [triangle, injection, delivery, Fin.sum_univ_three] at i0
    have h0 := (abs_le.1 (hl 0)).2
    have h2 := (abs_le.1 (hl 2)).2
    simp [limit] at h0 h2
    linarith
  · intro h
    refine ⟨![5 * p / 7, 5 * p / 7, 2 * p / 7], ?_, fun e => ?_⟩
    · funext v
      fin_cases v <;> simp [triangle, injection, delivery, Fin.sum_univ_three] <;> ring
    · fin_cases e <;> simp [limit] <;> rw [abs_of_nonneg (by linarith)] <;> linarith

end EnergyLib.Grid.Kirchhoff.Examples
