-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Dispatch

/-!
# Ramp scheduling under sequential revelation

A node describes restrictions on the current output (kW). A window constrains it,
a fork requires the *same* current output on both branches and then reveals the
branch, and a ramp chooses the next output within asymmetric limits (kW per
interval). Nest forks to represent any finite branching factor. Intersect a
window with the remaining tree at each time to impose generation limits.

The order of ramp and fork records the information available when acting.
The backward pass retains a validity flag because expanding the endpoints of
an empty interval could otherwise resurrect an impossible continuation. The
forward pass takes the least viable next output at every observed history.
This is a single continuously adjustable unit, with no starts, network flows,
probabilities, minimum run times or other intertemporal constraints.
-/

@[expose] public noncomputable section
namespace EnergyLib.Dispatch.RampTree

open EnergyLib.Foundations.Dispatch

/-- Finite scenarios, with information revealed at each fork. -/
inductive Tree where
  | window (lo hi : ℝ)
  | fork (left right : Tree)
  | ramp (up down : ℝ) (child : Tree)

/-- Existence of a feasible causal dispatch, with one decision per ramp.
A ramp outside a fork quantifies its decision before the branch is known. -/
def viable : Tree → ℝ → Prop
  | .window lo hi, x => generatorFeasible lo hi x
  | .fork a b, x => viable a x ∧ viable b x
  | .ramp u d t, x => ∃ y, rampFeasible x y u d ∧ viable t y

/-- A closed interval with an explicit guard on its interpretation. -/
structure Band where
  lower : ℝ
  upper : ℝ
  valid : Prop

def accepts (b : Band) (x : ℝ) : Prop :=
  b.valid ∧ b.lower ≤ x ∧ x ≤ b.upper

/-- Simultaneous restrictions on one output. -/
def intersect (a b : Band) : Band :=
  ⟨max a.lower b.lower, min a.upper b.upper, a.valid ∧ b.valid⟩

/-- Pull a band one interval back. Even algebraically inconsistent ramp
limits and empty child bands are handled without sign assumptions. -/
def preimageBand (b : Band) (u d : ℝ) : Band :=
  ⟨b.lower - u, b.upper + d, b.valid ∧ b.lower ≤ b.upper ∧ 0 ≤ u + d⟩

/-- One backward pass. -/
def band : Tree → Band
  | .window lo hi => ⟨lo, hi, True⟩
  | .fork a b => intersect (band a) (band b)
  | .ramp u d t => preimageBand (band t) u d

theorem accepts_intersect (a b : Band) (x : ℝ) :
    accepts (intersect a b) x ↔ accepts a x ∧ accepts b x := by
  simp only [accepts, intersect, max_le_iff, le_min_iff]
  tauto

/-- Forward decision rule. Its arguments contain no realized future branch. -/
def leastNext (b : Band) (d x : ℝ) : ℝ := max b.lower (x - d)

theorem leastNext_sound (b : Band) (u d x : ℝ)
    (h : accepts (preimageBand b u d) x) :
    rampFeasible x (leastNext b d x) u d ∧ accepts b (leastNext b d x) := by
  change (b.valid ∧ b.lower ≤ b.upper ∧ 0 ≤ u + d) ∧
    b.lower - u ≤ x ∧ x ≤ b.upper + d at h
  obtain ⟨⟨hv, hb, hr⟩, hl, hu⟩ := h
  have h₁ : max b.lower (x - d) ≤ x + u :=
    max_le (by linarith only [hl]) (by linarith only [hr])
  have h₂ := le_max_right b.lower (x - d)
  unfold leastNext
  exact ⟨⟨by linarith only [h₁], by linarith only [h₂]⟩,
    hv, le_max_left _ _, max_le hb (by linarith only [hu])⟩

theorem accepts_preimage (b : Band) (u d x : ℝ) :
    accepts (preimageBand b u d) x ↔
      ∃ y, rampFeasible x y u d ∧ accepts b y := by
  constructor
  · intro h
    exact ⟨leastNext b d x, leastNext_sound b u d x h⟩
  · rintro ⟨y, ⟨hu, hd⟩, hv, hl, hr⟩
    change (b.valid ∧ b.lower ≤ b.upper ∧ 0 ≤ u + d) ∧
      b.lower - u ≤ x ∧ x ≤ b.upper + d
    exact ⟨⟨hv, hl.trans hr, by linarith only [hu, hd]⟩,
      by linarith only [hl, hu], by linarith only [hr, hd]⟩

/-- Exact backward viability criterion at every history. -/
theorem viable_iff (t : Tree) (x : ℝ) : viable t x ↔ accepts (band t) x := by
  induction t generalizing x with
  | window lo hi => simp only [viable, generatorFeasible, band, accepts, true_and]
  | fork a b ha hb => rw [viable, band, accepts_intersect, ha, hb]
  | ramp u d t ih =>
    rw [viable, band, accepts_preimage]
    exact exists_congr fun y => and_congr_right fun _ => ih y

/-- With a free initial setpoint the entire test reduces to two conditions. -/
theorem exists_viable_iff (t : Tree) :
    (∃ x, viable t x) ↔ (band t).valid ∧ (band t).lower ≤ (band t).upper := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hv, hl, hu⟩ := (viable_iff t x).mp hx
    exact ⟨hv, hl.trans hu⟩
  · rintro ⟨hv, h⟩
    exact ⟨(band t).lower, (viable_iff _ _).mpr ⟨hv, le_rfl, h⟩⟩

/-- Exact interval of feasible commands at the next transition. -/
theorem next_iff (t : Tree) (x y u d : ℝ) :
    rampFeasible x y u d ∧ viable t y ↔
      (band t).valid ∧ leastNext (band t) d x ≤ y ∧
        y ≤ min (band t).upper (x + u) := by
  rw [viable_iff, leastNext, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hu, hd⟩, hv, hl, hr⟩
    exact ⟨hv, ⟨hl, by linarith only [hd]⟩, hr, by linarith only [hu]⟩
  · rintro ⟨hv, ⟨hl, hd⟩, hr, hu⟩
    exact ⟨⟨by linarith only [hu], by linarith only [hd]⟩, hv, hl, hr⟩

/-- Verify the explicit forward dispatch, with no existential choices. -/
def runs : Tree → ℝ → Prop
  | .window lo hi, x => generatorFeasible lo hi x
  | .fork a b, x => runs a x ∧ runs b x
  | .ramp u d t, x =>
    rampFeasible x (leastNext (band t) d x) u d ∧ runs t (leastNext (band t) d x)

/-- Forward execution succeeds precisely when some causal policy succeeds. -/
theorem runs_iff (t : Tree) (x : ℝ) : runs t x ↔ viable t x := by
  induction t generalizing x with
  | window lo hi => rw [runs, viable]
  | fork a b ha hb => rw [runs, viable, ha, hb]
  | ramp u d t ih =>
    rw [runs, ih]
    constructor
    · intro h
      rw [viable]
      exact ⟨_, h⟩
    · intro h
      rw [viable_iff, band] at h
      obtain ⟨hr, hv⟩ := leastNext_sound (band t) u d x h
      exact ⟨hr, (viable_iff _ _).mpr hv⟩

/-- Learning a branch before choosing a ramp target weakly enlarges viability. -/
theorem advance_notice (a b : Tree) (x u d : ℝ)
    (h : viable (.ramp u d (.fork a b)) x) :
    viable (.fork (.ramp u d a) (.ramp u d b)) x := by
  rw [viable] at h
  obtain ⟨y, hr, hy⟩ := h
  rw [viable] at hy
  rw [viable, viable, viable]
  exact ⟨⟨y, hr, hy.1⟩, ⟨y, hr, hy.2⟩⟩

/-- Final output is prescribed exactly one transition from now. -/
def target (z u d : ℝ) : Tree := .ramp u d (.window z z)

theorem target_iff (z u d x : ℝ) :
    viable (target z u d) x ↔ rampFeasible x z u d := by
  rw [target, viable]
  constructor
  · rintro ⟨y, hr, hy⟩
    rw [viable, generatorFeasible] at hy
    have he := le_antisymm hy.2 hy.1
    rw [he] at hr
    exact hr
  · intro h
    exact ⟨z, h, by rw [viable, generatorFeasible]; exact ⟨le_rfl, le_rfl⟩⟩

/-- From zero, the first ramp can pick any output in [0,L]. With notice,
one can preposition exactly at either target, even when both later limits vanish. -/
theorem informed_feasible {L u d : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    viable (.fork (.ramp L 0 (target 0 u d)) (.ramp L 0 (target L u d))) 0 := by
  rw [viable, viable, viable]
  refine ⟨⟨0, ?_, (target_iff _ _ _ _).mpr ?_⟩, ⟨L, ?_, (target_iff _ _ _ _).mpr ?_⟩⟩
  all_goals constructor <;> linarith

/-- Without notice there must be a shared prepositioning level. The threshold
is sharp for asymmetric limits as well as symmetric ones. -/
theorem uninformed_iff {L u d : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    viable (.ramp L 0 (.fork (target 0 u d) (target L u d))) 0 ↔ L ≤ u + d := by
  rw [viable]
  constructor
  · rintro ⟨y, _, hy⟩
    rw [viable, target_iff, target_iff] at hy
    have h₁ := hy.1.2
    have h₂ := hy.2.1
    linarith only [h₁, h₂]
  · intro h
    refine ⟨min L d, ?_, ?_⟩
    · exact ⟨by linarith only [min_le_left L d], by linarith only [le_min hL hd]⟩
    · rw [viable, target_iff, target_iff]
      have hb : L - u ≤ min L d := le_min (by linarith only [hu]) (by linarith only [h])
      exact ⟨⟨by linarith only [le_min hL hd, hu], by linarith only [min_le_right L d]⟩,
        by linarith only [hb], by linarith only [min_le_left L d, hd]⟩

/-- At the boundary there is exactly one common action, equal to the down limit. -/
theorem boundary_unique {L u d y : ℝ} (h : L = u + d)
    (hy : viable (.fork (target 0 u d) (target L u d)) y) : y = d := by
  rw [viable, target_iff, target_iff] at hy
  linarith only [h, hy.1.2, hy.2.1]

/-- At 10 kW spread and 4 kW each way, both paths work separately while
the causal schedule fails. -/
theorem pathwise_gap :
    viable (.fork (.ramp 10 0 (target 0 4 4)) (.ramp 10 0 (target 10 4 4))) 0 ∧
    ¬ viable (.ramp 10 0 (.fork (target 0 4 4) (target 10 4 4))) 0 := by
  refine ⟨informed_feasible (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [uninformed_iff (L := 10) (u := 4) (d := 4) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end EnergyLib.Dispatch.RampTree
