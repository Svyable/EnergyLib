-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Frontier
public import Mathlib.Data.Fintype.BigOperators

/-!
# Dispatch across regions and hours

Every node is one hour at one region. One directed flow records both same-hour
transfers and energy held at a region until the next hour. The two kinds of
arcs are disjoint. Their bounds, flows, demand, production and stocks are kWh.
The native net injection formula applies numerically to these one-hour totals.

Storage is lossless, with no charge or discharge power limit. Its rating here
bounds stock carried *between* hours. For a nonempty horizon the initial stock
is a fixed external supply and the terminal stock requirement is a fixed load.
Check any separate endpoint ratings externally. Empty horizons have no nodes
and impose no endpoint conditions. Surplus may be discarded at each node.
There are no AC flow, phase, ramp or uncertainty constraints.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.Chronology

open EnergyLib.Grid
open EnergyLib.Foundations.Transmission

abbrev Node (T n : ℕ) := Fin T × Fin n
abbrev Flow (T n : ℕ) := Node T n → Node T n → ℝ

variable {T n : ℕ}

/-- Signed demand after production, initial energy and terminal delivery.
For a single hour both endpoint terms apply to the same balance. -/
def need (demand production : Node T n → ℝ) (initial terminal : Fin n → ℝ)
    (v : Node T n) : ℝ :=
  demand v - production v - (if v.1.val = 0 then initial v.2 else 0) +
    (if v.1.val + 1 = T then terminal v.2 else 0)

section Arcs
variable (line : Fin T → Fin n → Fin n → ℝ) (stock : Fin T → Fin n → ℝ)

/-- A transfer joins distinct regions in one hour. A storage arc joins
consecutive hours in one region. All other ordered pairs have zero capacity. -/
def capacity (v w : Node T n) : ℝ :=
  (if v.1 = w.1 ∧ v.2 ≠ w.2 then line v.1 v.2 w.2 else 0) +
  (if v.1.val + 1 = w.1.val ∧ v.2 = w.2 then stock v.1 v.2 else 0)

theorem capacity_nonneg (hl : 0 ≤ line) (hs : 0 ≤ stock) :
    0 ≤ capacity line stock := by
  intro v w
  unfold capacity
  apply add_nonneg
  · split
    · exact hl v.1 v.2 w.2
    · exact le_rfl
  · split
    · exact hs v.1 v.2
    · exact le_rfl

variable {line stock} {f : Flow T n}

/-- Even a flow represented by a dense matrix cannot bypass the chronology. -/
theorem forbidden_zero (hf : Box (capacity line stock) f) (v w : Node T n)
    (hl : ¬ (v.1 = w.1 ∧ v.2 ≠ w.2))
    (hs : ¬ (v.1.val + 1 = w.1.val ∧ v.2 = w.2)) : f v w = 0 := by
  refine le_antisymm ?_ (hf.1 v w)
  have h : f v w ≤ capacity line stock v w := hf.2 v w
  simpa only [capacity, ite_eq_right hl, ite_eq_right hs, add_zero] using h

theorem split_arc (hf : Box (capacity line stock) f) (t s : Fin T) (i j : Fin n) :
    f (t, i) (s, j) =
      (if t = s then f (t, i) (s, j) else 0) +
      (if i = j then (if t.val + 1 = s.val then f (t, i) (s, j) else 0) else 0) := by
  by_cases ht : t = s
  · subst s
    simp
  by_cases hc : t.val + 1 = s.val ∧ i = j
  · simp [ht, hc.1, hc.2]
  have hz := forbidden_zero hf (t, i) (s, j) (fun h => ht h.1) hc
  simp [hz]

/-- Stock sent into the next hour, zero at the last hour. -/
def carryOut (g : Flow T n) (t : Fin T) (i : Fin n) : ℝ :=
  ∑ s : Fin T, if t.val + 1 = s.val then g (t, i) (s, i) else 0

/-- Stock from the preceding hour, zero at the first hour. -/
def carryIn (g : Flow T n) (t : Fin T) (i : Fin n) : ℝ :=
  ∑ s : Fin T, if s.val + 1 = t.val then g (s, i) (t, i) else 0

/-- The two balances use exactly the same energy on each inter-hour link. -/
theorem carry_agrees (g : Flow T n) (t s : Fin T) (i : Fin n)
    (h : t.val + 1 = s.val) :
    carryOut g t i = g (t, i) (s, i) ∧ carryIn g s i = g (t, i) (s, i) := by
  constructor
  · unfold carryOut
    rw [Finset.sum_eq_single s]
    · exact ite_eq_left h
    · intro b _ hb
      have hn : t.val + 1 ≠ b.val := fun he => hb (Fin.ext (he.symm.trans h))
      exact ite_eq_right hn
    · simp
  · unfold carryIn
    rw [Finset.sum_eq_single t]
    · exact ite_eq_left h
    · intro b _ hb
      have hn : b.val + 1 ≠ s.val := fun he => hb (Fin.ext (Nat.succ.inj (he.trans h.symm)))
      exact ite_eq_right hn
    · simp

theorem carry_rating (hf : Box (capacity line stock) f) (t s : Fin T) (i : Fin n)
    (h : t.val + 1 = s.val) : 0 ≤ carryOut f t i ∧ carryOut f t i ≤ stock t i := by
  rw [(carry_agrees f t s i h).1]
  refine ⟨hf.1 (t, i) (s, i), ?_⟩
  have hu : f (t, i) (s, i) ≤ capacity line stock (t, i) (s, i) := hf.2 _ _
  simpa [capacity, h] using hu

theorem sum_outgoing (hf : Box (capacity line stock) f) (t : Fin T) (i : Fin n) :
    (∑ w, f (t, i) w) = (∑ j, f (t, i) (t, j)) + carryOut f t i := by
  calc
    _ = ∑ s, ∑ j, f (t, i) (s, j) := Fintype.sum_prod_type (f (t, i))
    _ = ∑ s, ∑ j, ((if t = s then f (t, i) (s, j) else 0) +
        (if i = j then (if t.val + 1 = s.val then f (t, i) (s, j) else 0) else 0)) := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
      exact split_arc hf t s i j
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      apply congrArg₂ (· + ·)
      · rw [Finset.sum_comm]
        simp
      · simp [carryOut]

theorem sum_incoming (hf : Box (capacity line stock) f) (t : Fin T) (i : Fin n) :
    (∑ w, f w (t, i)) = (∑ j, f (t, j) (t, i)) + carryIn f t i := by
  calc
    _ = ∑ s, ∑ j, f (s, j) (t, i) := Fintype.sum_prod_type (fun w => f w (t, i))
    _ = ∑ s, ∑ j, ((if s = t then f (s, j) (t, i) else 0) +
        (if j = i then (if s.val + 1 = t.val then f (s, j) (t, i) else 0) else 0)) := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
      exact split_arc hf s t j i
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      apply congrArg₂ (· + ·)
      · rw [Finset.sum_comm]
        simp
      · simp [carryIn]

/-- Spatial net export from region i during hour t. -/
def netTransfer (g : Flow T n) (t : Fin T) (i : Fin n) : ℝ :=
  netInjection n (fun a b => g (t, a) (t, b)) i

/-- The abstract flow residual is the physical hourly energy deficit. -/
theorem residual_eq (d : Node T n → ℝ) (hf : Box (capacity line stock) f)
    (t : Fin T) (i : Fin n) :
    residual d f (t, i) = d (t, i) + netTransfer f t i + carryOut f t i - carryIn f t i := by
  unfold residual netTransfer netInjection
  rw [Finset.sum_sub_distrib, sum_outgoing hf, sum_incoming hf, Finset.sum_sub_distrib]
  ring

end Arcs

variable (d : Node T n → ℝ) (line : Fin T → Fin n → Fin n → ℝ) (stock : Fin T → Fin n → ℝ)

/-- Every hourly balance may discard surplus. Use `need` for fixed endpoints. -/
def Schedule (g : Flow T n) : Prop :=
  Box (capacity line stock) g ∧ ∀ t i,
    d (t, i) + netTransfer g t i + carryOut g t i ≤ carryIn g t i

/-- All space-time cuts are sufficient as well as necessary. -/
theorem schedule_iff (hl : 0 ≤ line) (hs : 0 ≤ stock) :
    (∃ g, Schedule d line stock g) ↔
      ∀ S : Finset (Node T n), (∑ v ∈ S, d v) ≤ incoming (capacity line stock) S := by
  rw [← route_iff d (capacity line stock) (capacity_nonneg line stock hl hs)]
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, ?_⟩
    rintro ⟨t, i⟩
    rw [residual_eq d hg, sub_nonpos]
    exact h t i
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, fun t i => ?_⟩
    have hv := h (t, i)
    rw [residual_eq d hg, sub_nonpos] at hv
    exact hv

/-- No future production can enter a cut consisting of all regions
strictly before hour k, regardless of line and storage ratings. -/
theorem prefix_bound (hl : 0 ≤ line) (hs : 0 ≤ stock) (h : ∃ g, Schedule d line stock g)
    (k : ℕ) :
    (∑ v ∈ Finset.univ.filter (fun v : Node T n => v.1.val < k), d v) ≤ 0 := by
  let S := Finset.univ.filter (fun v : Node T n => v.1.val < k)
  have hzero : incoming (capacity line stock) S = 0 := by
    unfold incoming
    refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun w hw => ?_
    have hv' : v.1.val < k := (Finset.mem_filter.mp hv).2
    have hw' : ¬ w.1.val < k :=
      fun hlt => (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hn : w.1 ≠ v.1 := fun he => hw' (he.symm ▸ hv')
    have hb : w.1.val + 1 ≠ v.1.val := by omega
    simp [capacity, hn, hb]
  have hcut := (schedule_iff d line stock hl hs).mp h S
  rw [hzero] at hcut
  exact hcut

end EnergyLib.Grid.Chronology
