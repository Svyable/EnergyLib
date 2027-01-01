-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Transmission

/-!
# Exact local line update at a fixed phase profile

One undirected connection is stored once, as an oriented signed arc, so that
the existing outgoing-minus-incoming injection convention counts it once.
Changing its susceptance by a signed amount alters only its two terminal
injections. The associated scalar Dirichlet quadratic changes by the
susceptance increment times the square of the fixed phase difference.

This is a fixed-phase linearized proxy, not a re-solved power-flow system,
an AC network result, or an assertion that the quadratic is physical energy.
-/

@[expose] public noncomputable section

namespace EnergyLib.Grid

open EnergyLib.Foundations.Transmission
open scoped BigOperators

/-- Flow increment of a single line at fixed endpoint phases. -/
def edgeFlowIncrement {n : ℕ} (x : Fin n → ℝ) (u v : Fin n) (dg : ℝ) : ℝ :=
  dcLineFlow dg (x u) (x v)

/-- Store an oriented line once in a signed directed matrix. -/
def edgeArcIncrement {n : ℕ} (u v : Fin n) (δ : ℝ) (i j : Fin n) : ℝ :=
  if i = u ∧ j = v then δ else 0

/-- Add the fixed-phase perturbation to any existing signed transfer matrix. -/
def edgeUpdatedFlow {n : ℕ} (f : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (u v : Fin n) (dg : ℝ) : Fin n → Fin n → ℝ :=
  fun i j ↦ f i j + edgeArcIncrement u v (edgeFlowIncrement x u v dg) i j

/-- The edge's scalar Dirichlet quadratic (not a physical energy unit). -/
def edgeQuadratic {n : ℕ} (g : ℝ) (x : Fin n → ℝ) (u v : Fin n) : ℝ :=
  g * (x u - x v) ^ 2

/-- The added line flow matches the difference of the two native DC proxies. -/
theorem dcLineFlow_update (g dg a b : ℝ) :
    dcLineFlow (g + dg) a b - dcLineFlow g a b = dcLineFlow dg a b := by
  unfold dcLineFlow
  ring

/-- The update changes exactly the chosen stored arc by the DC flow increment. -/
theorem edgeUpdatedFlow_at {n : ℕ} (f : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (u v : Fin n) (g dg : ℝ) (hf : f u v = dcLineFlow g (x u) (x v)) :
    edgeUpdatedFlow f x u v dg u v = dcLineFlow (g + dg) (x u) (x v) := by
  have h : edgeArcIncrement u v (edgeFlowIncrement x u v dg) u v =
      edgeFlowIncrement x u v dg := by simp [edgeArcIncrement]
  rw [edgeUpdatedFlow, h, hf, edgeFlowIncrement]
  unfold dcLineFlow
  ring

/-- All other stored directed entries are unchanged. -/
theorem edgeUpdatedFlow_other {n : ℕ} (f : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (u v i j : Fin n) (dg : ℝ) (h : ¬ (i = u ∧ j = v)) :
    edgeUpdatedFlow f x u v dg i j = f i j := by
  simp [edgeUpdatedFlow, edgeArcIncrement, h]

/-- A single stored arc has one outgoing delta and one incoming delta. -/
theorem edgeArc_outgoing_sum {n : ℕ} (u v i : Fin n) (δ : ℝ) :
    ∑ j, edgeArcIncrement u v δ i j = if i = u then δ else 0 := by
  classical
  by_cases h : i = u
  · subst i
    simp [edgeArcIncrement]
  · simp [edgeArcIncrement, h]

theorem edgeArc_incoming_sum {n : ℕ} (u v i : Fin n) (δ : ℝ) :
    ∑ j, edgeArcIncrement u v δ j i = if i = v then δ else 0 := by
  classical
  by_cases h : i = v
  · subst i
    simp [edgeArcIncrement]
  · simp [edgeArcIncrement, h]

/-- Local rank-one injection response at the fixed phase vector. -/
theorem netInjection_edge_update {n : ℕ} (f : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (u v i : Fin n) (dg : ℝ) :
    netInjection n (edgeUpdatedFlow f x u v dg) i - netInjection n f i =
      (if i = u then edgeFlowIncrement x u v dg else 0) -
        (if i = v then edgeFlowIncrement x u v dg else 0) := by
  unfold netInjection
  rw [← Finset.sum_sub_distrib]
  have he : ∀ j : Fin n,
      (edgeUpdatedFlow f x u v dg i j - edgeUpdatedFlow f x u v dg j i) -
        (f i j - f j i) =
      edgeArcIncrement u v (edgeFlowIncrement x u v dg) i j -
        edgeArcIncrement u v (edgeFlowIncrement x u v dg) j i := by
    intro j
    unfold edgeUpdatedFlow
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, edgeArc_outgoing_sum, edgeArc_incoming_sum]

theorem netInjection_edge_from {n : ℕ} (f : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (u v : Fin n) (dg : ℝ) (huv : u ≠ v) :
    netInjection n (edgeUpdatedFlow f x u v dg) u - netInjection n f u =
      edgeFlowIncrement x u v dg := by
  rw [netInjection_edge_update]
  simp [huv]

theorem netInjection_edge_to {n : ℕ} (f : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (u v : Fin n) (dg : ℝ) (huv : u ≠ v) :
    netInjection n (edgeUpdatedFlow f x u v dg) v - netInjection n f v =
      -edgeFlowIncrement x u v dg := by
  rw [netInjection_edge_update]
  simp [Ne.symm huv]

theorem netInjection_edge_other {n : ℕ} (f : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (u v i : Fin n) (dg : ℝ) (hiu : i ≠ u) (hiv : i ≠ v) :
    netInjection n (edgeUpdatedFlow f x u v dg) i = netInjection n f i := by
  have h := netInjection_edge_update f x u v i dg
  simp only [hiu, hiv, ite_false, sub_zero] at h
  exact sub_eq_zero.mp h

/-- Nodal injection changes sum to zero, even when the increment is signed. -/
theorem edge_update_conserves {n : ℕ} (f : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (u v : Fin n) (dg : ℝ) :
    ∑ i, (netInjection n (edgeUpdatedFlow f x u v dg) i - netInjection n f i) = 0 := by
  classical
  simp_rw [netInjection_edge_update]
  simp [Finset.sum_sub_distrib]

/-- Exact increment of the quadratic along the perturbed line. -/
theorem edgeQuadratic_update {n : ℕ} (g dg : ℝ) (x : Fin n → ℝ) (u v : Fin n) :
    edgeQuadratic (g + dg) x u v - edgeQuadratic g x u v =
      dg * (x u - x v) ^ 2 := by
  unfold edgeQuadratic
  ring

/-- Sum of the local quadratics over a finite list of oriented edges: updating
one conductance changes precisely its own contribution, even with parallel lines. -/
theorem networkQuadratic_update {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (g : E → ℝ) (u v : E → Fin n) (x : Fin n → ℝ) (e : E) (dg : ℝ) :
    (∑ j, edgeQuadratic (if j = e then g j + dg else g j) x (u j) (v j)) -
      (∑ j, edgeQuadratic (g j) x (u j) (v j)) =
      dg * (x (u e) - x (v e)) ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  have he : ∀ j : E,
      edgeQuadratic (if j = e then g j + dg else g j) x (u j) (v j) -
        edgeQuadratic (g j) x (u j) (v j) =
        if j = e then dg * (x (u e) - x (v e)) ^ 2 else 0 := by
    intro j
    by_cases h : j = e
    · subst j
      simp [edgeQuadratic_update]
    · simp [h]
  simp_rw [he]
  simp

/-- No change in the local quadratic iff no conductance change or no phase drop. -/
theorem edgeQuadratic_update_zero_iff {n : ℕ} (g dg : ℝ) (x : Fin n → ℝ)
    (u v : Fin n) :
    edgeQuadratic (g + dg) x u v - edgeQuadratic g x u v = 0 ↔
      dg = 0 ∨ x u = x v := by
  simp only [edgeQuadratic_update, mul_eq_zero, pow_two, or_self, sub_eq_zero]

/-- At distinct terminals the full injection vector is unchanged precisely
when the susceptance increment or the phase drop vanishes. -/
theorem edge_update_invisible_iff {n : ℕ} (f : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (u v : Fin n) (dg : ℝ) (huv : u ≠ v) :
    (∀ i, netInjection n (edgeUpdatedFlow f x u v dg) i = netInjection n f i) ↔
      dg = 0 ∨ x u = x v := by
  constructor
  · intro h
    have he := netInjection_edge_from f x u v dg huv
    rw [h u, sub_self] at he
    have hz : dcLineFlow dg (x u) (x v) = 0 := he.symm
    unfold dcLineFlow at hz
    rcases mul_eq_zero.mp hz with hg | hx
    · exact Or.inl hg
    · exact Or.inr (sub_eq_zero.mp hx)
  · intro h i
    have hz : edgeFlowIncrement x u v dg = 0 := by
      unfold edgeFlowIncrement dcLineFlow
      rcases h with hg | hx
      · rw [hg, zero_mul]
      · rw [hx, sub_self, mul_zero]
    have he := netInjection_edge_update f x u v i dg
    have hzero : netInjection n (edgeUpdatedFlow f x u v dg) i - netInjection n f i = 0 := by
      simpa [hz] using he
    exact sub_eq_zero.mp hzero

/-- Numerical control: a two-unit increment at phases 4 and 1 creates ±6
terminal injection changes, zero at the other node, and quadratic increment 18. -/
theorem edge_update_control :
    let f : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 0
    let x : Fin 3 → ℝ := fun i ↦ if i = 0 then 4 else if i = 1 then 1 else 0
    netInjection 3 (edgeUpdatedFlow f x 0 1 2) 0 - netInjection 3 f 0 = 6 ∧
      netInjection 3 (edgeUpdatedFlow f x 0 1 2) 1 - netInjection 3 f 1 = -6 ∧
      netInjection 3 (edgeUpdatedFlow f x 0 1 2) 2 = netInjection 3 f 2 ∧
      edgeQuadratic (5 + 2) x 0 1 - edgeQuadratic 5 x 0 1 = 18 := by
  intro f x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [netInjection_edge_from f x 0 1 2 (by decide)]
    norm_num [edgeFlowIncrement, dcLineFlow, x]
  · rw [netInjection_edge_to f x 0 1 2 (by decide)]
    norm_num [edgeFlowIncrement, dcLineFlow, x]
  · exact netInjection_edge_other f x 0 1 2 2 (by decide) (by decide)
  · rw [edgeQuadratic_update]
    norm_num [x]

end EnergyLib.Grid
