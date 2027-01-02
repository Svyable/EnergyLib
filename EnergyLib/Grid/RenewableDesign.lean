-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Frontier
public import EnergyLib.Grid.TwoProjects
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Minimum capital for service without backup purchases

Choose two nonnegative expenditures once, before the scenario is known.
Each project has a scenario-specific profile of available generation and
added arc ratings per unit of capital. A scenario can be an entire weather
trace, with one vertex per region and hour. Positive d is net need, after
existing production. Directed flows can adapt to the whole realized trace.

Quantities are kWh for a time-expanded graph. Use forward arcs for storage,
with no free initial charge. The model allows curtailment, independent
ratings and divisible builds. There is no storage loss, AC load flow,
unknown future within dispatch, reliability estimate or price forecast.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.RenewableDesign

open EnergyLib.TwoProjects

variable {W ι : Type*}

/-- A scalable installation. Both returns are specified per unit of spend. -/
structure Project (W ι : Type*) where
  supply : W → ι → ℝ
  arcs : W → ι → ι → ℝ
  supply_nonneg : 0 ≤ supply
  arcs_nonneg : 0 ≤ arcs

variable (d : W → ι → ℝ) (C : W → ι → ι → ℝ) (A B : Project W ι)

/-- Net need after both installations, before dispatch. -/
def load (x y : ℝ) (w : W) (i : ι) : ℝ :=
  d w i - A.supply w i * x - B.supply w i * y

/-- Import ratings include both expansion profiles. -/
def rating (x y : ℝ) (w : W) (u v : ι) : ℝ :=
  C w u v + A.arcs w u v * x + B.arcs w u v * y

theorem rating_nonneg (hC : 0 ≤ C) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (w : W) :
    0 ≤ rating C A B x y w := by
  intro u v
  exact add_nonneg (add_nonneg (hC w u v) (mul_nonneg (A.arcs_nonneg w u v) hx))
    (mul_nonneg (B.arcs_nonneg w u v) hy)

variable [Fintype ι]

/-- A dispatch meeting all demand in this scenario, with free disposal. -/
def Serves (x y : ℝ) (w : W) : Prop :=
  ∃ f, Box (rating C A B x y w) f ∧ ∀ i, residual (load d A B x y w) f i ≤ 0

/-- The two expenditures are shared across all scenarios. -/
def Plan (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ ∀ w, Serves d C A B x y w

variable [DecidableEq ι]

/-- A cut is identified by its scenario and the vertices inside it. -/
def shortfall (p : W × Finset ι) : ℝ :=
  (∑ i ∈ p.2, d p.1 i) - incoming (C p.1) p.2

/-- A project can help by supplying the inside or by increasing imports.
Arcs entirely inside the cut contribute nothing. -/
def gain (p : W × Finset ι) : ℝ :=
  (∑ i ∈ p.2, A.supply p.1 i) + incoming (A.arcs p.1) p.2

theorem gain_nonneg : 0 ≤ gain A := by
  intro p
  exact add_nonneg (Finset.sum_nonneg fun i _ => A.supply_nonneg p.1 i)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => A.arcs_nonneg p.1 j i)

/-- The existing directed routing theorem converts one dispatch problem into
affine capital constraints, with no loss in either direction. -/
theorem serves_iff (hC : 0 ≤ C) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (w : W) :
    Serves d C A B x y w ↔ ∀ S : Finset ι,
      shortfall d C (w, S) ≤ gain A (w, S) * x + gain B (w, S) * y := by
  rw [Serves, route_iff _ _ (rating_nonneg C A B hC hx hy w)]
  refine forall_congr' fun S => ?_
  simp only [load, rating, gain, shortfall, incoming, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  constructor <;> intro h <;> linarith only [h]

theorem plan_iff (hC : 0 ≤ C) (x y : ℝ) :
    Plan d C A B x y ↔ Covers (shortfall d C) (gain A) (gain B) x y := by
  constructor
  · rintro ⟨hx, hy, h⟩
    exact ⟨hx, hy, fun p => (serves_iff d C A B hC hx hy p.1).mp (h p.1) p.2⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨hx, hy, fun w => (serves_iff d C A B hC hx hy w).mpr (fun S => h (w, S))⟩

variable [Fintype W]

/-- Exact capital threshold, conditional on every deficient cut having a gain. -/
def cost : ℝ := minimum (shortfall d C) (gain A) (gain B)

/-- A zero-gain deficient cut makes every finite budget insufficient.
Otherwise the single and paired cut prices characterize service exactly. -/
theorem design_iff (hC : 0 ≤ C) (z : ℝ) :
    (∃ x y, Plan d C A B x y ∧ x + y ≤ z) ↔
      Reachable (shortfall d C) (gain A) (gain B) ∧ cost d C A B ≤ z := by
  simp only [plan_iff d C A B hC, cost, TwoProjects.budget_iff (gain_nonneg A) (gain_nonneg B)]

/-- An optimal shared investment split, with a dispatch in every scenario. -/
theorem attain (hC : 0 ≤ C) (hr : Reachable (shortfall d C) (gain A) (gain B)) :
    ∃ x y, Plan d C A B x y ∧ x + y = cost d C A B := by
  refine ⟨_, _, (plan_iff d C A B hC _ _).mpr
    (allocate (gain_nonneg A) (gain_nonneg B) hr (le_refl (cost d C A B))), ?_⟩
  exact add_sub_cancel _ _

/-- At most two of the original scenarios already force the full positive
budget. Their dispatches need not agree. A single scenario may repeat. -/
theorem two_scenarios (hC : 0 ≤ C) (h : 0 < cost d C A B) :
    ∃ u v, ∀ x y, 0 ≤ x → 0 ≤ y → Serves d C A B x y u → Serves d C A B x y v →
      cost d C A B ≤ x + y := by
  obtain ⟨p, q, hpq⟩ := two_rows (r := shortfall d C) (gain_nonneg A) (gain_nonneg B) h
  refine ⟨p.1, q.1, fun x y hx hy hu hv => hpq x y hx hy ?_ ?_⟩
  · exact (serves_iff d C A B hC hx hy p.1).mp hu p.2
  · exact (serves_iff d C A B hC hx hy q.1).mp hv q.2

/-- Given a feasible plan of positive cost, optimality is equivalent to
two weighted scenario cuts. Checking the right side never enumerates cuts. -/
theorem optimal_iff (hC : 0 ≤ C) {x y : ℝ} (hp : Plan d C A B x y) (hz : 0 < x + y) :
    (∀ x' y', Plan d C A B x' y' → x + y ≤ x' + y') ↔
      ∃ p q u v, Priced (shortfall d C) (gain A) (gain B) p q u v (x + y) := by
  constructor
  · intro hmin
    have hn := necessary (gain_nonneg A) (gain_nonneg B) ((plan_iff d C A B hC x y).mp hp)
    obtain ⟨x', y', hp', he⟩ := attain d C A B hC hn.1
    have heq : x + y = cost d C A B := le_antisymm ((hmin x' y' hp').trans_eq he) hn.2
    rw [heq]
    exact prices_exist (gain_nonneg A) (gain_nonneg B) (hz.trans_eq heq)
  · rintro ⟨p, q, u, v, h⟩ x' y' hp'
    have hc := (plan_iff d C A B hC x' y').mp hp'
    exact priced_le h hc.1 hc.2.1 (hc.2.2 p) (hc.2.2 q)

end EnergyLib.Grid.RenewableDesign
