-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Kirchhoff.Outage
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The redundancy budget

Each line has redundancy `1 - share`, zero for a bridge. In a connected grid
with `n` buses and `m` lines these numbers always sum to `m - n + 1`. Changing
reactances moves redundancy between lines and cannot create any. Some line
therefore has outage multiplier at least `m / (m - n + 1)`, for every choice of
reactances. Equal parallel circuits attain the bound.

The sum rule is Foster's theorem (1949), proved here as the trace of an
orthogonal projection.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.Kirchhoff

open Finset Module

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (N : Network V E)

/-- Any two buses are joined by lines, ignoring orientation. -/
def Connected : Prop :=
  ∀ u v, Relation.EqvGen (fun a b => ∃ e, N.src e = a ∧ N.dst e = b) u v

omit [DecidableEq V] in
theorem share_eq_inner (e : E) : share N e =
    inner ℝ (EuclideanSpace.basisFun E ℝ e)
      ((physicalSpace N).starProjection (EuclideanSpace.basisFun E ℝ e)) := by
  have hs := (Real.sqrt_pos.2 (N.x_pos e)).ne'
  have hu : scale N (unit e) = √(N.x e) • EuclideanSpace.basisFun E ℝ e := by
    ext a
    by_cases h : a = e
    · subst h; simp [scale, unit]
    · simp [scale, unit, h]
  rw [share, settle, hu, map_smul]
  simp [EuclideanSpace.inner_single_left, hs]

omit [DecidableEq V] in
/-- Foster's sum rule for any grid, as the rank of the angle-drop map. -/
theorem sum_share_eq_finrank : ∑ e, share N e = finrank ℝ (physicalSpace N) := by
  have hp : LinearMap.IsProj (physicalSpace N)
      ((physicalSpace N).starProjection : EuclideanSpace ℝ E →ₗ[ℝ] EuclideanSpace ℝ E) :=
    ⟨fun x => (physicalSpace N).starProjection_apply_mem x,
      fun x hx => Submodule.starProjection_eq_self_iff.2 hx⟩
  rw [← hp.trace, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun E ℝ)]
  exact sum_congr rfl fun e _ => share_eq_inner N e

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem finrank_physicalSpace [Nonempty V] (h : Connected N) :
    finrank ℝ (physicalSpace N) + 1 = Fintype.card V := by
  have hk : LinearMap.ker (scaledDrop N) = Submodule.span ℝ {fun _ : V => (1 : ℝ)} := by
    ext θ
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro h0
      have hc : ∀ u v, θ u = θ v := by
        intro u v
        induction h u v with
        | rel a b hab =>
          obtain ⟨e, rfl, rfl⟩ := hab
          have := congrArg (fun y : EuclideanSpace ℝ E => y e) h0
          have hs := (Real.sqrt_pos.2 (N.x_pos e)).ne'
          simp only [scaledDrop, LinearMap.coe_mk, AddHom.coe_mk, PiLp.zero_apply,
            div_eq_zero_iff, hs, or_false] at this
          exact sub_eq_zero.1 this
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ i j => exact i.trans j
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨θ v, by funext u; simp [hc u v]⟩
    · rintro ⟨c, rfl⟩
      ext e
      simp [scaledDrop]
  have h1 : finrank ℝ (LinearMap.ker (scaledDrop N)) = 1 := by
    rw [hk]
    refine finrank_span_singleton fun h0 => ?_
    obtain ⟨v⟩ := ‹Nonempty V›
    simpa using congrFun h0 v
  have := (scaledDrop N).finrank_range_add_finrank_ker
  rw [h1, finrank_fintype_fun_eq_card] at this
  exact this

omit [DecidableEq V] in
/-- **Redundancy is conserved.** It equals the number of independent loops for
every choice of positive reactances. -/
theorem redundancy_budget [Nonempty V] (h : Connected N) :
    ∑ e, (1 - share N e) = (Fintype.card E : ℝ) - Fintype.card V + 1 := by
  have h1 := finrank_physicalSpace N h
  have h2 : (finrank ℝ (physicalSpace N) : ℝ) + 1 = Fintype.card V := by exact_mod_cast h1
  rw [sum_sub_distrib, sum_share_eq_finrank]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
  linarith

omit [DecidableEq V] in
/-- Some line has at most the average redundancy. -/
theorem exists_redundancy_le [Nonempty V] [Nonempty E] (h : Connected N) :
    ∃ e, 1 - share N e ≤
      ((Fintype.card E : ℝ) - Fintype.card V + 1) / Fintype.card E := by
  have hm : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  by_contra! hc
  have := sum_lt_sum_of_nonempty (univ_nonempty (α := E)) fun e _ => hc e
  rw [redundancy_budget N h, sum_const, card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hm.ne'] at this
  exact lt_irrefl _ this

/-- **No reactance tuning beats the average.** If no line is a bridge, some
line outage multiplies that line's own energy by at least `m / (m - n + 1)`,
for every physical flow. -/
theorem exists_outage_stress [Nonempty V] [Nonempty E] (h : Connected N)
    (hb : ∀ e, share N e < 1) : ∃ e, ∀ f, Physical N f →
      (Fintype.card E : ℝ) / ((Fintype.card E : ℝ) - Fintype.card V + 1) * (N.x e * f e ^ 2) ≤
        energy N (afterTrip N f e) - energy N f := by
  obtain ⟨e, he⟩ := exists_redundancy_le N h
  refine ⟨e, fun f hf => ?_⟩
  have hr : 0 < 1 - share N e := by linarith [hb e]
  have hm : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  rw [outage_energy N hf (hb e), add_sub_cancel_left, div_eq_inv_mul (N.x e * f e ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (N.x_pos e).le (sq_nonneg _))
  rw [← inv_div]
  exact inv_anti₀ hr he

end EnergyLib.Grid.Kirchhoff
