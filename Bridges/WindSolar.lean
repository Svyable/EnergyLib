-- SPDX-License-Identifier: 0BSD
import EnergyLib.Reliability.Dependence.Adequacy
import MathEconLib.Probability.FinDist.Coupling

/-!
# Wind and solar laws from MathEconLib

An outside client. Laws are MathEconLib `FinDist` values, joint laws are those
whose two pushforwards match, and shortfall is MathEconLib's event probability.
Its total-variation theorem also covers marginals that are only estimated.
-/

noncomputable section
namespace WindSolar

open Finset EnergyLib.Reliability.Dependence MathEconLib.Probability

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- `J` has wind law `μ` and solar law `ν`. -/
def Couples (μ : FinDist ι) (ν : FinDist κ) (J : FinDist (ι × κ)) : Prop :=
  J.map Prod.fst = μ ∧ J.map Prod.snd = ν

/-- Probability that wind plus solar is strictly short of demand. -/
def lossProbability (J : FinDist (ι × κ)) (w : ι → ℝ) (s : κ → ℝ) (D : ℝ) : ℝ :=
  J.probEvent {x | Short w s D x.1 x.2}

omit [DecidableEq ι] in
theorem masses (μ : FinDist ι) : Masses μ.pmf := ⟨μ.nonneg, μ.sum_one⟩

theorem couples_iff (μ : FinDist ι) (ν : FinDist κ) (J : FinDist (ι × κ)) :
    Couples μ ν J ↔ Joint μ.pmf ν.pmf fun i j => J.pmf (i, j) := by
  have h1 : ∀ i, (J.map Prod.fst).pmf i = ∑ j, J.pmf (i, j) := fun i => by
    rw [FinDist.map_pmf_eq_probEvent, FinDist.probEvent_eq_sum_ite, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun j _ => by simp
  have h2 : ∀ j, (J.map Prod.snd).pmf j = ∑ i, J.pmf (i, j) := fun j => by
    rw [FinDist.map_pmf_eq_probEvent, FinDist.probEvent_eq_sum_ite, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by simp
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun i j => J.nonneg _, fun i => (h1 i).symm, fun j => (h2 j).symm⟩
  · intro h
    exact ⟨FinDist.ext _ _ fun i => (h1 i).trans (h.row i),
      FinDist.ext _ _ fun j => (h2 j).trans (h.col j)⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem lossProbability_eq (J : FinDist (ι × κ)) (w : ι → ℝ) (s : κ → ℝ) (D : ℝ) :
    lossProbability J w s D = eventMass (fun i j => J.pmf (i, j)) (Short w s D) := by
  rw [lossProbability, FinDist.probEvent_eq_sum_ite, Fintype.sum_prod_type]
  rfl

/-- Every table with the right marginals is a MathEconLib law. -/
theorem exists_law {μ : FinDist ι} {ν : FinDist κ} {P : ι → κ → ℝ} (h : Joint μ.pmf ν.pmf P) :
    ∃ J, Couples μ ν J ∧ (fun i j => J.pmf (i, j)) = P := by
  let J : FinDist (ι × κ) := ⟨fun x => P x.1 x.2, fun x => h.nonneg _ _, by
    rw [Fintype.sum_prod_type]; exact h.total (masses μ)⟩
  exact ⟨J, (couples_iff μ ν J).2 h, rfl⟩

variable [Nonempty ι] (μ : FinDist ι) (ν : FinDist κ) (w : ι → ℝ) (s : κ → ℝ) (D : ℝ)

/-- **Largest loss-of-load probability** over all joint laws, attained. -/
theorem worst_loss : IsGreatest {p | ∃ J, Couples μ ν J ∧ lossProbability J w s D = p}
    (worst μ.pmf ν.pmf w (Short w s D)) := by
  obtain ⟨⟨P, hP, h⟩, hle⟩ := worst_isGreatest (masses μ) (masses ν) (downward_short w s D)
  obtain ⟨J, hJ, rfl⟩ := exists_law hP
  refine ⟨⟨J, hJ, (lossProbability_eq J w s D).trans h⟩, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  exact hle ⟨_, (couples_iff μ ν K).1 hK, (lossProbability_eq K w s D).symm⟩

/-- **Smallest loss-of-load probability** over all joint laws, attained. -/
theorem best_loss : IsLeast {p | ∃ J, Couples μ ν J ∧ lossProbability J w s D = p}
    (1 - worst μ.pmf ν.pmf (-w) fun i j => ¬ Short w s D i j) := by
  obtain ⟨⟨P, hP, h⟩, hle⟩ := best_isLeast (masses μ) (masses ν) (downward_short w s D)
  obtain ⟨J, hJ, rfl⟩ := exists_law hP
  refine ⟨⟨J, hJ, (lossProbability_eq J w s D).trans h⟩, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  exact hle ⟨_, (couples_iff μ ν K).1 hK, (lossProbability_eq K w s D).symm⟩

/-- **Design rule.** A study that assumes independence and reports at most
`ε ^ 2 / 2` guarantees `ε` whatever the true dependence. -/
theorem design_rule {μ ν w s D} {I J : FinDist (ι × κ)}
    (hI : ∀ i j, I.pmf (i, j) = μ.pmf i * ν.pmf j) (hJ : Couples μ ν J) {ε : ℝ} (hε : 0 ≤ ε)
    (h : lossProbability I w s D ≤ ε ^ 2 / 2) : lossProbability J w s D ≤ ε := by
  rw [lossProbability_eq] at h ⊢
  simp_rw [hI] at h
  exact robust_of_independent (masses μ) (masses ν) (downward_short w s D) hε h
    ((couples_iff μ ν J).1 hJ)

omit [DecidableEq ι] [Nonempty ι] in
theorem sum_ite_sub_le_tv (p q : FinDist ι) (e : ι → Prop) [DecidablePred e] :
    (∑ i, if e i then p.pmf i else 0) ≤ (∑ i, if e i then q.pmf i else 0) + p.tv q := by
  have h := (le_abs_self _).trans (p.abs_expect_sub_le_tv q (fun i => if e i then (1 : ℝ) else 0)
    (fun i => by split_ifs <;> norm_num) fun i => by split_ifs <;> norm_num)
  simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  exact sub_le_iff_le_add'.1 h

/-- **Estimated marginals.** If the recorded laws are within total variation
`δ` and `η` of the true ones, the worst case moves by at most `δ + η`. -/
theorem worst_loss_estimated {μ ν w s D} {μ' : FinDist ι} {ν' : FinDist κ}
    {J : FinDist (ι × κ)} (hJ : Couples μ' ν' J) :
    lossProbability J w s D ≤ worst μ.pmf ν.pmf w (Short w s D) + (μ'.tv μ + ν'.tv ν) := by
  have t1 : 0 ≤ μ'.tv μ := by
    unfold FinDist.tv; exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two
  have t2 : 0 ≤ ν'.tv ν := by
    unfold FinDist.tv; exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two
  refine ((worst_loss μ' ν' w s D).2 ⟨J, hJ, rfl⟩).trans ?_
  rw [← sub_le_iff_le_add]
  have top : worst μ'.pmf ν'.pmf w (Short w s D) ≤ 1 := min_le_left _ _
  refine le_min (by linarith) (le_inf' _ _ fun i _ => ?_)
  have h := worst_le_cut (a := μ'.pmf) (b := ν'.pmf) (w := w) (A := Short w s D) i
  have h1 := sum_ite_sub_le_tv μ' μ fun k => w k < w i
  have h2 := sum_ite_sub_le_tv ν' ν fun j => Short w s D i j
  unfold cut at h ⊢
  linarith

end WindSolar
