-- SPDX-License-Identifier: 0BSD
import EnergyLib.Dispatch.Foresight.Price
import MathEconLib.DynamicProgramming.Bellman

/-!
# How much forecast should an operator buy?

An outside client of EnergyLib's exact foresight price and MathEconLib's
Bellman value function. Each period the operator holds `H ≤ N` periods of
foresight. It pays `cost` per period of foresight held, `build` for each one
added, and `penalty` per unit of worst-case miss. Dropping foresight is free.
-/

noncomputable section
namespace ForecastValue

open EnergyLib.Dispatch.Foresight MathEconLib.DynamicProgramming NNReal

variable {N : ℕ}

def problem (N : ℕ) (G p q penalty cost build : ℝ) :
    FiniteDecisionProblem (Fin (N + 1)) (Fin (N + 1)) where
  feasible _ := Finset.univ
  feasible_nonempty _ := Finset.univ_nonempty
  reward s a := -(penalty * price G p q a + cost * a + build * max 0 ((a : ℝ) - s))
  transition _ a := a

/-- Net gain per period from one more period of foresight. -/
def margin (p q penalty cost : ℝ) : ℝ := penalty * ((p + q) / 2) - cost

/-- Running reward with no foresight beyond the present period. -/
def base (G p q penalty : ℝ) : ℝ := -(penalty * ((G - (p + q)) / 2))

theorem reward_eq {G p q penalty cost build : ℝ} (hr : 0 ≤ p + q)
    (hN : (p + q) * (N + 1) ≤ G) (s a : Fin (N + 1)) :
    (problem N G p q penalty cost build).reward s a =
      base G p q penalty + margin p q penalty cost * a - build * max 0 ((a : ℝ) - s) := by
  have ha : (a : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 a.2
  have h := mul_le_mul_of_nonneg_left ha hr
  change -(penalty * price G p q a + _ + _) = _
  rw [price, max_eq_right (by linarith), base, margin]
  ring

variable {G p q penalty cost build : ℝ} {β : ℝ≥0}

/-- A proposed value is the Bellman value if one action is best at each state. -/
theorem value_eq (hβ : β < 1) (v : Fin (N + 1) → ℝ) (act : Fin (N + 1) → Fin (N + 1))
    (hv : ∀ s, (problem N G p q penalty cost build).objective β v s (act s) = v s)
    (hm : ∀ s a, (problem N G p q penalty cost build).objective β v s a ≤ v s) :
    (problem N G p q penalty cost build).valueFunction β hβ = v := by
  refine ((problem N G p q penalty cost build).eq_valueFunction β hβ (funext fun s => ?_)).symm
  rw [(problem N G p q penalty cost build).bellman_eq_of_isMax β v s (Finset.mem_univ (act s))
    fun b _ => by rw [hv]; exact hm s b, hv]

/-- **Build it all.** If the margin repays the financed build cost, the best
plan jumps at once to the longest useful forecast. -/
theorem value_build (hr : 0 ≤ p + q) (hN : (p + q) * (N + 1) ≤ G) (hβ : β < 1)
    (hb : 0 ≤ build) (h : build * (1 - β) ≤ margin p q penalty cost) (s : Fin (N + 1)) :
    (problem N G p q penalty cost build).valueFunction β hβ s =
      (base G p q penalty + margin p q penalty cost * N) / (1 - β) - build * ((N : ℝ) - s) := by
  have hβ' : (0 : ℝ) < 1 - β := sub_pos.2 (by exact_mod_cast hβ)
  have sN : ∀ a : Fin (N + 1), (a : ℝ) ≤ N := fun a => by exact_mod_cast Nat.lt_succ_iff.1 a.2
  refine congrFun (value_eq hβ (fun s : Fin (N + 1) =>
    (base G p q penalty + margin p q penalty cost * N) / (1 - β) - build * ((N : ℝ) - s))
    (fun _ => Fin.last N) (fun s => ?_) fun s a => ?_) s
  · change (problem N G p q penalty cost build).reward s (Fin.last N) + β * _ = _
    rw [reward_eq hr hN]
    simp only [Fin.val_last]
    change _ + β * (_ - build * ((N : ℝ) - ((Fin.last N : Fin (N + 1)) : ℕ))) = _
    rw [Fin.val_last, max_eq_right (by linarith [sN s])]
    field_simp
    ring
  · change (problem N G p q penalty cost build).reward s a + β * (_ - build * ((N : ℝ) - a)) ≤ _
    rw [reward_eq hr hN]
    have e1 := le_max_right 0 ((a : ℝ) - s)
    have e2 := mul_le_mul_of_nonneg_left e1 hb
    have e3 := mul_le_mul_of_nonneg_right h (sub_nonneg.2 (sN a))
    have e4 : (base G p q penalty + margin p q penalty cost * N) / (1 - β) =
        base G p q penalty + margin p q penalty cost * N +
          β * ((base G p q penalty + margin p q penalty cost * N) / (1 - β)) := by
      field_simp
      ring
    linarith

/-- **Keep what you have.** A positive margin too small to repay the financed
build cost leaves existing foresight in place and adds none. -/
theorem value_hold (hr : 0 ≤ p + q) (hN : (p + q) * (N + 1) ≤ G) (hβ : β < 1)
    (h0 : 0 ≤ margin p q penalty cost) (h : margin p q penalty cost ≤ build * (1 - β))
    (s : Fin (N + 1)) :
    (problem N G p q penalty cost build).valueFunction β hβ s =
      (base G p q penalty + margin p q penalty cost * s) / (1 - β) := by
  have hβ' : (0 : ℝ) < 1 - β := sub_pos.2 (by exact_mod_cast hβ)
  have e : ∀ a : ℝ, base G p q penalty + margin p q penalty cost * a +
      β * ((base G p q penalty + margin p q penalty cost * a) / (1 - β)) =
        (base G p q penalty + margin p q penalty cost * a) / (1 - β) := fun a => by
    field_simp
    ring
  refine congrFun (value_eq hβ (fun s : Fin (N + 1) =>
    (base G p q penalty + margin p q penalty cost * s) / (1 - β)) id (fun s => ?_)
      fun s a => ?_) s
  · change (problem N G p q penalty cost build).reward s s + β * _ = _
    rw [reward_eq hr hN, sub_self, max_self, mul_zero, sub_zero]
    exact e s
  · change (problem N G p q penalty cost build).reward s a +
      β * ((base G p q penalty + margin p q penalty cost * a) / (1 - β)) ≤ _
    rw [reward_eq hr hN, sub_add_eq_add_sub, e a, sub_le_iff_le_add, div_le_iff₀ hβ', add_mul,
      div_mul_cancel₀ _ hβ'.ne']
    rcases le_total (a : ℝ) s with hs | hs
    · rw [max_eq_left (by linarith)]
      have := mul_le_mul_of_nonneg_left hs h0
      linarith
    · rw [max_eq_right (by linarith)]
      have := mul_le_mul_of_nonneg_right h (sub_nonneg.2 hs)
      linarith

/-- **Drop it.** A negative margin makes zero foresight best from every state. -/
theorem value_drop (hr : 0 ≤ p + q) (hN : (p + q) * (N + 1) ≤ G) (hβ : β < 1)
    (hb : 0 ≤ build) (h : margin p q penalty cost ≤ 0) (s : Fin (N + 1)) :
    (problem N G p q penalty cost build).valueFunction β hβ s = base G p q penalty / (1 - β) := by
  have hβ' : (0 : ℝ) < 1 - β := sub_pos.2 (by exact_mod_cast hβ)
  have e : base G p q penalty + β * (base G p q penalty / (1 - β)) =
      base G p q penalty / (1 - β) := by
    field_simp
    ring
  refine congrFun (value_eq hβ (fun _ : Fin (N + 1) => base G p q penalty / (1 - β))
    (fun _ => 0) (fun s => ?_) fun s a => ?_) s
  · change (problem N G p q penalty cost build).reward s 0 + β * _ = _
    rw [reward_eq hr hN, max_eq_left (by simp)]
    simpa using e
  · change (problem N G p q penalty cost build).reward s a + β * _ ≤ _
    rw [reward_eq hr hN]
    have e1 := mul_nonneg hb (le_max_left 0 ((a : ℝ) - s))
    have e2 := mul_nonpos_of_nonpos_of_nonneg h (a : ℕ).cast_nonneg
    linarith

end ForecastValue
