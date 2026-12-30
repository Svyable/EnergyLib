-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Frontier

/-!
# Adaptive grid dispatch after up to k events

One set of events is realized for the entire network. Each event can change
many net demands and remove capacity on many directed arcs at once. The
operator observes this whole set before choosing a new dispatch. On a grid
with time-indexed vertices this means the whole disturbance is known before
the first hour. There is no claim about learning outages mid-dispatch.

Use kW throughout for a single interval, or kWh throughout on a time-expanded
graph. Effects add without clipping. Every admissible set must leave all
ratings nonnegative. The formulas allow signed changes and require no law
for the events. The finite cutoff can differ between cuts.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.Contingencies

open Finset EnergyLib.Reliability.FleetSecurity

variable {ι J : Type*} (d : ι → ℝ) (C : ι → ι → ℝ)
  (shock : J → ι → ℝ) (loss : J → ι → ι → ℝ)

/-- Net needs once every event in F has occurred. -/
def postD (F : Finset J) (i : ι) : ℝ :=
  d i + ∑ j ∈ F, shock j i

/-- Remaining capacity after the same events, including overlapping damage. -/
def postC (F : Finset J) (u i : ι) : ℝ :=
  C u i - ∑ j ∈ F, loss j u i

variable [Fintype ι] [DecidableEq ι]

/-- One event's effect on a cut is its added demand inside the cut plus
its damage to imports. Losses on internal links cancel from this test. -/
def exposure (S : Finset ι) (j : J) : ℝ :=
  (∑ i ∈ S, shock j i) + incoming (loss j) S

theorem incoming_post (F : Finset J) (S : Finset ι) :
    incoming (postC C loss F) S = incoming C S - ∑ j ∈ F, incoming (loss j) S := by
  unfold incoming postC
  simp_rw [Finset.sum_sub_distrib]
  apply congrArg (fun x : ℝ => (∑ i ∈ S, ∑ u ∈ univ \ S, C u i) - x)
  calc
    _ = ∑ i ∈ S, ∑ j ∈ F, ∑ u ∈ univ \ S, loss j u i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The gap of a fixed cut is affine in the realized event indicators. -/
theorem gap_post (F : Finset J) (b : ℝ) (S : Finset ι) :
    gap (postD d shock F) (postC C loss F) b S =
      gap d C b S + ∑ j ∈ F, exposure shock loss S j := by
  have h : (∑ i ∈ S, (postD d shock F i - b)) =
      (∑ i ∈ S, (d i - b)) + ∑ j ∈ F, ∑ i ∈ S, shock j i := by
    calc
      _ = ∑ i ∈ S, ((d i - b) + ∑ j ∈ F, shock j i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold postD
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib]
        exact congrArg (fun x : ℝ => (∑ i ∈ S, (d i - b)) + x) Finset.sum_comm
  unfold gap exposure
  rw [h, incoming_post, Finset.sum_add_distrib]
  ring

variable [Fintype J] (k : ℕ)

/-- An integral event set attaining the worst gap for this cut and a
matching scalar upper bound, even when fewer than k events are harmful. -/
theorem worst_cut_events (b : ℝ) (S : Finset ι) :
    ∃ F : Finset J, ∃ t : ℝ, Certificate (exposure shock loss S) k F t ∧
      (t = 0 ∨ ∃ j, t = exposure shock loss S j) ∧
      gap (postD d shock F) (postC C loss F) b S =
        gap d C b S + thresholdCost (exposure shock loss S) k t ∧
      ∀ G : Finset J, G.card ≤ k →
        gap (postD d shock G) (postC C loss G) b S ≤
          gap (postD d shock F) (postC C loss F) b S := by
  obtain ⟨F, t, hc, ht⟩ := exists_certificate (exposure shock loss S) k
  refine ⟨F, t, hc, ht, ?_, ?_⟩
  · rw [gap_post, loss_eq_threshold (exposure shock loss S) k hc]
  · intro G hG
    rw [gap_post, gap_post, loss_eq_threshold (exposure shock loss S) k hc]
    exact add_le_add le_rfl (loss_le_threshold (exposure shock loss S) k G hG hc.2.1)

/-- All admissible event sets permit redispatch within the shortage budget
iff each cut passes one scalar test. Necessity uses the actual maximizing
event set of that cut. Sufficiency works simultaneously for every cut of
one realized network before the flow is chosen. -/
theorem adaptive_iff (hC : ∀ F : Finset J, F.card ≤ k → 0 ≤ postC C loss F)
    (b limit : ℝ) :
    (∀ F : Finset J, F.card ≤ k → ∃ f,
      Box (postC C loss F) f ∧ excess (postD d shock F) f b ≤ limit) ↔
    ∀ S : Finset ι, ∃ t : ℝ, 0 ≤ t ∧ (t = 0 ∨ ∃ j, t = exposure shock loss S j) ∧
      thresholdCost (exposure shock loss S) k t ≤ limit - gap d C b S := by
  constructor
  · intro h S
    obtain ⟨F, t, hc, ht, he, _⟩ := worst_cut_events d C shock loss k b S
    refine ⟨t, hc.2.1, ht, ?_⟩
    have hb := (budget_iff (postD d shock F) (postC C loss F) (hC F hc.1) b limit).mp
      (h F hc.1) S
    rw [he] at hb
    linarith only [hb]
  · intro h F hF
    apply (budget_iff (postD d shock F) (postC C loss F) (hC F hF) b limit).mpr
    intro S
    obtain ⟨t, ht, _, hb⟩ := h S
    rw [gap_post]
    have hu := loss_le_threshold (exposure shock loss S) k F hF ht
    linarith only [hu, hb]

end EnergyLib.Grid.Contingencies
