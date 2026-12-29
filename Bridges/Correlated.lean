-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.NoisyWarning
public import WaveLib.Seed.Channels
public import MathEconLib.Probability.FinDist.Expect

/-!
# Sharp dependence bounds for a three-copy warning
The law records how many copies failed. No independence or exchangeability
is required for the forward bound. The two summaries are averages over
positions and unordered pairs, respectively.
-/
@[expose] public noncomputable section
namespace EnergyLib.Correlated
open MathEconLib.Probability WaveLib.Channels EnergyLib.NoisyWarning

variable {Ω : Type} [Fintype Ω]

/-- A threshold tie decodes as success for the positive pilot. -/
def failures (g t : ℝ) (x noise : ℕ → ℝ) : Fin 4 :=
  ⟨(if additiveChannel g x noise 0 < t then 1 else 0) +
    (if additiveChannel g x noise 1 < t then 1 else 0) +
    (if additiveChannel g x noise 2 < t then 1 else 0), by split_ifs <;> decide⟩

def channelLaw (μ : FinDist Ω) (g t : ℝ) (x : ℕ → ℝ) (noise : Ω → ℕ → ℝ) :
    FinDist (Fin 4) :=
  FinDist.finMixture μ fun w => FinDist.pure (failures g t x (noise w))

theorem channel_expect (μ : FinDist Ω) (g t : ℝ) (x : ℕ → ℝ) (noise : Ω → ℕ → ℝ)
    (f : Fin 4 → ℝ) :
    (channelLaw μ g t x noise).expect f =
      μ.expect (fun w => f (failures g t x (noise w))) := by
  simp only [channelLaw, FinDist.expect_finMixture, FinDist.expect_pure]

/-- A finite set of additive disturbance traces realizes every count law. -/
def pulses (k : Fin 4) (i : ℕ) : ℝ := if i < k.val then -2 else 0

theorem pulse_count (k : Fin 4) :
    failures 1 0 (fun _ => 1) (pulses k) = k := by
  apply Fin.ext
  fin_cases k <;> norm_num [failures, additiveChannel, pulses]

theorem channel_roundtrip (μ : FinDist (Fin 4)) :
    channelLaw μ 1 0 (fun _ => 1) pulses = μ := by
  simp only [channelLaw, pulse_count, FinDist.finMixture_pure_right]

variable (d : FinDist (Fin 4))

def bit := (d.pmf 1 + 2*d.pmf 2 + 3*d.pmf 3)/3
def pair := (d.pmf 2 + 3*d.pmf 3)/3
def vote := d.pmf 2 + d.pmf 3

theorem vote_expect : d.expect (fun k => if 2 ≤ k.val then (1:ℝ) else 0) = vote d := by
  norm_num [FinDist.expect, Fin.sum_univ_succ, vote]

theorem triple_identity : vote d = 3 * pair d - 2 * d.pmf 3 := by
  unfold vote pair
  ring

variable (b q : ℝ)
def lo := max 0 (2*q-b)
def hi := min q (1-3*b+3*q)
def lower := 3*q - 2*hi b q
def upper := 3*q - 2*lo b q

theorem triple_bounds : d.pmf 3 ∈ Set.Icc (lo (bit d) (pair d)) (hi (bit d) (pair d)) := by
  have hs : d.pmf 0 + (d.pmf 1 + (d.pmf 2 + d.pmf 3)) = 1 := by
    have hn := d.sum_one
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hn
    exact hn
  unfold lo hi bit pair
  refine ⟨max_le (d.nonneg 3) ?_, le_min ?_ ?_⟩
  · linarith [d.nonneg 1]
  · linarith [d.nonneg 2]
  · linarith [d.nonneg 0]

theorem realize (t : ℝ) (ht : t ∈ Set.Icc (lo b q) (hi b q)) :
    ∃ μ : FinDist (Fin 4), bit μ = b ∧ pair μ = q ∧ vote μ = 3*q-2*t := by
  obtain ⟨h0, h1⟩ := max_le_iff.mp ht.1
  obtain ⟨h2, h3⟩ := le_min_iff.mp ht.2
  let f : Fin 4 → ℝ := ![1-3*b+3*q-t, 3*b-6*q+3*t, 3*q-3*t, t]
  have hn : ∀ i, 0 ≤ f i := by
    intro i
    fin_cases i <;> simp [f] <;> linarith
  have hs : ∑ i, f i = 1 := by
    simp [Fin.sum_univ_succ, f]
    ring
  let μ : FinDist (Fin 4) := ⟨f, hn, hs⟩
  refine ⟨μ, ?_, ?_, ?_⟩ <;> norm_num [bit, pair, vote, FinDist.pmf, μ, f] <;> ring

/-- Includes infeasible observations: the interval is then empty. -/
theorem sharp (v : ℝ) :
    (∃ μ : FinDist (Fin 4), bit μ = b ∧ pair μ = q ∧ vote μ = v) ↔
      v ∈ Set.Icc (lower b q) (upper b q) := by
  constructor
  · rintro ⟨μ, rfl, rfl, rfl⟩
    obtain ⟨h, k⟩ := triple_bounds μ
    unfold lower upper
    constructor <;> linarith [triple_identity μ]
  · rintro ⟨h, k⟩
    unfold lower at h
    unfold upper at k
    obtain ⟨μ, hb, hq, hv⟩ := realize b q ((3*q-v)/2) ⟨by linarith, by linarith⟩
    exact ⟨μ, hb, hq, by linarith⟩

/-- Same marginals and same pair measurements, opposite repetition decisions. -/
theorem reversal :
    (∃ μ : FinDist (Fin 4), bit μ = 1/10 ∧ pair μ = 3/50 ∧ vote μ = 3/50) ∧
    (∃ μ : FinDist (Fin 4), bit μ = 1/10 ∧ pair μ = 3/50 ∧ vote μ = 7/50) := by
  constructor <;> apply (sharp _ _ _).mpr <;>
    norm_num [Set.mem_Icc, lower, upper, hi, lo, min_def, max_def]

variable (D H p V s : ℝ)

def bill (v : ℝ) := EnergyLib.NoisyWarning.frontier D H p V (delivered s v)

theorem ordered (hh : 0 ≤ H) (hv : 0 ≤ V) (hs : s ≤ 1/2) :
    Monotone (bill D H p V s) := by
  intro u v huv
  have h : delivered s u ≤ delivered s v := by
    unfold delivered
    linarith [mul_nonneg (show 0 ≤ 1-2*s by linarith) (sub_nonneg.mpr huv)]
  unfold bill EnergyLib.NoisyWarning.frontier
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (mul_le_mul_of_nonneg_right h hv)) hh)

/-- Compare the average single-copy contract against every compatible
three-copy contract. Interpret as optimized investment for error ≤ 1/2. -/
theorem robust_fee (hh : 0 ≤ H) (hv : 0 ≤ V) (hs : s ≤ 1/2)
    (ok : lo b q ≤ hi b q) (price : ℝ) :
    (∀ μ : FinDist (Fin 4), bit μ = b → pair μ = q →
      bill D H p V s (vote μ) + 3*price ≤ bill D H p V s b + price) ↔
      price ≤ (bill D H p V s b - bill D H p V s (upper b q))/2 := by
  constructor
  · intro h
    obtain ⟨μ, hb, hq, he⟩ := realize b q (lo b q) ⟨le_rfl, ok⟩
    have hu := h μ hb hq
    rw [he] at hu
    unfold upper
    linarith
  · intro h μ hb hq
    have hu := ((sharp b q (vote μ)).mp ⟨μ, hb, hq, rfl⟩).2
    linarith [ordered D H p V s hh hv hs hu]

end EnergyLib.Correlated
