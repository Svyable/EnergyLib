-- SPDX-License-Identifier: 0BSD
module
public import EnergyLib.Storage.BoxRefill
public import WaveLib.Seed.RedundantDrift
public import AgriLib.WaterIrrigation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact storage premium for a metered irrigation load

The uncertain scale multiplies demand only. The guaranteed refill profile
stays fixed. The planner knows a gain cap G before reading three instruments,
one of which may fail arbitrarily. The two working traces may have different
affine backgrounds. No common binding drawdown interval is assumed.
-/

@[expose] public noncomputable section
namespace EnergyLib.Storage.Irrigation
open WaveLib.Metrics.Drift AgriLib.WaterIrrigation

/-- A supporting affine function at every argument. -/
def Supported (F : ℝ → ℝ) : Prop :=
  ∀ b, ∃ p : ℝ, ∀ a, F b + p * (a - b) ≤ F a

/-- The largest increase over a bounded step occurs at the upper endpoint.
The two supporting slopes need not come from the same time interval. -/
theorem end_step {F : ℝ → ℝ} (mono : Monotone F) (hs : Supported F)
    {a b G δ : ℝ} (hG : 0 ≤ G) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : b ≤ G) (hstep : b - a ≤ δ) :
    F b - F a ≤ F G - F (max 0 (G - δ)) := by
  let u := max 0 (G - δ)
  change F b - F a ≤ F G - F u
  rcases le_total u a with h | h
  · exact sub_le_sub (mono hb) (mono h)
  have hlen : b - a ≤ G - u := by
    rcases le_total (G - δ) 0 with e | e
    · rw [show u = 0 from max_eq_left e]
      linarith
    · rw [show u = G - δ from max_eq_right e]
      linarith
  obtain ⟨q, hq⟩ := hs u
  -- Extend the first step so the two steps have equal length.
  let v := G - u + a
  have ev : F b ≤ F v := mono (by unfold v; linarith)
  obtain ⟨s, hS⟩ := hs v
  rcases le_total s q with le | le
  · have hu : u ≤ G := max_le hG (sub_le_self _ hδ)
    have z := mul_le_mul_of_nonneg_right le (sub_nonneg.mpr hu)
    have w := hS a
    unfold v at w ev
    linarith only [z, w, ev, hq G]
  · have z := mul_le_mul_of_nonneg_right le (sub_nonneg.mpr h)
    have w := hS G
    unfold v at w ev
    linarith only [z, w, ev, hq a]

def cost (n : ℕ) (load refill : ℕ → ℝ) (g : ℝ) :=
  maxDrawdown (surplus (fun k => g * load k) refill) n

/-- The optimizing interval supplies a global supporting line. -/
theorem cost_supported (n : ℕ) (load refill : ℕ → ℝ) :
    Supported (cost n load refill) := by
  let net := fun g : ℝ => surplus (fun k => g * load k) refill
  have cum (g : ℝ) (j : ℕ) :
      cumEnergy (net g) j = cumEnergy refill j - g * cumEnergy load j := by
    simp only [net, surplus, cumEnergy, Finset.sum_sub_distrib, Finset.mul_sum]
  intro b
  obtain ⟨i,j,hij,hj,eq⟩ := maxDrawdown_attained (net b) n
  refine ⟨cumEnergy load j - cumEnergy load i, fun a => ?_⟩
  change maxDrawdown (net b) n + _ ≤ maxDrawdown (net a) n
  have bound := (maxDrawdown_le_iff (net a) n _).mp le_rfl i j hij hj
  rw [eq, cum, cum]
  rw [cum, cum] at bound
  linarith only [bound]

variable {N : ℕ} {t x : Fin N → ℝ} {l r m : Fin N} {ε G W : ℝ}

/-- A trace shared by both endpoints of the last indistinguishable gain interval. -/
theorem common_trace (he : 0 ≤ ε) (hG : 0 ≤ G) (hg : 0 < gap t x l r m)
    (hmax : ∀ i, 0 ≤ gap t x l r i ∧ gap t x l r i ≤ gap t x l r m) :
    ∃ y, Fits t x y ε (max 0 (G - 4 * ε / gap t x l r m)) ∧ Fits t x y ε G := by
  let u := max 0 (G - 4 * ε / gap t x l r m)
  have hu : 0 ≤ u := le_max_left _ _
  have huG : u ≤ G := max_le hG (sub_le_self _ (by positivity))
  have hδ : G - u ≤ 4 * ε / gap t x l r m := by
    have h : G - 4 * ε / gap t x l r m ≤ u := le_max_right _ _
    linarith
  have bounds (i : Fin N) : 0 ≤ (G - u) * gap t x l r i ∧
      (G - u) * gap t x l r i ≤ 4 * ε :=
    ⟨mul_nonneg (sub_nonneg.mpr huG) (hmax i).1,
      (mul_le_mul_of_nonneg_left (hmax i).2 (sub_nonneg.mpr huG)).trans
        ((le_div_iff₀ hg).mp hδ)⟩
  let y := fun i => u * x i + ε - (G - u) * gap t x l r i / 2
  change ∃ z, Fits t x z ε u ∧ Fits t x z ε G
  refine ⟨y, ⟨hu, 0, 0, ?_⟩, ⟨hG, 2 * ε - (G-u) * x l, 2 * ε - (G-u) * x r, ?_⟩⟩
  · intro i
    dsimp only [y]
    exact abs_le.mpr ⟨by linarith only [(bounds i).1, (bounds i).2],
      by linarith only [(bounds i).1, (bounds i).2]⟩
  · intro i
    have e := bounds i
    dsimp only [y, gap] at e ⊢
    rw [abs_le]
    constructor <;> linarith only [e.1, e.2]

def Good (t x : Fin N → ℝ) (ε : ℝ) (a b c : Fin N → ℝ) (g : ℝ) : Prop :=
  (Fits t x a ε g ∧ Fits t x b ε g) ∨ (Fits t x a ε g ∧ Fits t x c ε g) ∨
    (Fits t x b ε g ∧ Fits t x c ε g)

/-- For any increasing supported cost, the exact premium uses just two values. -/
theorem price_iff (F : ℝ → ℝ) (mono : Monotone F) (hs : Supported F)
    (he : 0 ≤ ε) (hG : 0 ≤ G) (hl : t l = 0) (hr : t r = 1)
    (hm : 0 ≤ t m ∧ t m ≤ 1) (hg : 0 < gap t x l r m)
    (hmax : ∀ i, 0 ≤ gap t x l r i ∧ gap t x l r i ≤ gap t x l r m) :
    (∃ f : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ,
      ∀ a b c g, g ≤ G → Good t x ε a b c g → F g ≤ f a b c ∧ f a b c ≤ F g + W) ↔
      F G - F (max 0 (G - 4 * ε / gap t x l r m)) ≤ W := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨y, hy, hz⟩ := common_trace he hG hg hmax
    have h := hf y y y _ (max_le hG (sub_le_self _ (by positivity : 0 ≤ 4 * ε / gap t x l r m)))
      (Or.inl ⟨hy, hy⟩)
    have k := hf y y y G le_rfl (Or.inl ⟨hz, hz⟩)
    linarith
  · intro h
    let R := 2 * ε / gap t x l r m
    obtain ⟨d, hd⟩ := (redundant_iff (R := R) he hl hr hm hg hmax).mpr le_rfl
    refine ⟨fun a b c => F (min G (d a b c + R)), ?_⟩
    intro a b c g hcap ok
    have h0 : 0 ≤ g := by rcases ok with h' | h' | h' <;> exact h'.1.1
    obtain ⟨lo, hi⟩ := abs_le.mp (hd a b c g ok)
    refine ⟨mono (le_min hcap (by linarith)), ?_⟩
    have step : min G (d a b c + R) - g ≤ 4 * ε / gap t x l r m := by
      have e : 4 * ε / gap t x l r m = 2 * R := by unfold R; ring
      linarith [min_le_right G (d a b c + R)]
    have q := end_step mono hs hG (by positivity) h0 (min_le_left G _) step
    linarith

/-- Pump energy per unit scale after effective rain and conveyance losses. -/
def pumpLoad (crop rain : ℕ → ℝ) (delivery density gravity head efficiency : ℝ) (k : ℕ) :=
  pumpEnergy density gravity
    (grossIrrigationDemand (netIrrigationDemand (crop k) (rain k)) delivery) head efficiency

/-- A full-start greedy policy must cover every admissible path. -/
def Covers (n : ℕ) (load refill : ℕ → ℝ) (g C : ℝ) : Prop :=
  ∀ d r : ℕ → ℝ, (∀ k < n, 0 ≤ d k ∧ d k ≤ g * load k) → (∀ k < n, refill k ≤ r k) →
    Supplies n 0 C C d r (fullestRefill d r) (spillState (surplus d r) C 0)

/-- Exact premium above informed minimum capacity for a pump with fixed refill floor.
The physical coefficients and time series are input data. -/
theorem pump_premium_iff (n : ℕ) (crop rain refill : ℕ → ℝ)
    {delivery density gravity head efficiency : ℝ}
    (hd : 0 < delivery) (hρ : 0 ≤ density) (ha : 0 ≤ gravity)
    (hh : 0 ≤ head) (hf : 0 < efficiency) (hrel : ∀ k < n, 0 ≤ refill k)
    (he : 0 ≤ ε) (hG : 0 ≤ G) (hl : t l = 0) (hr : t r = 1)
    (hm : 0 ≤ t m ∧ t m ≤ 1) (hg : 0 < gap t x l r m)
    (hmax : ∀ i, 0 ≤ gap t x l r i ∧ gap t x l r i ≤ gap t x l r m) :
    let L := pumpLoad crop rain delivery density gravity head efficiency
    (∃ f : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ,
      ∀ a b c g, g ≤ G → Good t x ε a b c g →
        Covers n L refill g (f a b c) ∧ ∀ z, Covers n L refill g z → f a b c ≤ z + W) ↔
      cost n L refill G - cost n L refill (max 0 (G - 4 * ε / gap t x l r m)) ≤ W := by
  intro L
  have nn (k : ℕ) : 0 ≤ L k := by
    unfold L pumpLoad pumpEnergy grossIrrigationDemand netIrrigationDemand
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hρ ha)
      (div_nonneg (le_max_left _ _) hd.le)) hh) hf.le
  have mono : Monotone (cost n L refill) := by
    intro a b hab
    unfold cost
    apply maxDrawdown_anti
    intro k _
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hab (nn k))
  have cover (g C : ℝ) (h0 : 0 ≤ g) : Covers n L refill g C ↔ cost n L refill g ≤ C := by
    simpa only [Covers, cost, zero_add] using
      robust_refill_iff n 0 C (fun k => g * L k) refill (fun k _ => mul_nonneg h0 (nn k)) hrel
  rw [← price_iff _ mono (cost_supported n L refill) he hG hl hr hm hg hmax]
  constructor
  · rintro ⟨f, h⟩
    refine ⟨f, fun a b c g hcap ok => ?_⟩
    have h0 : 0 ≤ g := by rcases ok with e | e | e <;> exact e.1.1
    obtain ⟨p,q⟩ := h a b c g hcap ok
    exact ⟨(cover g _ h0).mp p, q _ ((cover g _ h0).mpr le_rfl)⟩
  · rintro ⟨f, h⟩
    refine ⟨f, fun a b c g hcap ok => ?_⟩
    have h0 : 0 ≤ g := by rcases ok with e | e | e <;> exact e.1.1
    obtain ⟨p,q⟩ := h a b c g hcap ok
    exact ⟨(cover g _ h0).mpr p, fun z hz =>
      q.trans (add_le_add ((cover g z h0).mp hz) le_rfl)⟩

end EnergyLib.Storage.Irrigation
