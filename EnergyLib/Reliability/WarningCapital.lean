-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.Expansion

/-!
# Capital avoided by reliable outage information

Fix a service target. Equate routing and canonical storage actions whenever
the operator cannot distinguish paths at decision time. All assets are
purchased before the report. No probability distribution is required.
-/
@[expose] public noncomputable section
namespace EnergyLib.WarningCapital
open EnergyLib.Expansion EnergyLib.Recharge EnergyLib.Regional
open EnergyLib.Foundations.Transmission
variable {n m : ℕ}

abbrev History (m : ℕ) := ℕ → Fin m → Fin m → Prop

variable (a : Study n m) (T : ℕ) (q : ℝ)

def action (s : Fin m) (t : ℕ) (i j : Fin n) (z : Design n m) : ℝ × ℝ × ℝ :=
  (z.2 s t i j, accept (station a z s i) 0 t, drain (station a z s i) 0 t)

theorem continuous_action (s : Fin m) (t : ℕ) (i j : Fin n) :
    Continuous (action a s t i j) := by
  have h := inventory a s i t
  simp only [station, localPlan, netInjection] at h
  unfold action
  simp only [accept, gain, drain, margin, station, localPlan, netInjection]
  fun_prop

def Eligible (R : History m) (z : Design n m) : Prop :=
  Works a T z ∧ q ≤ z.1.1 ∧ ∀ t, t < T → ∀ s u, R t s u → ∀ i j,
    action a s t i j z = action a u t i j z

theorem closed_box (R : History m) : IsCompact {z | Eligible a T q R z} := by
  unfold Eligible
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (Expansion.compact a T).inter_right ?_
  refine IsClosed.inter (isClosed_le continuous_const (by fun_prop)) ?_
  exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun s =>
    isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_iInter fun j => isClosed_eq (continuous_action a s t i j)
        (continuous_action a u t i j)

def Optimal (R : History m) (z : Design n m) : Prop :=
  Eligible a T q R z ∧ ∀ y, Eligible a T q R y → spend a z ≤ spend a y

theorem attained {R : History m} (start : ∃ x, Eligible a T q R x) :
    ∃ z, Optimal a T q R z := by
  obtain ⟨z, hz, low⟩ := (closed_box a T q R).exists_isMinOn start (bill a).continuousOn
  exact ⟨z, hz, fun _ hy => low hy⟩

variable {R F : History m}

def Refines (F R : History m) := ∀ t s u, F t s u → R t s u

theorem reuse (h : Refines F R) {x : Design n m} (hx : Eligible a T q R x) :
    Eligible a T q F x :=
  ⟨hx.1, hx.2.1, fun t ht s u he => hx.2.2 t ht s u (h t s u he)⟩

/-- The quote is exact even when investment and operating plans are nonunique. -/
theorem warning_value (h : Refines F R) (start : ∃ x, Eligible a T q R x) :
    ∃ x y, Optimal a T q R x ∧ Optimal a T q F y ∧
      0 ≤ spend a x - spend a y ∧
      (∀ fee : ℝ, (∃ z, Eligible a T q F z ∧ spend a z + fee ≤ spend a x) ↔
        fee ≤ spend a x - spend a y) ∧
      (spend a x - spend a y = 0 ↔ ∃ z, Eligible a T q R z ∧ Optimal a T q F z) := by
  obtain ⟨x, hx⟩ := attained a T q start
  have hxf := reuse a T q h hx.1
  obtain ⟨y, hy⟩ := attained a T q (R := F) ⟨x, hxf⟩
  have le := hy.2 x hxf
  refine ⟨x, y, hx, hy, sub_nonneg.mpr le, ?_, ?_⟩
  · intro fee
    constructor
    · rintro ⟨z, hz, hb⟩
      linarith [hy.2 z hz]
    · intro hf
      exact ⟨y, hy.1, by linarith⟩
  · constructor
    · intro he
      exact ⟨x, hx.1, hxf, fun z hz => by linarith [hy.2 z hz]⟩
    · rintro ⟨z, hz, opt⟩
      linarith [hx.2 z hz, opt.2 y hy.1]

/- Two sites can receive H useful kWh before one is isolated. The warning
arrives before routing. Buy x and y dedicated backup kWh at rates p ≤ r. -/
def Blind (A B H x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ H ∧ A ≤ x+u ∧ B ≤ y+v

def Told (A B H x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ A ≤ x+H ∧ B ≤ y+H

def floorNeed (A H : ℝ) := max 0 (A-H)
def overlap (A B H : ℝ) := max 0 (A+B-H-floorNeed A H-floorNeed B H)

variable (A B H p r : ℝ)

theorem blind_iff (hh : 0 ≤ H) (x y : ℝ) :
    Blind A B H x y ↔ Told A B H x y ∧ A+B-H ≤ x+y := by
  constructor
  · rintro ⟨hx, hy, u, v, hu, hv, h, ha, hb⟩
    exact ⟨⟨hx, hy, by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨hx, hy, ha, hb⟩, h⟩
    refine ⟨hx, hy, max 0 (A-x), max 0 (B-y), le_max_left _ _, le_max_left _ _, ?_,
      by linarith [le_max_right (0:ℝ) (A-x)], by linarith [le_max_right (0:ℝ) (B-y)]⟩
    simp only [max_def]
    split_ifs <;> linarith

theorem told_iff (x y : ℝ) :
    Told A B H x y ↔ floorNeed A H ≤ x ∧ floorNeed B H ≤ y := by
  simp only [Told, floorNeed, max_le_iff]
  constructor
  · rintro ⟨hx, hy, ha, hb⟩
    exact ⟨⟨hx, by linarith⟩, hy, by linarith⟩
  · rintro ⟨⟨hx, ha⟩, hy, hb⟩
    exact ⟨hx, hy, by linarith, by linarith⟩

def informedCost := p * floorNeed A H + r * floorNeed B H

theorem informed_min (hp : 0 ≤ p) (hr : p ≤ r) :
    IsLeast {c : ℝ | ∃ x y, Told A B H x y ∧ c = p*x+r*y} (informedCost A B H p r) := by
  refine ⟨⟨floorNeed A H, floorNeed B H, (told_iff A B H _ _).mpr ⟨le_rfl, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, y, h, rfl⟩
  obtain ⟨hx, hy⟩ := (told_iff A B H x y).mp h
  exact add_le_add (mul_le_mul_of_nonneg_left hx hp) (mul_le_mul_of_nonneg_left hy (hp.trans hr))

theorem blind_min (hh : 0 ≤ H) (hp : 0 ≤ p) (hr : p ≤ r) :
    IsLeast {c : ℝ | ∃ x y, Blind A B H x y ∧ c = p*x+r*y}
      (informedCost A B H p r + p * overlap A B H) := by
  have hn : 0 ≤ overlap A B H := le_max_left _ _
  have hs : A+B-H-floorNeed A H-floorNeed B H ≤ overlap A B H := le_max_right _ _
  constructor
  · refine ⟨floorNeed A H + overlap A B H, floorNeed B H,
      (blind_iff A B H hh _ _).mpr ⟨(told_iff A B H _ _).mpr
        ⟨le_add_of_nonneg_right hn, le_rfl⟩, by linarith⟩, ?_⟩
    unfold informedCost
    ring
  · rintro _ ⟨x, y, h, rfl⟩
    obtain ⟨ht, hb⟩ := (blind_iff A B H hh x y).mp h
    obtain ⟨hx, hy⟩ := (told_iff A B H x y).mp ht
    have hu : overlap A B H ≤ x+y-floorNeed A H-floorNeed B H :=
      max_le (by linarith) (by linarith)
    unfold informedCost
    linarith [mul_le_mul_of_nonneg_left hu hp, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hy)]

theorem fee_iff (hp : 0 ≤ p) (hr : p ≤ r) (fee : ℝ) :
    (∃ x y, Told A B H x y ∧ p*x+r*y+fee ≤ informedCost A B H p r + p * overlap A B H) ↔
      fee ≤ p * overlap A B H := by
  constructor
  · rintro ⟨x, y, h, hb⟩
    have low : informedCost A B H p r ≤ p*x+r*y :=
      (informed_min A B H p r hp hr).2 ⟨x, y, h, rfl⟩
    linarith
  · intro hf
    exact ⟨floorNeed A H, floorNeed B H, (told_iff A B H _ _).mpr ⟨le_rfl, le_rfl⟩, add_le_add le_rfl hf⟩

/-- A tent with a possibly flat top. No warning can replace more than
the smaller load, the prepositioning pool or the remaining combined gap. -/
theorem curve :
    overlap A B H = max 0 (min (min A B) (min H (A+B-H))) := by
  unfold overlap floorNeed
  congr 1
  apply le_antisymm
  · have hA := le_max_right (0:ℝ) (A-H)
    have hB := le_max_right (0:ℝ) (B-H)
    have h0 := le_max_left (0:ℝ) (A-H)
    have h1 := le_max_left (0:ℝ) (B-H)
    exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
  · let w := min (min A B) (min H (A+B-H))
    have h : w ≤ min A B := min_le_left _ _
    have g : w ≤ min H (A+B-H) := min_le_right _ _
    obtain ⟨ha, hb⟩ := le_min_iff.mp h
    obtain ⟨hc, hd⟩ := le_min_iff.mp g
    change w ≤ _
    simp only [max_def]
    split_ifs <;> linarith

theorem peak (ha : 0 ≤ A) (hb : 0 ≤ B) :
    IsGreatest {v : ℝ | ∃ h : ℝ, 0 ≤ h ∧ v = overlap A B h} (min A B) := by
  have hm := le_min ha hb
  constructor
  · refine ⟨A, ha, ?_⟩
    rw [curve, add_sub_cancel_left, min_self, max_eq_right hm]
  · rintro _ ⟨h, _, rfl⟩
    rw [curve]
    exact max_le hm (min_le_left _ _)

/-- More charging capacity can first increase and then erase the warning premium. -/
theorem nonmonotone :
    overlap 8 8 0 = 0 ∧ overlap 8 8 8 = 8 ∧ overlap 8 8 16 = 0 := by
  norm_num [overlap, floorNeed, max_def]

end EnergyLib.WarningCapital
