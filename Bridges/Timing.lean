-- SPDX-License-Identifier: 0BSD
module

public import OddVote

/-!
# When is a more accurate report worth waiting for?

Two equiprobable sites, symmetric errors. Slot capacity is in usable kWh.
The West allocation is common before decoding, report-dependent afterwards.
East gets the remainder. The two slot vectors can encode any split at decode.
-/
@[expose] public noncomputable section
namespace EnergyLib.Timing
open EnergyLib.NoisyWarning EnergyLib.OddVote

variable {N : ℕ}

structure Plan (N : ℕ) where
  x : ℝ
  y : ℝ
  prior : Fin N → ℝ
  west : Fin N → ℝ
  east : Fin N → ℝ

def sumK (a : Fin N → ℝ) := ∑ i, a i

def Fits (c a : Fin N → ℝ) := ∀ i, 0 ≤ a i ∧ a i ≤ c i

theorem totals {c a : Fin N → ℝ} (h : Fits c a) :
    0 ≤ sumK a ∧ sumK a ≤ sumK c :=
  ⟨Finset.sum_nonneg fun i _ => (h i).1, Finset.sum_le_sum fun i _ => (h i).2⟩

variable (D p V : ℝ) (a f : Fin N → ℝ)

def Feasible (z : Plan N) : Prop :=
  0 ≤ z.x ∧ 0 ≤ z.y ∧ Fits a z.prior ∧ Fits f z.west ∧ Fits f z.east

def spend (e : ℝ) (z : Plan N) :=
  cost D (sumK f) p V e (z.x + sumK z.prior) (z.y + (sumK a - sumK z.prior))
    (sumK z.west) (sumK z.east) - p * sumK a

def price (e : ℝ) :=
  EnergyLib.NoisyWarning.frontier D (sumK f) p V e - p * sumK a

theorem floor_price (hp : 0 ≤ p) (hv : 2*p ≤ V) {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) (1/2))
    {z : Plan N} (hz : Feasible a f z) :
    price D p V a f e ≤ spend D p V a f e z := by
  obtain ⟨hx, hy, hc, hu, hw⟩ := hz
  exact sub_le_sub (lower D (sumK f) p V e hp hv he.1 he.2
    ⟨add_nonneg hx (totals hc).1, add_nonneg hy (sub_nonneg.mpr (totals hc).2),
      (totals hu).1, (totals hu).2, (totals hw).1, (totals hw).2⟩) le_rfl

/-- Choose once, before nature selects a compatible channel law. -/
theorem attain (hp : 0 ≤ p) (hv : 2*p ≤ V) (ha : ∀ i, 0 ≤ a i)
    (hf : ∀ i, 0 ≤ f i) (hd : sumK a + sumK f ≤ D) (e : ℝ) :
    ∃ z, Feasible a f z ∧ ∀ r : ℝ, r ≤ e →
      spend D p V a f r z ≤ price D p V a f e := by
  have ca : Fits a a := fun i => ⟨ha i, le_rfl⟩
  have cf : Fits f f := fun i => ⟨hf i, le_rfl⟩
  have A := (totals ca).1
  have F := (totals cf).1
  have X : D - (sumK a + sumK f) + sumK a = D - sumK f := by ring
  rcases le_total p (e*V) with h | h
  · refine ⟨⟨D-(sumK a + sumK f), D, a, f, f⟩,
      ⟨by linarith, by linarith, ca, cf, cf⟩, ?_⟩
    intro r _
    simp only [spend, price, X, sub_self, add_zero]
    unfold cost rightGap wrongGap EnergyLib.NoisyWarning.frontier
    rw [min_eq_left h, show D-(D-sumK f)-sumK f = 0 by ring,
      show D-D-(sumK f-sumK f) = 0 by ring, max_self]
    exact le_of_eq (by ring)
  · refine ⟨⟨D-(sumK a + sumK f), D-sumK f, a, f, fun _ => 0⟩,
      ⟨by linarith, by linarith, ca, cf, fun i => ⟨le_rfl, hf i⟩⟩, ?_⟩
    intro r hr
    have Z : sumK (fun _ : Fin N => 0) = 0 := by simp [sumK]
    simp only [spend, price, X, Z, sub_self, add_zero]
    unfold cost rightGap wrongGap EnergyLib.NoisyWarning.frontier
    rw [min_eq_right h, show D-(D-sumK f)-sumK f = 0 by ring,
      show D-(D-sumK f)-(sumK f-0) = 0 by ring,
      show D-(D-sumK f)-0 = sumK f by ring,
      show D-(D-sumK f)-(sumK f-sumK f) = sumK f by ring, max_self, max_eq_right F]
    linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr (show 0 ≤ V by linarith)) F]

theorem option_value (e : ℝ) :
    p*(2*D-(sumK a + sumK f)) - price D p V a f e =
      sumK f * max 0 (p-e*V) := by
  unfold price EnergyLib.NoisyWarning.frontier
  rcases le_total p (e*V) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring

structure Contract where
  listen : ℕ
  k : ℕ
  sensor : ℝ
  fee : ℝ

variable (cap : Fin N → ℝ) (b q : ℝ)

def decode (o : Contract) := o.listen + (2*o.k+1)
def early (o : Contract) (i : Fin N) := if i.val < decode o then cap i else 0
def late (o : Contract) (i : Fin N) := if i.val < decode o then 0 else cap i

theorem split_capacity (o : Contract) :
    sumK (early cap o) + sumK (late cap o) = sumK cap := by
  unfold sumK
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold early late
  split <;> simp

def Valid (horizon : ℕ) (o : Contract) :=
  decode o ≤ horizon ∧ o.sensor ∈ Set.Icc (0:ℝ) (1/2) ∧ Possible o.k b q

def expected (o : Contract) (z : Plan N) (x : Count o.k → ℝ) :=
  spend D p V (early cap o) (late cap o) (delivered o.sensor (dotProduct (loss o.k) x)) z + o.fee

def premium (o : Contract) :=
  price D p V (early cap o) (late cap o) (delivered o.sensor (worst o.k b q)) + o.fee

theorem saddle (hp : 0 ≤ p) (hv : 2*p ≤ V) (hc : ∀ i, 0 ≤ cap i)
    (hd : sumK cap ≤ D) (hb : b ≤ 1/4) (o : Contract) (ho : Valid b q N o) :
    (∃ z, Feasible (early cap o) (late cap o) z ∧
      ∀ x, Law o.k b q x → expected D p V cap o z x ≤ premium D p V cap b q o) ∧
    (∃ x, Law o.k b q x ∧ ∀ z, Feasible (early cap o) (late cap o) z →
      premium D p V cap b q o ≤ expected D p V cap o z x) := by
  obtain ⟨_, ⟨hs, ht⟩, ok⟩ := ho
  obtain ⟨x, _, hx, _, eq, _, top⟩ := sharp o.k b q ok
  have mono : Monotone (delivered o.sensor) := by
    intro u v h
    unfold delivered
    linarith [mul_nonneg (show 0 ≤ 1-2*o.sensor by linarith) (sub_nonneg.mpr h)]
  obtain ⟨hl, hu⟩ := safe_error o.k b q ok hb
  have he : delivered o.sensor (worst o.k b q) ∈ Set.Icc (0:ℝ) (1/2) := by
    constructor
    · exact le_trans (by simpa [delivered] using hs : 0 ≤ delivered o.sensor 0) (mono hl)
    · exact le_trans (mono hu) (by unfold delivered; linarith)
  have ha : ∀ i, 0 ≤ early cap o i := fun i => by unfold early; split <;> simp [hc i]
  have hf : ∀ i, 0 ≤ late cap o i := fun i => by unfold late; split <;> simp [hc i]
  obtain ⟨z, hz, good⟩ := attain D p V _ _ hp hv ha hf
    ((split_capacity cap o).trans_le hd) (delivered o.sensor (worst o.k b q))
  refine ⟨⟨z, hz, fun y hy => add_le_add (good _ (mono (top y hy))) le_rfl⟩,
    ⟨x, hx, ?_⟩⟩
  intro w hw
  unfold expected
  rw [← eq]
  exact add_le_add (floor_price D p V _ _ hp hv he hw) le_rfl

/-- Simultaneous optimization over all admissible durations and copy counts
in a nonempty finite menu, and a continuum of batteries and transfers. -/
theorem joint (hp : 0 ≤ p) (hv : 2*p ≤ V) (hc : ∀ i, 0 ≤ cap i)
    (hd : sumK cap ≤ D) (hb : b ≤ 1/4) (menu : Finset Contract)
    (hm : menu.Nonempty) (ok : ∀ o ∈ menu, Valid b q N o) :
    ∃ o ∈ menu, ∃ z, Feasible (early cap o) (late cap o) z ∧
      (∀ x, Law o.k b q x → expected D p V cap o z x ≤ premium D p V cap b q o) ∧
      ∀ j ∈ menu, ∃ y, Law j.k b q y ∧ ∀ w, Feasible (early cap j) (late cap j) w →
        premium D p V cap b q o ≤ expected D p V cap j w y := by
  classical
  obtain ⟨o, ho, least⟩ := Finset.exists_min_image menu (premium D p V cap b q) hm
  have aux := saddle D p V cap b q hp hv hc hd hb
  obtain ⟨z, hz, bound⟩ := (aux o (ok o ho)).1
  refine ⟨o, ho, z, hz, bound, ?_⟩
  intro j hj
  obtain ⟨y, hy, bad⟩ := (aux j (ok j hj)).2
  exact ⟨y, hy, fun w hw => (least j hj).trans (bad w hw)⟩

/-- For a fixed physical window, compare fees against the remaining
rerouting opportunity for each candidate, even with different decode times. -/
theorem wait_iff (o u : Contract) :
    premium D p V cap b q u ≤ premium D p V cap b q o ↔
      u.fee - o.fee ≤
        sumK (late cap u) * max 0 (p-delivered u.sensor (worst u.k b q)*V) -
        sumK (late cap o) * max 0 (p-delivered o.sensor (worst o.k b q)*V) := by
  have gain (j : Contract) := option_value D p V (early cap j) (late cap j)
    (delivered j.sensor (worst j.k b q))
  have hu := gain u
  have ho := gain o
  rw [split_capacity] at hu ho
  unfold premium
  constructor <;> intro h <;> linarith only [hu, ho, h]

/-- At the deadline even a perfect forecast cannot displace backup. -/
theorem expired (o : Contract) (h : N ≤ decode o) (e : ℝ) :
    price D p V (early cap o) (late cap o) e = p*(2*D-sumK cap) := by
  have z : sumK (late cap o) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_left (lt_of_lt_of_le i.isLt h)
  have g := option_value D p V (early cap o) (late cap o) e
  rw [split_capacity, z, zero_mul] at g
  exact (sub_eq_zero.mp g).symm

/-- A perfect but expired report loses even with zero fees. Two aggregate
blocks represent the common and adaptive portions of an 8 kWh window. -/
theorem reversal :
    price 8 100 500 (fun _ : Fin 1 => 8/3) (fun _ => 16/3) (3/25) + 40 = 1880/3 ∧
    price 8 100 500 (fun _ : Fin 1 => 8) (fun _ => 0) 0 = 800 ∧
    (1880:ℝ)/3 < 800 := by
  norm_num [price, EnergyLib.NoisyWarning.frontier, sumK, min_def]

end EnergyLib.Timing
