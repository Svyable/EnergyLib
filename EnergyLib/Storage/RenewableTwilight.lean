-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.RenewableExample
public import EnergyLib.Storage.RenewableJoint

/-!
# Joint generation, storage and site decisions on the twilight profiles

For a fixed site count the cost on the sloping part of the feasible boundary
is quadratic. Clipping its vertex to the two breakpoints gives a unique
design. Even strict optimality in each of two separate decisions can miss
a cheaper joint design. The prices and profiles below are synthetic.
-/

@[expose] public section

namespace EnergyLib.Storage

noncomputable section

/-- Plant size at linear price `p`, storage price `q` and quadratic coefficient `a`. -/
def twilightPlant (p q a : ℝ) : ℝ :=
  min 1 (max (3 / 4) ((2 * q - p) / (2 * a)))

/-- The candidate supplies every order of the two day types. -/
theorem twilightPlant_feasible (p q a : ℝ) :
    let z := twilightPlant p q a
    0 ≤ z ∧ AllOrders 3 0 (4 - 2 * z) (fun _ => steadyDemand) (plantOutput twilightYield z) := by
  intro z
  have hl : 3 / 4 ≤ z := le_min (by norm_num) (le_max_left _ _)
  have hu : z ≤ 1 := min_le_left _ _
  have hz : 0 ≤ z := by linarith
  refine ⟨hz, (twilight_iff _ _ hz).mpr ?_⟩
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem twilight_support {p q a x B : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a)
    (hd : 3 ≤ 4 * x) (hb : 2 ≤ B) (hw : 4 ≤ 2 * x + B) :
    let z := twilightPlant p q a
    0 ≤ (p + 2 * a * z) * (x - z) + q * (B - (4 - 2 * z)) := by
  have hden : 0 < 2 * a := by positivity
  have hwin : 0 ≤ q * (B + 2 * x - 4) := mul_nonneg hq.le (by linarith)
  dsimp only [twilightPlant]
  rcases le_total ((2 * q - p) / (2 * a)) (3 / 4) with hl | hl
  · rw [max_eq_left hl, min_eq_right (by norm_num : (3 / 4 : ℝ) ≤ 1)]
    have hdif : 0 ≤ (p + 2 * a * (3 / 4) - 2 * q) * (x - 3 / 4) :=
      mul_nonneg (by linarith only [(div_le_iff₀ hden).mp hl]) (by linarith)
    linarith only [hwin, hdif]
  rw [max_eq_right hl]
  rcases le_total ((2 * q - p) / (2 * a)) 1 with hu | hu
  · rw [min_eq_right hu]
    have he : p + 2 * a * ((2 * q - p) / (2 * a)) = 2 * q := by
      linarith only [div_mul_cancel₀ (2 * q - p) hden.ne']
    rw [he]
    linarith only [hwin]
  rw [min_eq_left hu]
  rcases le_total x 1 with hx | hx
  · have hdif : 0 ≤ (p + 2 * a - 2 * q) * (x - 1) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith only [(le_div_iff₀ hden).mp hu]) (by linarith)
    linarith only [hwin, hdif]
  · exact add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg hq.le (by linarith))

/-- At fixed site count, the extra cost covers a quadratic penalty for missing
the optimal plant size, including when the vertex lies outside the interval. -/
theorem twilight_balanced_gap {p s r q f x B : ℝ} {n : ℕ} (_hn : 0 < n)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < s + r / n) (hx : 0 ≤ x)
    (h : AllOrders 3 0 B (fun _ => steadyDemand) (plantOutput twilightYield x)) :
    let z := twilightPlant p q (s + r / n)
    balancedCost p s r q f n z (4 - 2 * z) + (s + r / n) * (x - z) ^ 2 ≤
      balancedCost p s r q f n x B := by
  obtain ⟨hd, hb, hw⟩ := (twilight_iff x B hx).mp h
  dsimp only [balancedCost]
  linarith only [twilight_support hp hq ha hd hb hw]

/-- Only the clipped vertex with its minimum store can meet the optimal cost. -/
theorem twilight_balanced_iff {p s r q f x B : ℝ} {n : ℕ} (hn : 0 < n)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < s + r / n) (hx : 0 ≤ x)
    (h : AllOrders 3 0 B (fun _ => steadyDemand) (plantOutput twilightYield x)) :
    let z := twilightPlant p q (s + r / n)
    balancedCost p s r q f n x B ≤ balancedCost p s r q f n z (4 - 2 * z) ↔
      x = z ∧ B = 4 - 2 * z := by
  intro z
  constructor
  · intro hc
    have hgap := twilight_balanced_gap (f := f) hn hp hq ha hx h
    have hxz : x = z := by
      by_contra hne
      have hpos : 0 < (s + r / n) * (x - z) ^ 2 :=
        mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith only [hgap, hc, hpos]
    subst x
    have hw := ((twilight_iff z B hx).mp h).2.2
    refine ⟨rfl, le_antisymm ?_ (by linarith)⟩
    apply le_of_mul_le_mul_left _ hq
    unfold balancedCost at hc
    linarith only [hc]
  · rintro ⟨rfl, rfl⟩
    exact le_rfl

/-- At two sites only the design (1, 2) fits the budget of 21. At those
sizes every other site count costs strictly more. Changing both decisions
together still buys service in every order for 83/4. -/
theorem twilight_separate_optima_fail :
    AllOrders 3 0 2 (fun _ => steadyDemand) (plantOutput twilightYield 1) ∧
    balancedCost 1 0 8 5 3 2 1 2 = 21 ∧
    (∀ x B : ℝ, 0 ≤ x →
      AllOrders 3 0 B (fun _ => steadyDemand) (plantOutput twilightYield x) →
      (balancedCost 1 0 8 5 3 2 x B ≤ 21 ↔ x = 1 ∧ B = 2)) ∧
    (∀ m : ℕ, 0 < m → m ≠ 2 → 21 < balancedCost 1 0 8 5 3 m 1 2) ∧
    AllOrders 3 0 (5 / 2) (fun _ => steadyDemand) (plantOutput twilightYield (3 / 4)) ∧
    balancedCost 1 0 8 5 3 1 (3 / 4) (5 / 2) = 83 / 4 ∧ (83 / 4 : ℝ) < 21 := by
  refine ⟨?_, by norm_num [balancedCost], ?_, ?_, ?_, by norm_num [balancedCost], by norm_num⟩
  · rw [twilight_iff _ _ (by norm_num)]
    norm_num
  · intro x B hx h
    have opt := twilight_balanced_iff (p := 1) (s := 0) (r := 8) (q := 5) (f := 3) (n := 2)
      (by decide) (by norm_num) (by norm_num) (by norm_num) hx h
    norm_num [twilightPlant, min_def, max_def, balancedCost] at opt ⊢
    exact opt
  · intro m hm hne
    -- The endpoint fees support the same site count. At an interior fee
    -- a change in either direction becomes strictly more expensive.
    have test (f : ℝ) (hl : 2 ≤ f) (hu : f ≤ 4) :
        balancedCost 1 0 8 5 f 2 1 2 ≤ balancedCost 1 0 8 5 f m 1 2 := by
      refine (balancedCost_count_iff (by decide) (by norm_num) (by linarith)).mpr ?_ m hm
      norm_num
      constructor <;> linarith
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (m : ℝ) < 2 := by exact_mod_cast h
      have ht := test 4 (by norm_num) le_rfl
      norm_num [balancedCost] at ht ⊢
      linarith only [ht, h']
    · have h' : 2 < (m : ℝ) := by exact_mod_cast h
      have ht := test 2 le_rfl (by norm_num)
      norm_num [balancedCost] at ht ⊢
      linarith only [ht, h']
  · rw [twilight_iff _ _ (by norm_num)]
    norm_num

/-- The cheaper witness above is globally optimal over every positive number
of sites, every nonnegative allocation, and every battery size. -/
theorem twilight_joint_budget_iff (K : ℝ) :
    (∃ n : ℕ, 0 < n ∧ ∃ (z : Fin n → ℝ) (B : ℝ), (∀ i, 0 ≤ z i) ∧
      AllOrders 3 0 B (fun _ => steadyDemand) (plantOutput twilightYield (∑ i, z i)) ∧
      siteCost 1 0 8 5 3 z B ≤ K) ↔ 83 / 4 ≤ K := by
  have witness := twilight_separate_optima_fail.2.2.2.2
  have hd : ∀ _ : Bool, ∀ j, j < 3 → 0 ≤ steadyDemand j := by
    intros
    norm_num [steadyDemand]
  have hg : ∀ i j, j < 3 → 0 ≤ twilightYield i j := by
    intro i j _
    unfold twilightYield
    split_ifs <;> norm_num
  constructor
  · rintro ⟨n, hn, z, B, hz, hZ, hK⟩
    rw [← witness.2.1]
    refine le_trans ((siteCost_global_iff_neighbors (by decide) hd hg (by norm_num)
      (by norm_num) (by decide) (by norm_num) witness.1).mpr ?_ n hn z B hz hZ) hK
    intro k hk htop _ y C hy hY
    have ha : 0 < (0 : ℝ) + 8 / k := by positivity
    have gap := twilight_balanced_gap (p := 1) (q := 5) (f := 3) hk (by norm_num)
      (by norm_num) ha hy hY
    refine le_trans ?_ (le_trans (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))) gap)
    interval_cases k <;> norm_num [twilightPlant, balancedCost, min_def, max_def]
  · intro hK
    obtain ⟨hp, ht, he⟩ := equalSites_attain (p := 1) (s := 0) (r := 8)
      (q := 5) (f := 3) (B := 5 / 2) (by decide : 0 < 1) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    refine ⟨1, by decide, fun _ => (3 / 4) / (↑(1 : ℕ) : ℝ), 5 / 2, hp, ?_, ?_⟩
    · rw [ht]
      exact witness.1
    · rw [he, witness.2.1]
      exact hK

end
end EnergyLib.Storage
