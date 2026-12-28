-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.Regional

/-!
# Advance line warnings and nonanticipative regional retirement

The fleet is fixed before the path is known. At interval t operators observe all
current local inputs and the directed line ratings through t + lead, truncated
to the modeled horizon. Lead counts intervals, not clock hours.
-/
@[expose] public section
namespace EnergyLib.Warnings
open EnergyLib.Regional EnergyLib.Recharge
open EnergyLib.Foundations.StorageOperations EnergyLib.Foundations.Transmission
noncomputable section

variable {n m : ℕ} (g : Grid n m) (T lead : ℕ)

/-- All static equipment and the physical inputs observed so far coincide. -/
def Observed (p q : Plan) (t : ℕ) : Prop :=
  p.firm = q.firm ∧ p.input = q.input ∧ p.output = q.output ∧
  p.capacity = q.capacity ∧ p.initial = q.initial ∧ p.reserve = q.reserve ∧
  p.chargeEff = q.chargeEff ∧ p.dischargeEff = q.dischargeEff ∧
  ∀ k ≤ t, p.demand k = q.demand k ∧ p.renewable k = q.renewable k ∧
    p.hours k = q.hours k ∧ p.retain k = q.retain k

def Same (t : ℕ) (s u : Fin m) : Prop :=
  (∀ k < T, k ≤ t + lead → g.line s k = g.line u k) ∧
  ∀ i, Observed (g.plan s i) (g.plan u i) t

def Causal (z : Choice n m) : Prop :=
  ∀ t < T, ∀ s u, Same g T lead t s u → z.2 s t = z.2 u t

def Safe (z : Choice n m) : Prop := Works g T z ∧ Causal g T lead z

def Optimum (b : ℝ) : Prop :=
  IsGreatest {x | ∃ z, Safe g T lead z ∧ total z = x} b

theorem history_prefix {k t : ℕ} {s u : Fin m} (e : Same g T lead t s u) (hk : k ≤ t) :
    Same g T lead k s u := by
  refine ⟨fun j hj h => e.1 j hj (by omega), fun i => ?_⟩
  obtain ⟨a,b,c,d,f,l,x,y,w⟩ := e.2 i
  exact ⟨a,b,c,d,f,l,x,y,fun j hj => w j (hj.trans hk)⟩

/-- The jointly chosen transfer policy induces actual causal battery dispatch. -/
theorem dispatch_agrees {z : Choice n m} (hz : Safe g T lead z)
    {t : ℕ} (ht : t < T) {s u : Fin m} (e : Same g T lead t s u) (i : Fin n) :
    let p := localPlan g z.2 s i
    let q := localPlan g z.2 u i
    let r := z.1 i
    Dispatch p T r (stock p r) (accept p r) ∧
    stock p r t = stock q r t ∧ accept p r t = accept q r t ∧
    drain p r t = drain q r t := by
  dsimp only
  obtain ⟨a,b,_,d,f,_,x,y,w⟩ := e.2 i
  have step (k : ℕ) (hk : k ≤ t) :
      gain (localPlan g z.2 s i) (z.1 i) k = gain (localPlan g z.2 u i) (z.1 i) k ∧
      drain (localPlan g z.2 s i) (z.1 i) k = drain (localPlan g z.2 u i) (z.1 i) k := by
    obtain ⟨load,gen,time,_⟩ := w k hk
    have flow := hz.2 k (lt_of_le_of_lt hk ht) s u (history_prefix g T lead e hk)
    simp only [gain, drain, margin, localPlan, a, b, x, y, flow, load, gen, time, and_self]
  have eq (k : ℕ) (hk : k ≤ t) :
      stock (localPlan g z.2 s i) (z.1 i) k = stock (localPlan g z.2 u i) (z.1 i) k := by
    induction k with
    | zero => exact f
    | succ k ih =>
      have h : k ≤ t := by omega
      have ret : (localPlan g z.2 s i).retain k = (localPlan g z.2 u i).retain k :=
        (w k h).2.2.2
      have cap : (localPlan g z.2 s i).capacity = (localPlan g z.2 u i).capacity := d
      rw [stock, stock, ih h, ret, cap, (step k h).1, (step k h).2]
  have valid := local_valid g z.2 s i
  refine ⟨realize valid ((feasible_iff valid).mp (hz.1.2 s i)).2.2,
    eq t le_rfl, ?_, (step t le_rfl).2⟩
  have ret : (localPlan g z.2 s i).retain t = (localPlan g z.2 u i).retain t :=
    (w t le_rfl).2.2.2
  have cap : (localPlan g z.2 s i).capacity = (localPlan g z.2 u i).capacity := d
  unfold accept
  rw [eq t le_rfl, ret, cap, (step t le_rfl).1, (step t le_rfl).2]

theorem compact_safe : IsCompact {z | Safe g T lead z} := by
  have closed : IsClosed {z | Causal g T lead z} := by
    simp only [Causal, Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun s =>
      isClosed_iInter fun u => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
  exact (compact_choices g T).inter_right closed

theorem optimal_interval (h : ∃ z, Safe g T lead z) :
    ∃ b, Optimum g T lead b ∧ ∀ x, (∃ z, Safe g T lead z ∧ total z = x) ↔ 0 ≤ x ∧ x ≤ b := by
  have c : Continuous (total (n := n) (m := m)) := by unfold total; fun_prop
  obtain ⟨z, hz, top⟩ := (compact_safe g T lead).exists_isMaxOn h c.continuousOn
  have upper : ∀ x ∈ {x | ∃ w, Safe g T lead w ∧ total w = x}, x ≤ total z := by
    rintro _ ⟨w, hw, rfl⟩
    exact top hw
  refine ⟨total z, ⟨⟨z, hz, rfl⟩, fun _ hx => upper _ hx⟩, fun b => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨Finset.sum_nonneg fun i _ => hw.1.1.1.1 i, top hw⟩
  · rintro ⟨hb, ht⟩
    by_cases he : total z = 0
    · exact ⟨z, hz, by linarith⟩
    have pos : 0 < total z := lt_of_le_of_ne (hb.trans ht) (Ne.symm he)
    let r := fun i => b / total z * z.1 i
    have low := lower g T hz.1 r (fun i => mul_nonneg (div_nonneg hb pos.le)
      (hz.1.1.1.1 i)) (fun i => mul_le_of_le_one_left (hz.1.1.1.1 i) ((div_le_one pos).mpr ht))
    refine ⟨(r,z.2), ⟨low,hz.2⟩, ?_⟩
    change (∑ i, b / total z * z.1 i) = b
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ b he

theorem more_notice {early : ℕ} (h : lead ≤ early) {z : Choice n m}
    (hz : Safe g T lead z) : Safe g T early z := by
  exact ⟨hz.1, fun t ht s u e => hz.2 t ht s u
    ⟨fun k hk a => e.1 k hk (by omega), e.2⟩⟩

theorem value_nonneg {early : ℕ} {a b : ℝ} (h : lead ≤ early)
    (ha : Optimum g T lead a) (hb : Optimum g T early b) : 0 ≤ b - a := by
  obtain ⟨z,hz,eq⟩ := ha.1
  exact sub_nonneg.mpr (hb.2 ⟨z, more_notice g T lead h hz, eq⟩)

/-- Extra notice has zero value precisely when one early-warning optimum
can be implemented with the shorter history. -/
theorem zero_iff {early : ℕ} {a b : ℝ} (h : lead ≤ early)
    (ha : Optimum g T lead a) (hb : Optimum g T early b) :
    b - a = 0 ↔ ∃ z, Safe g T lead z ∧ total z = b := by
  constructor
  · intro eq
    rw [sub_eq_zero.mp eq]
    exact ha.1
  · intro hw
    exact le_antisymm (sub_nonpos.mpr (ha.2 hw)) (value_nonneg g T lead h ha hb)

/-- At a common value per retired kW, this is the maximum break-even fee. -/
theorem fee_iff {early : ℕ} {a b : ℝ} (ha : Optimum g T lead a) (hb : Optimum g T early b)
    {price : ℝ} (hp : 0 ≤ price) (fee : ℝ) :
    (∃ z, Safe g T early z ∧ ∀ w, Safe g T lead w →
      price * total w ≤ price * total z - fee) ↔ fee ≤ price * (b - a) := by
  obtain ⟨u,hu,eu⟩ := ha.1
  obtain ⟨v,hv,ev⟩ := hb.1
  constructor
  · rintro ⟨z,hz,h⟩
    have q := h u hu
    rw [eu] at q
    have up : total z ≤ b := hb.2 ⟨z,hz,rfl⟩
    linarith [mul_le_mul_of_nonneg_left up hp]
  · intro hf
    refine ⟨v,hv,fun w hw => ?_⟩
    rw [ev]
    have up : total w ≤ a := ha.2 ⟨w,hw,rfl⟩
    linarith [mul_le_mul_of_nonneg_left up hp]

/-- Two identical towns (0 and 1) depend on a solar hub (2). -/
def town (i : Fin 3) : Plan where
  firm := if i = 2 then 0 else 2
  input := if i = 2 then 0 else 4
  output := if i = 2 then 0 else 4
  initial := 0
  capacity := if i = 2 then 0 else 4
  reserve := 0
  chargeEff := 1
  dischargeEff := 1
  demand t := if i = 2 then 0 else if t = 0 then 2 else 4
  renewable t := if i = 2 then (if t = 0 then 8 else 4) else 0
  hours _ := 1
  retain _ := 1

/-- In path s the line to town s fails at the start of the second hour. -/
def fork : Grid 3 2 where
  firm i := if i = 2 then 0 else 2
  line s t i j := if i = 2 ∧ j ≠ 2 then
      (if t = 0 then 6 else if j.val = s.val then 0 else 4) else 0
  plan _ := town
  valid := by
    intro _ i
    fin_cases i <;> constructor <;> norm_num [town]
  same := by intro _ _; rfl

def policy (warn : Bool) : Choice 3 2 :=
  (fun i => if i = 2 then 0 else if warn then 2 else 1,
   fun s t i j => if i = 2 ∧ j ≠ 2 then
     (if t = 0 then (if warn then (if j.val = s.val then 6 else 2) else 4)
      else if j.val = s.val then 0 else if warn then 4 else 3) else 0)

set_option maxHeartbeats 5000000 in
theorem policy_works (w : Bool) : Works fork 2 (policy w) := by
  apply (works_iff ..).mpr
  refine ⟨⟨⟨fun i => ?_, fun s t i j => ?_⟩, ⟨fun i => ?_, fun s t i j => ?_⟩⟩, ?_⟩
  · change (0 : ℝ) ≤ (policy w).1 i
    cases w <;> fin_cases i <;> norm_num [policy]
  · change (0 : ℝ) ≤ (policy w).2 s t i j
    simp only [policy]
    split_ifs <;> norm_num
  · change (policy w).1 i ≤ fork.firm i
    cases w <;> fin_cases i <;> norm_num [fork, policy]
  · change (policy w).2 s t i j ≤ fork.line s t i j
    simp only [fork, policy]
    split_ifs <;> norm_num
  · intro s i
    refine ⟨?_, ?_, ?_⟩
    · cases w <;> fin_cases i <;> norm_num [Set.mem_Icc, localPlan, fork, town, policy]
    · intro t ht
      cases w <;> fin_cases s <;> fin_cases i <;> interval_cases t <;>
        norm_num [margin, localPlan, fork, town, policy, netInjection, Fin.sum_univ_succ, max_def]
    · intro t ht
      cases w <;> fin_cases s <;> fin_cases i <;> interval_cases t <;>
        norm_num [stock, storageStep, gain, drain, margin, localPlan, fork, town, policy,
          netInjection, Fin.sum_univ_succ, min_def, max_def]

theorem policy_safe (w : Bool) : Safe fork 2 (if w then 1 else 0) (policy w) := by
  refine ⟨policy_works w, fun t ht s u same => ?_⟩
  by_cases h : 1 ≤ t + (if w then 1 else 0)
  · have eq := congrFun (congrFun (same.1 1 (by decide) h) 2) 0
    have su : s = u := by
      fin_cases s <;> fin_cases u <;> norm_num [fork] at eq <;> rfl
    rw [su]
  · cases w
    · have : t = 0 := by simp at h; omega
      simp [this, policy]
    · simp at h

/-- Conservation over both hours for a town with unit efficiencies. -/
theorem town_energy {p : Plan} {r : ℝ} (h : Feasible p 2 r)
    (start : p.initial = 0) (res : p.reserve = 0)
    (hc : p.chargeEff = 1) (hd : p.dischargeEff = 1)
    (hr : ∀ i, p.retain i = 1) (hh : ∀ i, p.hours i = 1) :
    0 ≤ margin p r 0 + margin p r 1 := by
  obtain ⟨_,_,x,a,d⟩ := h
  have step (i : ℕ) (hi : i < 2) : x (i+1) ≤ x i + margin p r i := by
    obtain ⟨_,ha,hx⟩ := d.2.1 i hi
    rw [hx]
    simp only [storageStep, gain, drain, hr, hh, hc, hd, one_mul, mul_one, div_one] at ha ⊢
    have up := ha.trans (min_le_right _ _)
    rcases le_total 0 (margin p r i) with hm | hm
    · rw [max_eq_right hm] at up
      linarith [le_max_left (0 : ℝ) (-margin p r i)]
    · rw [max_eq_left hm] at up
      linarith [le_max_right (0 : ℝ) (-margin p r i)]
  have endLo := (d.2.2 2 le_rfl).1
  linarith [d.1, step 0 (by decide), step 1 (by decide)]

/-- The isolated town must have received its full two-hour gap before failure. -/
theorem preposition {z : Choice 3 2} (h : Works fork 2 z) (s : Fin 2) (i : Fin 3)
    (hi : i ≠ 2) (his : i.val = s.val) : 2 + 2 * z.1 i ≤ z.2 s 0 2 i := by
  have energy := town_energy (h.2 s i) rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
  have lo (t : ℕ) (j k : Fin 3) : 0 ≤ z.2 s t j k := h.1.1.2 s t j k
  have no (t : ℕ) (j : Fin 3) (hj : j ≠ 2) : z.2 s t j i ≤ 0 := by
    have bound := h.1.2.2 s t j i
    simpa [fork,hj] using bound
  have broken : z.2 s 1 2 i ≤ 0 := by
    have bound := h.1.2.2 s 1 2 i
    simpa [fork,hi,his] using bound
  norm_num [margin, localPlan, fork, town, hi, netInjection, Fin.sum_univ_succ] at energy
  linarith [no 0 0 (by decide), no 0 1 (by decide), no 1 0 (by decide), no 1 1 (by decide),
    lo 0 i 0, lo 0 i 1, lo 0 i 2, lo 1 i 0, lo 1 i 1, lo 1 i 2]

theorem no_warning : Optimum fork 2 0 2 := by
  constructor
  · exact ⟨_,policy_safe false,by norm_num [total, policy, Fin.sum_univ_succ]⟩
  · rintro _ ⟨z,h,rfl⟩
    have same : Same fork 2 0 0 0 1 := by
      constructor
      · intro k _ hk
        have : k = 0 := by omega
        simp [this, fork]
      · intro i
        simp [Observed, fork]
    have common := h.2 0 (by decide) 0 1 same
    have west := preposition h.1 0 0 (by decide) rfl
    have east := preposition h.1 1 1 (by decide) rfl
    rw [← common] at east
    have budget := ((h.1.2 0 2).2.1 0 (by decide)).2.2
    have bound (j : Fin 3) : z.2 0 0 j 2 ≤ 0 := by
      have b := h.1.1.2.2 0 0 j 2
      simpa [fork] using b
    have hub : z.1 2 ≤ 0 := h.1.1.2.1 2
    have nonneg : 0 ≤ z.1 2 := h.1.1.1.1 2
    norm_num [localPlan, fork, town, netInjection, Fin.sum_univ_succ] at budget
    rw [total]
    norm_num [Fin.sum_univ_succ]
    linarith [bound 0, bound 1]

theorem one_warning : Optimum fork 2 1 4 := by
  constructor
  · exact ⟨_,policy_safe true,by norm_num [total, policy, Fin.sum_univ_succ]⟩
  · rintro _ ⟨z,h,rfl⟩
    have up := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.1.1.2.1 i)
    exact up.trans (by norm_num [fork, Fin.sum_univ_succ])

end
end EnergyLib.Warnings
