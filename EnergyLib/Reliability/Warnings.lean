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

theorem prefix {k t : ℕ} {s u : Fin m} (e : Same g T lead t s u) (hk : k ≤ t) :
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
    have flow := hz.2 k (lt_of_le_of_lt hk ht) s u (prefix g T lead e hk)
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

end
end EnergyLib.Warnings
