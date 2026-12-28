-- SPDX-License-Identifier: 0BSD
import EnergyLib.Reliability.Retirement
import EnergyLib.Foundations.StorageOperations
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Retiring firm generation with lossy, curtailable renewable recharge

At each boundary apply retention to stored kWh, then settle the interval.
Use available supply for demand first. Surplus can charge up to the input rating
or be curtailed. Only deficits discharge. No simultaneous cycling or export.
The clipped inventory argument adapts the spill-capacity construction to retention.
-/
namespace EnergyLib.Recharge
open EnergyLib.Foundations.StorageOperations EnergyLib.Foundations.Reliability
noncomputable section

structure Plan where
  firm : ℝ
  input : ℝ
  output : ℝ
  initial : ℝ
  capacity : ℝ
  reserve : ℝ
  chargeEff : ℝ
  dischargeEff : ℝ
  demand : ℕ → ℝ
  renewable : ℕ → ℝ
  hours : ℕ → ℝ
  retain : ℕ → ℝ

variable (p : Plan) (n : ℕ)

/-- Sign hypotheses used in the order argument. Physical efficiencies and
retentions are at most one, but the proofs do not need those upper bounds. -/
structure Valid : Prop where
  start : p.initial ≤ p.capacity
  input : 0 ≤ p.input
  output : 0 ≤ p.output
  charge : 0 ≤ p.chargeEff
  discharge : 0 < p.dischargeEff
  hours : ∀ i : ℕ, 0 < p.hours i
  retain : ∀ i : ℕ, 0 ≤ p.retain i
  bounded : ∀ i : ℕ, p.retain i * p.capacity ≤ p.capacity

def margin (r : ℝ) (i : ℕ) := p.firm - r + p.renewable i - p.demand i

/-- Potential stored inflow after charge power and efficiency limits. -/
def gain (r : ℝ) (i : ℕ) :=
  p.chargeEff * (min p.input (max 0 (margin p r i)) * p.hours i)

def drain (r : ℝ) (i : ℕ) :=
  max 0 (-margin p r i) * p.hours i / p.dischargeEff

/-- Accepted charge is measured on the stored side. Its unused portion is spilled. -/
def Dispatch (r : ℝ) (x a : ℕ → ℝ) : Prop :=
  x 0 = p.initial ∧
  (∀ i < n, 0 ≤ a i ∧ a i ≤ gain p r i ∧
    x (i+1) = storageStep (x i) (p.retain i) (a i - drain p r i)) ∧
  (∀ i ≤ n, storageBounds p.reserve p.capacity (x i))

def Feasible (r : ℝ) : Prop :=
  r ∈ Set.Icc 0 p.firm ∧
  (∀ i < n, firmRetirementFeasible p.firm r (p.demand i) (p.renewable i + p.output)) ∧
  ∃ x a, Dispatch p n r x a

def stock (r : ℝ) : ℕ → ℝ
  | 0 => p.initial
  | i+1 => min p.capacity (storageStep (stock r i) (p.retain i) (gain p r i - drain p r i))

def accept (r : ℝ) (i : ℕ) :=
  min (gain p r i) (p.capacity - p.retain i * stock p r i + drain p r i)

def Test (r : ℝ) : Prop :=
  r ∈ Set.Icc 0 p.firm ∧
  (∀ i < n, max 0 (-margin p r i) ≤ p.output) ∧
  ∀ i ≤ n, p.reserve ≤ stock p r i

variable {p n} {r : ℝ}

theorem dominates (v : Valid p) {x a : ℕ → ℝ} (d : Dispatch p n r x a) :
    ∀ i ≤ n, x i ≤ stock p r i := by
  intro i
  induction i with
  | zero => intro _; exact le_of_eq d.1
  | succ i ih =>
    intro hi
    obtain ⟨_, ha, hx⟩ := d.2.1 i hi
    rw [stock]
    refine le_min (d.2.2 _ hi).2 ?_
    rw [hx]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) (v.retain i))
      (sub_le_sub ha le_rfl)

theorem realize (v : Valid p) (lo : ∀ i ≤ n, p.reserve ≤ stock p r i) :
    Dispatch p n r (stock p r) (accept p r) := by
  have cap (i : ℕ) : stock p r i ≤ p.capacity := by
    cases i with
    | zero => exact v.start
    | succ i => exact min_le_left _ _
  refine ⟨rfl, fun i _ => ?_, fun i hi => ⟨lo i hi, cap i⟩⟩
  have hd : 0 ≤ drain p r i :=
    div_nonneg (mul_nonneg (le_max_left _ _) (v.hours i).le) v.discharge.le
  have hg : 0 ≤ gain p r i :=
    mul_nonneg v.charge (mul_nonneg (le_min v.input (le_max_left _ _)) (v.hours i).le)
  have room := (mul_le_mul_of_nonneg_left (cap i) (v.retain i)).trans (v.bounded i)
  refine ⟨le_min hg (by linarith), min_le_left _ _, ?_⟩
  rw [stock]
  unfold accept storageStep
  rcases le_total (gain p r i) (p.capacity - p.retain i * stock p r i + drain p r i) with h | h
  · rw [min_eq_left h, min_eq_right (by linarith)]
  · rw [min_eq_right h, min_eq_left (by linarith)]
    ring

theorem feasible_iff (v : Valid p) : Feasible p n r ↔ Test p n r := by
  constructor
  · rintro ⟨b, power, x, a, d⟩
    refine ⟨b, fun i hi => max_le v.output ?_, fun i hi =>
      (d.2.2 i hi).1.trans (dominates v d i hi)⟩
    have h := (le_min_iff.mp (retirement_iff.mp (power i hi)).2).2
    unfold margin
    linarith
  · rintro ⟨b, power, lo⟩
    refine ⟨b, fun i hi => retirement_iff.mpr ⟨b.1, le_min b.2 ?_⟩, _, _, realize v lo⟩
    have h := (le_max_right _ _).trans (power i hi)
    unfold margin at h
    linarith

theorem stock_antitone (v : Valid p) (i : ℕ) : Antitone (fun r => stock p r i) := by
  intro a b hab
  have hm (k : ℕ) : margin p b k ≤ margin p a k := by unfold margin; linarith
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    simp only [stock, storageStep, gain, drain]
    have hc := v.charge
    have hd := v.discharge
    have ht := v.hours i
    have hr := v.retain i
    gcongr <;> first | exact hm i | exact ih

theorem stock_continuous (p : Plan) (i : ℕ) : Continuous (fun r => stock p r i) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih =>
    simp only [stock, storageStep, gain, drain, margin]
    fun_prop

theorem feasible_lower (v : Valid p) (hr : Feasible p n r) {s : ℝ}
    (hs : 0 ≤ s) (le : s ≤ r) : Feasible p n s := by
  obtain ⟨b, power, lo⟩ := (feasible_iff v).mp hr
  apply (feasible_iff v).mpr
  refine ⟨⟨hs, le.trans b.2⟩, fun i hi => ?_, fun i hi =>
    (lo i hi).trans (stock_antitone v i le)⟩
  exact (max_le_max le_rfl (neg_le_neg (by unfold margin; linarith :
    margin p r i ≤ margin p s i))).trans (power i hi)

/-- A feasible baseline guarantees an attained optimum and the whole feasible interval. -/
theorem optimal (v : Valid p) (base : Feasible p n 0) :
    ∃ m, IsGreatest {r | Feasible p n r} m ∧
      ∀ r, Feasible p n r ↔ 0 ≤ r ∧ r ≤ m := by
  have closed : IsClosed {r | Test p n r} := by
    unfold Test
    refine isClosed_Icc.inter (IsClosed.inter ?_ ?_)
    · refine isClosed_setOf_forall fun i => isClosed_setOf_forall fun _ =>
        isClosed_le ?_ continuous_const
      unfold margin
      fun_prop
    · exact isClosed_setOf_forall fun i => isClosed_setOf_forall fun _ =>
        isClosed_le continuous_const (stock_continuous p i)
  have compact : IsCompact {r | Test p n r} :=
    isCompact_Icc.of_isClosed_subset closed (fun _ h => h.1)
  obtain ⟨m, hm, upper⟩ := compact.exists_isGreatest ⟨0, (feasible_iff v).mp base⟩
  have witness := (feasible_iff v).mpr hm
  have bound (x : ℝ) (hx : Feasible p n x) : x ≤ m := upper ((feasible_iff v).mp hx)
  exact ⟨m, ⟨witness, fun x hx => bound x hx⟩, fun x =>
    ⟨fun hx => ⟨hx.1.1, bound x hx⟩, fun hx => feasible_lower v witness hx.1 hx.2⟩⟩

end
end EnergyLib.Recharge
