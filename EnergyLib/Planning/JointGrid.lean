-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Planning.BudgetProjection
public import EnergyLib.Foundations.StorageOperations
public import EnergyLib.Foundations.Transmission
import Mathlib.Tactic

/-!
# Joint expansion on a lossy corridor with a receiving battery

Each node is an observed history at the start of a one-hour interval.
Give every non-root its unique earlier parent, and roots zero retention
(empty start). Siblings inherit the same state. Branches are possible joint
weather, load and failure histories, with no independence assumption.

G and L are remote plant and sending-end line kW, B is cell kWh. Variable
order is G,B,L then sent,charged,discharged,closing stock by history.
Input and output power limits are grid-side kW per installed kWh. Use
nonnegative prices and loads, fractions in [0,1], positive discharge
efficiency and externally validated tree data. Zero availability models
an outage. Stock may be discarded. A reserve can enforce terminal stock.
This is a linear planning model with fixed loss factors, free curtailment
and no AC constraints, commitment, degradation or variable operating cost.
-/

@[expose] public section
noncomputable section
namespace EnergyLib.Planning.Corridor

open EnergyLib.Foundations.StorageOperations EnergyLib.Foundations.Transmission

structure History (N : Type) where
  parent : N
  yieldFactor : ℝ
  lineUp : ℝ
  efficiency : ℝ
  batteryUp : ℝ
  chargeRate : ℝ
  dischargeRate : ℝ
  chargeEff : ℝ
  dischargeEff : ℝ
  retention : ℝ
  demand : ℝ
  reserve : ℝ

structure Prices where
  plant : ℝ
  cell : ℝ
  line : ℝ

abbrev Decision (N : Type) := Fin 3 ⊕ (N × Fin 4)

variable {N : Type}

def cost (p : Prices) (x : Decision N → ℝ) : ℝ :=
  p.plant * x (.inl 0) + p.cell * x (.inl 1) + p.line * x (.inl 2)

def operates (h : N → History N) (x : Decision N → ℝ) (n : N) : Prop :=
  let t := h n
  let send := x (.inr (n,0))
  let c := x (.inr (n,1))
  let d := x (.inr (n,2))
  let stock := x (.inr (n,3))
  send ≤ t.yieldFactor * x (.inl 0) ∧
  send ≤ t.lineUp * x (.inl 2) ∧
  stock ≤ t.batteryUp * x (.inl 1) ∧
  c ≤ t.chargeRate * t.batteryUp * x (.inl 1) ∧
  d ≤ t.dischargeRate * t.batteryUp * x (.inl 1) ∧
  t.demand + c ≤ deliveredTransfer send t.efficiency + d ∧
  stock ≤ storageStep (x (.inr (t.parent,3))) t.retention
    (storedIncrement c d t.chargeEff t.dischargeEff) ∧
  t.reserve ≤ stock

def feasible (h : N → History N) (x : Decision N → ℝ) : Prop :=
  (∀ v, 0 ≤ x v) ∧ ∀ n, operates h x n

variable [DecidableEq N] [Fintype N]

def term (v : Decision N) (c : ℝ) (w : Decision N) : ℝ :=
  if v = w then c else 0

theorem term_sum (v : Decision N) (c : ℝ) (x : Decision N → ℝ) :
    (∑ w, term v c w * x w) = c * x v := by
  simp [term]

def localRow (h : N → History N) (n : N) (i : Fin 8) : Row (Decision N) :=
  let t := h n
  let e := fun (j : Fin 4) => term (N := N) (.inr (n,j))
  let b := term (N := N) (.inl 1)
  match i with
  | 0 => ⟨term (.inl 0) t.yieldFactor - e 0 1, 0, 0⟩
  | 1 => ⟨term (.inl 2) t.lineUp - e 0 1, 0, 0⟩
  | 2 => ⟨b t.batteryUp - e 3 1, 0, 0⟩
  | 3 => ⟨b (t.chargeRate * t.batteryUp) - e 1 1, 0, 0⟩
  | 4 => ⟨b (t.dischargeRate * t.batteryUp) - e 2 1, 0, 0⟩
  | 5 => ⟨e 0 t.efficiency + e 2 1 - e 1 1, 0, t.demand⟩
  | 6 => ⟨term (.inr (t.parent,3)) t.retention + e 1 t.chargeEff -
      e 2 t.dischargeEff⁻¹ - e 3 1, 0, 0⟩
  | 7 => ⟨e 3 1, 0, t.reserve⟩

def rows (p : Prices) (h : N → History N) : Unit ⊕ (N × Fin 8) → Row (Decision N)
  | .inl _ => ⟨term (.inl 0) (-p.plant) + term (.inl 1) (-p.cell) +
      term (.inl 2) (-p.line), 1, 0⟩
  | .inr (n,i) => localRow h n i

theorem local_iff (h : N → History N) (x : Decision N → ℝ) (K : ℝ) (n : N) :
    (∀ i, 0 ≤ (localRow h n i).value Finset.univ x K) ↔ operates h x n := by
  have enum (P : Fin 8 → Prop) : (∀ i, P i) ↔
      P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 := by
    constructor
    · intro a
      exact ⟨a _,a _,a _,a _,a _,a _,a _,a _⟩
    · rintro ⟨a,b,c,d,e,f,g,j⟩ i
      fin_cases i <;> assumption
  rw [enum]
  simp only [operates, localRow, Row.value, Pi.sub_apply, Pi.add_apply, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, term_sum, deliveredTransfer, storageStep,
    storedIncrement, div_eq_mul_inv]
  constructor <;> intro hh <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem rows_iff (p : Prices) (h : N → History N) (K : ℝ) :
    Holds Finset.univ (rows p h) K ↔ ∃ x, feasible h x ∧ cost p x ≤ K := by
  have budget (x : Decision N → ℝ) :
      0 ≤ (rows p h (.inl ())).value Finset.univ x K ↔ cost p x ≤ K := by
    simp only [rows, Row.value, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      term_sum, cost]
    constructor <;> intro e <;> linarith only [e]
  constructor
  · rintro ⟨x,hx,hall⟩
    exact ⟨x,⟨hx,fun n => (local_iff h x K n).mp (fun i => hall (.inr (n,i)))⟩,
      (budget x).mp (hall (.inl ()))⟩
  · rintro ⟨x,⟨hx,ho⟩,hc⟩
    refine ⟨x,hx,?_⟩
    rintro (⟨⟩ | ⟨n,i⟩)
    · exact (budget x).mpr hc
    · exact (local_iff h x K n).mpr (ho n) i

/-- The exact nonnegative budget threshold, or none if impossible. -/
def minimum (p : Prices) (h : N → History N) : Option ℝ :=
  quoteCost Finset.univ.toList (rows p h)

theorem budget_iff (p : Prices) (h : N → History N) (K : ℝ) :
    (∃ m, minimum p h = some m ∧ m ≤ K) ↔
      0 ≤ K ∧ ∃ x, feasible h x ∧ cost p x ≤ K := by
  have hk : ∀ i, 0 ≤ (rows p h i).k := by
    rintro (⟨⟩ | ⟨n,i⟩)
    · exact zero_le_one
    · fin_cases i <;> exact le_rfl
  rw [minimum, quoteCost_iff _ (Finset.nodup_toList _) _ hk, Finset.toList_toFinset,
    rows_iff]

theorem attained_iff (p : Prices) (h : N → History N)
    (hp : 0 ≤ p.plant) (hb : 0 ≤ p.cell) (hl : 0 ≤ p.line) (m : ℝ) :
    minimum p h = some m ↔ IsLeast {k | ∃ x, feasible h x ∧ cost p x = k} m := by
  have nn (x : Decision N → ℝ) (hx : feasible h x) : 0 ≤ cost p x :=
    add_nonneg (add_nonneg (mul_nonneg hp (hx.1 _)) (mul_nonneg hb (hx.1 _)))
      (mul_nonneg hl (hx.1 _))
  constructor
  · intro hm
    obtain ⟨_,x,hx,hc⟩ := (budget_iff p h m).mp ⟨m,hm,le_rfl⟩
    have lb (y : Decision N → ℝ) (hy : feasible h y) : m ≤ cost p y := by
      obtain ⟨z,hz,hzy⟩ := (budget_iff p h (cost p y)).mpr ⟨nn y hy,y,hy,le_rfl⟩
      rw [hm] at hz
      exact (Option.some.inj hz).symm ▸ hzy
    refine ⟨⟨x,hx,le_antisymm hc (lb x hx)⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact lb y hy
  · rintro ⟨⟨x,hx,rfl⟩,lb⟩
    obtain ⟨z,hz,hzx⟩ := (budget_iff p h (cost p x)).mpr ⟨nn x hx,x,hx,le_rfl⟩
    obtain ⟨_,y,hy,hcy⟩ := (budget_iff p h z).mp ⟨z,hz,le_rfl⟩
    exact hz.trans (congrArg some (le_antisymm hzx ((lb ⟨y,hy,rfl⟩).trans hcy)))

end EnergyLib.Planning.Corridor
end
