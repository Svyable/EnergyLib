-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.Recharge
public import EnergyLib.Reliability.Deliverability
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Constructions.SumProd

/-!
# Regional retirement with contingency-specific transfers and storage

One retirement vector is chosen before the path is known. On each path,
nonnegative directed flows face time-dependent upper limits, including zero
for failed lines. Net export increases the local load seen by Recharge.
All regions use the same time grid in the physical interpretation.
-/
@[expose] public section
namespace EnergyLib.Regional
open EnergyLib.Recharge EnergyLib.Foundations.Transmission
open EnergyLib.Foundations.Reliability
noncomputable section

abbrev Routing (n m : ℕ) := Fin m → ℕ → Fin n → Fin n → ℝ
abbrev Choice (n m : ℕ) := (Fin n → ℝ) × Routing n m

structure Grid (n m : ℕ) where
  firm : Fin n → ℝ
  line : Routing n m
  plan : Fin m → Fin n → Plan
  valid : ∀ s i, Valid (plan s i)
  same : ∀ s i, (plan s i).firm = firm i

variable {n m : ℕ} (g : Grid n m) (T : ℕ)

/-- Signed net export is a load adjustment. Imported energy can charge
a battery and a stored surplus can be exported. -/
def localPlan (u : Routing n m) (s : Fin m) (i : Fin n) : Plan :=
  { g.plan s i with demand := fun t => (g.plan s i).demand t + netInjection n (u s t) i }

theorem local_valid (u : Routing n m) (s : Fin m) (i : Fin n) :
    Valid (localPlan g u s i) := by
  have v := g.valid s i
  exact ⟨v.start, v.input, v.output, v.charge, v.discharge, v.hours, v.retain, v.bounded⟩

/-- Real dispatch witnesses at every site, using one routing per path. -/
def Works (z : Choice n m) : Prop :=
  z ∈ Set.Icc (0 : Choice n m) (g.firm, g.line) ∧
    ∀ s i, Feasible (localPlan g z.2 s i) T (z.1 i)

theorem works_iff (z : Choice n m) :
    Works g T z ↔ z ∈ Set.Icc (0 : Choice n m) (g.firm, g.line) ∧
      ∀ s i, Test (localPlan g z.2 s i) T (z.1 i) := by
  unfold Works
  exact and_congr_right fun _ => forall_congr' fun s => forall_congr' fun i =>
    feasible_iff (local_valid g z.2 s i)

theorem stock_joint (s : Fin m) (i : Fin n) (t : ℕ) :
    Continuous (fun z : Choice n m => stock (localPlan g z.2 s i) (z.1 i) t) := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    simp only [stock, EnergyLib.Foundations.StorageOperations.storageStep, gain, drain, margin, localPlan, netInjection]
    simp only [localPlan, netInjection] at ih
    fun_prop

theorem compact_choices : IsCompact {z | Works g T z} := by
  have box : IsCompact (Set.Icc (0 : Choice n m) (g.firm, g.line)) := isCompact_Icc
  refine box.of_isClosed_subset ?_ (fun _ h => h.1)
  simp only [works_iff, Test, Set.ofPred_and, Set.ofPred_forall]
  refine isClosed_Icc.inter (isClosed_iInter fun s => isClosed_iInter fun i => ?_)
  refine IsClosed.inter (isClosed_Icc.preimage (by fun_prop)) (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le ?_ ?_
    · simp only [margin, localPlan, netInjection]
      fun_prop
    · exact continuous_const
  · exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le continuous_const (stock_joint g s i t)

def total (z : Choice n m) : ℝ := ∑ i, z.1 i

/-- Endogenous siting: both the retirement split and all flow decisions are optimized. -/
theorem best (h : ∃ z, Works g T z) :
    ∃ z, Works g T z ∧ ∀ w, Works g T w → total w ≤ total z := by
  have c : Continuous (total (n := n) (m := m)) := by unfold total; fun_prop
  obtain ⟨z, hz, hmax⟩ := (compact_choices g T).exists_isMaxOn h c.continuousOn
  exact ⟨z, hz, fun w hw => hmax hw⟩

/-- Reuse a routing when reinstating firm capacity at any sites. -/
theorem lower {z : Choice n m} (h : Works g T z) (r : Fin n → ℝ)
    (a : 0 ≤ r) (b : r ≤ z.1) : Works g T (r, z.2) := by
  exact ⟨⟨⟨a, h.1.1.2⟩, ⟨b.trans h.1.2.1, h.1.2.2⟩⟩, fun s i =>
    feasible_lower (local_valid g z.2 s i) (h.2 s i) (a i) (b i)⟩

/-- The entire interval is attainable even though optimal routes need not be unique. -/
theorem optimal_interval (h : ∃ z, Works g T z) :
    ∃ z, Works g T z ∧ ∀ b, (∃ w, Works g T w ∧ total w = b) ↔ 0 ≤ b ∧ b ≤ total z := by
  obtain ⟨z, hz, top⟩ := best g T h
  refine ⟨z, hz, fun b => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨Finset.sum_nonneg fun i _ => hw.1.1.1 i, top w hw⟩
  · rintro ⟨hb, ht⟩
    by_cases he : total z = 0
    · exact ⟨z, hz, by linarith⟩
    have pos : 0 < total z := lt_of_le_of_ne (hb.trans ht) (Ne.symm he)
    have ratio := (div_le_one pos).mpr ht
    let r := fun i => b / total z * z.1 i
    refine ⟨(r, z.2), lower g T hz r (fun i =>
      mul_nonneg (div_nonneg hb pos.le) (hz.1.1.1 i)) (fun i =>
      mul_le_of_le_one_left (hz.1.1.1 i) ratio), ?_⟩
    change (∑ i, b / total z * z.1 i) = b
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ b he

/-- Minimal power deficit before transfers if the battery could run at nameplate. -/
def residual (i : Fin n) (t : ℕ) (s : Fin m) :=
  (g.plan s i).demand t - (g.plan s i).renewable t - (g.plan s i).output

/-- The symmetric relaxation of a pair of directed ratings. -/
def corridor (a : Grid 2 m) (t : ℕ) (s : Fin m) :=
  max (a.line s t 0 1) (a.line s t 1 0)

theorem corridor_screen (a : Grid 2 m) {z : Choice 2 m} (h : Works a T z)
    {t : ℕ} (ht : t < T) :
    deliverable (residual a 0 t) (residual a 1 t) (corridor a t)
      (a.firm 0 - z.1 0) (a.firm 1 - z.1 1) := by
  refine ⟨sub_nonneg.mpr (h.1.2.1 0), sub_nonneg.mpr (h.1.2.1 1), fun s => ?_⟩
  have lo (i j : Fin 2) : 0 ≤ z.2 s t i j := h.1.1.2 s t i j
  have up (i j : Fin 2) : z.2 s t i j ≤ a.line s t i j := h.1.2.2 s t i j
  have row (i : Fin 2) := ((h.2 s i).2.1 t ht).2.2
  simp only [localPlan, netInjection, Fin.sum_univ_two, a.same] at row
  refine ⟨z.2 s t 0 1 - z.2 s t 1 0, ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold corridor
    linarith [lo 0 1, up 1 0, le_max_right (a.line s t 0 1) (a.line s t 1 0)]
  · unfold corridor
    linarith [lo 1 0, up 0 1, le_max_left (a.line s t 0 1) (a.line s t 1 0)]
  · unfold residual
    linarith [row 0]
  · unfold residual
    linarith [row 1]

/-- E066 and Corridor Desk bound the global optimum at each instant.
An energy shortage can make this bound strict. -/
theorem corridor_bound [NeZero m] (a : Grid 2 m) {z : Choice 2 m}
    (h : Works a T z) {t : ℕ} (ht : t < T) :
    total z + networkReserve (residual a 0 t) (residual a 1 t) (corridor a t)
      ≤ a.firm 0 + a.firm 1 := by
  have hk (s : Fin m) : 0 ≤ corridor a t s :=
    le_trans (show 0 ≤ z.2 s t 0 1 from h.1.1.2 s t 0 1)
      ((h.1.2.2 s t 0 1).trans (le_max_left _ _))
  have hres := (networkReserve_iff _ _ _ hk
    ((a.firm 0 - z.1 0) + (a.firm 1 - z.1 1))).mpr
      ⟨_, _, corridor_screen T a h ht, rfl⟩
  rw [total, Fin.sum_univ_two]
  linarith

/-- Two-zone adaptation of the E065 sunset path. Only the east has storage. -/
def sites (i : Fin 2) : Plan :=
  if i = 0 then
    { sunset with input := 0, output := 0, capacity := 0,
      demand := fun t => if t = 0 then 10 else 8 }
  else
    { sunset with renewable := fun _ => 0, output := 6 }

def daylight (k : ℝ) : Grid 2 1 where
  firm := fun _ => 10
  line := fun _ t i j => if t = 0 ∧ i = 0 ∧ j = 1 then k else 0
  plan := fun _ => sites
  valid := by
    intro _ i
    fin_cases i <;> constructor <;> norm_num [sites, sunset]
  same := by
    intro _ i
    fin_cases i <;> norm_num [sites, sunset]

set_option maxHeartbeats 800000 in
theorem daylight_attained :
    Works (daylight 18) 2 ((fun _ => 2), (daylight 18).line) := by
  apply (works_iff ..).mpr
  refine ⟨⟨⟨fun i => ?_, fun s t i j => ?_⟩, ⟨fun i => ?_, le_rfl⟩⟩, ?_⟩
  · change (0 : ℝ) ≤ 2
    norm_num
  · change (0 : ℝ) ≤ if t = 0 ∧ i = 0 ∧ j = 1 then 18 else 0
    split <;> norm_num
  · change (2 : ℝ) ≤ 10
    norm_num
  · intro s i
    refine ⟨?_, ?_, ?_⟩
    · fin_cases i <;> norm_num [Set.mem_Icc, localPlan, daylight, sites, sunset]
    · intro t ht
      fin_cases i <;> interval_cases t <;>
        norm_num [margin, localPlan, daylight, sites, sunset, netInjection, Fin.sum_univ_two,
          max_def]
    · intro t ht
      fin_cases i <;> interval_cases t <;>
        norm_num [stock, EnergyLib.Foundations.StorageOperations.storageStep, gain, drain,
          margin, localPlan, daylight, sites, sunset, netInjection, Fin.sum_univ_two,
          min_def, max_def]

theorem daylight_max : IsGreatest {b | ∃ z, Works (daylight 18) 2 z ∧ total z = b} 4 := by
  constructor
  · exact ⟨_, daylight_attained, by norm_num [total, Fin.sum_univ_two]⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨f, _, l, r⟩ := (corridor_screen 2 _ hz (t := 1) (by decide)).2.2 0
    norm_num [residual, daylight, sites, sunset] at l r
    rw [total, Fin.sum_univ_two]
    linarith

/-- Losing the charging hour too destroys baseline feasibility. -/
theorem early_failure : ¬ ∃ z, Works (daylight 0) 2 z := by
  rintro ⟨z, hz⟩
  have cap : (daylight 0).line = 0 := by
    funext s t i j
    simp [daylight]
  have zero : z.2 = 0 := le_antisymm (hz.1.2.2.trans cap.le) hz.1.1.2
  have h := lower _ _ hz 0 le_rfl hz.1.1.1
  rw [zero] at h
  have bad := (((works_iff ..).mp h).2 0 1).2.2 2 le_rfl
  norm_num [stock, EnergyLib.Foundations.StorageOperations.storageStep, gain, drain,
    margin, localPlan, daylight, sites, sunset, netInjection, Fin.sum_univ_two,
    min_def, max_def] at bad

end
end EnergyLib.Regional
