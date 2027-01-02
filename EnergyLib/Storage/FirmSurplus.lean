-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.SwitchingDays
public import EnergyLib.Foundations.StorageOperations
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

/-!
# Firm power from otherwise curtailed generation

Each entry is available generation after existing obligations, in kW for one hour.
The bus may discard energy but cannot import it. A candidate dispatch may know the
whole future, choose any initial stock and even charge and discharge simultaneously.
With passive conversion, direct use followed by charging as much as fits suffices
whenever such a dispatch exists. The proof reduces the physical bus to the existing
arbitrary-day switching theorem. No idle loss, network, cost or weather model.
-/

@[expose] public section
namespace EnergyLib.Storage.FirmSurplus

open EnergyLib.Foundations.StorageOperations

noncomputable section

/-- Usable stored kWh, grid-side kW limits, then the two conversion fractions. -/
structure Battery where
  capacity : ℝ
  input : ℝ
  output : ℝ
  charge : ℝ
  discharge : ℝ

structure Valid (b : Battery) : Prop where
  capacity : 0 ≤ b.capacity
  input : 0 ≤ b.input
  output : 0 ≤ b.output
  charge : 0 < b.charge
  discharge : 0 < b.discharge
  charge_le : b.charge ≤ 1
  discharge_le : b.discharge ≤ 1

/-- The slack in the bus inequality is spilled energy. Both flows are grid-side. -/
def Operates (b : Battery) (L : ℝ) (s x c d : ℕ → ℝ) : Prop :=
  (∀ k, storageBounds 0 b.capacity (x k)) ∧
  ∀ k, chargeLimit (c k) b.input 1 ∧ dischargeLimit (d k) b.output 1 ∧
    L + c k ≤ s k + d k ∧
    x (k + 1) = x k + storedIncrement (c k) (d k) b.charge b.discharge

/-- Every infinite ordering admits a dispatch, allowing a different plan for each. -/
def Firm {ι : Type*} (b : Battery) (day : ℕ) (g : ι → ℕ → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ σ : ℕ → ι, ∃ x c d, Operates b L (dayTrace day σ g) x c d

/-- Required withdrawal from stock when available energy serves load first. -/
def draw (b : Battery) (L g : ℝ) : ℝ := max 0 (L - g) / b.discharge

/-- Maximum addition to stock after serving load directly. -/
def fill (b : Battery) (L g : ℝ) : ℝ := b.charge * min b.input (max 0 (g - L))

variable {ι : Type*} {b : Battery} {day : ℕ} {g : ι → ℕ → ℝ} {L : ℝ}
  {s x c d : ℕ → ℝ}

theorem draw_nonneg (v : Valid b) (L u : ℝ) : 0 ≤ draw b L u :=
  div_nonneg (le_max_left _ _) v.discharge.le

theorem fill_nonneg (v : Valid b) (L u : ℝ) : 0 ≤ fill b L u :=
  mul_nonneg v.charge.le (le_min v.input (le_max_left _ _))

/-- A bus plan cannot improve the direct-first increment by cycling through storage. -/
theorem increment_le (v : Valid b) {u p q : ℝ}
    (hp : chargeLimit p b.input 1) (hq : 0 ≤ q) (h : L + p ≤ u + q) :
    storedIncrement p q b.charge b.discharge ≤ fill b L u - draw b L u := by
  have passive (t : ℝ) (ht : 0 ≤ t) : b.charge * t ≤ t / b.discharge := by
    apply (mul_le_of_le_one_left ht v.charge_le).trans
    exact (le_div_iff₀ v.discharge).2 (mul_le_of_le_one_right ht v.discharge_le)
  unfold storedIncrement fill draw
  rcases le_total L u with hu | hu
  · rw [max_eq_left (sub_nonpos.mpr hu), zero_div, sub_zero,
      max_eq_right (sub_nonneg.mpr hu)]
    have cap : p ≤ b.input := by simpa using hp.2
    rcases le_total b.input (u - L) with hi | hi
    · rw [min_eq_left hi]
      exact (sub_le_self _ (div_nonneg hq v.discharge.le)).trans
        (mul_le_mul_of_nonneg_left cap v.charge.le)
    · rw [min_eq_right hi]
      have hnet := mul_le_mul_of_nonneg_left (show p - q ≤ u - L by linarith) v.charge.le
      linarith only [hnet, passive q hq]
  · rw [max_eq_left (sub_nonpos.mpr hu), min_eq_right v.input, mul_zero,
      max_eq_right (sub_nonneg.mpr hu)]
    have hnet := div_le_div_of_nonneg_right (show p - q ≤ -(L - u) by linarith) v.discharge.le
    rw [sub_div, neg_div] at hnet
    linarith only [hnet, passive p hp.1]

/-- Apply the increment bound to every interval, including ones crossing day boundaries. -/
theorem Operates.window (v : Valid b) (h : Operates b L s x c d) {i j : ℕ} (hij : i ≤ j) :
    cumEnergy (fun k => fill b L (s k) - draw b L (s k)) i -
    cumEnergy (fun k => fill b L (s k) - draw b L (s k)) j ≤ b.capacity := by
  let f := fun k => fill b L (s k) - draw b L (s k)
  have step : x j ≤ x i + cumEnergy f j - cumEnergy f i := by
    induction j, hij using Nat.le_induction with
    | base => linarith
    | succ j _ ih =>
      obtain ⟨hc, hd, hb, he⟩ := h.2 j
      rw [he, prefix_succ]
      have hh : storedIncrement (c j) (d j) b.charge b.discharge ≤ f j :=
        increment_le v hc hd.1 hb
      linarith only [ih, hh]
  change cumEnergy f i - cumEnergy f j ≤ b.capacity
  linarith only [step, (h.1 i).2, (h.1 j).1]

/-- Realize a refill plan on the physical bus, including the charger input limit. -/
theorem operate_of_supplies (v : Valid b) {initial : ℝ} {a : ℕ → ℝ}
    (hp : ∀ k, L ≤ s k + b.output)
    (h : ∀ n, Supplies n 0 b.capacity initial (fun k => draw b L (s k))
      (fun k => fill b L (s k)) a x) :
    Operates b L s x (fun k => a k / b.charge) (fun k => max 0 (L - s k)) := by
  refine ⟨fun k => (h k).2.2.2 k le_rfl, fun k => ?_⟩
  obtain ⟨ha, hb⟩ := (h (k+1)).1 k (Nat.lt_succ_self _)
  have hc : a k / b.charge ≤ min b.input (max 0 (s k - L)) := by
    rw [div_le_iff₀ v.charge, mul_comm]
    exact hb
  refine ⟨⟨div_nonneg ha v.charge.le, by rw [mul_one]; exact hc.trans (min_le_left _ _)⟩,
    ⟨le_max_left _ _, by rw [mul_one]; exact max_le v.output (by linarith [hp k])⟩, ?_, ?_⟩
  · have hw := hc.trans (min_le_right _ _)
    rcases le_total L (s k) with ht | ht
    · rw [max_eq_right (sub_nonneg.mpr ht)] at hw
      linarith only [hw, le_max_left (0 : ℝ) (L - s k)]
    · rw [max_eq_left (sub_nonpos.mpr ht)] at hw
      linarith only [hw, le_max_right (0 : ℝ) (L - s k)]
  · unfold storedIncrement
    rw [mul_comm, div_mul_cancel₀ _ v.charge.ne']
    exact (h (k+1)).2.2.1 k (Nat.lt_succ_self _)

/-- A single feedback rule attains every feasible load. It starts full, never charges
in a deficit and only discharges to meet the current shortfall. See
`fullestRefill_feedback` for its expression in terms of the current stock. -/
theorem direct_first (v : Valid b) (h : Operates b L s x c d) :
    Operates b L s
      (spillState (fun k => fill b L (s k) - draw b L (s k)) b.capacity 0)
      (fun k => fullestRefill (fun i => draw b L (s i)) (fun i => fill b L (s i)) k /
        b.charge)
      (fun k => max 0 (L - s k)) := by
  apply operate_of_supplies (initial := b.capacity) v
  · intro k
    obtain ⟨hc, hd, hb, _⟩ := h.2 k
    linarith only [hc.1, hd.2, hb]
  · intro n
    apply fullest_supplies (fun k _ => draw_nonneg v L (s k)) (fun k _ => fill_nonneg v L (s k))
    intro i j hij _
    rw [sub_zero]
    exact h.window v hij

/-- The finite power check and the existing arbitrary-order refill problem together
characterize the bus, even though the bus allows more general dispatches. -/
theorem firm_iff (v : Valid b) (hd : 0 < day) :
    Firm b day g L ↔ 0 ≤ L ∧ (∀ a i, i < day → L ≤ g a i + b.output) ∧
      AllOrders day 0 b.capacity (fun a i => draw b L (g a i))
        (fun a i => fill b L (g a i)) := by
  constructor
  · intro h
    refine ⟨h.1, fun a i hi => ?_, fun σ => ?_⟩
    · obtain ⟨_, _, _, hw⟩ := h.2 (fun _ => a)
      obtain ⟨hc, ho, hb, _⟩ := hw.2 i
      simp only [dayTrace, Nat.mod_eq_of_lt hi] at hb
      linarith only [hc.1, ho.2, hb]
    · obtain ⟨_, _, _, hw⟩ := h.2 σ
      refine ⟨b.capacity, _, _, fun n => fullest_supplies
        (fun k _ => draw_nonneg v L (dayTrace day σ g k))
        (fun k _ => fill_nonneg v L (dayTrace day σ g k)) ?_⟩
      intro i j hij _
      rw [sub_zero]
      exact hw.window v hij
  · rintro ⟨hl, hp, ha⟩
    refine ⟨hl, fun σ => ?_⟩
    obtain ⟨_, _, _, hw⟩ := ha σ
    exact ⟨_, _, _, operate_of_supplies (s := dayTrace day σ g) v
      (fun k => hp _ _ (Nat.mod_lt k hd)) hw⟩

/-- Exact finite test for any nonempty menu. The two days defining the worst
overnight deficit need not be equal. Equality in the capacity test is feasible. -/
theorem firm_capacity_iff [Fintype ι] [Nonempty ι] (v : Valid b) (hd : 0 < day) :
    Firm b day g L ↔ 0 ≤ L ∧ (∀ a i, i < day → L ≤ g a i + b.output) ∧
      (∀ a, 0 ≤ cumEnergy (fun i => fill b L (g a i) - draw b L (g a i)) day) ∧
      switchingDrawdown day (fun a i => fill b L (g a i) - draw b L (g a i)) ≤
        b.capacity := by
  rw [firm_iff v hd, allOrders_capacity_iff hd
    (fun _ _ _ => draw_nonneg v _ _) (fun _ _ _ => fill_nonneg v _ _), zero_add]
  rfl

/-- Decreasing load needs no new schedule. Discard the newly spare energy. -/
theorem Firm.lower (h : Firm b day g L) {M : ℝ} (hm : 0 ≤ M) (hle : M ≤ L) :
    Firm b day g M := by
  refine ⟨hm, fun σ => ?_⟩
  obtain ⟨x, c, d, hw⟩ := h.2 σ
  refine ⟨x, c, d, hw.1, fun k => ?_⟩
  obtain ⟨hc, hd, hb, he⟩ := hw.2 k
  exact ⟨hc, hd, (add_le_add hle le_rfl).trans hb, he⟩

/-- No finite initial stock supports a permanent shortfall. Every allowed profile
must supply at least the energy delivered to the load over one complete day. -/
theorem Firm.energy_le (v : Valid b) (hd : 0 < day) (h : Firm b day g L) (a : ι) :
    (day : ℝ) * L ≤ cumEnergy (g a) day := by
  have ha := ((firm_iff v hd).mp h).2.2
  have bal := ((allOrders_iff hd (fun _ _ _ => draw_nonneg v _ _)
    (fun _ _ _ => fill_nonneg v _ _)).mp ha).1 a
  have aux (u : ℝ) : fill b L u - draw b L u ≤ u - L := by
    have hf : fill b L u ≤ max 0 (u - L) :=
      (mul_le_of_le_one_left (le_min v.input (le_max_left _ _)) v.charge_le).trans
        (min_le_right _ _)
    have hw : max 0 (L - u) ≤ draw b L u :=
      (le_div_iff₀ v.discharge).mpr (mul_le_of_le_one_right (le_max_left _ _) v.discharge_le)
    rcases le_total L u with hu | hu
    · rw [max_eq_right (sub_nonneg.mpr hu)] at hf
      exact (sub_le_self _ (draw_nonneg v _ _)).trans hf
    · rw [max_eq_left (sub_nonpos.mpr hu)] at hf
      rw [max_eq_right (sub_nonneg.mpr hu)] at hw
      linarith only [hf, hw]
  have hs : 0 ≤ ∑ k ∈ Finset.range day, (g a k - L) :=
    bal.trans (Finset.sum_le_sum fun k _ => aux (g a k))
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sub_nonneg, cumEnergy] using hs

/-- Interval form for arbitrary menus. It avoids any finite-menu hypothesis when
taking limits of achievable loads. -/
theorem firm_windows_iff (v : Valid b) (hd : 0 < day) :
    Firm b day g L ↔ 0 ≤ L ∧ (∀ a i, i < day → L ≤ g a i + b.output) ∧
      ∀ (σ : ℕ → ι) (i j : ℕ), i ≤ j →
        cumEnergy (fun k => fill b L (dayTrace day σ g k) - draw b L (dayTrace day σ g k)) i -
        cumEnergy (fun k => fill b L (dayTrace day σ g k) - draw b L (dayTrace day σ g k)) j ≤
          b.capacity := by
  constructor
  · intro h
    refine ⟨h.1, ((firm_iff v hd).mp h).2.1, fun σ _ _ hij => ?_⟩
    obtain ⟨_, _, _, hw⟩ := h.2 σ
    exact hw.window v hij
  · rintro ⟨hl, hp, hw⟩
    apply (firm_iff v hd).mpr
    refine ⟨hl, hp, fun σ => ⟨b.capacity, _, _, fun n => fullest_supplies
      (fun k _ => draw_nonneg v L (dayTrace day σ g k))
      (fun k _ => fill_nonneg v L (dayTrace day σ g k)) ?_⟩⟩
    intro i j hij _
    rw [sub_zero]
    exact hw σ i j hij

/-- There is a largest firm load even for an infinite nonempty menu. Every lower
nonnegative load is also feasible. No common upper bound on the profiles is needed. -/
theorem optimal [Nonempty ι] (v : Valid b) (hd : 0 < day)
    (hg : ∀ a i, i < day → 0 ≤ g a i) :
    ∃ m, IsGreatest {L | Firm b day g L} m ∧
      ∀ L, Firm b day g L ↔ 0 ≤ L ∧ L ≤ m := by
  have base : Firm b day g 0 := by
    refine ⟨le_rfl, fun σ => ⟨fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => ⟨le_rfl, v.capacity⟩, fun k => ?_⟩⟩
    have hu : 0 ≤ dayTrace day σ g k := hg _ _ (Nat.mod_lt k hd)
    simp [chargeLimit, dischargeLimit, storedIncrement, hu, v.input, v.output]
  have cont (s : ℕ → ℝ) (i : ℕ) : Continuous (fun z =>
      cumEnergy (fun k => fill b z (s k) - draw b z (s k)) i) := by
    induction i with
    | zero => simp only [prefix_zero]; exact continuous_const
    | succ i ih =>
      simp only [prefix_succ]
      apply ih.add
      unfold fill draw
      fun_prop
  have closed : IsClosed {L | Firm b day g L} := by
    simp only [firm_windows_iff v hd, Set.ofPred_and, Set.ofPred_forall]
    refine isClosed_Ici.inter (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_id continuous_const
    · exact isClosed_iInter fun σ => isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_iInter fun _ => isClosed_le
          ((cont (dayTrace day σ g) i).sub (cont (dayTrace day σ g) j)) continuous_const
  obtain ⟨a⟩ := ‹Nonempty ι›
  have small : {L | Firm b day g L} ⊆ Set.Icc 0 (g a 0 + b.output) :=
    fun _ h => ⟨h.1, ((firm_iff v hd).mp h).2.1 a 0 hd⟩
  have compact := isCompact_Icc.of_isClosed_subset closed small
  obtain ⟨m, hm, upper⟩ := compact.exists_isGreatest ⟨0, base⟩
  have ok : Firm b day g m := hm
  exact ⟨m, ⟨hm, upper⟩, fun _ =>
    ⟨fun h => ⟨h.1, upper h⟩, fun h => ok.lower h.1 h.2⟩⟩

/-- Negative control. Dropping passivity admits a fictitious perpetual 1 kW
on a zero-generation bus. The impossible charge factor doubles each unit. -/
theorem nonpassive_control :
    let bad : Battery := ⟨0, 1, 2, 2, 1⟩
    ¬ Valid bad ∧ Firm bad 1 (fun (_ : Unit) _ => 0) 1 := by
  dsimp only
  constructor
  · intro h
    have hh := h.charge_le
    norm_num at hh
  · refine ⟨by norm_num, fun σ => ⟨fun _ => 0, fun _ => 1, fun _ => 2,
      fun _ => ?_, fun _ => ?_⟩⟩
    · norm_num [storageBounds]
    · norm_num [chargeLimit, dischargeLimit, dayTrace, storedIncrement]

end

end EnergyLib.Storage.FirmSurplus
