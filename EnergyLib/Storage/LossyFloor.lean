-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.FirmSurplus
public import EnergyLib.Storage.RenewableSizing

/-!
# The exact usable storage floor with power limits and two conversion losses

Fix the input and output ratings, conversion fractions and a constant load in kW.
The profile theorem also allows demand to vary by slot and by day type.
Scale every slot of a finite menu of nonnegative one-hour yield profiles by the
same nonnegative plant size. A slot with positive yield can eventually serve
the load and charge at full input power. A zero slot must draw the entire load
through the output converter.

This gives a finite attaining size, without a limiting argument or a positive
lower bound supplied by the caller. The size saturating all inputs need not be
the smallest attaining size. The *storage* floor is exact. No idle losses,
ramping, network limits, costs or external purchases are included.
-/

@[expose] public section

namespace EnergyLib.Storage.FirmSurplus

noncomputable section

variable {ι : Type*} {day : ℕ} {b : Battery} {L : ℝ} {g h : ι → ℕ → ℝ}

/-- Keep the very same trajectories. Supply above load plus the charger input
limit is immaterial even to a plan that cycles energy or knows the future. -/
theorem Firm.transfer (hd : 0 < day) (hf : Firm b day g L)
    (hc : ∀ a i, i < day → min (g a i) (L + b.input) ≤ h a i) :
    Firm b day h L := by
  refine ⟨hf.1, fun σ => ?_⟩
  obtain ⟨x, c, d, hx⟩ := hf.2 σ
  refine ⟨x, c, d, hx.1, fun k => ?_⟩
  obtain ⟨hin, hout, hbus, he⟩ := hx.2 k
  refine ⟨hin, hout, ?_, he⟩
  have hu : min (dayTrace day σ g k) (L + b.input) ≤ dayTrace day σ h k :=
    hc _ _ (Nat.mod_lt k hd)
  have hlim : c k ≤ b.input := by simpa using hin.2
  rcases le_total (dayTrace day σ g k) (L + b.input) with hw | hw
  · rw [min_eq_left hw] at hu
    exact hbus.trans (add_le_add hu le_rfl)
  · rw [min_eq_right hw] at hu
    linarith only [hu, hout.1, hlim]

/-- Supply sufficient to serve the load and saturate the input whenever lit. -/
def fullSupply (b : Battery) (L : ℝ) (g : ι → ℕ → ℝ) (a : ι) (k : ℕ) : ℝ :=
  if g a k = 0 then 0 else L + b.input

/-- Best possible stored-energy increment in kWh at each slot. -/
def ceilingNet (b : Battery) (L : ℝ) (g : ι → ℕ → ℝ) (a : ι) (k : ℕ) : ℝ :=
  if g a k = 0 then -(L / b.discharge) else b.charge * b.input

theorem fullSupply_net (v : Valid b) (hl : 0 ≤ L) (g : ι → ℕ → ℝ) (a : ι) (i : ℕ) :
    fill b L (fullSupply b L g a i) - draw b L (fullSupply b L g a i) =
      ceilingNet b L g a i := by
  by_cases hz : g a i = 0
  · simp [fullSupply, ceilingNet, fill, draw, hz, max_eq_right hl,
      max_eq_left (neg_nonpos.mpr hl), min_eq_right v.input]
  · simp [fullSupply, ceilingNet, fill, draw, hz, max_eq_right v.input,
      max_eq_left (neg_nonpos.mpr v.input)]

theorem firm_fullSupply_iff [Fintype ι] [Nonempty ι] (v : Valid b) (hd : 0 < day)
    (hl : 0 ≤ L) :
    Firm b day (fullSupply b L g) L ↔
      (∀ a i, i < day → g a i = 0 → L ≤ b.output) ∧
      (∀ a, 0 ≤ cumEnergy (ceilingNet b L g a) day) ∧
      switchingDrawdown day (ceilingNet b L g) ≤ b.capacity := by
  rw [firm_capacity_iff v hd, and_iff_right hl]
  simp only [fullSupply_net v hl]
  refine and_congr_left fun _ => ?_
  constructor
  · intro hp a i hi hz
    simpa [fullSupply, hz] using hp a i hi
  · intro hp a i hi
    by_cases hz : g a i = 0
    · simpa [fullSupply, hz] using hp a i hi hz
    · simp only [fullSupply, ite_eq_right hz]
      linarith only [v.input, v.output]

section Finite

variable [Fintype ι] [Nonempty ι]

/-- A finite installation that fills every lit slot to the extent useful.
The maximum includes zero and ignores zero denominators. -/
def fullScale (b : Battery) (day : ℕ) (g : ι → ℕ → ℝ) (L : ℝ) [NeZero day] : ℝ :=
  scaleFloor (fun z : ι × Fin day => g z.1 z.2) (fun _ => L + b.input)

/-- A concrete installation suffices. Extra generation above this level
may be discarded, so the result also applies to any larger plant. -/
theorem Firm.at_fullScale [NeZero day] (hd : 0 < day)
    (hg : ∀ a i, i < day → 0 ≤ g a i) (hf : Firm b day (fullSupply b L g) L) :
    0 ≤ fullScale b day g L ∧ Firm b day (plantOutput g (fullScale b day g L)) L := by
  let X := fullScale b day g L
  have hbound := (scaleFloor_le_iff (fun z : ι × Fin day => g z.1 z.2)
    (fun _ => L + b.input) X).mp le_rfl
  refine ⟨hbound.1, hf.transfer hd fun a i hi => ?_⟩
  apply (min_le_left _ _).trans
  unfold fullSupply plantOutput
  rcases (hg a i hi).eq_or_lt with he | hp
  · rw [← he, ite_eq_left rfl, mul_zero]
  · rw [ite_eq_right hp.ne']
    exact (div_le_iff₀ hp).mp (hbound.2 (a, ⟨i, hi⟩) hp)

/-- The entire feasible set of batteries is unchanged if we prescribe a
single sufficiently large plant. Its size is independent of usable capacity. -/
theorem exists_plant_iff_fullSupply (hd : 0 < day)
    (hg : ∀ a i, i < day → 0 ≤ g a i) :
    (∃ x : ℝ, 0 ≤ x ∧ Firm b day (plantOutput g x) L) ↔
      Firm b day (fullSupply b L g) L := by
  constructor
  · rintro ⟨x, _, hf⟩
    apply hf.transfer hd
    intro a i _
    by_cases hz : g a i = 0
    · simp only [plantOutput, fullSupply, hz, mul_zero, ite_true]
      exact min_le_left _ _
    · rw [fullSupply, ite_eq_right hz]
      exact min_le_right _ _
  · intro hf
    let _ : NeZero day := ⟨hd.ne'⟩
    exact ⟨_, hf.at_fullScale hd hg⟩

/-- **Sharp floor.** Failure of power or recurring balance is fatal at every
capacity. Otherwise storage at equality suffices for all infinite orders. -/
theorem lossy_floor_iff (v : Valid b) (hd : 0 < day) (hl : 0 ≤ L)
    (hg : ∀ a i, i < day → 0 ≤ g a i) :
    (∃ x : ℝ, 0 ≤ x ∧ Firm b day (plantOutput g x) L) ↔
      (∀ a i, i < day → g a i = 0 → L ≤ b.output) ∧
      (∀ a, 0 ≤ cumEnergy (ceilingNet b L g a) day) ∧
      switchingDrawdown day (ceilingNet b L g) ≤ b.capacity := by
  rw [exists_plant_iff_fullSupply hd hg, firm_fullSupply_iff v hd hl]

/-- The sharp floor is attained as an actual storage choice with the original
power ratings. The side conditions do not depend on the trial capacity. -/
theorem lossy_floor_isLeast (v : Valid b) (hd : 0 < day) (hl : 0 ≤ L)
    (hg : ∀ a i, i < day → 0 ≤ g a i)
    (hp : ∀ a i, i < day → g a i = 0 → L ≤ b.output)
    (hb : ∀ a, 0 ≤ cumEnergy (ceilingNet b L g a) day) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∃ x : ℝ, 0 ≤ x ∧
        Firm { b with capacity := C } day (plantOutput g x) L}
      (switchingDrawdown day (ceilingNet b L g)) := by
  let D := switchingDrawdown day (ceilingNet b L g)
  have fits (C : ℝ) (hC : 0 ≤ C) :
      (∃ x : ℝ, 0 ≤ x ∧ Firm { b with capacity := C } day (plantOutput g x) L) ↔
        D ≤ C := by
    have vc : Valid { b with capacity := C } :=
      ⟨hC, v.input, v.output, v.charge, v.discharge, v.charge_le, v.discharge_le⟩
    rw [lossy_floor_iff vc hd hl hg]
    exact ⟨fun h => h.2.2, fun h => ⟨hp, hb, h⟩⟩
  have ht := (dayTest_iff day (ceilingNet b L g) D).mpr ⟨hb, le_rfl⟩
  obtain ⟨a⟩ := ‹Nonempty ι›
  have hD : 0 ≤ D := by
    simpa using (maxDrawdown_le_iff _ _ _).mp (ht.2.1 a) 0 0 le_rfl (Nat.zero_le day)
  exact ⟨⟨hD, (fits D hD).mpr le_rfl⟩, fun C h => (fits C h.1).mp h.2⟩

/-- Slot-dependent load and generation may be correlated. The signed bus
input is generation less current demand. A negative value is an obligation
to discharge. The zero in `Firm` is the additional constant service required.
The proof reuses the same physical dispatch and saturation argument. -/
theorem profile_floor_iff (v : Valid b) (hd : 0 < day)
    {d : ι → ℕ → ℝ} (hl : ∀ a i, 0 ≤ d a i)
    (hg : ∀ a i, i < day → 0 ≤ g a i) :
    (∃ x : ℝ, 0 ≤ x ∧ Firm b day (fun a i => x * g a i - d a i) 0) ↔
      (∀ a i, i < day → g a i = 0 → d a i ≤ b.output) ∧
      (∀ a, 0 ≤ cumEnergy (fun i => ceilingNet b (d a i) g a i) day) ∧
      switchingDrawdown day (fun a i => ceilingNet b (d a i) g a i) ≤ b.capacity := by
  let s := fun a i => fullSupply b (d a i) g a i - d a i
  have cap : (∃ x : ℝ, 0 ≤ x ∧ Firm b day (fun a i => x * g a i - d a i) 0) ↔
      Firm b day s 0 := by
    constructor
    · rintro ⟨x, _, hf⟩
      apply hf.transfer hd
      intro a i _
      by_cases hz : g a i = 0
      · simp only [s, fullSupply, hz, mul_zero, ite_true]
        exact min_le_left _ _
      · simp [s, fullSupply, hz]
    · intro hf
      let _ : NeZero day := ⟨hd.ne'⟩
      let y := fun z : ι × Fin day => g z.1 z.2
      let r := fun z : ι × Fin day => d z.1 z.2 + b.input
      let X := scaleFloor y r
      have hX := (scaleFloor_le_iff y r X).mp le_rfl
      refine ⟨X, hX.1, hf.transfer hd fun a i hi => ?_⟩
      apply (min_le_left _ _).trans
      refine sub_le_sub ?_ le_rfl
      rcases (hg a i hi).eq_or_lt with he | hp
      · simp [fullSupply, ← he]
      · rw [fullSupply, ite_eq_right hp.ne']
        exact (div_le_iff₀ hp).mp (hX.2 (a, ⟨i, hi⟩) hp)
  have net (a i) : fill b 0 (s a i) - draw b 0 (s a i) =
      ceilingNet b (d a i) g a i := by
    rw [← fullSupply_net v (hl a i)]
    simp [s, fill, draw]
  rw [cap, firm_capacity_iff v hd, and_iff_right (le_refl (0 : ℝ))]
  simp only [net]
  refine and_congr_left fun _ => ?_
  constructor
  · intro hp a i hi hz
    have h := hp a i hi
    simp only [s, fullSupply, hz, ite_true] at h
    linarith only [h]
  · intro hp a i hi
    change 0 ≤ fullSupply b (d a i) g a i - d a i + b.output
    by_cases hz : g a i = 0
    · rw [fullSupply, ite_eq_left hz]
      linarith only [hp a i hi hz]
    · rw [fullSupply, ite_eq_right hz]
      linarith only [v.input, v.output]

end Finite

/-! ### Interrupted recharging

Each lit slot can add one stored kWh and each dark slot needs two. Under
arbitrary switching, four dark slots separated by only two lit slots force
six stored kWh. The longest consecutive run of darkness lasts two slots.
-/

/-- Two six-hour profiles, with interrupted charging at opposite ends. -/
def interruptedYield (a : Bool) (i : ℕ) : ℝ :=
  if a then (if i = 3 ∨ i = 5 then 0 else 1)
  else (if i = 0 ∨ i = 2 then 0 else 1)

/-- An exact storage requirement strictly above the energy of the longest
dark run. Generation size is unrestricted, but the input is capped at 2 kW. -/
theorem interrupted_six (C : ℝ) (hC : 0 ≤ C) :
    (∃ x : ℝ, 0 ≤ x ∧ Firm ⟨C, 2, 1, 1/2, 1/2⟩ 6 (plantOutput interruptedYield x) 1) ↔
      6 ≤ C := by
  let b : Battery := ⟨C, 2, 1, 1/2, 1/2⟩
  have v : Valid b := by constructor <;> norm_num [b, hC]
  have hg : ∀ a i, i < 6 → 0 ≤ interruptedYield a i := by
    intro a i _
    unfold interruptedYield
    split_ifs <;> norm_num
  let f := ceilingNet b 1 interruptedYield
  have bal (a) : cumEnergy (f a) 6 = 0 := by
    cases a <;> norm_num [f, b, ceilingNet, interruptedYield, cumEnergy, Finset.sum_range_succ]
  have hn (a) : 0 ≤ cumEnergy (f a) 6 := (bal a).ge
  have power : ∀ a i, i < 6 → interruptedYield a i = 0 → (1 : ℝ) ≤ b.output :=
    fun _ _ _ _ => le_rfl
  rw [lossy_floor_iff v (by decide : 0 < 6) (by norm_num : (0 : ℝ) ≤ 1) hg,
    and_iff_right power, and_iff_right hn]
  change switchingDrawdown 6 f ≤ C ↔ 6 ≤ C
  rw [← (dayTest_iff 6 f C).trans (and_iff_right hn)]
  constructor
  · intro ht
    have hu := (prefix_mem_interval (f true) (show 3 ≤ 6 by decide)).2
    have hv := (prefix_mem_interval (f false) (show 3 ≤ 6 by decide)).1
    have high : cumEnergy (f true) 3 = 3 := by
      norm_num [f, b, ceilingNet, interruptedYield, cumEnergy, Finset.sum_range_succ]
    have low : cumEnergy (f false) 3 = -3 := by
      norm_num [f, b, ceilingNet, interruptedYield, cumEnergy, Finset.sum_range_succ]
    linarith only [ht.2.2 true false, hu, hv, high, low, bal true]
  · intro h
    have band (a) (i : ℕ) (hi : i ≤ 6) :
        -3 ≤ cumEnergy (f a) i ∧ cumEnergy (f a) i ≤ 3 := by
      cases a <;> interval_cases i <;>
        norm_num [f, b, ceilingNet, interruptedYield, cumEnergy, Finset.sum_range_succ]
    refine ⟨hn, fun a => ?_, fun a d => ?_⟩
    · rw [maxDrawdown_le_iff]
      intro i j hij hj
      linarith only [(band a i (hij.trans hj)).2, (band a j hj).1, h]
    · obtain ⟨i, hi, ei⟩ := maxPrefix_attained 6 (f a)
      obtain ⟨j, hj, ej⟩ := minPrefix_attained 6 (f d)
      linarith only [ei, ej, (band a i hi).2, (band d j hj).1, bal a, h]

end
end EnergyLib.Storage.FirmSurplus
