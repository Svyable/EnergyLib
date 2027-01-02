-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Dispatch.Foresight.Certify
public import EnergyLib.Foundations.Dispatch
public import EnergyLib.Foundations.StorageOperations

/-!
# Generators and batteries

Both devices use the library's existing one-step models. A generator moves its
output within ramp limits. A battery moves its stored energy by charging and
discharging with losses.
-/

@[expose] public noncomputable section
namespace EnergyLib.Dispatch.Foresight

open EnergyLib.Foundations.Dispatch EnergyLib.Foundations.StorageOperations

theorem follows_iff_ramp (T : Task) (x : ℕ → ℝ) :
    Follows T x ↔ ∀ t, rampFeasible (x t) (x (t + 1)) (T.up t) (T.down t) :=
  forall_congr' fun t => by
    unfold rampFeasible
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Stored energy can follow the path with feasible grid-side charge and
discharge, limited by input power `c`, output power `d` and period length `h`. -/
def BatteryRuns (c d ηc ηd h : ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ charge discharge : ℕ → ℝ, ∀ t, chargeLimit (charge t) c h ∧ dischargeLimit (discharge t) d h ∧
    x (t + 1) = storageStep (x t) 1 (storedIncrement (charge t) (discharge t) ηc ηd)

/-- Rate limits seen by stored energy. -/
def batteryTask (c d ηc ηd h : ℝ) (reserve ceiling : ℕ → ℝ) : Task :=
  ⟨reserve, ceiling, fun _ => ηc * (c * h), fun _ => d * h / ηd⟩

theorem batteryRuns_iff {c d ηc ηd h : ℝ} (hc : 0 ≤ c * h) (hd : 0 ≤ d * h) (h1 : 0 < ηc)
    (h2 : 0 < ηd) (reserve ceiling x : ℕ → ℝ) :
    BatteryRuns c d ηc ηd h x ↔ Follows (batteryTask c d ηc ηd h reserve ceiling) x := by
  constructor
  · rintro ⟨a, b, hab⟩ t
    obtain ⟨⟨ha0, ha⟩, ⟨hb0, hb⟩, hx⟩ := hab t
    have e1 := mul_le_mul_of_nonneg_left ha h1.le
    have e2 := div_le_div_of_nonneg_right hb h2.le
    have e3 := mul_nonneg h1.le ha0
    have e4 := div_nonneg hb0 h2.le
    simp only [storageStep, storedIncrement, one_mul] at hx
    simp only [batteryTask]
    constructor <;> linarith
  · intro hf
    refine ⟨fun t => max 0 ((x (t + 1) - x t) / ηc), fun t => max 0 ((x t - x (t + 1)) * ηd),
      fun t => ?_⟩
    obtain ⟨hu, hv⟩ := hf t
    simp only [batteryTask] at hu hv
    refine ⟨⟨le_max_left _ _, max_le hc ?_⟩, ⟨le_max_left _ _, max_le hd ?_⟩, ?_⟩
    · rw [div_le_iff₀ h1]; linarith
    · rw [← le_div_iff₀ h2]; linarith
    · simp only [storageStep, storedIncrement, one_mul]
      rcases le_total (x t) (x (t + 1)) with h | h
      · rw [max_eq_right (div_nonneg (sub_nonneg.2 h) h1.le),
          max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) h2.le)]
        field_simp
        ring
      · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) h1.le),
          max_eq_right (mul_nonneg (sub_nonneg.2 h) h2.le)]
        field_simp
        ring

/-- **Exact battery foresight.** A battery of capacity `C` can meet every
solvable schedule of reserve and headroom limits exactly when charging and
discharging together could cross the capacity in `H + 1` periods. -/
theorem battery_foresight_iff {C c d ηc ηd h : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c * h) (hd : 0 ≤ d * h)
    (h1 : 0 < ηc) (h2 : 0 < ηd) (H : ℕ) :
    (∃ π : Policy, π.Foresees H ∧ ∀ reserve ceiling : ℕ → ℝ,
      (∀ t, 0 ≤ reserve t) → (∀ t, ceiling t ≤ C) →
      (∃ x, BatteryRuns c d ηc ηd h x ∧ ∀ t, storageBounds (reserve t) (ceiling t) (x t)) →
      BatteryRuns c d ηc ηd h (π (batteryTask c d ηc ηd h reserve ceiling)) ∧
        ∀ t, storageBounds (reserve t) (ceiling t)
          (π (batteryTask c d ηc ηd h reserve ceiling) t)) ↔
      C ≤ (ηc * (c * h) + d * h / ηd) * (H + 1) := by
  have hp : 0 ≤ ηc * (c * h) := mul_nonneg h1.le hc
  have hq : 0 ≤ d * h / ηd := div_nonneg hd h2.le
  constructor
  · rintro ⟨π, hπ, hg⟩
    have run : ∀ T : Task, InClass C (ηc * (c * h)) (d * h / ηd) T → Solvable T →
        batteryTask c d ηc ηd h T.lo T.hi = T → Follows T (π T) ∧ miss T (π T) (H + 1) = 0 := by
      intro T hT ⟨x, hx, hb⟩ he
      have g := hg T.lo T.hi hT.lo_nonneg hT.hi_le
        ⟨x, (batteryRuns_iff hc hd h1 h2 T.lo T.hi x).2 (he ▸ hx), fun t => by
          have := hb t
          simpa [storageBounds] using this⟩
      rw [he] at g
      have f := (batteryRuns_iff hc hd h1 h2 T.lo T.hi (π T)).1 g.1
      rw [he] at f
      refine ⟨f, ?_⟩
      have := g.2 (H + 1)
      exact max_eq_left (max_le (by linarith [this.1]) (by linarith [this.2]))
    have rS := run _ (surge_inClass hC _ _ H) (surge_solvable hC hp hq H) rfl
    have rD := run _ (drop_inClass hC _ _ H) (drop_solvable hC hp hq H) rfl
    have key := two_futures H (fun _ : Unit => 1) (by simp) (by simp) (fun _ => π)
      (fun _ => hπ) (fun _ => rS.1) fun _ => rD.1
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, rS.2, rD.2, or_self] at key
    have := (le_max_right _ _).trans key
    linarith
  · intro hH
    obtain ⟨π, hπ, hg⟩ := (foresight_enough_iff hC hp hq H).2 hH
    refine ⟨π, hπ, fun r u hr hu ⟨x, hx, hb⟩ => ?_⟩
    have g := hg (batteryTask c d ηc ηd h r u) ⟨hr, hu, fun _ => le_rfl, fun _ => le_rfl⟩
      ⟨x, (batteryRuns_iff hc hd h1 h2 r u x).1 hx, fun t => by
        have := hb t
        simpa [batteryTask, storageBounds] using this⟩
    refine ⟨(batteryRuns_iff hc hd h1 h2 r u _).2 g.1, fun t => ?_⟩
    have := g.2.1 t
    simpa [batteryTask, storageBounds] using this

/-- An 8 MWh range moving 2 MWh per period each way. One period of foresight
operates it and none does not. Three-step windows certify it and two do not. -/
theorem eight_two :
    ((∃ π : Policy, π.Foresees 1 ∧ π.Guarantees 8 2 2 0) ∧
      ¬ ∃ π : Policy, π.Foresees 0 ∧ π.Guarantees 8 2 2 0) ∧
    ((∀ T, InClass 8 2 2 T → (∀ a, WindowSolvable T a 3) → Solvable T) ∧
      ¬ ∀ T, InClass 8 2 2 T → (∀ a, WindowSolvable T a 2) → Solvable T) := by
  rw [foresight_enough_iff (by norm_num) (by norm_num) (by norm_num),
    foresight_enough_iff (by norm_num) (by norm_num) (by norm_num),
    windows_certify_iff (by norm_num) (by norm_num) (by norm_num),
    windows_certify_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end EnergyLib.Dispatch.Foresight
