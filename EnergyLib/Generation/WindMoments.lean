-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Renewables
import Mathlib.Tactic

/-!
# What two wind-speed counters can certify

Speed is divided by rated speed and power by nameplate. Fixed density,
area and extraction, instantaneous response, no cut-in or cut-out. The
weights are fractions of the observation interval. This is a statement
about information lost in averaging, not a forecast or a field power curve.
-/

@[expose] public section
noncomputable section
namespace EnergyLib.Generation.Wind

open EnergyLib.Foundations.Renewables

def output (x : ℝ) : ℝ := min 1 (x ^ 3)

/-- Normalize the native turbine at any positive rated speed. -/
theorem scaled (ρ area r e x : ℝ) (h : 0 ≤ availableWindPower ρ area r * e) :
    turbinePower (availableWindPower ρ area (r * x)) e (availableWindPower ρ area r * e) =
      (availableWindPower ρ area r * e) * output x := by
  unfold turbinePower output
  have key : availableWindPower ρ area (r * x) * e =
      availableWindPower ρ area r * e * x ^ 3 := by
    unfold availableWindPower
    ring
  rw [key]
  rcases le_total (x^3) 1 with hx | hx
  · rw [min_eq_right hx, min_eq_right (by simpa using mul_le_mul_of_nonneg_left hx h)]
  · rw [min_eq_left hx, mul_one, min_eq_left (by simpa using mul_le_mul_of_nonneg_left hx h)]

variable {n : ℕ}

def avg (w x : Fin n → ℝ) : ℝ := ∑ i, w i * x i

def second (w x : Fin n → ℝ) : ℝ := avg w (fun i => x i ^ 2)

def power (w x : Fin n → ℝ) : ℝ := avg w (fun i => output (x i))

structure Record (w x : Fin n → ℝ) : Prop where
  weights : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  speeds : ∀ i, 0 ≤ x i

theorem avg_le {w x y : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, x i ≤ y i) :
    avg w x ≤ avg w y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem quadratic {w : Fin n → ℝ} (h : ∑ i, w i = 1) (x : Fin n → ℝ) (a b c : ℝ) :
    avg w (fun i => a * x i ^ 2 + b * x i + c) =
      a * second w x + b * avg w x + c := by
  unfold second avg
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, h, one_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine congrArg (fun z : ℝ => z + c) (congrArg₂ (· + ·) ?_ ?_)
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- Tangent below the cubic and a quadratic through 0, 1 and the gust ceiling. -/
theorem raw_support (x t u : ℝ) (hx : 0 ≤ x) (hu : x ≤ u) (ht : 0 ≤ t)
    (hc : 3 * t ^ 2 * u - 2 * t ^ 3 ≤ 1) (hu1 : 1 ≤ u) :
    3 * t ^ 2 * x - 2 * t ^ 3 ≤ output x ∧
      u * output x ≤ (u + 1) * x - x ^ 2 := by
  constructor
  · refine le_min ?_ ?_
    · linarith only [hc, mul_le_mul_of_nonneg_left hu (sq_nonneg t)]
    · linarith only [mul_nonneg (sq_nonneg (x - t)) (show 0 ≤ x + 2 * t by linarith)]
  · rcases le_total x 1 with h | h
    · have z : output x ≤ x := (min_le_right _ _).trans (by
        linarith only [mul_nonneg (mul_nonneg hx (sub_nonneg.mpr h))
          (show 0 ≤ 1 + x by linarith)])
      linarith only [mul_le_mul_of_nonneg_left z (show 0 ≤ u by linarith),
        mul_nonneg hx (sub_nonneg.mpr h)]
    · linarith only [mul_le_mul_of_nonneg_left (show output x ≤ 1 from min_le_left _ _)
        (show 0 ≤ u by linarith), mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

theorem raw_bounds {w x : Fin n → ℝ} (h : Record w x) (t u : ℝ)
    (hu : ∀ i, x i ≤ u) (ht : 0 ≤ t) (hc : 3 * t ^ 2 * u - 2 * t ^ 3 ≤ 1)
    (hu1 : 1 ≤ u) :
    3 * t ^ 2 * avg w x - 2 * t ^ 3 ≤ power w x ∧
      u * power w x ≤ (u + 1) * avg w x - second w x := by
  have b := fun i => raw_support (x i) t u (h.speeds i) (hu i) ht hc hu1
  constructor
  · have z := quadratic h.mass x 0 (3*t^2) (-(2*t^3))
    rw [zero_mul, zero_add, ← sub_eq_add_neg] at z
    rw [← z]
    exact avg_le h.weights fun i => by simpa [sub_eq_add_neg] using (b i).1
  · have z : u * power w x = avg w (fun i => u * output (x i)) := by
      unfold power avg
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [z]
    calc
      _ ≤ avg w (fun i => -1 * x i ^ 2 + (u + 1) * x i + 0) :=
        avg_le h.weights fun i => by linarith only [(b i).2]
      _ = _ := by rw [quadratic h.mass]; ring

/-- Mean 1, variance 1/3, and a positive-duration maximum of 5/3. -/
def rawReport (w x : Fin n → ℝ) : Prop :=
  Record w x ∧ avg w x = 1 ∧ second w x = 4/3 ∧
    (∀ i, x i ≤ 5/3) ∧ ∃ i, 0 < w i ∧ x i = 5/3

set_option maxHeartbeats 600000 in
theorem raw_range (y : ℝ) :
    (∃ k : ℕ, ∃ w x : Fin k → ℝ, rawReport w x ∧ power w x = y) ↔
      1/2 ≤ y ∧ y ≤ 4/5 := by
  constructor
  · rintro ⟨k,w,x,⟨h,hm,hs,hu,_⟩,rfl⟩
    have b := raw_bounds h (1/2) (5/3) hu (by norm_num) (by norm_num) (by norm_num)
    rw [hm,hs] at b
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    let a := (y - 1/2) * (10/3)
    have ha : 0 ≤ a := by unfold a; linarith
    have hb : a ≤ 1 := by unfold a; linarith
    let w : Fin 4 → ℝ := ![a/5,(1-a)*4/7,a/2,(1-a)*3/7+a*3/10]
    let x : Fin 4 → ℝ := ![0,1/2,1,5/3]
    refine ⟨4,w,x,⟨⟨?_,?_,?_⟩,?_,?_,?_,3,?_,rfl⟩,?_⟩
    · intro i
      fin_cases i <;> norm_num [w] <;> linarith
    · norm_num [w, Fin.sum_univ_succ] <;> ring
    · intro i
      fin_cases i <;> norm_num [x]
    · norm_num [avg,w,x,Fin.sum_univ_succ] <;> ring
    · norm_num [second,avg,w,x,Fin.sum_univ_succ] <;> ring
    · intro i
      fin_cases i <;> norm_num [x]
    · norm_num [w] <;> linarith
    · norm_num [power,avg,w,x,output,Fin.sum_univ_succ,min_def,a] <;> ring

def clip (x : Fin n → ℝ) (i : Fin n) : ℝ := min 1 (x i)

def estimate (m s : ℝ) : ℝ := (3/2)*s + (-9/16)*m + 1/32

/-- The shifted cubic Chebyshev residual factors with two double contacts. -/
theorem residual (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    estimate x (x^2) - 1/32 ≤ x^3 ∧ x^3 ≤ estimate x (x^2) + 1/32 := by
  unfold estimate
  constructor
  · linarith only [mul_nonneg hx (sq_nonneg (x - 3/4))]
  · linarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (x - 1/4))]

theorem clipped_cube (x : ℝ) : output x = (min 1 x)^3 := by
  unfold output
  rcases le_total x 1 with h | h
  · have b : x^3 ≤ 1 := by
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x + 1/2)), h]
    rw [min_eq_right b, min_eq_right h]
  · have b : 1 ≤ x^3 := by
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x + 1/2)), h]
    rw [min_eq_left b, min_eq_left h, one_pow]

theorem estimate_error {w x : Fin n → ℝ} (h : Record w x) :
    |power w x - estimate (avg w (clip x)) (second w (clip x))| ≤ 1/32 := by
  have b (i : Fin n) := residual (clip x i) (le_min zero_le_one (h.speeds i)) (min_le_left _ _)
  have l : avg w (fun i => (3/2)*clip x i ^ 2 + (-9/16)*clip x i + 0) ≤ power w x := by
    refine avg_le h.weights fun i => ?_
    rw [clipped_cube]
    change _ ≤ clip x i ^ 3
    have e := (b i).1
    unfold estimate at e
    linarith
  have u : power w x ≤ avg w (fun i => (3/2)*clip x i ^ 2 + (-9/16)*clip x i + 1/16) := by
    refine avg_le h.weights fun i => ?_
    rw [clipped_cube]
    change clip x i ^ 3 ≤ _
    have e := (b i).2
    unfold estimate at e
    linarith
  rw [quadratic h.mass] at l u
  unfold estimate
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Even nonlinear estimators cannot lower the uniform error. -/
theorem unavoidable (F : ℝ → ℝ → ℝ) (ε : ℝ)
    (h : ∀ (w x : Fin 2 → ℝ), Record w x →
      |power w x - F (avg w (clip x)) (second w (clip x))| ≤ ε) : 1/32 ≤ ε := by
  let w : Fin 2 → ℝ := ![1/3,2/3]
  let x : Fin 2 → ℝ := ![0,3/4]
  let z : Fin 2 → ℝ := ![1,1/4]
  have a : Record w x := by
    constructor
    · intro i; fin_cases i <;> norm_num [w]
    · norm_num [w,Fin.sum_univ_succ]
    · intro i; fin_cases i <;> norm_num [x]
  have b : Record w z := by
    constructor
    · exact a.weights
    · exact a.mass
    · intro i; fin_cases i <;> norm_num [z]
  have l := abs_le.mp (h w x a)
  have u := abs_le.mp (h w z b)
  norm_num [power,output,avg,second,clip,w,x,z,Fin.sum_univ_succ,min_def] at l u
  linarith

end EnergyLib.Generation.Wind
end
