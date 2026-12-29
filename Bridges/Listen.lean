-- SPDX-License-Identifier: 0BSD
module

public import MathEconLib.Probability.FinDist.Expect
public import WaveLib.Seed.Channels
public import EnergyLib.Reliability.NoisyWarning

/-!
# Adaptive outage warnings with sunk batteries
Each site has D-H dedicated usable kWh. While receiving, transfer equally.
At commitment choose any West fraction of the remaining F kWh.
Signals enter the decision state only via the received sample.
-/
@[expose] public noncomputable section
namespace EnergyLib.Listen
open MathEconLib.Probability WaveLib.Channels

abbrev Share := Set.Icc (0 : ℝ) 1

def route (H F V w u : ℝ) :=
  V * (w * ((H-F)/2 + F*(1-u)) + (1-w)*((H-F)/2 + F*u))

def stop (H F V w : ℝ) := V*((H-F)/2 + F*min w (1-w))

/-- Correspondence to the symmetric two-site EnergyLib recourse bill.
Remove the sunk equipment purchase. The reported site receives the full
flexible tranche plus its share of the earlier even split. -/
theorem recourse (D H F V p e : ℝ) (hf : 0 ≤ F) (hh : F ≤ H) (he : e ≤ 1/2) :
    NoisyWarning.cost D H p V e (D-H) (D-H) ((H-F)/2+F) ((H-F)/2) -
      2*p*(D-H) = stop H F V e := by
  unfold NoisyWarning.cost NoisyWarning.rightGap NoisyWarning.wrongGap stop
  rw [min_eq_left (by linarith : e ≤ 1-e)]
  rw [max_eq_right (by linarith : 0 ≤ D-(D-H)-((H-F)/2+F)),
      max_eq_right (by linarith : 0 ≤ D-(D-H)-(H-(H-F)/2)),
      max_eq_right (by linarith : 0 ≤ D-(D-H)-(H-((H-F)/2+F))),
      max_eq_right (by linarith : 0 ≤ D-(D-H)-(H-F)/2)]
  ring

/-- Compared with a balanced guess the useful energy is proportional to
remaining capacity times absolute posterior bias. -/
theorem confidence (H F V w : ℝ) :
    V*H/2 - stop H F V w = V*F*|w-1/2| := by
  unfold stop
  rcases le_total w (1-w) with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith : w-1/2 ≤ 0)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith : 0 ≤ w-1/2)]
    ring

def send (w : ℝ) : Share :=
  if w ≤ 1-w then ⟨0, le_rfl, zero_le_one⟩ else ⟨1, zero_le_one, le_rfl⟩

theorem dispatch (H F V w : ℝ) :
    route H F V w (send w) = stop H F V w := by
  unfold send route stop
  split
  · rename_i h
    rw [min_eq_left h]
    dsimp
    ring
  · rename_i h
    rw [min_eq_right (le_of_not_ge h)]
    dsimp
    ring

theorem route_bound (H F V w : ℝ) (hf : 0 ≤ F) (hv : 0 ≤ V) (u : Share) :
    stop H F V w ≤ route H F V w u := by
  unfold stop route
  apply mul_le_mul_of_nonneg_left _ hv
  have a := mul_le_mul_of_nonneg_right (min_le_left w (1-w))
    (mul_nonneg hf (sub_nonneg.mpr u.property.2))
  have c := mul_le_mul_of_nonneg_right (min_le_right w (1-w)) (mul_nonneg hf u.property.1)
  linarith only [a,c]

/-- A sufficient state may include the whole observation history.
The predictive law and posterior must be supplied by a calibrated model. -/
structure Feed (S Ω : Type) [Fintype Ω] where
  H : ℝ
  V : ℝ
  left : S → ℝ
  west : S → ℝ
  fee : S → ℝ
  law : S → FinDist Ω
  gain : S → ℝ
  signal : S → Ω → ℕ → ℝ
  noise : S → Ω → ℕ → ℝ
  clock : S → ℕ
  update : S → ℝ → S
  hv : 0 ≤ V
  hf : ∀ s, 0 ≤ left s

variable {S Ω : Type} [Fintype Ω] (m : Feed S Ω)

def nextState (s : S) (i : Ω) :=
  m.update s (additiveChannel (m.gain s) (m.signal s i) (m.noise s i) (m.clock s))

theorem indistinguishable (s : S) (i j : Ω)
    (h : m.gain s * m.signal s i (m.clock s) + m.noise s i (m.clock s) =
      m.gain s * m.signal s j (m.clock s) + m.noise s j (m.clock s)) :
    nextState m s i = nextState m s j := congrArg (m.update s) h

def now (s : S) := stop m.H (m.left s) m.V (m.west s)
def more (v : S → ℝ) (s : S) :=
  m.fee s + (m.law s).expect (fun i => v (nextState m s i))

theorem more_mono {v z : S → ℝ} (h : ∀ s, v s ≤ z s) (s : S) :
    more m v s ≤ more m z s :=
  add_le_add le_rfl ((m.law s).expect_mono _ _ fun i => h (nextState m s i))

def value : ℕ → S → ℝ
  | 0 => now m
  | n+1 => fun s => min (now m s) (more m (value n) s)

abbrev Policy (X : Type) := ℕ → X → Option Share

/-- None requests one more sample. At the hard deadline dispatch optimally. -/
def cost (π : Policy S) : ℕ → S → ℝ
  | 0 => now m
  | n+1 => fun s => match π n s with
    | some u => route m.H (m.left s) m.V (m.west s) u
    | none => more m (cost π n) s

def rule : Policy S := fun n s =>
  if now m s ≤ more m (value m n) s then some (send (m.west s)) else none

theorem lower (π : Policy S) (n : ℕ) (s : S) : value m n s ≤ cost m π n s := by
  induction n generalizing s with
  | zero => simp [value, cost]
  | succ n ih =>
    simp only [value, cost]
    cases π n s with
    | none => exact (min_le_right _ _).trans (more_mono m ih s)
    | some u =>
      exact (min_le_left _ _).trans (route_bound m.H (m.left s) m.V (m.west s) (m.hf s) m.hv u)

theorem attain (n : ℕ) : cost m (rule m) n = value m n := by
  induction n with
  | zero => simp [cost, value]
  | succ n ih =>
    funext s
    simp only [cost, value, ih]
    by_cases h : now m s ≤ more m (value m n) s
    · rw [min_eq_left h]
      simp only [rule, h, ↓reduceIte]
      exact dispatch _ _ _ _
    · rw [min_eq_right (le_of_not_ge h)]
      simp [rule, h]

theorem optimal (n : ℕ) (s : S) :
    IsLeast {x | ∃ π, x = cost m π n s} (value m n s) := by
  refine ⟨⟨rule m, by rw [attain]⟩, ?_⟩
  rintro _ ⟨π, rfl⟩
  exact lower m π n s

theorem listen_iff (n : ℕ) (s : S) :
    rule m n s = none ↔ m.fee s < now m s -
      (m.law s).expect (fun i => value m n (nextState m s i)) := by
  unfold rule more
  split <;> simp <;> linarith

theorem horizon (n : ℕ) (s : S) : value m (n+1) s ≤ value m n s := by
  induction n generalizing s with
  | zero => simp [value]
  | succ n ih =>
    exact min_le_min (le_refl (now m s)) (more_mono m ih s)

/-- Exact loss from committing now to one action across all next reports.
x and y are the stop and continue bills at a received sample. -/
theorem adaptivity_gap (d : FinDist Ω) (x y : Ω → ℝ) :
    min (d.expect x) (d.expect y) - d.expect (fun i => min (x i) (y i)) =
      min (d.expect (fun i => max 0 (x i-y i))) (d.expect (fun i => max 0 (y i-x i))) := by
  let z := fun i => min (x i) (y i)
  have hx : x = z + (fun i => max 0 (x i-y i)) := by
    funext i
    simp only [Pi.add_apply, z]
    rcases le_total (x i) (y i) with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
      ring
  have hy : y = z + (fun i => max 0 (y i-x i)) := by
    funext i
    simp only [Pi.add_apply, z]
    rcases le_total (x i) (y i) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), add_zero]
  have ex := (congrArg (fun f : Ω → ℝ => d.expect f) hx).trans (d.expect_add _ _)
  have ey := (congrArg (fun f : Ω → ℝ => d.expect f) hy).trans (d.expect_add _ _)
  rw [ex, ey]
  change min (d.expect z + _) (d.expect z + _) - d.expect z = _
  generalize d.expect z = r
  rw [min_def, min_def]
  split <;> split <;> linarith

/-- First alert resolves half of cases. Second resolves all. With two
samples left, each costs 40 and strands one kWh of flexible routing. -/
theorem example_gap :
    let clear := stop 8 7 100 1
    let unclear := stop 8 7 100 (1/2)
    let second := 40 + stop 8 6 100 1
    40 + (min clear second + min unclear second)/2 = 135 ∧
    min (stop 8 8 100 (1/2)) (min (40+(clear+unclear)/2) (40+second)) = 180 ∧
    (135:ℝ) < 180 := by
  norm_num [stop, min_def]

end EnergyLib.Listen
