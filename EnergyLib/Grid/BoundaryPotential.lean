-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Transmission

/-!
# Boundary potential recovery

An exact complete oriented difference matrix comes from real node potentials
if and only if all triangle identities hold. A chosen reference removes the
single global additive gauge. This assumes complete pairwise difference data,
not merely a disconnected collection of measured edges. It applies to phase
differences in the lossless linear proxy, not to arbitrary AC measurements.

Inspired by the translation-cancellation and exact-transfer mechanisms in
arithmetic tensor papers VIII, X and XI; all proofs are elementary real algebra.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.BoundaryPotential
open EnergyLib.Foundations.Transmission

variable {ι : Type*}

/-- Complete oriented differences satisfy the triangle or cocycle identity. -/
def TriangleLaw (d : ι → ι → ℝ) : Prop :=
  ∀ i j k, d i j + d j k = d i k

/-- The observations are exactly the differences of node potentials. -/
def Represents (d : ι → ι → ℝ) (x : ι → ℝ) : Prop :=
  ∀ i j, d i j = x i - x j

/-- An observed reference column produces a canonical candidate. -/
def anchored (d : ι → ι → ℝ) (r : ι) : ι → ℝ := fun i => d i r

theorem represents_triangle {d : ι → ι → ℝ} {x : ι → ℝ}
    (h : Represents d x) : TriangleLaw d := by
  intro i j k
  rw [h i j, h j k, h i k]
  ring

theorem triangle_diagonal {d : ι → ι → ℝ} (h : TriangleLaw d) (i : ι) :
    d i i = 0 := by
  linarith [h i i i]

theorem triangle_antisymm {d : ι → ι → ℝ} (h : TriangleLaw d) (i j : ι) :
    d i j = -d j i := by
  linarith [h i j i, triangle_diagonal h i]

/-- Exact anchored reconstruction; no optimization or spectral assumption. -/
theorem anchored_represents {d : ι → ι → ℝ} (h : TriangleLaw d) (r : ι) :
    Represents d (anchored d r) := by
  intro i j
  unfold anchored
  linarith [h i j r]

/-- The triangle law completely characterizes the representable matrices on a
nonempty set with a chosen reference. -/
theorem triangle_iff_exists (d : ι → ι → ℝ) (r : ι) :
    TriangleLaw d ↔ ∃ x, Represents d x :=
  ⟨fun h => ⟨anchored d r, anchored_represents h r⟩,
    fun ⟨_, hx⟩ => represents_triangle hx⟩

/-- Reference normalization is exact and uniquely determined by the data. -/
theorem anchored_unique {d : ι → ι → ℝ} (h : TriangleLaw d) (r : ι) :
    ∃! x : ι → ℝ, Represents d x ∧ x r = 0 := by
  refine ⟨anchored d r, ⟨anchored_represents h r, triangle_diagonal h r⟩, ?_⟩
  intro x hx
  funext i
  have eq := hx.1 i r
  unfold anchored
  rw [hx.2, sub_zero] at eq
  exact eq.symm

/-- Any two representations differ exactly by a common additive shift. -/
theorem represents_iff_shift {d : ι → ι → ℝ} {x : ι → ℝ}
    (hx : Represents d x) (r : ι) (y : ι → ℝ) :
    Represents d y ↔ ∃ c : ℝ, ∀ i, y i = x i + c := by
  constructor
  · intro hy
    refine ⟨y r - x r, ?_⟩
    intro i
    linarith [hx i r, hy i r]
  · rintro ⟨c, hc⟩
    intro i j
    rw [hc i, hc j]
    linarith [hx i j]

/-- A complete matrix certifies every native line-flow value regardless of
which representative potential is stored. -/
theorem dc_of_representation {d : ι → ι → ℝ} {x : ι → ℝ}
    (hx : Represents d x) (w : ℝ) (i j : ι) :
    dcLineFlow w (x i) (x j) = w * d i j := by
  unfold dcLineFlow
  rw [← hx i j]

/-- A triangle whose directed edge observations sum to a nonzero cycle cannot
be recovered from any potential vector. -/
theorem nonzero_triangle {d : ι → ι → ℝ} (i j k : ι)
    (bad : d i j + d j k ≠ d i k) : ¬ ∃ x, Represents d x := by
  rintro ⟨x, hx⟩
  exact bad (represents_triangle hx i j k)

/-- Synthetic oriented cycle, all edge magnitudes one and self-differences zero. -/
def cycleDiff (i j : Fin 3) : ℝ :=
  if i = j then 0 else if (i.val + 1) % 3 = j.val then 1 else -1

/-- Pairwise antisymmetry alone is not the triangle law. -/
theorem cycle_control :
    (∀ i j, cycleDiff i j = -cycleDiff j i) ∧ ¬ ∃ x, Represents cycleDiff x := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [cycleDiff]
  · apply nonzero_triangle (0 : Fin 3) 1 2
    norm_num [cycleDiff]

/-- With only the edge 0↔1 measured, a disconnected third node has its own
gauge. Equal measurements on that edge do not imply a common global shift. -/
theorem disconnected_control :
    ∃ x y : Fin 3 → ℝ, x 0 - x 1 = y 0 - y 1 ∧
      x 1 - x 0 = y 1 - y 0 ∧ ¬ ∃ c : ℝ, ∀ i, y i = x i + c := by
  refine ⟨fun _ => 0, fun i => if i = 2 then 1 else 0, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h2 := hc 2
    norm_num at h0 h2
    linarith

end EnergyLib.Grid.BoundaryPotential
