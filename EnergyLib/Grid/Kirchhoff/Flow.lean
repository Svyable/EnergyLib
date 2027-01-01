-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Transmission
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Kirchhoff flows on a finite grid

The transport model in `EnergyLib.Grid` may route power at will. Here a flow
must also come from bus angles, as in the linear (DC) power-flow model.
Lines are labelled, so parallel circuits are allowed. Reactances are positive.
Every balanced schedule has the same injections as exactly one angle-driven
flow, and its energy splits exactly into the physical part and a loop part.

Ingredients: Kirchhoff's laws, Thomson's principle, orthogonal projection.
Flow is signed along each line from `src` to `dst`. Use one power unit
throughout. `energy` is proportional to resistive loss only if every line has
the same resistance to reactance ratio.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.Kirchhoff

open Finset

/-- Buses `V`, labelled lines `E`, and a positive reactance on each line. -/
structure Network (V E : Type*) where
  src : E → V
  dst : E → V
  x : E → ℝ
  x_pos : ∀ e, 0 < x e

variable {V E : Type*} [Fintype E] [DecidableEq V] (N : Network V E)

/-- Net power leaving each bus. -/
def injection (f : E → ℝ) (v : V) : ℝ :=
  ∑ e, ((if N.src e = v then f e else 0) - if N.dst e = v then f e else 0)

/-- Reactance-weighted pairing of two flows. -/
def pairing (f g : E → ℝ) : ℝ := ∑ e, N.x e * (f e * g e)

def energy (f : E → ℝ) : ℝ := pairing N f f

omit [Fintype E] [DecidableEq V] in
/-- Every line in `S` obeys the DC angle law for one common set of angles. -/
def AngleLaw (S : Set E) (f : E → ℝ) : Prop :=
  ∃ θ : V → ℝ, ∀ e ∈ S, N.x e * f e = θ (N.src e) - θ (N.dst e)

omit [Fintype E] [DecidableEq V] in
/-- A physical flow obeys the angle law on every line. -/
def Physical (f : E → ℝ) : Prop := AngleLaw N Set.univ f

omit [Fintype E] [DecidableEq V] in
theorem physical_iff_dcLineFlow (f : E → ℝ) : Physical N f ↔
    ∃ θ : V → ℝ, ∀ e, f e =
      Foundations.Transmission.dcLineFlow (N.x e)⁻¹ (θ (N.src e)) (θ (N.dst e)) := by
  refine exists_congr fun θ => ⟨fun h e => ?_, fun h e _ => ?_⟩
  · have := (N.x_pos e).ne'
    rw [Foundations.Transmission.dcLineFlow, ← h e trivial]
    field_simp
  · have := (N.x_pos e).ne'
    rw [h e, Foundations.Transmission.dcLineFlow]
    field_simp

theorem injection_add (f g : E → ℝ) : injection N (f + g) = injection N f + injection N g := by
  funext v
  simp only [injection, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

theorem injection_smul (c : ℝ) (f : E → ℝ) : injection N (c • f) = c • injection N f := by
  funext v
  simp only [injection, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

theorem injection_sub (f g : E → ℝ) : injection N (f - g) = injection N f - injection N g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, injection_add, injection_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- Summation by parts: line flow times angle drop is injection times angle. -/
theorem sum_mul_drop [Fintype V] (f : E → ℝ) (θ : V → ℝ) :
    ∑ e, f e * (θ (N.src e) - θ (N.dst e)) = ∑ v, θ v * injection N f v := by
  simp only [injection, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  ring

omit [DecidableEq V] in
theorem energy_nonneg (f : E → ℝ) : 0 ≤ energy N f :=
  sum_nonneg fun e _ => mul_nonneg (N.x_pos e).le (mul_self_nonneg _)

omit [DecidableEq V] in
theorem energy_eq_zero {f : E → ℝ} : energy N f = 0 ↔ f = 0 := by
  constructor
  · intro h
    funext e
    have := (sum_eq_zero_iff_of_nonneg
      fun e _ => mul_nonneg (N.x_pos e).le (mul_self_nonneg (f e))).1 h e (mem_univ e)
    simpa [(N.x_pos e).ne'] using this
  · rintro rfl
    simp [energy, pairing]

omit [DecidableEq V] in
theorem energy_add (f g : E → ℝ) :
    energy N (f + g) = energy N f + 2 * pairing N f g + energy N g := by
  simp only [energy, pairing, mul_sum, ← sum_add_distrib, Pi.add_apply]
  exact sum_congr rfl fun e _ => by ring

omit [DecidableEq V] in
theorem energy_smul (c : ℝ) (f : E → ℝ) : energy N (c • f) = c ^ 2 * energy N f := by
  simp only [energy, pairing, mul_sum, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun e _ => by ring

/-- A loop flow supported on lines that obey the angle law has zero pairing. -/
theorem pairing_loop [Fintype V] {S : Set E} {f z : E → ℝ} (hf : AngleLaw N S f)
    (hz : injection N z = 0) (hS : ∀ e ∉ S, z e = 0) : pairing N f z = 0 := by
  obtain ⟨θ, hθ⟩ := hf
  calc pairing N f z = ∑ e, z e * (θ (N.src e) - θ (N.dst e)) := by
        refine sum_congr rfl fun e _ => ?_
        by_cases he : e ∈ S
        · rw [← hθ e he]
          ring
        · simp [hS e he]
    _ = 0 := by simp [sum_mul_drop, hz]

/-- **Exact loop-energy split.** Any schedule with the same injections uses the
physical energy plus the energy of its difference from the physical flow. -/
theorem energy_split [Fintype V] {f g : E → ℝ} (hf : Physical N f)
    (h : injection N g = injection N f) : energy N g = energy N f + energy N (g - f) := by
  have hz : injection N (g - f) = 0 := by rw [injection_sub, h, sub_self]
  have := energy_add N f (g - f)
  rw [add_sub_cancel, pairing_loop N hf hz (by simp)] at this
  linarith

/-- **Thomson's principle.** The physical flow has least energy for its injections. -/
theorem physical_least [Fintype V] {f g : E → ℝ} (hf : Physical N f)
    (h : injection N g = injection N f) : energy N f ≤ energy N g := by
  linarith [energy_split N hf h, energy_nonneg N (g - f)]

/-- Flows that vanish off `S`, obey the angle law on `S`, and share injections agree. -/
theorem angleLaw_unique [Fintype V] {S : Set E} {f g : E → ℝ}
    (hf : AngleLaw N S f) (hg : AngleLaw N S g)
    (hf0 : ∀ e ∉ S, f e = 0) (hg0 : ∀ e ∉ S, g e = 0)
    (h : injection N f = injection N g) : f = g := by
  have hz : injection N (f - g) = 0 := by rw [injection_sub, h, sub_self]
  have h0 : ∀ e ∉ S, (f - g) e = 0 := fun e he => by simp [hf0 e he, hg0 e he]
  have h₁ := pairing_loop N hf hz h0
  have h₂ := pairing_loop N hg hz h0
  have : energy N (f - g) = pairing N f (f - g) - pairing N g (f - g) := by
    simp only [energy, pairing, ← sum_sub_distrib, Pi.sub_apply]
    exact sum_congr rfl fun e _ => by ring
  rw [h₁, h₂, sub_zero, energy_eq_zero] at this
  exact sub_eq_zero.1 this

theorem physical_unique [Fintype V] {f g : E → ℝ} (hf : Physical N f) (hg : Physical N g)
    (h : injection N f = injection N g) : f = g :=
  angleLaw_unique N hf hg (by simp) (by simp) h

/-- Sensitivities are symmetric: the angles of one physical flow price the
injections of another equally in both directions. -/
theorem reciprocity [Fintype V] {f g : E → ℝ} {θ φ : V → ℝ}
    (hf : ∀ e, N.x e * f e = θ (N.src e) - θ (N.dst e))
    (hg : ∀ e, N.x e * g e = φ (N.src e) - φ (N.dst e)) :
    ∑ v, θ v * injection N g v = ∑ v, φ v * injection N f v := by
  rw [← sum_mul_drop, ← sum_mul_drop]
  exact sum_congr rfl fun e _ => by rw [← hf, ← hg]; ring

/-! ### Existence by orthogonal projection -/

/-- Angle drops in coordinates where the energy is the Euclidean square norm. -/
def scaledDrop : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E where
  toFun θ := WithLp.toLp 2 fun e => (θ (N.src e) - θ (N.dst e)) / √(N.x e)
  map_add' θ φ := by ext e; simp; ring
  map_smul' c θ := by ext e; simp; ring

/-- Scaled physical flows. -/
abbrev physicalSpace : Submodule ℝ (EuclideanSpace ℝ E) := LinearMap.range (scaledDrop N)

def scale (f : E → ℝ) : EuclideanSpace ℝ E := WithLp.toLp 2 fun e => √(N.x e) * f e

/-- The physical flow with the same injections as a given schedule. -/
def settle (g : E → ℝ) (e : E) : ℝ :=
  (physicalSpace N).starProjection (scale N g) e / √(N.x e)

omit [DecidableEq V] in
theorem settle_physical (g : E → ℝ) : Physical N (settle N g) := by
  obtain ⟨θ, hθ⟩ := (physicalSpace N).starProjection_apply_mem (scale N g)
  refine ⟨θ, fun e _ => ?_⟩
  have hs := Real.sqrt_pos.2 (N.x_pos e)
  have : (θ (N.src e) - θ (N.dst e)) / √(N.x e)
      = (physicalSpace N).starProjection (scale N g) e := by
    rw [← hθ]; rfl
  rw [settle, ← this]
  field_simp
  rw [Real.sq_sqrt (N.x_pos e).le]
  ring

theorem settle_injection [Fintype V] (g : E → ℝ) :
    injection N (settle N g) = injection N g := by
  have key : ∀ θ : V → ℝ, ∑ v, θ v * injection N (g - settle N g) v = 0 := by
    intro θ
    have h := (physicalSpace N).sub_starProjection_mem_orthogonal (scale N g)
      (scaledDrop N θ) ⟨θ, rfl⟩
    rw [← sum_mul_drop, ← h, PiLp.inner_apply]
    refine sum_congr rfl fun e _ => ?_
    have hs := (Real.sqrt_pos.2 (N.x_pos e)).ne'
    simp only [scale, scaledDrop, settle, Pi.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    field_simp
  have h0 : injection N (g - settle N g) = 0 := by
    funext v
    simpa [Pi.single_apply] using key (Pi.single v 1)
  rw [injection_sub, sub_eq_zero] at h0
  exact h0.symm

/-- Every schedule has exactly one physical flow with the same injections. -/
theorem existsUnique_physical [Fintype V] (g : E → ℝ) :
    ∃! f, Physical N f ∧ injection N f = injection N g :=
  ⟨settle N g, ⟨settle_physical N g, settle_injection N g⟩, fun _ h =>
    physical_unique N h.1 (settle_physical N g) (h.2.trans (settle_injection N g).symm)⟩

end EnergyLib.Grid.Kirchhoff
