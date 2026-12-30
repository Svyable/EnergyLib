-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Transmission
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Constructions.SumProd

/-!
# Local conditions for balancing a lossless directed grid

Positive d means net need. Sending one unit increases the sender's residual
and decreases the receiver's by one. Negative residual is unused surplus.
Arcs have independent nonnegative ratings. Within one interval use kW.
For a time-expanded graph use kWh on every edge and at every vertex.
These are transport constraints, without angle equations or conversion losses.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid

open Finset
open EnergyLib.Foundations.Transmission

variable {ι : Type*}

/-- An admissible directed transfer lies in the capacity box. -/
def Box (C f : ι → ι → ℝ) : Prop := f ∈ Set.Icc 0 C

variable [Fintype ι]

def residual (d : ι → ℝ) (f : ι → ι → ℝ) (i : ι) : ℝ :=
  d i + ∑ j, (f i j - f j i)

/-- Across any strict residual difference, every possible transfer toward
the larger residual has been used, including cancellation of reverse flow. -/
def Balanced (d : ι → ℝ) (C f : ι → ι → ℝ) : Prop :=
  Box C f ∧ ∀ i j, residual d f i < residual d f j → f i j = C i j ∧ f j i = 0

/-- Total remaining shortfall after a common additive allowance b per vertex. -/
def excess (d : ι → ℝ) (f : ι → ι → ℝ) (b : ℝ) : ℝ :=
  ∑ i, max 0 (residual d f i - b)

/-- The strict superlevel set of a residual vector. -/
def island (d : ι → ℝ) (f : ι → ι → ℝ) (b : ℝ) : Finset ι :=
  univ.filter fun i => b < residual d f i

variable [DecidableEq ι]

def incoming (C : ι → ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ univ \ S, C j i

def gap (d : ι → ℝ) (C : ι → ι → ℝ) (b : ℝ) (S : Finset ι) : ℝ :=
  (∑ i ∈ S, (d i - b)) - incoming C S

theorem residual_eq_netInjection {n : ℕ} (d : Fin n → ℝ) (f : Fin n → Fin n → ℝ)
    (i : Fin n) : residual d f i = d i + netInjection n f i := rfl

theorem incoming_eq_cutCapacity {n : ℕ} (C : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    incoming C S = cutCapacity n S (fun i j => C j i) := rfl

end EnergyLib.Grid
