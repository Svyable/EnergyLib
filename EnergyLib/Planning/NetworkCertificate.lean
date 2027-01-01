-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import EnergyLib.Foundations.Transmission
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse joint network optimality certificates

N indexes balances at region/history/commodity nodes (including cell stock).
C indexes engineering limits, A investments, E operating activities. All can
have arbitrary finite size. Incidences are lists, with additive duplicates.
Only listed coefficients contribute. One shared column can appear in many
histories, including sibling stock balances. This permits nonanticipativity
without copies of the investment vector. Recourse costs include the supplied
history weights. Reliability is imposed on every row, even at weight zero.

Each activity consumes inputs (negative net entries), produces outputs
(positive entries after losses), and uses ratings (positive use entries).
A cumulative wear row can debit both earlier throughput and current stock
against the same installed battery. Costs are linear. Balances allow spill.
-/

@[expose] public section
noncomputable section
namespace EnergyLib.Planning.Network

variable {N C A E I J : Type}

abbrev Entries (I J : Type) := List (I × J × ℝ)

def dot [Fintype I] (x y : I → ℝ) : ℝ := ∑ i, x i * y i

/-- Add a contribution at a single index, leaving the others unchanged. -/
def deposit [DecidableEq I] (i : I) (a : ℝ) (y : I → ℝ) (k : I) : ℝ :=
  (if i = k then a else 0) + y k

def forward [DecidableEq I] (x : J → ℝ) : Entries I J → I → ℝ
  | [] => fun _ => 0
  | (i,j,a) :: es => deposit i (a * x j) (forward x es)

def backward [DecidableEq J] (p : I → ℝ) : Entries I J → J → ℝ
  | [] => fun _ => 0
  | (i,j,a) :: es => deposit j (a * p i) (backward p es)

/-- Collect primal and dual contributions together. The counter records two
coefficient products per entry. The functional accumulators specify the
values of the indexed arrays in the companion rational checker. -/
def scan [DecidableEq I] [DecidableEq J] (p : I → ℝ) (x : J → ℝ) :
    Entries I J → ℕ × (I → ℝ) × (J → ℝ)
  | [] => (0,fun _ => 0,fun _ => 0)
  | (i,j,a) :: es =>
    let s := scan p x es
    (s.1 + 2, deposit i (a * x j) s.2.1, deposit j (a * p i) s.2.2)

theorem scan_spec [DecidableEq I] [DecidableEq J] (p : I → ℝ) (x : J → ℝ)
    (es : Entries I J) :
    scan p x es = (2 * es.length, forward x es, backward p es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨i,j,a⟩
    simp only [scan, ih, forward, backward, List.length_cons, Nat.mul_add, Nat.mul_one]

theorem dot_deposit [Fintype I] [DecidableEq I] (p y : I → ℝ) (i : I) (a : ℝ) :
    dot p (deposit i a y) = p i * a + dot p y := by
  simp [dot, deposit, mul_add, Finset.sum_add_distrib, mul_ite]

theorem transpose [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : I → ℝ) (x : J → ℝ) (es : Entries I J) :
    dot p (forward x es) = dot x (backward p es) := by
  induction es with
  | nil => simp [forward, backward, dot]
  | cons e es ih =>
    rcases e with ⟨i,j,a⟩
    rw [forward, backward, dot_deposit, dot_deposit, ih]
    ring

structure Model (N C A E : Type) where
  net : Entries N E
  use : Entries C E
  rating : Entries C A
  demand : N → ℝ
  capital : A → ℝ
  operating : E → ℝ

variable (m : Model N C A E)

def feasible [DecidableEq N] [DecidableEq C] (x : A → ℝ) (f : E → ℝ) : Prop :=
  (∀ a, 0 ≤ x a) ∧ (∀ e, 0 ≤ f e) ∧
  (∀ n, m.demand n ≤ forward f m.net n) ∧
  (∀ c, forward f m.use c ≤ forward x m.rating c)

def priced [DecidableEq A] [DecidableEq E] (p : N → ℝ) (q : C → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧ (∀ c, 0 ≤ q c) ∧
  (∀ a, backward q m.rating a ≤ m.capital a) ∧
  (∀ e, backward p m.net e ≤ m.operating e + backward q m.use e)

def bill [Fintype A] [Fintype E] (x : A → ℝ) (f : E → ℝ) : ℝ :=
  dot x m.capital + dot f m.operating

/-- Number of coefficient visits for all primal and dual accumulations.
The remaining comparisons and objective sums are indexed by nodes, limits,
assets and activities. This counts entries, not bit complexity. -/
def visits (data : Model N C A E) : ℕ :=
  2 * (data.net.length + data.use.length + data.rating.length)

variable [Fintype N] [Fintype C] [Fintype A] [Fintype E]
  [DecidableEq N] [DecidableEq C] [DecidableEq A] [DecidableEq E]

/-- The gap splits into four local bills for slack. -/
theorem gap_identity (x : A → ℝ) (f : E → ℝ) (p : N → ℝ) (q : C → ℝ) :
    bill m x f - dot p m.demand =
      dot p (fun n => forward f m.net n - m.demand n) +
      dot q (fun c => forward x m.rating c - forward f m.use c) +
      dot x (fun a => m.capital a - backward q m.rating a) +
      dot f (fun e => m.operating e + backward q m.use e - backward p m.net e) := by
  have hn := transpose p f m.net
  have hr := transpose q x m.rating
  have hu := transpose q f m.use
  unfold bill
  simp only [dot, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hn hr hu ⊢
  linarith only [hn, hr, hu]

theorem dot_nonneg [Fintype I] {x y : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) : 0 ≤ dot x y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)

/-- A dual certificate bounds every possible expansion and operating policy. -/
theorem lower_bound {x : A → ℝ} {f : E → ℝ} {p : N → ℝ} {q : C → ℝ}
    (h : feasible m x f) (d : priced m p q) : dot p m.demand ≤ bill m x f := by
  rw [← sub_nonneg, gap_identity m x f p q]
  exact add_nonneg (add_nonneg (add_nonneg
    (dot_nonneg d.1 fun n => sub_nonneg.mpr (h.2.2.1 n))
    (dot_nonneg d.2.1 fun c => sub_nonneg.mpr (h.2.2.2 c)))
    (dot_nonneg h.1 fun a => sub_nonneg.mpr (d.2.2.1 a)))
    (dot_nonneg h.2.1 fun e => sub_nonneg.mpr (d.2.2.2 e))

/-- A nonzero verified gap still bounds every attainable saving. -/
theorem savings_le {x y : A → ℝ} {f g : E → ℝ} {p : N → ℝ} {q : C → ℝ}
    (h : feasible m y g) (d : priced m p q) :
    bill m x f - bill m y g ≤ bill m x f - dot p m.demand :=
  sub_le_sub_left (lower_bound m h d) _

theorem optimal {x : A → ℝ} {f : E → ℝ} {p : N → ℝ} {q : C → ℝ}
    (h : feasible m x f) (d : priced m p q) (tight : bill m x f = dot p m.demand) :
    IsLeast {z | ∃ y g, feasible m y g ∧ bill m y g = z} (bill m x f) := by
  refine ⟨⟨x,f,h,rfl⟩,?_⟩
  rintro _ ⟨y,g,hy,rfl⟩
  exact tight.trans_le (lower_bound m hy d)

/-- End-to-end certificate using the three paired sparse traversals.
No dimension-indexed dense coefficient matrix is needed. -/
theorem scan_optimal (x : A → ℝ) (f : E → ℝ) (p : N → ℝ) (q : C → ℝ)
    (hx : ∀ a, 0 ≤ x a) (hf : ∀ e, 0 ≤ f e)
    (hp : ∀ n, 0 ≤ p n) (hq : ∀ c, 0 ≤ q c)
    (tight : bill m x f = dot p m.demand) :
    let b := scan p f m.net
    let u := scan q f m.use
    let r := scan q x m.rating
    (∀ n, m.demand n ≤ b.2.1 n) →
    (∀ c, u.2.1 c ≤ r.2.1 c) →
    (∀ a, r.2.2 a ≤ m.capital a) →
    (∀ e, b.2.2 e ≤ m.operating e + u.2.2 e) →
    b.1 + u.1 + r.1 = visits m ∧
      IsLeast {z | ∃ y g, feasible m y g ∧ bill m y g = z} (bill m x f) := by
  simp only [scan_spec]
  intro hn hc ha he
  refine ⟨?_, optimal m ⟨hx,hf,hn,hc⟩ ⟨hp,hq,ha,he⟩ tight⟩
  simp only [visits, Nat.mul_add]

end EnergyLib.Planning.Network
end
