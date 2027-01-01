module

public import SchubertCounting.SkewFields.MNSeriesInv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Lean.Meta.CompletionName
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun

/-!
# Laurent series over a division ring, lattices and determinant orders

For a division ring `D` (written `𝔻` in the lattice optimization problem), `Counting.Laur D` is
the division ring `D((π))` of Laurent series in a central variable `π`: Malcev–Neumann series on
the ordered group `Multiplicative ℤ` (`SkewFields.MNSeries`), so that `π` commutes with `D`.

* `piPow j`: `π^j`; `ordL x`: the least exponent of `x` (`⊤` at `0`); `IsIntL x`: `x` is
  integral, i.e. lies in `𝒪 = D[[π]]`; `redL x`: its reduction, the constant coefficient.
* `IsOrdDet M d`: the square `M` over `D((π))` is full and its determinant order `orddet M` is
  `d`. The determinant order is the sum of the orders of the Gaussian pivots; the pivots give a
  factorization `M = P diag(π^{μ_i}) Q` with `P`, `Q` integral with integral inverses, and
  `∑ μ_i` does not depend on the choices. Here `IsOrdDet M d` asks for such a factorization with
  `∑ μ_i = d`. A singular square has `orddet = +∞` (`HasOrdDet M ⊤`).
* `latOf G`: the right `𝒪`-span of the columns of `G`; `IsLattice V`: `V = latOf G` for an
  invertible `G` (a basis); `HasVol V v`: some basis `G_V` of `V` has `orddet G_V = v`.
* `rSpan S`: the right `𝒪`-span of a set of columns (finite sums `∑ x_t o_t`, `o_t ∈ 𝒪`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

/-- **`D((π))`**: Laurent series in a central variable `π` over the division ring `D`. -/
abbrev Laur (D : Type*) [DivisionRing D] : Type _ := MNSeries (Multiplicative ℤ) D

variable {D : Type*} [DivisionRing D]

/-- `π^j` in `D((π))`. -/
noncomputable def piPow (j : ℤ) : Laur D := MNSeries.single (Multiplicative.ofAdd j) 1

/-- The coefficient of `π^j`. -/
def coeffL (x : Laur D) (j : ℤ) : D := x.coeff (Multiplicative.ofAdd j)

/-- The order of a series: its least exponent, and `⊤` for `0`. -/
noncomputable def ordL (x : Laur D) : WithTop ℤ :=
  open Classical in if x = 0 then ⊤ else ((Multiplicative.toAdd x.order : ℤ) : WithTop ℤ)

/-- A series is **integral** (lies in `𝒪 = D[[π]]`) if it has no negative exponents. -/
def IsIntL (x : Laur D) : Prop := ∀ j : ℤ, j < 0 → coeffL x j = 0

/-- The **reduction** of an integral series: its constant coefficient. -/
def redL (x : Laur D) : D := coeffL x 0

/-- A matrix over `D((π))` is integral if all its entries are. -/
def IsIntMat {m n : Type*} (M : Matrix m n (Laur D)) : Prop := ∀ i j, IsIntL (M i j)

/-- A square over `D((π))` is a unit over `𝒪`: integral with an integral two-sided inverse. -/
def IsIntUnit {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n (Laur D)) : Prop :=
  IsIntMat P ∧ ∃ P' : Matrix n n (Laur D), IsIntMat P' ∧ P * P' = 1 ∧ P' * P = 1

/-- **`orddet M = d`** for a full square `M`: `M = P diag(π^{μ_i}) Q` with `P`, `Q` units over
`𝒪` and `∑ μ_i = d` (the Gaussian pivots). -/
def IsOrdDet {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (Laur D)) (d : ℤ) : Prop :=
  ∃ (P Q : Matrix n n (Laur D)) (μ : n → ℤ), IsIntUnit P ∧ IsIntUnit Q ∧
    M = P * diagonal (fun i => piPow (μ i)) * Q ∧ ∑ i, μ i = d

/-- The right `𝒪`-span of the columns of `G`: the vectors `G v` with `v` integral. -/
def latOf {m n : Type*} [Fintype n] (G : Matrix m n (Laur D)) : Set (m → Laur D) :=
  {x | ∃ v : n → Laur D, (∀ i, IsIntL (v i)) ∧ x = G *ᵥ v}

/-- A **lattice** in `D((π))^n`: the right `𝒪`-span of a basis of the ambient space. -/
def IsLattice {n : Type*} [Fintype n] [DecidableEq n] (V : Set (n → Laur D)) : Prop :=
  ∃ G : Matrix n n (Laur D), IsUnit G ∧ latOf G = V

/-- **`vol V = v`**: some basis matrix `G_V` of the lattice `V` has `orddet G_V = v`. -/
def HasVol {n : Type*} [Fintype n] [DecidableEq n] (V : Set (n → Laur D)) (v : ℤ) : Prop :=
  ∃ G : Matrix n n (Laur D), IsUnit G ∧ latOf G = V ∧ IsOrdDet G v

/-- The right `𝒪`-span of a set of columns: finite sums `∑ x_t o_t` with `x_t ∈ S` and `o_t`
integral. -/
def rSpan {n : Type*} (S : Set (n → Laur D)) : Set (n → Laur D) :=
  {x | ∃ l : List ((n → Laur D) × Laur D), (∀ p ∈ l, p.1 ∈ S ∧ IsIntL p.2) ∧
    x = (l.map fun p => fun i => p.1 i * p.2).sum}

/-- `π^i π^j = π^{i+j}`. -/
theorem piPow_mul (i j : ℤ) : (piPow i : Laur D) * piPow j = piPow (i + j) := by
  rw [piPow, piPow, MNSeries.single_mul_single, one_mul, piPow]
  rfl

/-- `π^0 = 1`. -/
theorem piPow_zero : (piPow 0 : Laur D) = 1 := rfl

/-- `1` is integral. -/
theorem isIntL_one : IsIntL (1 : Laur D) := fun j hj => by
  rw [coeffL, MNSeries.coeff_one]
  split_ifs with h
  · have := congrArg Multiplicative.toAdd h
    simp only [toAdd_ofAdd, toAdd_one] at this
    omega
  · rfl

/-- `0` is integral. -/
theorem isIntL_zero : IsIntL (0 : Laur D) := fun _ _ => rfl

/-- The identity matrix is integral. -/
theorem isIntMat_one {n : Type*} [DecidableEq n] : IsIntMat (1 : Matrix n n (Laur D)) :=
  fun i j => by
    by_cases h : i = j
    · subst h; rw [one_apply_eq]; exact isIntL_one
    · rw [one_apply_ne h]; exact isIntL_zero

/-- The identity matrix is a unit over `𝒪`. -/
theorem isIntUnit_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsIntUnit (1 : Matrix n n (Laur D)) :=
  ⟨isIntMat_one, 1, isIntMat_one, mul_one 1, mul_one 1⟩

/-- `π^j I` is invertible. -/
theorem isUnit_piPow_diag {n : Type*} [Fintype n] [DecidableEq n] (j : ℤ) :
    IsUnit (diagonal fun _ : n => (piPow j : Laur D)) := by
  have h : ∀ i i' : ℤ, i + i' = 0 → diagonal (fun _ : n => (piPow i : Laur D)) *
      diagonal (fun _ => piPow i') = 1 := fun i i' hi => by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext _
    rw [piPow_mul, hi, piPow_zero]
  exact ⟨⟨_, _, h j (-j) (by omega), h (-j) j (by omega)⟩, rfl⟩

end Counting
