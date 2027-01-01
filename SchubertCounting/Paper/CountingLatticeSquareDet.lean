module

public import SchubertCounting.Paper.CountingLatticeSquareRows
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Lean.Compiler.IR.CompilerM
public import Lean.Meta.Tactic.Simp.Rewrite
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# `Δ = det M_J` and the square response

Over a commutative ring `R`, for a column system `C`:
* `det_updBlock`: the block of the update rows on the added coordinates is block triangular in the
  step order with identity diagonal blocks, so its determinant is `1` (eliminating the added
  variables uses a triangular square with identity diagonal).
* `det_sq`: **`Δ = det H = det M_J`**, with the rows of `H` in the order anchors, then updates
  (listing the update rows first changes the determinant by a fixed sign).
* `obs_mul_inv_mul_incl`: **the square response** `G = E H⁻¹ I_J`, where `G = M M_J⁻¹` and `I_J`
  inserts the anchor inputs in their rows (`inclJ`).
* `obs_mul_adjugate`: **the row replacement for the square response**: `(E adj H)_{e, j}` is the
  determinant of `H` with the anchor row `j` replaced by the observation row `e`.
-/

@[expose] public section

namespace Counting

open Matrix Finset

namespace ColSystem

variable {n G : ℕ} (C : ColSystem n G)

/-- A holder after `t` steps is not a version made at a step `≥ t`. -/
theorem hold_ne_inr {t : ℕ} (j : Fin n) {g : Fin G} (hg : t ≤ g) : C.hold t j ≠ .inr g := by
  intro h
  rcases C.hold_spec t j with h1 | ⟨g', hg', -, h1⟩
  · rw [h1] at h; cases h
  · rw [h1] at h; cases h; omega

section Ring

variable {Q : Type*} [Ring Q]

/-- The incidence block of the update rows on the new coordinates. -/
def updBlock (X : Matrix (Fin n) (Fin n) Q) (y : Fin G → Q) (jr jc : C.InitIdx → Fin n) :
    Matrix C.NewIdx C.NewIdx Q := fun u u' => C.sq X y jr jc (.inr u) (.inr u')

/-- The update block at two new coordinates of steps `g ≤ g'`. -/
theorem updBlock_of_le (X : Matrix (Fin n) (Fin n) Q) (y : Fin G → Q)
    (jr jc : C.InitIdx → Fin n) {u u' : C.NewIdx} (h : u.1.1 ≤ u'.1.1) :
    C.updBlock X y jr jc u u' = if u = u' then 1 else 0 := by
  have h1 := C.hold_ne_inr (t := u.1.1) (C.p u.1.1) (g := u'.1.1) h
  have h2 := C.hold_ne_inr (t := u.1.1) (C.c u.1.1) (g := u'.1.1) h
  simp only [updBlock, sq, verOf, rowOf, Ne.symm h1, Ne.symm h2, ite_false, sub_zero, add_zero,
    Sum.inr.injEq]
  by_cases he : u = u'
  · subst he; simp
  · rw [ite_eq_right he]
    split_ifs with ha hb
    · exact absurd (Subtype.ext (Prod.ext hb.symm ha.symm)) he
    · rfl
    · rfl

/-- The versions in the new coordinates as functions of the initial coordinates. -/
def solNew (y : Fin G → Q) : Matrix C.NewIdx C.InitIdx Q := fun u w => C.solMat y (.inr u) w

/-- The versions: the identity on the initial coordinates, `solNew` on the new ones. -/
theorem solMat_eq_fromRows (y : Fin G → Q) : C.solMat y = fromRows 1 (C.solNew y) := by
  classical
  ext v w
  rcases v with x | u
  · simp [solMat, solVec, Pi.single_apply, Matrix.one_apply]
  · rfl

end Ring

variable {R : Type*} [CommRing R]

/-- **The update block has determinant `1`**: it is block triangular in the step order with
identity diagonal blocks. -/
theorem det_updBlock (X : Matrix (Fin n) (Fin n) R) (y : Fin G → R)
    (jr jc : C.InitIdx → Fin n) : (C.updBlock X y jr jc).det = 1 := by
  classical
  have hT : (C.updBlock X y jr jc).BlockTriangular fun u => OrderDual.toDual u.1.1 := by
    intro u u' h
    rw [C.updBlock_of_le X y jr jc (le_of_lt h), ite_eq_right]
    rintro rfl
    exact lt_irrefl _ h
  rw [hT.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have h1 : (C.updBlock X y jr jc).toSquareBlock (fun u => OrderDual.toDual u.1.1) a = 1 := by
    ext ⟨u, hu⟩ ⟨u', hu'⟩
    simp only [toSquareBlock_def, Matrix.one_apply, Subtype.mk.injEq]
    exact C.updBlock_of_le X y jr jc (le_of_eq (OrderDual.toDual.injective (hu.trans hu'.symm)))
  rw [h1, det_one]

/-- A square `H` on `α ⊕ β` with `H [I; Ψ] = [M; 0]` and `det H₂₂ = 1` has `det H = det M`
(elimination of the second block of variables). -/
theorem det_of_mul_fromRows {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (H : Matrix (α ⊕ β) (α ⊕ β) R) (Ψ : Matrix β α R) (M : Matrix α α R)
    (h : H * fromRows 1 Ψ = fromRows M 0) (hD : H.toBlocks₂₂.det = 1) : H.det = M.det := by
  have hA : H.toBlocks₁₁ + H.toBlocks₁₂ * Ψ = M := by
    ext i j
    have := congrFun (congrFun h (.inl i)) j
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, toBlocks₁₁, toBlocks₁₂,
        Matrix.one_apply] using this
  have hC : H.toBlocks₂₁ + H.toBlocks₂₂ * Ψ = 0 := by
    ext i j
    have := congrFun (congrFun h (.inr i)) j
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, toBlocks₂₁, toBlocks₂₂,
        Matrix.one_apply] using this
  have key : H * fromBlocks 1 0 Ψ 1 = fromBlocks M H.toBlocks₁₂ 0 H.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks H]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, hA, hC]
  have h2 := congrArg det key
  rw [det_mul, det_fromBlocks_zero₁₂, det_one, det_one, mul_one, mul_one, det_fromBlocks_zero₂₁,
    hD, mul_one] at h2
  exact h2

/-- **`Δ = det H = det M_J`** (rows of `H` in the order anchors, updates). -/
theorem det_sq (X : Matrix (Fin n) (Fin n) R) (y : Fin G → R) (jr jc : C.InitIdx → Fin n) :
    (C.sq X y jr jc).det = (C.anchorSq X y jr jc).det := by
  classical
  refine det_of_mul_fromRows _ (C.solNew y) _ ?_ (C.det_updBlock X y jr jc)
  rw [← C.solMat_eq_fromRows]
  exact C.sq_mul_solMat X y jr jc

/-- `I_J`: the anchor inputs in their rows of `H`, zeros in the update rows. -/
def inclJ : Matrix (C.InitIdx ⊕ C.NewIdx) C.InitIdx R := fromRows 1 0

/-- **The square response**: `G = M M_J⁻¹ = E H⁻¹ I_J` whenever `Δ ≠ 0` is a unit. -/
theorem obs_mul_inv_mul_incl {ι : Type*} (X : Matrix (Fin n) (Fin n) R)
    (y : Fin G → R) (jr jc : C.InitIdx → Fin n) (er ec : ι → Fin n)
    (hdet : IsUnit (C.anchorSq X y jr jc).det) :
    C.obs X er ec * (C.sq X y jr jc)⁻¹ * C.inclJ =
      C.obsFull X y er ec * (C.anchorSq X y jr jc)⁻¹ := by
  classical
  set H := C.sq X y jr jc
  set MJ := C.anchorSq X y jr jc
  have hH : IsUnit H.det := by rw [C.det_sq]; exact hdet
  have h1 : H * C.solMat y = C.inclJ * MJ := by
    rw [C.sq_mul_solMat, inclJ, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have h2 : H⁻¹ * C.inclJ = C.solMat y * MJ⁻¹ := by
    calc H⁻¹ * C.inclJ = H⁻¹ * C.inclJ * (MJ * MJ⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = H⁻¹ * (H * C.solMat y) * MJ⁻¹ := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = C.solMat y * MJ⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH, Matrix.one_mul]
  rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, C.obs_mul_solMat]

/-- **The row replacement for the square response**: `(E adj H)_{e,j}` is the determinant of `H`
with the anchor row `j` replaced by the observation row `e`. -/
theorem obs_mul_adjugate {ι : Type*} (X : Matrix (Fin n) (Fin n) R) (y : Fin G → R)
    (jr jc : C.InitIdx → Fin n) (er ec : ι → Fin n) (e : ι) (w : C.InitIdx) :
    (C.obs X er ec * adjugate (C.sq X y jr jc)) e (.inl w) =
      ((C.sq X y jr jc).updateRow (.inl w) (C.obs X er ec e)).det := by
  classical
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
    Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.transpose_apply, mul_comm]

end ColSystem

end Counting
