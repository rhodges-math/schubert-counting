module

public import SchubertCounting.Paper.CountingLabelPositions
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.PiLex
public import Lean.Compiler.IR.CompilerM
public import Lean.Meta.CompletionName
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Transform
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# The weights: the strict Monge condition (2.46) and the choice (6.18)

The values `ω_{ij} ∈ ℚ^N` of the lower positions are compared lexicographically.
* `IsStrictMonge ω`: the strict Monge condition (2.46),
  `ω_{ij} + ω_{kl} < ω_{il} + ω_{kj}` whenever `j < l ≤ i < k`.
* `stdWeight`: the choice (6.18), `ω_{ij} = e'_j + ∑_{l=j}^{i-1} e_{jl}`. The basis vector
  `e_{jl}` (`0 ≤ j ≤ l < n - 1` zero-based; the paper's `1 ≤ j ≤ l < n`) is the coordinate of
  the position `(l + 1, j)` and `e'_j` that of `(j, j)`; the coordinates are ordered by
  `e_{jl}` with increasing `j` and then decreasing `l`, followed by `e'_j` with increasing `j`
  (`WeightCoord`). Thus `ω_{ij}` is the indicator
  of the positions `(r, j)` with `r ≤ i`.
* `linearIndependent_stdWeight`, `isStrictMonge_stdWeight`: the choice (6.18) is a strictly
  Monge basis (Construction 6.17).
-/

@[expose] public section

namespace Counting

open LowerPos

variable {n : ℕ}

/-- **The strict Monge condition (2.46)**: `ω_{ij} + ω_{kl} < ω_{il} + ω_{kj}` in the
lexicographic order of `ℚ^N` whenever `j < l ≤ i < k`. -/
def IsStrictMonge {b : ℕ} (ω : LowerPos n → Fin b → ℚ) : Prop :=
  ∀ (i j k l : Fin n) (hjl : j < l) (hli : l ≤ i) (hik : i < k),
    toLex (ω (mk i j (hjl.le.trans hli)) + ω (mk k l (hli.trans hik.le))) <
      toLex (ω (mk i l hli) + ω (mk k j ((hjl.le.trans hli).trans hik.le)))

/-- The coordinates of `ℚ^N` in (6.18): the position `(l + 1, j)` stands for `e_{jl}` and the
position `(j, j)` for `e'_j`. -/
def WeightCoord (n : ℕ) : Type := LowerPos n

/-- There are `N` coordinates `e_{jl}`, `e'_j`. -/
instance : Fintype (WeightCoord n) := inferInstanceAs (Fintype (LowerPos n))

/-- A position as a coordinate of (6.18). -/
def WeightCoord.ofPos (e : LowerPos n) : WeightCoord n := e

/-- The row of a position read as a coordinate of (6.18). -/
@[simp] theorem WeightCoord.row_ofPos (e : LowerPos n) :
    LowerPos.row (WeightCoord.ofPos e) = e.row := rfl

/-- The column of a position read as a coordinate of (6.18). -/
@[simp] theorem WeightCoord.col_ofPos (e : LowerPos n) :
    LowerPos.col (WeightCoord.ofPos e) = e.col := rfl

/-- The sort key of a coordinate: `e_{jl}` by increasing `j` and decreasing `l`, then `e'_j` by
increasing `j`. -/
def coordKey (p : WeightCoord n) : Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (if (LowerPos.row p).val = (LowerPos.col p).val then 1 else 0,
    toLex ((LowerPos.col p).val, n - (LowerPos.row p).val))

/-- Distinct coordinates have distinct sort keys. -/
theorem coordKey_injective : Function.Injective (coordKey (n := n)) := by
  intro p q h
  simp only [coordKey, toLex_inj, Prod.mk.injEq] at h
  have := (LowerPos.row p).isLt
  have := (LowerPos.row q).isLt
  exact LowerPos.ext (Fin.ext (by omega)) (Fin.ext h.2.1)

/-- The order of the coordinates in (6.18). -/
instance : LinearOrder (WeightCoord n) := LinearOrder.lift' coordKey coordKey_injective

/-- The coordinates of `ℚ^N` in the order of (6.18). -/
def coordIso (n : ℕ) : Fin (numLower n) ≃o WeightCoord n :=
  Fintype.orderIsoFinOfCardEq (WeightCoord n) rfl

/-- The indicator that the coordinate `(r, c)` lies in column `j` at or above row `i`. -/
def colInd (c r j i : ℕ) : ℚ := if c = j ∧ r ≤ i then 1 else 0

/-- **The weights (6.18)**: `ω_{ij} = e'_j + ∑_{l=j}^{i-1} e_{jl}`, the indicator of the
coordinates `(r, j)` with `r ≤ i`. -/
def stdWeight (e : LowerPos n) : Fin (numLower n) → ℚ := fun t =>
  colInd (LowerPos.col (coordIso n t)).val (LowerPos.row (coordIso n t)).val e.col.val e.row.val

/-- The matrix of the weights (6.18) in the coordinates `WeightCoord`. -/
def stdWeightMatrix (n : ℕ) : Matrix (LowerPos n) (LowerPos n) ℚ := fun e p =>
  if p.col.val = e.col.val ∧ p.row.val ≤ e.row.val then 1 else 0

/-- The matrix of the weights (6.18) is lower triangular in the order of positions. -/
theorem stdWeightMatrix_isLowerTriangular : (stdWeightMatrix n).IsLowerTriangular := by
  intro e p hep
  change e < p at hep
  rw [LowerPos.lt_iff, Fin.lt_def, Fin.lt_def, Fin.ext_iff] at hep
  unfold stdWeightMatrix
  refine ite_eq_right_iff.2 fun h => ?_
  exfalso
  have := e.col_le_row
  have := p.col_le_row
  rw [Fin.le_def] at *
  omega

/-- The matrix of the weights (6.18) is unitriangular. -/
theorem det_stdWeightMatrix : (stdWeightMatrix n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ stdWeightMatrix_isLowerTriangular]
  exact Finset.prod_eq_one fun e _ => by simp [stdWeightMatrix]

/-- **The weights (6.18) are linearly independent**: the diagonal and the successive differences
down the columns recover the basis. -/
theorem linearIndependent_stdWeight : LinearIndependent ℚ (stdWeight (n := n)) := by
  have hA : LinearIndependent ℚ (stdWeightMatrix n).row :=
    Matrix.linearIndependent_row_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_stdWeightMatrix]; exact isUnit_one))
  have h := hA.map' (LinearEquiv.funCongrLeft ℚ ℚ (coordIso n).toEquiv).toLinearMap
    (LinearEquiv.ker _)
  convert h using 1
  funext e t
  rfl

/-- The order of the coordinates (6.18) is that of their sort keys. -/
theorem coordKey_lt_iff (p q : WeightCoord n) :
    p < q ↔ coordKey p < coordKey q := Iff.rfl

/-- **The weights (6.18) are strictly Monge (2.46)**: the increase on moving down from row `i` to
row `k` is greater in the earlier column; the first coordinate where the two sides differ is
`e_{j,k-1}`, the position `(k, j)`. -/
theorem isStrictMonge_stdWeight : IsStrictMonge (stdWeight (n := n)) := by
  intro i j k l hjl hli hik
  have hjk : j ≤ k := (hjl.le.trans hli).trans hik.le
  simp only [Fin.lt_def, Fin.le_def] at hjl hli hik
  have hk := k.isLt
  refine ⟨(coordIso n).symm (WeightCoord.ofPos (mk k j hjk)), fun t ht => ?_, ?_⟩
  · have hlt : coordIso n t < (WeightCoord.ofPos (mk k j hjk)) := by
      have := (coordIso n).lt_iff_lt.2 ht
      rwa [OrderIso.apply_symm_apply] at this
    rw [coordKey_lt_iff] at hlt
    simp only [coordKey, Prod.Lex.toLex_lt_toLex, WeightCoord.row_ofPos, WeightCoord.col_ofPos,
      row_mk, col_mk] at hlt
    have hrk := (LowerPos.row (coordIso n t)).isLt
    have hkj : ¬ ((k : ℕ) = j) := by omega
    simp only [hkj, ite_false] at hlt
    simp only [Pi.toLex_apply, Pi.add_apply, stdWeight, row_mk, col_mk]
    generalize (LowerPos.col (coordIso n t)).val = c at *
    generalize (LowerPos.row (coordIso n t)).val = r at *
    have hc : c < j ∨ (c = j ∧ k.val < r) := by split_ifs at hlt <;> omega
    unfold colInd
    split_ifs <;> first | (exfalso; omega) | norm_num
  · have hp : coordIso n ((coordIso n).symm (WeightCoord.ofPos (mk k j hjk))) =
        WeightCoord.ofPos (mk k j hjk) := OrderIso.apply_symm_apply _ _
    simp only [Pi.toLex_apply, Pi.add_apply, stdWeight, hp, WeightCoord.row_ofPos,
      WeightCoord.col_ofPos, row_mk, col_mk]
    unfold colInd
    split_ifs <;> first | (exfalso; omega) | norm_num

end Counting
