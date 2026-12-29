import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Reduction of an anchored forest of binomials

In traversal order each root has its prescribed equation. Every other
vertex has one reduced equation relating it to an earlier vertex.
-/

namespace Counting.RankExample.ForestReduction

open Matrix

/-- A traversal with roots and a nonzero propagation coefficient at each nonroot. -/
structure Traversal (r : ℕ) (k : Type*) [Zero k] where
  /-- The parent of a vertex, equal to the vertex itself at a root. -/
  parent : Fin r → Fin r
  /-- The root of the component containing a vertex. -/
  root : Fin r → Fin r
  /-- The scalar multiplying the parent after normalizing a reduced equation. -/
  coeff : Fin r → k
  /-- A nonroot is visited strictly after its parent. -/
  parent_lt : ∀ i, parent i ≠ i → parent i < i
  /-- Following a parent stays in the same component. -/
  root_parent : ∀ i, root (parent i) = root i
  /-- The root of a fixed point is that fixed point. -/
  root_fixed : ∀ i, parent i = i → root i = i
  /-- Reduction leaves a nonzero propagation coefficient. -/
  coeff_ne_zero : ∀ i, parent i ≠ i → coeff i ≠ 0

variable {r : ℕ} {k : Type*} [Field k]

/-- The reduced square with unit diagonal and one possible earlier entry in each row. -/
def Traversal.matrix (T : Traversal r k) : Matrix (Fin r) (Fin r) k :=
  fun i j => (if j = i then 1 else 0) -
    if T.parent i ≠ i ∧ j = T.parent i then T.coeff i else 0

/-- Every entry above the diagonal of the traversal square vanishes. -/
theorem Traversal.matrix_lower (T : Traversal r k) : T.matrix.IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  have hn : ¬ (T.parent i ≠ i ∧ j = T.parent i) := by
    rintro ⟨hi, rfl⟩
    exact (T.parent_lt i hi).asymm hij
  simp only [Traversal.matrix, ite_eq_right (ne_of_gt hij), ite_eq_right hn, sub_zero]

/-- The reduced square is unimodular, also in characteristic two. -/
theorem Traversal.matrix_det (T : Traversal r k) : T.matrix.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ T.matrix_lower]
  apply Finset.prod_eq_one
  intro i _
  have hn : ¬ (T.parent i ≠ i ∧ i = T.parent i) := fun h => h.1 h.2.symm
  simp only [Traversal.matrix, ite_true, ite_eq_right hn, sub_zero]

private theorem Traversal.matrix_mulVec (T : Traversal r k) (y : Fin r → k) (i : Fin r) :
    (T.matrix *ᵥ y) i = y i - if T.parent i ≠ i then T.coeff i * y (T.parent i) else 0 := by
  by_cases hi : T.parent i = i
  · simp [Matrix.mulVec, dotProduct, Traversal.matrix, hi, ite_mul]
  · simp [Matrix.mulVec, dotProduct, Traversal.matrix, hi, ite_mul, sub_mul, Finset.sum_sub_distrib]

/-- The normalized response to one root input is supported exactly on that root's component. -/
theorem Traversal.response_support (T : Traversal r k) {j : Fin r} (hj : T.parent j = j)
    {y : Fin r → k} (hy : T.matrix *ᵥ y = fun i => if i = j then 1 else 0) :
    ∀ i, y i ≠ 0 ↔ T.root i = j := by
  intro i
  induction i using (wellFounded_lt (α := Fin r)).induction with
  | h i ih =>
    have he := congrFun hy i
    rw [T.matrix_mulVec] at he
    by_cases hi : T.parent i = i
    · simp only [hi, ne_self_iff_false, ↓reduceIte, sub_zero] at he
      rw [he, T.root_fixed i hi]
      by_cases hij : i = j <;> simp [hij]
    · have hij : i ≠ j := by
        rintro rfl
        exact hi hj
      simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte, ite_eq_right hij, sub_eq_zero] at he
      rw [he, mul_ne_zero_iff, and_iff_right (T.coeff_ne_zero i hi),
        ih (T.parent i) (T.parent_lt i hi), T.root_parent]

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Reduction to a traversal square proves that the original integral determinant is a unit. -/
theorem isUnit_det_of_reduction (T : Traversal r (IsLocalRing.ResidueField R))
    (A : Matrix (Fin r) (Fin r) R) (hA : A.map (IsLocalRing.residue R) = T.matrix) :
    IsUnit A.det := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit A.det).mp
  rw [RingHom.map_det]
  change (A.map (IsLocalRing.residue R)).det ≠ 0
  rw [hA, T.matrix_det]
  exact one_ne_zero

/-- The integral response to one prescribed root has the expected residue support. -/
theorem exists_response_of_reduction (T : Traversal r (IsLocalRing.ResidueField R))
    (A : Matrix (Fin r) (Fin r) R) (hA : A.map (IsLocalRing.residue R) = T.matrix)
    {j : Fin r} (hj : T.parent j = j) :
    ∃ y : Fin r → R, A *ᵥ y = (fun i => if i = j then 1 else 0) ∧
      ∀ i, IsLocalRing.residue R (y i) ≠ 0 ↔ T.root i = j := by
  let b : Fin r → R := fun i => if i = j then 1 else 0
  let y : Fin r → R := A⁻¹ *ᵥ b
  have hy : A *ᵥ y = b := by
    rw [show y = A⁻¹ *ᵥ b from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (isUnit_det_of_reduction T A hA), Matrix.one_mulVec]
  have hy' : T.matrix *ᵥ (IsLocalRing.residue R ∘ y) = fun i => if i = j then 1 else 0 := by
    funext i
    rw [← hA, ← RingHom.map_mulVec, hy]
    by_cases hi : i = j <;> simp [b, hi]
  exact ⟨y, hy, T.response_support hj hy'⟩

end Counting.RankExample.ForestReduction
