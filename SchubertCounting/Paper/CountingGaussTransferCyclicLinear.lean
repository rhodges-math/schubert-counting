module

public import SchubertCounting.Paper.CountingGaussTransferCyclicLaurBasis

/-!
# Finite linear coordinates for the cyclic division algebra

Base Laurent scalars act as scalar matrices before splitting. The wrapped
Laurent coordinates are linear over that scalar field and give a basis
indexed by the cyclic diagonal and the constant extension basis.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {m : ℕ}

/-- Base Laurent scalars in the cyclic division algebra. -/
noncomputable def scalarLaurCyclicHom (σ : L ≃ₐ[k] L) :
    Laur k →+* cycS (scalarCyclicRho σ) (m := m) :=
  ((Matrix.scalar (Fin (m + 1))).comp laurBaseMap).codRestrict
      (cycS (scalarCyclicRho σ)) fun x => by
    have hfix : cycMap (scalarCyclicRho σ) (laurBaseMap x) = laurBaseMap x := by
      apply laur_ext
      intro q
      exact (σ⁻¹).commutes (coeffL x q)
    have hdiag : ((Matrix.scalar (Fin (m + 1))) (laurBaseMap x)).map
        (cycMap (scalarCyclicRho σ)) = (Matrix.scalar (Fin (m + 1))) (laurBaseMap x) := by
      rw [Matrix.scalar_apply, Matrix.diagonal_map (map_zero _), hfix]
    change cycZ L m * Matrix.scalar (Fin (m + 1)) (laurBaseMap x) =
      (Matrix.scalar (Fin (m + 1)) (laurBaseMap x)).map (cycMap (scalarCyclicRho σ)) * cycZ L m
    rw [hdiag]
    exact (Matrix.scalar_commute _ (Commute.all _) _).eq.symm

/-- The base Laurent field is central in the cyclic division algebra. -/
noncomputable scoped instance scalarLaurCyclicAlgebra (σ : L ≃ₐ[k] L) :
    Algebra (Laur k) (cycS (scalarCyclicRho σ) (m := m)) where
  algebraMap := scalarLaurCyclicHom σ
  smul a x := scalarLaurCyclicHom σ a * x
  commutes' a x := Subtype.ext (Matrix.scalar_commute (laurBaseMap a) (Commute.all _) x.val).eq
  smul_def' _ _ := rfl

/-- Wrapped Laurent coordinates identify the cyclic division algebra with a
finite coordinate space over its central Laurent scalar field. -/
noncomputable def cyclicLaurCoordinateLinearEquiv (σ : L ≃ₐ[k] L) (hσ : σ ^ (m + 1) = 1)
    (b : Basis (Fin (m + 1)) k L) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur k) ≃ₗ[Laur k] cycS (scalarCyclicRho σ) (m := m) where
  toEquiv := cyclicLaurCoordinateEquiv σ hσ b
  map_add' x y := by
    apply scalarCyclic_ext σ
    intro p
    change cyclicLaurMatrix σ (fun q => laurExpand b ((x + y) q)) p 0 =
      cyclicLaurMatrix σ (fun q => laurExpand b (x q)) p 0 +
        cyclicLaurMatrix σ (fun q => laurExpand b (y q)) p 0
    simp only [cyclicLaurMatrix_first_col, laurExpand, Matrix.add_apply, map_add, add_mul,
      Finset.sum_add_distrib]
  map_smul' a x := by
    apply scalarCyclic_ext σ
    intro p
    change cyclicLaurMatrix σ (fun q => laurExpand b ((a • x) q)) p 0 =
      ((Matrix.scalar (Fin (m + 1)) (laurBaseMap a) * cyclicLaurMatrix σ
        (fun q => laurExpand b (x q))) : Matrix (Fin (m + 1)) (Fin (m + 1)) (Laur L)) p 0
    rw [cyclicLaurMatrix_first_col, Matrix.scalar_apply, Matrix.diagonal_mul,
      cyclicLaurMatrix_first_col]
    simp only [laurExpand, Matrix.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

/-- Square matrices as functions on pairs of indices, as a linear equivalence. -/
def matrixRowCoordinates (m : ℕ) (F : Type*) [Field F] :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F ≃ₗ[F] (Fin (m + 1) × Fin (m + 1) → F) where
  toFun M := fun p => M p.1 p.2
  invFun f := fun i j => f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A finite Laurent basis of the cyclic division algebra. -/
noncomputable def cyclicLaurBasis (σ : L ≃ₐ[k] L) (hσ : σ ^ (m + 1) = 1)
    (b : Basis (Fin (m + 1)) k L) :
    Basis (Fin (m + 1) × Fin (m + 1)) (Laur k) (cycS (scalarCyclicRho σ) (m := m)) :=
  Basis.ofEquivFun ((cyclicLaurCoordinateLinearEquiv σ hσ b).symm.trans
    (matrixRowCoordinates m (Laur k)))

end Counting
