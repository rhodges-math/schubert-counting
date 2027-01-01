module

public import SchubertCounting.Paper.CountingGaussTransferCyclicLinear
public import SchubertCounting.SkewFields.Systems
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Splitting a cyclic division algebra over its constant extension -/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {m : ℕ}
variable (σ : L ≃ₐ[k] L) (hσ : orderOf σ = m + 1) (b : Basis (Fin (m + 1)) k L)

local notation "c" => Fin (m + 1)
local notation "D" => cycS (scalarCyclicRho σ) (m := m)
local notation "F" => Laur L
local notation "BIdx" => (Fin (m + 1) × Fin (m + 1))

include hσ in
/-- An automorphism of order `m + 1` satisfies `σ ^ (m + 1) = 1`. -/
theorem cyclicSplit_pow : σ ^ (m + 1) = 1 := by
  rw [← hσ]
  exact pow_orderOf_eq_one _

/-- The element of the wrapped basis at a pair of basis indices. -/
noncomputable def cyclicSplitBasisEntry (j : BIdx) : D :=
  cyclicLaurCoordinateEquiv σ (cyclicSplit_pow σ hσ) b
    (Matrix.single j.1 j.2 (1 : Laur k))

/-- No split basis element vanishes. -/
theorem cyclicSplitBasisEntry_ne_zero (j : BIdx) : cyclicSplitBasisEntry σ hσ b j ≠ 0 := by
  intro hz
  let E := cyclicLaurCoordinateLinearEquiv (σ) (cyclicSplit_pow σ hσ)
    (b)
  have h : E (Matrix.single j.1 j.2 (1 : Laur k)) = E 0 := by
    rw [map_zero]
    exact hz
  have hh := congrArg (fun A : Matrix c c (Laur k) => A j.1 j.2) (E.injective h)
  simp at hh

private def cyclicMatrixRows (E : Type*) [Field E] :
    Matrix c c E ≃ₗ[E] (BIdx → E) where
  toFun x := fun i => x i.1 i.2
  invFun x := fun i j => x (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient matrix taking the cyclic basis to split entries is invertible. -/
theorem cyclicSplitBasis_isUnit :
    IsUnit (Matrix.of
        (fun i j : BIdx => ((cyclicSplitBasisEntry σ hσ b j : D) : Matrix c c F) i.1 i.2)) := by
  let G := Units.map ((MNSeries.C : L →+* Laur L).mapMatrix.toMonoidHom)
    (isUnit_galMat σ hσ b).unit
  let z := Units.mk0 (piPow 1 : F) piPow_one_ne_zero
  let E := (cyclicMatrixRows (m := m) F).symm.trans
    ((cyclicCoordinateEquiv G z).trans (cyclicMatrixRows (m := m) F))
  have hE : IsUnit (LinearMap.toMatrixAlgEquiv' E.toLinearMap) := by
    rw [isUnit_iff_mulVec_eq_zero]
    intro x hx
    apply E.injective
    rw [map_zero]
    rw [← Matrix.toLinAlgEquiv'_apply, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv'] at hx
    exact hx
  have hEq :
      Matrix.of (fun i j : BIdx => ((cyclicSplitBasisEntry σ hσ b j : D) : Matrix c c F) i.1 i.2) =
      LinearMap.toMatrixAlgEquiv' E.toLinearMap := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrixAlgEquiv'_apply]
    change ((cyclicSplitBasisEntry σ hσ b j : D) : Matrix c c F) i.1 i.2 = _
    rw [cyclicSplitBasisEntry, cyclicLaurCoordinateEquiv_split]
    have hG : (G : Matrix c c F) = (galMat σ b).map MNSeries.C := by
      change (((isUnit_galMat (σ) (hσ)
        (b)).unit : Matrix c c L).map MNSeries.C) = _
      rw [IsUnit.unit_spec]
    have hsingle : (Matrix.single j.1 j.2 (1 : Laur k)).map laurBaseMap =
        (cyclicMatrixRows (m := m) F).symm (Pi.single j 1) := by
      apply Matrix.ext
      intro i l
      change laurBaseMap (Matrix.single j.1 j.2 (1 : Laur k) i l) =
        (Pi.single j 1 : BIdx → F) (i, l)
      simp only [Matrix.single_apply, Pi.single_apply, Prod.ext_iff]
      split_ifs <;> simp_all
    rw [hsingle, ← hG]
    rfl
  rw [hEq]
  exact hE

end Counting
