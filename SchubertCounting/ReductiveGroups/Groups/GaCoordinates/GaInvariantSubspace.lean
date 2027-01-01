module

public import SchubertCounting.ReductiveGroups.Groups.Additive.GaAffineGroupPoints
public import SchubertCounting.ReductiveGroups.Lie.Exponential.InvariantSubspace
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Ga Invariant Subspace

Stability of an additive-group point from stability under its
matrix differential. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K : Type*} [Field K] [CharZero K]

/-- Finite exponential of a nilpotent matrix preserves every subspace
preserved by the matrix. -/
theorem matrixExponential_preserves_submodule (n : ℕ)
    (X : Matrix (Fin n) (Fin n) K) (hX : IsNilpotent X)
    (W : Submodule K (Fin n → K))
    (hW : ∀ v ∈ W, Matrix.toLin' X v ∈ W)
    (t : K) (v : Fin n → K) (hv : v ∈ W) :
    Matrix.toLin' (associativeExponential (K := K) (t • X)) v ∈ W := by
  let _ : Algebra ℚ K := (Rat.castHom K).toAlgebra
  let _ : Module ℚ (Matrix (Fin n) (Fin n) K) :=
    Module.compHom _ (algebraMap ℚ K)
  let _ : Module ℚ (Module.End K (Fin n → K)) :=
    Module.compHom _ (algebraMap ℚ K)
  let f : Matrix (Fin n) (Fin n) K →ₐ[K] Module.End K (Fin n → K) :=
    Matrix.toLinAlgEquiv'.toAlgHom
  have hmap : f (associativeExponential (K := K) (t • X)) =
      associativeExponential (K := K) (f (t • X)) :=
    IsNilpotent.map_exp ((hX.smul t)) f
  change f (associativeExponential (K := K) (t • X)) v ∈ W
  rw [hmap, map_smul]
  exact endomorphismExponential_preserves (f X) (hX.map f) W hW t v hv

/-- If the matrix differential of an original affine-group Ga morphism
preserves a subspace, every point of that Ga subgroup preserves it. -/
theorem GaAffineGroupMatrixPoint.preserves_of_tangent
    {B : Type*} [CommRing B] [HopfAlgebra K B]
    (n : ℕ) (x : B →ₐc[K] SymmetricAlgebra K K)
    (ρ : TauCeti.GeneralLinear.coordinateHopfAlgebra K n →ₐc[K] B)
    (W : Submodule K (Fin n → K))
    (hW : ∀ v ∈ W,
      Matrix.toLin' (affineGroupMatrixDifferential n ρ
        (gaAffineGroupTangent x)) v ∈ W)
    (t : K) (v : Fin n → K) (hv : v ∈ W) :
    Matrix.toLin'
      (↑(TauCeti.GeneralLinear.pointsMulEquiv n
        (BialgHom.mapDomain ρ
          (gaAffineGroupPoints x (Multiplicative.ofAdd t)))) :
            Matrix (Fin n) (Fin n) K) v ∈ W := by
  rw [GaAffineGroupPoints.matrix_eq_exponential n x ρ t]
  exact matrixExponential_preserves_submodule n
    (affineGroupMatrixDifferential n ρ (gaAffineGroupTangent x))
    (gaAffineGroupTangent_matrix_nilpotent n x ρ) W hW t v hv

end ReductiveGroups
