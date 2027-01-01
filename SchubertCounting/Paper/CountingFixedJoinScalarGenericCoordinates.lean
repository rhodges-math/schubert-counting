module

public import SchubertCounting.Paper.CountingGaussTransferAffineTensor
public import SchubertCounting.Paper.CountingGaussTransferNestedFraction
public import SchubertCounting.Paper.CountingUniversalTuplePassiveGeneric
public import SchubertCounting.Paper.CountingTensorPolynomialDomain

/-! # Identifying the split cyclic tuple with ordinary independent coordinates -/

@[expose] public section

namespace Counting.FixedJoin

open GaussSeries Matrix MvPolynomial SkewFields

noncomputable section

variable {k : Type} {F : Type*} [Field k] [Field F] {g r a b : ℕ}

local notation "U" => FoldedPassiveVar g a
local notation "V" => FoldedPassiveVar r b
local notation "J" => Fin b × Fin b
local notation "W" => TensorVars (Fin g) (Fin r) a b
local notation "L" => RationalVarField F V
local notation "K" => RationalVarField L U
local notation "TF" => TensorGenField k (Fin g) (Fin r) a b
local notation "P" => MvPolynomial W F

/-- Replace the passive generic blocks by their coordinates in an invertible split
basis and keep the active generic entries independent. -/
def scalarNestedCoordinates (c : k →+* F) (Q : (Matrix J J F)ˣ) : TF →+* K :=
  (flatToNested (F := F) (σ := U) (τ := V)).comp
    ((affineTensorFractionHom (σ := U) (ι := Fin r) Q (fun _ => 0)).comp (rationalVarMap c W))

private theorem scalarNestedCoordinates_polynomial (c : k →+* F) (Q : (Matrix J J F)ˣ)
    (p : MvPolynomial W k) :
    scalarNestedCoordinates (g := g) (r := r) (a := a) c Q (algebraMap _ TF p) =
      flatToNested (algebraMap P (RationalVarField F W)
        (MvPolynomial.aeval (tensorCoordinateImages (↑Q : Matrix J J F)) (p.map c))) := by
  rw [scalarNestedCoordinates, RingHom.comp_apply, RingHom.comp_apply, rationalVarMap_polynomial,
    affineTensorFractionHom, IsFractionRing.lift_algebraMap]
  have hz : (MvPolynomial.aeval (fun i => X i + C (0 : F)) : P →ₐ[F] P) = AlgHom.id F P := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [affineTensorCoordinateHom, hz, AlgHom.comp_id]
  rfl

/-- Ground constants are unchanged except for their given coefficient embedding. -/
theorem scalarNestedCoordinates_const (c : k →+* F) (Q : (Matrix J J F)ˣ) (x : k) :
    scalarNestedCoordinates (g := g) (r := r) (a := a) c Q (algebraMap k TF x) =
      algebraMap L K (algebraMap F L (c x)) := by
  change scalarNestedCoordinates c Q (algebraMap (MvPolynomial W k) TF (MvPolynomial.C x)) = _
  rw [scalarNestedCoordinates_polynomial, MvPolynomial.map_C, aeval_C, flatToNested_algebraMap]
  simp [flatPolynomialToNested]
  change algebraMap (MvPolynomial U L) K (algebraMap L (MvPolynomial U L)
    (algebraMap (MvPolynomial V F) L (algebraMap F (MvPolynomial V F) (c x)))) = _
  rw [← IsScalarTower.algebraMap_apply L (MvPolynomial U L) K,
    ← IsScalarTower.algebraMap_apply F (MvPolynomial V F) L]

/-- Active entries become the independent outer rational variables. -/
theorem scalarNestedCoordinates_first (c : k →+* F) (Q : (Matrix J J F)ˣ)
    (i : Fin g) (p q : Fin a) :
    scalarNestedCoordinates (r := r) c Q (tensorGenericFirst k g r a b i p q) =
      genMatrix L g a i p q := by
  change scalarNestedCoordinates c Q (algebraMap (MvPolynomial W k) TF (X (.inl (i, p, q)))) = _
  rw [scalarNestedCoordinates_polynomial, MvPolynomial.map_X, aeval_X]
  change flatToNested (algebraMap P (RationalVarField F W) (X (.inl (i, p, q)))) = _
  rw [flatToNested_algebraMap]
  simp [flatPolynomialToNested, genMatrix]

private theorem flatToNested_rename_passive (p : MvPolynomial V F) :
    flatToNested (F := F) (σ := U) (τ := V)
      (algebraMap P (RationalVarField F W) (rename Sum.inr p)) =
        algebraMap L K (algebraMap (MvPolynomial V F) L p) := by
  rw [flatToNested_algebraMap]
  have hp := DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr (R := F) (S₁ := U) (S₂ := V)) p
  change sumAlgEquiv F U V (rename Sum.inr p) = MvPolynomial.C p at hp
  change algebraMap (MvPolynomial U L) K
    (MvPolynomial.map (algebraMap (MvPolynomial V F) L) (sumAlgEquiv F U V (rename Sum.inr p))) = _
  rw [hp, MvPolynomial.map_C]
  rfl

/-- Passive entries become the split-basis combinations of the inner variables. -/
theorem scalarNestedCoordinates_second (c : k →+* F) (Q : (Matrix J J F)ˣ)
    (i : Fin r) (p q : Fin b) :
    scalarNestedCoordinates (g := g) (a := a) c Q (tensorGenericSecond k g r a b i p q) =
      algebraMap L K (algebraMap (MvPolynomial V F) L
        (∑ w : J, C ((Q : Matrix J J F) (p, q) w) * X (i, w.1, w.2))) := by
  change scalarNestedCoordinates c Q (algebraMap (MvPolynomial W k) TF (X (.inr (i, p, q)))) = _
  rw [scalarNestedCoordinates_polynomial, MvPolynomial.map_X, aeval_X]
  have he : tensorCoordinateImages (σ := U) (ι := Fin r) (↑Q : Matrix J J F) (.inr (i, p, q)) =
      rename Sum.inr (∑ w : J, C ((Q : Matrix J J F) (p, q) w) * X (i, w.1, w.2)) := by
    simp [tensorCoordinateImages, Matrix.mulVec, dotProduct]
  rw [he, flatToNested_rename_passive]

end

end Counting.FixedJoin
