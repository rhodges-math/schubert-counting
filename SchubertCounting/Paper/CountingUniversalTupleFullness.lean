module

public import SchubertCounting.Paper.CountingUniversalTupleRegular
public import SchubertCounting.Paper.CountingFoldedFields
public import SchubertCounting.Paper.CountingFixedJoinSchurOrder
public import SchubertCounting.SkewFields.FreeExtensionMap

/-! # The fixed tuple and a uniform fullness certificate -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields

variable {k K L M : Type} [Field k] [Field K] [Field L] [Field M]
variable [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
variable [Algebra k K] [Algebra k M] [IsScalarTower k K M] [FiniteDimensional k M]
variable {s l r : ℕ}

/-- Extending coefficients preserves fullness of the formal Magnus pencil. -/
theorem foldedMap_magnus_full {D E : Type*} [DivisionRing D] [DivisionRing E] {a : ℕ}
    (φ : D →+* E) (C : Option (Fin l) → Matrix (Fin a) (Fin a) D)
    (hC : IsUnit (evalDivisionPencil MNSeries.C C magnusLetter)) :
    IsUnit (evalDivisionPencil MNSeries.C (fun f => (C f).map φ) magnusLetter) := by
  let ψ := MNSeries.mapCoeffHom (G := CostGroup (Fin l) 0) φ
  have he : (evalDivisionPencil MNSeries.C C magnusLetter).map ψ =
      evalDivisionPencil MNSeries.C (fun f => (C f).map φ) magnusLetter := by
    refine Matrix.ext fun i j => ?_
    simp only [ψ, evalDivisionPencil, Matrix.map_apply, map_add, map_sum, map_mul,
      MNSeries.mapCoeffHom_const, magnusLetter, MNSeries.mapCoeffHom_of]
  rw [← he]
  exact hC.map ψ.mapMatrix

/-- A full formal Magnus pencil cannot shrink any right subspace. -/
theorem foldedNoShrink_magnus {E : Type*} [DivisionRing E] {a : ℕ}
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) E)
    (hC : IsUnit (evalDivisionPencil MNSeries.C C magnusLetter))
    (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    finrank Eᵐᵒᵖ U ≤ finrank Eᵐᵒᵖ (imgSum C U) := by
  let B := (LetterCoefficients.costSeries (0 : Fin l → ℤ)).pencil C
  have hNull : rightNullity B = 0 := (isUnit_iff_rightNullity_eq_zero _).mp hC
  let d : ℤ := (finrank Eᵐᵒᵖ U : ℤ) - finrank Eᵐᵒᵖ (imgSum C U)
  have hFormula := letterNullity_series (0 : Fin l → ℤ) C
  have hD : d ≤ (rightNullity B : ℤ) := hFormula.2 (show d ∈ _ from ⟨U, rfl⟩)
  rw [hNull, Nat.cast_zero] at hD
  have he : (finrank Eᵐᵒᵖ U : ℤ) ≤ finrank Eᵐᵒᵖ (imgSum C U) := sub_nonpos.mp hD
  exact_mod_cast he

omit [FiniteDimensional k M] in
/-- Restriction of scalars in any basis supplies a uniform fullness certificate. -/
theorem FoldedSquareData.regular_preservesFullness_basis
    (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1)) (hs : 1 ≤ s)
    {d : ℕ} (b : Basis (Fin d) k M) :
    FixedJoin.PreservesFullness (RingHom.id (SkewD k r))
      (fun f => ((optLetter (fun i => regularSubMatrix b (T.affine i))) f).map (constD k r)) s := by
  intro a ha C hC
  have hU := foldedNoShrink_magnus (extC K C) (foldedMap_magnus_full (extendD K r) C hC)
  have hM := T.affine_full_skew hs ha (extC K C) hU
  rw [secondMat_eq_tensMat, extC_extC] at hM
  rw [← secondMat_eq_tensMat] at hM
  exact letterAffine_regular b C T.affine hM

/-- The fixed tuple supplies the uniform fullness assumption of the signed tensor-order results. -/
theorem FoldedSquareData.regular_preservesFullness
    (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1)) (hs : 1 ≤ s) :
    FixedJoin.PreservesFullness (RingHom.id (SkewD k r))
      (fun f => ((optLetter (T.regular (k := k))) f).map (constD k r)) s := by
  intro a ha C hC
  change IsUnit (tensMat C (optLetter (T.regular (k := k))))
  exact T.regular_full_of_no_shrink hs ha C
    (foldedNoShrink_magnus (extC K C) (foldedMap_magnus_full (extendD K r) C hC))

end Counting
