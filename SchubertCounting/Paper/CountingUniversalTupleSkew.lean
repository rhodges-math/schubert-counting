module

public import SchubertCounting.Paper.CountingFoldedDehomogenize
public import SchubertCounting.Paper.CountingRankSecondMain

/-! # The fixed affine tuple for the coefficient division algebra -/

@[expose] public section

namespace Counting

open Matrix Module SkewFields
open scoped Function

/-- Homogenization reindexes the coefficient span on every right subspace. -/
theorem foldedHomCoeffs_imgSum {E : Type*} [DivisionRing E] {l a : ℕ}
    (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) (U : Submodule Eᵐᵒᵖ (Fin a → E)) :
    imgSum (foldedHomCoeffs A) U = imgSum A U := by
  unfold imgSum
  apply le_antisymm
  · refine iSup_le fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_iSup (fun j => U.map (mulVecRight (A j))) none
    · exact le_iSup (fun k => U.map (mulVecRight (A k))) (some j)
  · refine iSup_le fun i => ?_
    cases i with
    | none => exact le_iSup (fun j => U.map (mulVecRight (foldedHomCoeffs A j))) 0
    | some i => exact le_iSup (fun j => U.map (mulVecRight (foldedHomCoeffs A j))) i.succ

private theorem foldedGalD_coeff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {r : ℕ} (σ : L ≃ₐ[K] L) (j : ℕ) (x : SkewD L r) (g : CostGroup (Fin r) 0) :
    (((galD σ)^[j]) x).1.coeff g = (σ ^ j) (x.1.coeff g) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change σ ((((galD σ)^[j]) x).1.coeff g) = (σ ^ (j + 1)) (x.1.coeff g)
    rw [ih, pow_succ', AlgEquiv.mul_apply]

private theorem foldedGalD_iterate {K L : Type*} [Field K] [Field L] [Algebra K L]
    {r j : ℕ} (σ : L ≃ₐ[K] L) (hσ : σ ^ j = 1) :
    (galD (r := r) σ)^[j] = id := by
  funext x
  refine Subtype.ext (MNSeries.coeff_injective (funext fun g => ?_))
  rw [foldedGalD_coeff, hσ, AlgEquiv.one_apply]
  rfl

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
variable [Algebra L M] [IsScalarTower K L M] {s l a r : ℕ}

/-- The fixed affine tuple is full over the central extension whenever the original pencil
over the working field has no shrinking right space. -/
theorem FoldedSquareData.affine_full_skew
    (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1))
    (hs : 1 ≤ s) (ha : a ≤ s) (C : Option (Fin l) → Matrix (Fin a) (Fin a) (SkewD K r))
    (hU : ∀ U : Submodule (SkewD K r)ᵐᵒᵖ (Fin a → SkewD K r),
      finrank (SkewD K r)ᵐᵒᵖ U ≤ finrank (SkewD K r)ᵐᵒᵖ (imgSum C U)) :
    IsUnit (secondMat M C (optLetter T.affine)) := by
  let _ : Algebra K (SkewD L r) :=
    ((algebraMap L (SkewD L r)).comp (algebraMap K L)).toAlgebra'
      (fun x y => Algebra.commutes (algebraMap K L x) y)
  let _ : IsScalarTower K L (SkewD L r) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra L (SkewD M r) :=
    ((algebraMap M (SkewD M r)).comp (algebraMap L M)).toAlgebra'
      (fun x y => Algebra.commutes (algebraMap L M x) y)
  let _ : IsScalarTower L M (SkewD M r) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f := extendD L r (k := K)
  let g := extendD M r (k := L)
  let ρ₁ := galD (r := r) T.σ
  let ρ₂ := galD (r := r) T.τ
  have hf (x : K) : f (algebraMap K (SkewD K r) x) = algebraMap K (SkewD L r) x :=
    extendD_constD x
  have hg (x : L) : g (algebraMap L (SkewD L r) x) = algebraMap L (SkewD M r) x :=
    extendD_constD x
  have hA (U : Submodule (SkewD K r)ᵐᵒᵖ (Fin a → SkewD K r)) :
      finrank (SkewD K r)ᵐᵒᵖ U ≤ finrank (SkewD K r)ᵐᵒᵖ (imgSum (foldedHomCoeffs C) U) := by
    rw [foldedHomCoeffs_imgSum]
    exact hU U
  have hFix₂ (x : SkewD K r) : ρ₂ (g (f x)) = g (f x) := by
    change galD T.τ (extendD M r (extendD L r x)) = extendD M r (extendD L r x)
    rw [extendD_extendD, galD_extendD]
  have hHom := T.homogeneous_full (Nat.succ_pos l) ha (foldedHomCoeffs C) f g hf hg ρ₁ ρ₂
    (foldedGalD_iterate T.σ T.σ_pow) (galD_constD T.σ) (galD_constD T.τ)
    (galD_extendD T.σ) hFix₂ hA
  have he : foldedHomCoeffs (extC M C) = (fun i => (foldedHomCoeffs C i).map (g.comp f)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> refine Matrix.ext fun p q => ?_ <;>
      simp [foldedHomCoeffs, extC, f, g, Matrix.map_apply, extendD_extendD]
  change IsUnit (tensMat (extC M C) (optLetter T.affine))
  exact T.affine_full hs (extC M C) (he.symm ▸ hHom)

end Counting
