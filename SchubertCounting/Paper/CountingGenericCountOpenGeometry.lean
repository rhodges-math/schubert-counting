module

public import SchubertCounting.Paper.CountingGenericCountSchemeCard
public import SchubertCounting.Paper.CountingGenericCountIncidence
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Affine-cell coordinates for rational points of the normalized scheme -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory FlagVarieties Schubert Schubert.Geometry SchubertIntersections
open BruhatIntervals.TypeA

variable {n : ℕ} {K : Type} [Field K] [IsAlgClosed K]
local notation "Mat" => Matrix (Fin n) (Fin n)

variable (u v w : Equiv.Perm (Fin n))

/-- Rational points of the normalized scheme of pairs over a field. -/
abbrev RichardsonPairPoint (T : Mat K) (hT : IsUnit T) :=
  let I := richardsonPairIdeal u v w T hT
  {p : Spec (.of K) ⟶ I.subscheme // p ≫ I.subschemeι ≫ FlagScheme.toSpec K n = 𝟙 _}

private theorem pairCodimension_sum (hbal : (permutationCoxeterSystem n).length w =
    (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v) :
    let L := FinPermutation.length (Fin.revPerm : FinPermutation n)
    (∑ i : Fin 3, (L - FinPermutation.length (pairSchubertIndices u v w i))) = L := by
  have hb : FinPermutation.length w = FinPermutation.length u + FinPermutation.length v := by
    rwa [← coxeterLength_eq_finLength, ← coxeterLength_eq_finLength, ← coxeterLength_eq_finLength]
  let L := FinPermutation.length (Fin.revPerm : FinPermutation n)
  have h₁ := FinPermutation.length_trans_revPerm_add u
  have h₂ := FinPermutation.length_trans_revPerm_add v
  have h₃ := FinPermutation.length_trans_revPerm_add w
  change (∑ i : Fin 3, (L - FinPermutation.length (pairSchubertIndices u v w i))) = L
  rw [Fin.sum_univ_three]
  change L - FinPermutation.length (u.trans Fin.revPerm) +
    (L - FinPermutation.length (v.trans Fin.revPerm)) + (L - FinPermutation.length w) = L
  omega

/-- When the normalized scheme lies in its three open cells at every rational
point, its rational points are exactly the flags represented by first-cell
coordinates satisfying the two other open cell conditions. -/
noncomputable def richardsonPairPointEquivFirstCell (T : Mat K) (hT : IsUnit T)
    (hCells :
      let G := normalizedReferenceMatrices T
      let hG (i : Fin 3) :=
          (Matrix.isUnit_iff_isUnit_det _).mp (normalizedReferenceMatrices_isUnit T hT i)
      let I := richardsonPairIdeal u v w T hT
      ∀ p : RichardsonPairPoint u v w T hT,
        ∃ (H : Mat K) (hH : IsUnit H.det),
          p.val ≫ I.subschemeι = FlagScheme.ofRingFlag K (matrixFlag H hH) ∧
            ∀ i, InTranslatedSchubertCell (G i) H (hG i) hH (pairSchubertIndices u v w i)) :
    RichardsonPairPoint u v w T hT ≃
        RichardsonFirstCell u v w T ((Matrix.isUnit_iff_isUnit_det _).mp hT) := by
  classical
  let a := Fin.revPerm * u
  let d := pairSchubertIndices u v w
  let G := normalizedReferenceMatrices T
  let hG (i : Fin 3) :=
      (Matrix.isUnit_iff_isUnit_det _).mp (normalizedReferenceMatrices_isUnit T hT i)
  let I := richardsonPairIdeal u v w T hT
  let P := RichardsonPairPoint u v w T hT
  let X := RichardsonFirstCell u v w T ((Matrix.isUnit_iff_isUnit_det _).mp hT)
  have hLeft (p : P) :
      ∃ x : X, p.val ≫ I.subschemeι = FlagScheme.ofRingFlag K (cellFlag a x.val) := by
    obtain ⟨H, hH, hp, hC⟩ := hCells p
    obtain ⟨x, hx⟩ := hC 0
    have hx' : matrixFlag H hH = cellFlag a x :=
      hx.trans (matrixFlag_congr' (Matrix.one_mul (cellMatrix a x)))
    obtain ⟨y, hy⟩ := hC 1
    obtain ⟨z, hz⟩ := hC 2
    refine ⟨⟨x, ⟨⟨y, hx'.symm.trans hy⟩, ⟨z, hx'.symm.trans hz⟩⟩⟩, ?_⟩
    exact hp.trans (congrArg (FlagScheme.ofRingFlag K) hx')
  have hRight (x : X) :
      ∃ p : P, p.val ≫ I.subschemeι = FlagScheme.ofRingFlag K (cellFlag a x.val) := by
    have hC (i : Fin 3) : InTranslatedSchubertCell (G i) (cellMatrix a x.val) (hG i)
        (cellMatrix_isUnit_det a x.val) (d i) := by
      fin_cases i
      · exact ⟨x.val, matrixFlag_congr' (Matrix.one_mul (cellMatrix a x.val)).symm⟩
      · exact x.property.1
      · exact x.property.2
    obtain ⟨p, hp, he⟩ := exists_translatedSchubert_point_of_cells G hG d (cellMatrix a x.val)
      (cellMatrix_isUnit_det a x.val) hC
    exact ⟨⟨p, hp⟩, he⟩
  choose f hf using hLeft
  choose g hg using hRight
  refine ⟨f, g, fun p => ?_, fun x => ?_⟩
  · exact Subtype.ext ((cancel_mono I.subschemeι).mp ((hg (f p)).trans (hf p).symm))
  · apply Subtype.ext
    apply cellFlag_injective a
    exact FlagScheme.ofRingFlag_injective (R := K) ((hf (g x)).symm.trans (hg x))

/-- In a transverse balanced intersection the normalized pair scheme is finite
and reduced, and its rational points identify with the affine-cell solutions. -/
theorem richardsonPair_finite_reduced_firstCell
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (T : Mat K) (hT : IsUnit T)
    (hNormal : ∀ F : CompleteFlag K n,
    Function.Surjective (schubertNormalMap F (pairReferenceFlags T hT))) :
    let I := richardsonPairIdeal u v w T hT
    IsFinite (I.subschemeι ≫ FlagScheme.toSpec K n) ∧ IsReduced I.subscheme ∧
      Nonempty (RichardsonPairPoint u v w T hT ≃ RichardsonFirstCell u v w T
        ((Matrix.isUnit_iff_isUnit_det _).mp hT)) := by
  let G := normalizedReferenceMatrices T
  let hG (i : Fin 3) :=
      (Matrix.isUnit_iff_isUnit_det _).mp (normalizedReferenceMatrices_isUnit T hT i)
  let d := pairSchubertIndices u v w
  have hn (F : CompleteFlag K n) : Function.Surjective (schubertNormalMap F
      (fun i => conormalFrameFlag (G i) ((Matrix.isUnit_iff_isUnit_det _).mpr (hG i)))) :=
    (congrArg (fun E : Fin 3 → CompleteFlag K n => Function.Surjective (schubertNormalMap F E))
      (funext (normalizedReferenceMatrices_flag T hT))).mpr (hNormal F)
  have hd := pairCodimension_sum u v w hbal
  obtain ⟨hf, hr⟩ := translatedSchubert_finite_reduced G hG d hn hd
  exact ⟨hf, hr, ⟨richardsonPairPointEquivFirstCell u v w T hT (fun p =>
    translatedSchubert_point_in_cells G hG d hn hd p.val p.property)⟩⟩

/-- A finite normalized scheme over an algebraically closed field has a finite
type of rational points. -/
theorem richardsonPairPoint_finite (T : Mat K) (hT : IsUnit T)
    (hf : IsFinite ((richardsonPairIdeal u v w T hT).subschemeι ≫ FlagScheme.toSpec K n)) :
    Finite (RichardsonPairPoint u v w T hT) := by
  let I := richardsonPairIdeal u v w T hT
  let f := I.subschemeι ≫ FlagScheme.toSpec K n
  let _ : IsFinite f := hf
  have hs : (Set.univ : Set (PrimeSpectrum K)).Finite := Set.toFinite _
  have hfin : (Set.univ : Set I.subscheme).Finite :=
    (f.finite_preimage hs).subset (fun _ _ => Set.mem_univ _)
  let _ : Finite I.subscheme := Set.finite_univ_iff.mp hfin
  exact Finite.of_injective _ (pointEquivClosedPoint f).injective

end Counting

