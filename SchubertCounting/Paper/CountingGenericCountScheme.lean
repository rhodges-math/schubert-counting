module

public import SchubertCounting.Paper.CountingGenericCountLength
public import SchubertCounting.Paper.CountingSchubertTransverseComplete
public import SchubertCounting.Paper.CountingSchubertTransverseLower
public import SchubertCounting.Paper.CountingFormulaBruhat
public import SchubertCounting.FlagVarieties.TypeA.Permutations.BalancedWordLengths

/-! # Finite reduced balanced intersections at lower matrix targets -/

@[expose] public section

namespace Counting

open Schubert Schubert.Geometry BruhatIntervals BruhatIntervals.TypeA FlagVarieties
    AlgebraicGeometry CategoryTheory
open scoped Matrix

variable {n : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] [PerfectField k] [Infinite k]

local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "L" => FinPermutation.length (Fin.revPerm : FinPermutation n)

/-- The three Schubert indices for the standard, moving, and opposite reference
flags of a Richardson pair. -/
def pairSchubertIndices (u v w : Equiv.Perm (Fin n)) : Fin 3 → Equiv.Perm (Fin n) :=
  ![Fin.revPerm * u, Fin.revPerm * v, w]

/-- The balanced Richardson pair locus in the first flag, with the second
flag obtained by applying the inverse target matrix. -/
noncomputable def richardsonPairIdeal (u v w : Equiv.Perm (Fin n)) (T : Mat K) (hT : IsUnit T) :
    (FlagScheme K n).IdealSheafData :=
  translatedSchubertIdeal (normalizedReferenceMatrices T)
    (fun i => (Matrix.isUnit_iff_isUnit_det _).mp (normalizedReferenceMatrices_isUnit T hT i))
    (pairSchubertIndices u v w)

private theorem pairCodim_sum (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v) :
    (∑ i : Fin 3, (L - FinPermutation.length (pairSchubertIndices u v w i))) = L := by
  have hb : FinPermutation.length w = FinPermutation.length u + FinPermutation.length v := by
    rwa [← coxeterLength_eq_finLength, ← coxeterLength_eq_finLength, ← coxeterLength_eq_finLength]
  have hs := FinPermutation.balanced_schubertCell_lengths u v w hb
  have hle (p : Equiv.Perm (Fin n)) : FinPermutation.length p ≤ L := by
    have := FinPermutation.length_trans_revPerm_add p
    omega
  rw [Fin.sum_univ_three]
  change (L - FinPermutation.length (u.trans Fin.revPerm)) +
    (L - FinPermutation.length (v.trans Fin.revPerm)) + (L - FinPermutation.length w) = L
  have hu := hle (u.trans Fin.revPerm)
  have hv := hle (v.trans Fin.revPerm)
  have hw := hle w
  omega

/-- A lower triangular matrix with nonzero diagonal over a field is invertible. -/
theorem lowerTarget_isUnit (T : Mat K) (hT : IsLowerTri T) (hn : ∀ i, T i i ≠ 0) :
    IsUnit T := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [Matrix.det_of_isLowerTriangular T (fun {i j} hij => hT i j hij)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hn i

/-- At a generic lower target, the balanced Richardson pair locus is finite and
reduced, and each rational point belongs to all three prescribed cells. -/
theorem generic_richardsonPair_finite_reduced [IsAlgClosed K]
    (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (T : Mat K) (hT : IsLowerTri T)
    (hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col)) :
    let hU : IsUnit T := lowerTarget_isUnit T hT (fun i => hAlg.ne_zero (LowerPos.mk i i le_rfl))
    let G := normalizedReferenceMatrices T
    let hG (i : Fin 3) :=
        (Matrix.isUnit_iff_isUnit_det _).mp (normalizedReferenceMatrices_isUnit T hU i)
    let I := richardsonPairIdeal u v w T hU
    IsFinite (I.subschemeι ≫ FlagScheme.toSpec K n) ∧ IsReduced I.subscheme ∧
      ∀ p : Spec (.of K) ⟶ I.subscheme,
        p ≫ I.subschemeι ≫ FlagScheme.toSpec K n = 𝟙 _ →
        ∃ (H : Mat K) (hH : IsUnit H.det),
          p ≫ I.subschemeι = FlagScheme.ofRingFlag K (matrixFlag H hH) ∧
            ∀ i, InTranslatedSchubertCell (G i) H (hG i) hH (pairSchubertIndices u v w i) := by
  dsimp only
  let hU : IsUnit T := lowerTarget_isUnit T hT (fun i => hAlg.ne_zero (LowerPos.mk i i le_rfl))
  let G := normalizedReferenceMatrices T
  let hG (i : Fin 3) :=
      (Matrix.isUnit_iff_isUnit_det _).mp (normalizedReferenceMatrices_isUnit T hU i)
  have hnormal (F : CompleteFlag K n) : Function.Surjective
      (schubertNormalMap F
          (fun i => conormalFrameFlag (G i) ((Matrix.isUnit_iff_isUnit_det _).mpr (hG i)))) := by
    have he : (fun i => conormalFrameFlag (G i) ((Matrix.isUnit_iff_isUnit_det _).mpr (hG i))) =
        pairReferenceFlags T hU := funext (normalizedReferenceMatrices_flag T hU)
    exact (congrArg (fun E : Fin 3 → CompleteFlag K n =>
      Function.Surjective (schubertNormalMap F E)) he).mpr
      (schubert_normal_surj_of_indep_lower T hU hT hAlg F)
  have hd := pairCodim_sum u v w hbal
  obtain ⟨hf, hr⟩ := translatedSchubert_finite_reduced G hG (pairSchubertIndices u v w) hnormal hd
  exact ⟨hf, hr, fun p hp =>
    translatedSchubert_point_in_cells G hG (pairSchubertIndices u v w) hnormal hd p hp⟩

end Counting

