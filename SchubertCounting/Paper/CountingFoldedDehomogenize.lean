module

public import SchubertCounting.Paper.CountingFoldedSquareData

/-! # Dehomogenizing the fixed tuple -/

@[expose] public section

namespace Counting

open Matrix SkewFields Module
open scoped Function

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
variable [Algebra L M] [IsScalarTower K L M] {s l a : ℕ}

/-- Move the affine constant to the initial, homogenizing letter. -/
def foldedHomCoeffs {E : Type*} (A : Option (Fin l) → Matrix (Fin a) (Fin a) E) :
    Fin (l + 1) → Matrix (Fin a) (Fin a) E :=
  Fin.cases (A none) fun i => A (some i)

namespace FoldedSquareData

variable (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1))

/-- The homogenizing matrix is itself invertible. -/
theorem homogenizer_isUnit (hs : 1 ≤ s) : IsUnit (T.homogeneous 0) := by
  let A (i : Fin (l + 1)) : Matrix (Fin 1) (Fin 1) K := if i = 0 then 1 else 0
  have hU (U : Submodule Kᵐᵒᵖ (Fin 1 → K)) :
      finrank Kᵐᵒᵖ U ≤ finrank Kᵐᵒᵖ (imgSum A U) := by
    have h0 : mulVecRight (A 0) = LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      simp [A, mulVecRight_apply]
    apply Submodule.finrank_mono
    change U ≤ ⨆ i, U.map (mulVecRight (A i))
    have h := le_iSup (fun i => U.map (mulVecRight (A i))) (0 : Fin (l + 1))
    simpa only [h0, Submodule.map_id] using h
  have hσ : (T.σ.toRingHom^[T.m + 1]) = id := by
    change (T.σ : L → L)^[T.m + 1] = id
    rw [← AlgEquiv.coe_pow, T.σ_pow]
    rfl
  let f := algebraMap K L
  let g := algebraMap L M
  have hu := T.homogeneous_full (Nat.succ_pos l) hs A f g
    (fun x => by simp [f]) (fun x => by simp [g]) T.σ.toRingHom T.τ.toRingHom hσ
    (fun x => by simp) (fun x => by simp)
    (fun x => T.σ.commutes x)
    (fun x => (congrArg T.τ (IsScalarTower.algebraMap_apply K L M x).symm).trans
      ((T.τ.commutes x).trans (IsScalarTower.algebraMap_apply K L M x))) hU
  let e : (Fin 1 × Fin (T.m + 1)) ≃ Fin (T.m + 1) :=
    ⟨Prod.snd, fun i => (0, i), fun p => Prod.ext (Subsingleton.elim _ _) rfl, fun _ => rfl⟩
  have hh := hu.map (Matrix.reindexRingEquiv M e).toRingHom
  have he : (Matrix.reindexRingEquiv M e)
      (tensMat (fun i => (A i).map (g.comp f)) T.homogeneous) = T.homogeneous 0 := by
    refine Matrix.ext fun i j => ?_
    change (∑ k : Fin (l + 1), (g.comp f) (A k 0 0) *
      algebraMap M M (T.homogeneous k i j)) = T.homogeneous 0 i j
    rw [Fin.sum_univ_succ]
    simp [A]
  exact he ▸ hh

/-- Divide each active matrix on the right by the homogenizing matrix. -/
noncomputable def affine : Fin l → Matrix (Fin (T.m + 1)) (Fin (T.m + 1)) M :=
  fun i => T.homogeneous i.succ * Ring.inverse (T.homogeneous 0)

variable {E : Type*} [DivisionRing E] [Algebra M E]

/-- Fullness of the fixed homogeneous evaluation is preserved by dehomogenization. -/
theorem affine_full (hs : 1 ≤ s) (A : Option (Fin l) → Matrix (Fin a) (Fin a) E)
    (hA : IsUnit (tensMat (foldedHomCoeffs A) T.homogeneous)) :
    IsUnit (tensMat A (optLetter T.affine)) := by
  let Q := Ring.inverse (T.homogeneous 0)
  have hQ : IsUnit Q := isUnit_ringInverse.mpr (T.homogenizer_isUnit hs)
  have hQ₀ : T.homogeneous 0 * Q = 1 :=
    Ring.mul_inverse_cancel _ (T.homogenizer_isUnit hs)
  have he : tensMat A (optLetter T.affine) =
      tensMat (foldedHomCoeffs A) (fun i => T.homogeneous i * Q) := by
    refine Matrix.ext fun p q => ?_
    unfold tensMat
    rw [Fintype.sum_option, Fin.sum_univ_succ]
    simp [optLetter, affine, foldedHomCoeffs, Q, hQ₀]
  have he' : tensMat (foldedHomCoeffs A) (fun i => T.homogeneous i * Q) =
      tensMat (foldedHomCoeffs A) T.homogeneous * foldedRepeatHom (Q.map (algebraMap M E)) := by
    rw [← foldedBlocks_eq_tensMat, ← foldedBlocks_eq_tensMat _ T.homogeneous,
      foldedBlocks_mul_right]
    simp only [Matrix.map_mul]
  rw [he, he']
  exact hA.mul ((hQ.map (algebraMap M E).mapMatrix).map foldedRepeatHom)

end FoldedSquareData
end Counting
