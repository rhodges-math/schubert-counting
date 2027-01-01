module

public import SchubertCounting.Paper.CountingPrimeWord
public import SchubertCounting.Paper.CountingRankEvalDomainExpr

/-!
# Flattening and reindexing the products

The products `wordMat` of the anchor generators commute with flattening `ℓ × ℓ` blocks
(`Counting.flatMat_wordMat`); the path products `segProd` of the product bounds commute with
conjugation by a reindexing (`Counting.segProd_submatrix`) and with renaming the letters of the
word (`Counting.segProd_map`).
-/

@[expose] public section

namespace Counting

open Matrix

/-- One step of `wordMat`. -/
theorem wordMat_cons {R : Type*} [Ring R] {ι κ F : Type*} [Fintype ι]
    (Hi : Matrix ι ι R) (A : F → Matrix ι ι R) (f : F) (w : List F) (M : Matrix ι κ R) :
    wordMat Hi A (f :: w) M = wordMat Hi A w (Hi * (A f * M)) := rfl

/-- **Flattening the products of the anchor generators.** -/
theorem flatMat_wordMat {K : Type*} [Field K] {ℓ : ℕ} {ι κ F : Type*} [Fintype ι]
    (Hi : Matrix ι ι (Matrix (Fin ℓ) (Fin ℓ) K))
    (A : F → Matrix ι ι (Matrix (Fin ℓ) (Fin ℓ) K)) (w : List F)
    (M : Matrix ι κ (Matrix (Fin ℓ) (Fin ℓ) K)) :
    flatMat (wordMat Hi A w M) = wordMat (flatMat Hi) (fun f => flatMat (A f)) w (flatMat M) := by
  induction w generalizing M with
  | nil => rfl
  | cons f w ih => rw [wordMat_cons, wordMat_cons, ih, flatMat_mul, flatMat_mul]

/-- `U_{w_i}` after renaming the letters. -/
theorem uAt_map {R : Type*} [CommRing R] {ι F F' : Type*} [DecidableEq ι]
    (U : F' → Matrix ι ι R) (g : F → F') (w : List F) (i : ℕ) :
    uAt U (w.map g) i = uAt (U ∘ g) w i := by
  unfold uAt
  by_cases h : i < w.length <;> simp [h]

/-- **Renaming the letters of the word.** -/
theorem segProd_map {R : Type*} [CommRing R] {ι F F' : Type*} [Fintype ι] [DecidableEq ι]
    (U : F' → Matrix ι ι R) (g : F → F') (w : List F) (β m : ℕ) :
    segProd U (w.map g) β m = segProd (U ∘ g) w β m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [segProd, segProd, ih, uAt_map]

/-- `U_{w_i}` after a reindexing. -/
theorem uAt_submatrix {R : Type*} [CommRing R] {ι ι' F : Type*} [DecidableEq ι]
    [DecidableEq ι'] (U : F → Matrix ι ι R) (e : ι' ≃ ι) (w : List F) (i : ℕ) :
    uAt (fun f => (U f).submatrix e e) w i = (uAt U w i).submatrix e e := by
  unfold uAt
  split_ifs
  · rfl
  · rw [submatrix_one_equiv]

/-- **Reindexing the path products.** -/
theorem segProd_submatrix {R : Type*} [CommRing R] {ι ι' F : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (U : F → Matrix ι ι R) (e : ι' ≃ ι) (w : List F) (β m : ℕ) :
    segProd (fun f => (U f).submatrix e e) w β m = (segProd U w β m).submatrix e e := by
  induction m with
  | zero => exact (submatrix_one_equiv e).symm
  | succ m ih => rw [segProd, segProd, ih, uAt_submatrix, submatrix_mul_equiv]

end Counting
