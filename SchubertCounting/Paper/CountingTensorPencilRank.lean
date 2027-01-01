module

public import SchubertCounting.Paper.CountingTensorPencilGeneric
public import SchubertCounting.Paper.CountingLetterRankRect

/-! # Rank under two-group tensor substitutions

Apply the coefficient-space bound to the last group, then to the first group.
The bound also applies at a transcendental ground-field extension, yielding
the upper bound on the rank at generic matrices.
-/

@[expose] public section

namespace Counting

open Matrix SkewFields

noncomputable section

section LastGroup

variable {E S ι m n : Type*} [DivisionRing E] [DivisionRing S] [Fintype ι] [LinearOrder ι]
  [WellFoundedLT ι] [Fintype m] [Fintype n] {h : ℕ}

/-- The rank bound for a Laurent affine pencil evaluated at central block matrices. -/
theorem rationalLetterTensor_rank_le (φ : E →+* S) (C : Option ι → Matrix m n (Laur E))
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY : ∀ i p q c, Commute (Y i p q) (φ c)) :
    rightRank (letterTensorLaur φ C Y) ≤ rightRank (rationalLetterPencilLaur C) * h := by
  have hr := letterTensor_rect_rank_le
    ((LetterCoefficients.costSeries (0 : ι → ℤ)).outer (H := Multiplicative ℤ))
    (mapL φ) C (fun i => (Y i).map MNSeries.C) (fun i p q c => by
      change Commute (MNSeries.C (Y i p q)) (mapL φ c)
      apply laur_ext
      intro j
      rw [coeffL_C_mul, coeffL_mul_C, coeffL_mapL]
      exact (hY i p q (coeffL c j)).eq)
  change rightRank (letterTensorLaur φ C Y) ≤ rightRank (letterPencilLaur C) * h at hr
  rwa [← rationalLetterPencilLaur_map, rightRank_map_ringHom] at hr

end LastGroup

variable {k : Type*} [Field k] {ι κ n : Type*} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype κ] [LinearOrder κ] [WellFoundedLT κ] [Fintype n] [DecidableEq n] {a b : ℕ}

omit [DecidableEq n] in
/-- Every two-group Laurent tensor evaluation has rank bounded by the scaled generic rank. -/
theorem twoGroupTensorLaur_rank_le (C : Option (ι ⊕ κ) → Matrix n n (Laur k))
    (X : ι → Matrix (Fin a) (Fin a) k) (Y : κ → Matrix (Fin b) (Fin b) k) :
    rightRank (twoGroupTensorLaur C X Y) ≤ rightRank (twoGroupPencilLaur C) * (a * b) := by
  have h₂ := rationalLetterTensor_rank_le (RingHom.id (FreeExtension k ι))
    (secondGroupLaurCoeffs C) (fun j => (optLetter Y j).map FreeExtension.coeffIncl)
    (fun j p q c => FreeExtension.coeffIncl_central (optLetter Y j p q) (mul_comm _) c)
  rw [← twoGroupPencilLaur_eq_second, ← rationalLetterPencilLaur_firstGroupAt C Y] at h₂
  have h₁ := rationalLetterTensor_rank_le (RingHom.id k) (firstGroupCoeffsAt C Y) (optLetter X)
    (fun i p q c => mul_comm (optLetter X i p q) c)
  have h := h₁.trans (Nat.mul_le_mul_right a h₂)
  rwa [Nat.mul_assoc, Nat.mul_comm b a] at h

omit [Fintype n] [DecidableEq n] in
/-- Embedding constant entries in Laurent series does not change the letter evaluation. -/
theorem twoGroupPencilLaur_C (C : Option (ι ⊕ κ) → Matrix n n k) :
    twoGroupPencilLaur (fun j => (C j).map MNSeries.C) =
      (evalDivisionPencil TwoGroupField.const C TwoGroupField.letter).map MNSeries.C := by
  let E : Type _ := TwoGroupField k ι κ
  let α : E →+* Laur E := MNSeries.C
  have hsum (f : (ι ⊕ κ) → E) : α (∑ i, f i) = ∑ i, α (f i) := map_sum α f Finset.univ
  refine Matrix.ext fun p q => ?_
  change (mapL TwoGroupField.const) (MNSeries.C (C none p q)) +
      ∑ j, (mapL TwoGroupField.const) (MNSeries.C (C (some j) p q)) * α (TwoGroupField.letter j) =
    α (TwoGroupField.const (C none p q) +
      ∑ j, TwoGroupField.const (C (some j) p q) * TwoGroupField.letter j)
  simp only [α.map_add, hsum, α.map_mul, mapL_C]
  rfl

variable {K : Type*} [Field K] [Algebra k K]

omit [DecidableEq n] in
/-- The concrete two-group division-ring rank bounds the ordinary tensor rank over any
ground-field extension. -/
theorem twoGroupTensorOrd_rank_le (C : Option (ι ⊕ κ) → Matrix n n k)
    (X : ι → Matrix (Fin a) (Fin a) K) (Y : κ → Matrix (Fin b) (Fin b) K) :
    rightRank (twoGroupTensorOrd C X Y) ≤
      rightRank (evalDivisionPencil TwoGroupField.const C TwoGroupField.letter) * (a * b) := by
  let C₀ := fun j => (C j).map (MNSeries.C (G := Multiplicative ℤ))
  have he : (fun j => (C₀ j).map (mapL (algebraMap k K))) =
      fun j => (C j).map (MNSeries.C.comp (algebraMap k K)) := by
    funext j
    exact Matrix.ext fun p q => mapL_C (C j p q)
  have h := twoGroupTensorLaur_rank_le (fun j => (C₀ j).map (mapL (algebraMap k K))) X Y
  rw [he, twoGroupTensorLaur_C, rightRank_map_ringHom] at h
  rw [← he, twoGroupPencilLaur_extend, rightRank_map_ringHom, twoGroupPencilLaur_C,
    rightRank_map_ringHom] at h
  exact h

end

end Counting
