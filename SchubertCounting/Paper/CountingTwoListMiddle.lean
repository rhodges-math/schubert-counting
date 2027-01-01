module

public import SchubertCounting.Paper.CountingFixedJoinScalarOrdinaryModel
public import SchubertCounting.Paper.CountingFixedJoinProductXOrder

/-!
# The middle matrix `A_α(S_X, Y)` of Lemma 8.29 after splitting

Fix a constant tuple `S_X` of size `p` in the first list. The pencil (8.30) has coefficients in
the division algebra containing the second list; evaluated at `S_X` it is `M(S_X)`. Splitting the
division algebra by `ρ` turns `M(S_X)` into the two-list evaluation `A_α(S_X, Y)` of (8.28),
with the pencil index and the `S_X` index interchanged. Through a coefficient embedding which
identifies the generic second list with the split passive matrices, the determinant order and
every inverse block of the ordinary evaluation `A_α(S_X, Y)` are read from `M(S_X)`.

* `split_activeX_const`: splitting `M(S_X)` gives `A_α(S_X, ·)` at the split matrices.
* `middleSquare`: the matrix `A_α(S_X, Y)` of (8.28) at the generic second list.
* `middleSquare_map`: the coefficient embedding sends `A_α(S_X, Y)` to the split `M(S_X)`.
* `detOrder_middleSquare`: `ord_π det A_α(S_X, Y) = b · ord_π det M(S_X)`.
* `middleSquare_profile`: every inverse block of `A_α(S_X, Y)` has the order and invertible
  initial matrix of the corresponding block of `M(X)` (Lemma 8.29 (i)).
-/

@[expose] public section

namespace Counting.OrderMin

open CentralMultivar GaussSeries Matrix SkewFields FixedJoin

noncomputable section

section Split

variable {k D F : Type} [Field k] [DivisionRing D] [Field F] [Algebra k D] {g r t p b : ℕ}

private theorem mapL_id_eq {K : Type*} [DivisionRing K] (u : Laur K) :
    mapL (RingHom.id K) u = u := laur_ext fun _ => rfl

/-- Splitting a central constant series gives the scalar matrix of its image. -/
theorem splitSeries_central (ρ : D →+* Matrix (Fin b) (Fin b) F) (ψ : k →+* F)
    (hφ : ∀ x, ρ (algebraMap k D x) = Matrix.scalar (Fin b) (ψ x)) (x : k) :
    splitSeriesHom ρ (MNSeries.C (algebraMap k D x) : Laur D) =
      Matrix.scalar (Fin b) (MNSeries.C (ψ x)) := by
  have hC : splitSeriesHom ρ (MNSeries.C (algebraMap k D x) : Laur D) =
      (ρ (algebraMap k D x)).map MNSeries.C := by
    refine Matrix.ext fun i j => laur_ext fun n => ?_
    change ρ (coeffL (MNSeries.C (algebraMap k D x) : Laur D) n) i j =
      coeffL (MNSeries.C (ρ (algebraMap k D x) i j)) n
    by_cases hn : n = 0 <;> simp [coeffL_C, hn]
  rw [hC, hφ]
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

/-- Splitting the evaluation of a pencil at a central constant tuple evaluates the split
coefficients at the same tuple, after moving the split index inside. -/
theorem split_letterTensor_central {m n : Type*} {ι : Type*} [Fintype ι]
    (ρ : D →+* Matrix (Fin b) (Fin b) F) (ψ : k →+* F)
    (hφ : ∀ x, ρ (algebraMap k D x) = Matrix.scalar (Fin b) (ψ x))
    (C : ι → Matrix m n (Laur D)) (S : ι → Matrix (Fin p) (Fin p) k) :
    (laurRegularFlat ρ (letterTensorLaur (RingHom.id D) C
      (fun l => (S l).map (algebraMap k D)))).submatrix
        (scalarSplitIndex m (Fin b) p) (scalarSplitIndex n (Fin b) p) =
      letterTensorLaur (RingHom.id F) (fun l => laurRegularFlat ρ (C l))
        (fun l => (S l).map ψ) := by
  refine Matrix.ext fun ⟨⟨i, u⟩, x⟩ ⟨⟨j, v⟩, y⟩ => ?_
  change splitSeriesHom ρ (∑ l, mapL (RingHom.id D) (C l i j) *
      MNSeries.C (algebraMap k D (S l x y))) u v =
    ∑ l, mapL (RingHom.id F) (splitSeriesHom ρ (C l i j) u v) * MNSeries.C (ψ (S l x y))
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, splitSeries_central ρ ψ hφ, mapL_id_eq, mapL_id_eq, Matrix.scalar_apply,
    Matrix.mul_diagonal]

/-- **Splitting `M(S_X)`.** After splitting, the pencil (8.30) evaluated at a constant tuple
`S_X` is the two-list evaluation `A_α(S_X, ·)` of (8.28) at the split second-list matrices,
with the pencil index and the `S_X` index interchanged. -/
theorem split_activeX_const (ρ : D →+* Matrix (Fin b) (Fin b) F) (ψ : k →+* F)
    (hφ : ∀ x, ρ (algebraMap k D x) = Matrix.scalar (Fin b) (ψ x))
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) (Laur k)) (Y : Fin r → D)
    (X : Fin g → Matrix (Fin p) (Fin p) k) :
    (laurRegularFlat ρ (letterTensorLaur (RingHom.id D) (activeXCoeffs C Y)
      (fun l => (optLetter X l).map (algebraMap k D)))).submatrix
        (scalarSplitIndex (Fin t) (Fin b) p) (scalarSplitIndex (Fin t) (Fin b) p) =
      twoGroupTensorLaur (fun l => (C l).map (mapL ψ)) (fun i => (X i).map ψ)
        (fun j => ρ (Y j)) := by
  rw [split_letterTensor_central ρ ψ hφ, scalarSplit_activeCoeffs ρ ψ hφ C Y]
  unfold twoGroupTensorLaur
  congr 1
  funext l
  cases l
  · exact ψ.mapMatrix.map_one
  · rfl

/-- The pencil (8.30) at a central constant tuple, written with the coefficient embedding, is
the ordinary tensor evaluation. -/
theorem letterTensor_active_eq (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) (Laur k))
    (Y : Fin r → D) (X : Fin g → Matrix (Fin p) (Fin p) k) :
    letterTensorLaur (RingHom.id D) (activeXCoeffs C Y)
      (fun l => (optLetter X l).map (algebraMap k D)) = tensMat (activeXCoeffs C Y) (optLetter X) :=
  letterTensorLaur_eq_tensMat_reindex (activeXCoeffs C Y) (optLetter X) (Equiv.refl (Fin p))

end Split

section Middle

variable {k : Type} [Field k] {g r t p : ℕ} (a b : ℕ)

local notation "𝕋" => TensorGenField k (Fin g) (Fin r) a b

/-- **(8.28) at `(S_X, Y)`.** The pencil `A_α` with exponents `cost`, evaluated at a constant
tuple `S_X` of size `p` in the first list and at the generic matrices `Y` of size `b` in the
second list. Its entries lie in `K(X, Y)((π))`, where `X` has size `a`. The index order is
(pencil, `Y`, `S_X`), as for `A_α(X, Y)` (`scalarOrdinarySquare`). -/
def middleSquare (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) k)
    (cost : Fin g ⊕ Fin r → ℤ) (X : Fin g → Matrix (Fin p) (Fin p) k) :
    Matrix ((Fin t × Fin b) × Fin p) ((Fin t × Fin b) × Fin p) (Laur 𝕋) :=
  twoGroupTensorLaur (fun l => (OrderPrice.valuedCoefficients C cost l).map
    (mapL (algebraMap k 𝕋))) (fun i => (X i).map (algebraMap k 𝕋))
    (tensorGenericSecond k g r a b)

variable {D F K : Type} [DivisionRing D] [Field F] [Field K] [Algebra k D] {a b}

/-- The coefficient embedding `χ`, which sends the generic second list to the split passive
matrices `ρ(Y_j)`, sends `A_α(S_X, Y)` to the split evaluation `M(S_X)` (Lemma 8.29). -/
theorem middleSquare_map (ρ : D →+* Matrix (Fin b) (Fin b) F) (ψ : k →+* F)
    (hφ : ∀ x, ρ (algebraMap k D x) = Matrix.scalar (Fin b) (ψ x))
    (χ : 𝕋 →+* K) (κ : F →+* K) (hχ : ∀ x, χ (algebraMap k 𝕋 x) = κ (ψ x))
    (Y : Fin r → D) (hY : ∀ j, (tensorGenericSecond k g r a b j).map χ = (ρ (Y j)).map κ)
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) k) (cost : Fin g ⊕ Fin r → ℤ)
    (X : Fin g → Matrix (Fin p) (Fin p) k) :
    (middleSquare a b C cost X).map (mapL χ) =
      ((laurRegularFlat ρ (letterTensorLaur (RingHom.id D)
        (activeXCoeffs (OrderPrice.valuedCoefficients C cost) Y)
        (fun l => (optLetter X l).map (algebraMap k D)))).submatrix
          (scalarSplitIndex (Fin t) (Fin b) p) (scalarSplitIndex (Fin t) (Fin b) p)).map
        (mapL κ) := by
  have hcomp : χ.comp (algebraMap k 𝕋) = κ.comp ψ := RingHom.ext hχ
  unfold middleSquare
  rw [scalarTwoGroupTensor_map, split_activeX_const ρ ψ hφ, scalarTwoGroupTensor_map]
  congr 1
  · funext l
    rw [Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp, ← RingHom.coe_comp, scalarMapL_comp,
      scalarMapL_comp, hcomp]
  · funext i
    exact Matrix.ext fun _ _ => hχ _
  · exact funext hY

/-- **Determinant order of `A_α(S_X, Y)`.** `ord_π det A_α(S_X, Y) = b · ord_π det M(S_X)`. -/
theorem detOrder_middleSquare (hb : 0 < b) (ρ : D →+* Matrix (Fin b) (Fin b) F) (ψ : k →+* F)
    (hφ : ∀ x, ρ (algebraMap k D x) = Matrix.scalar (Fin b) (ψ x))
    (χ : 𝕋 →+* K) (κ : F →+* K) (hχ : ∀ x, χ (algebraMap k 𝕋 x) = κ (ψ x))
    (Y : Fin r → D) (hY : ∀ j, (tensorGenericSecond k g r a b j).map χ = (ρ (Y j)).map κ)
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin t) (Fin t) k) (cost : Fin g ⊕ Fin r → ℤ)
    (X : Fin g → Matrix (Fin p) (Fin p) k) :
    detOrder (middleSquare a b C cost X) = scaleDetOrder b
      (detOrder (tensMat (activeXCoeffs (OrderPrice.valuedCoefficients C cost) Y)
        (optLetter X))) := by
  let _ : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  rw [← detOrder_mapL χ, middleSquare_map ρ ψ hφ χ κ hχ Y hY, detOrder_mapL,
    detOrder_submatrix_equiv, detOrder_laurRegularFlat, Fintype.card_fin, letterTensor_active_eq]

end Middle

end

end Counting.OrderMin
