module

public import SchubertCounting.Paper.CountingFixedJoinWitnessSelectedEquations
public import SchubertCounting.Paper.CountingFixedJoinWitnessBounds

/-! # Specializing each right block of the first-list integral witness -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D S T ι α : Type} [Field E] [DivisionRing D] [Field S] [DivisionRing T]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype α] [DecidableEq α]
  {s hX h d bound fixed : ℕ}

private theorem mapL_piScale_right {a c : Type*} (φ : E →+* D) (b : ℤ)
    (A : Matrix a c (Laur E)) :
    (piScale b A).map (mapL φ) = piScale b (A.map (mapL φ)) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.map_apply, map_mul, mapL_piPow]

private theorem piScale_mul_right {a c l : Type*} [Fintype c] (b : ℤ)
    (A : Matrix a c (Laur D)) (B : Matrix c l (Laur D)) :
    piScale b A * B = piScale b (A * B) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private theorem copyDiag_right_copy {q : Type*} (Q : Matrix (Fin s) (Fin hX) (Laur D))
    (X : Matrix (Fin hX × α) q (Laur D)) (a : α) :
    (copyDiag Q * X).submatrix (fun i => (i, a)) id = Q * X.submatrix (fun i => (i, a)) id := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply, Fintype.sum_prod_type, copyDiag, ite_mul]

/-- The right factor is built one active block at a time over the passive
division ring, then evaluated at the fixed passive tuple. -/
theorem specializeCyclicRightBlocks
    (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h) (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hBound : 7 * hX * s + 1 ≤ bound)
    (τ : E →+* T) (Z : Option ι → Matrix (Fin d) (Fin d) T) (hZ0 : Z none = 1)
    (hZ : ∀ l a b c, Commute (Z l a b) (τ c)) (hFixed : PreservesFullness τ Z fixed)
    (hFixedSize : 4 * hX * s ≤ fixed) (hα : Fintype.card α ≤ hX + hX)
    (C : Option ι → Matrix (Fin s × Fin hX) (Fin s × Fin hX) (Laur E))
    (C' : Option ι → Matrix (Fin s × α) (Fin s × α) (Laur E))
    (e : Fin hX) (v : Fin s → Laur E) (b : ℕ)
    (J : (Matrix (Fin s × Fin hX) (Fin s × Fin hX) (Laur D))ˣ)
    (A : (Matrix (Fin s × α) (Fin s × α) (Laur D))ˣ)
    (hJ : J.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (hA : A.val = evalDivisionPencil (mapL φ) C' (fun l => MNSeries.C (Y l)))
    (hDom : ∀ a : α, columnOrderDominates (rightSlice e ((J⁻¹).val * repeatCol (mapL φ ∘ v)))
      ((piScale b ((A⁻¹).val * repeatCol (mapL φ ∘ v))).submatrix (fun i => (i, a)) id))
    (P : (Matrix ((Fin s × Fin hX) × Fin d) ((Fin s × Fin hX) × Fin d) (Laur T))ˣ)
    (A₀ : (Matrix ((Fin s × α) × Fin d) ((Fin s × α) × Fin d) (Laur T))ˣ)
    (hP : P.val = letterTensorLaur τ C Z) (hA₀ : A₀.val = letterTensorLaur τ C' Z) :
    ∀ a : α, ∃ X : Matrix (Fin hX × Fin d) (α × Fin d) (Laur T), IsIntMat X ∧
      (rankKronR (h := d) ((rowPick (fun i : Fin s => (i, e)) :
          Matrix (Fin s) (Fin s × Fin hX) (Laur E)).map (mapL τ)) *
        (P⁻¹).val * rankKronR (h := d) ((repeatCol (α := Fin hX) v).map (mapL τ))) * X =
      rankKronR (h := d) ((piScale b (rowPick (fun i : Fin s => (i, a)) :
        Matrix (Fin s) (Fin s × α) (Laur E))).map (mapL τ)) *
        (A₀⁻¹).val * rankKronR (h := d) ((repeatCol v).map (mapL τ)) := by
  let vD := mapL φ ∘ v
  let Q := rightSlice e ((J⁻¹).val * repeatCol vD)
  obtain ⟨r, I, L, H, hr, hRank, hH, hMin⟩ := exists_min_right_minor Q
  obtain ⟨X, hXInt, hXeq, hRead⟩ := selectedRightWitness b e vD J A I L H hH hRank hMin hDom
  have hXpos : 0 < hX := Nat.zero_lt_of_lt e.isLt
  have hSize := affineWitness_card_le hXpos hα hr
  have hTarget : Fintype.card (Fin s × α) ≤ 2 * hX * s := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_left s hα).trans_eq (by ring)
  have hModel : Fintype.card (((Fin s × Fin hX) ⊕ (((Fin s × Fin hX) ⊕ (Fin s × α)) ⊕ Fin r)) ⊕
      (Fin s × α)) + 1 ≤ bound := by
    simp only [Fintype.card_sum] at hSize ⊢
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm s, Nat.mul_assoc]
      at hSize hTarget hBound ⊢
    omega
  intro a
  obtain ⟨B, hB, hOut⟩ := hRead a
  let V := repeatCol v * (rowPick L : Matrix (Fin r) (Fin hX) (Laur E)).transpose
  let R : Matrix (Fin r) (Fin s × Fin hX) (Laur E) := rowPick (fun i => (I i, e))
  let S₀ : Matrix (Fin r) (Fin s × α) (Laur E) := rowPick (fun i => (I i, a))
  let K := (rowPick L : Matrix (Fin r) (Fin hX) (Laur E)).transpose
  let W := piScale b (repeatCol (α := α) v)
  let U₀ : Matrix (Fin s) (Fin s × Fin hX) (Laur E) := rowPick (fun i => (i, e))
  let V₀ := repeatCol (α := Fin hX) v
  let U₁ : Matrix (Fin s) (Fin s × α) (Laur E) := piScale b (rowPick (fun i => (i, a)))
  let V₁ := repeatCol (α := α) v
  have hB' : B.val = minorWitnessSquare J.val A.val
      (V.map (mapL φ)) (R.map (mapL φ)) (S₀.map (mapL φ)) := by
    dsimp only [V, R, S₀]
    simp only [Matrix.map_mul, Matrix.transpose_map, rowPick_map, repeatCol_map]
    exact hB
  have hXO : minorWitnessRead (K.map (mapL φ)) * (B⁻¹).val * minorWitnessCols (W.map (mapL φ)) =
      X.submatrix (fun i => (i, a)) id := by
    dsimp only [K, W]
    simp only [Matrix.transpose_map, rowPick_map, mapL_piScale_right, repeatCol_map]
    exact hOut.symm
  have hI : IsIntMat
      (minorWitnessRead (K.map (mapL φ)) * (B⁻¹).val * minorWitnessCols (W.map (mapL φ))) :=
    hXO.symm ▸ fun i j => hXInt (i, a) j
  have hQ : U₀.map (mapL φ) * (J⁻¹).val * V₀.map (mapL φ) = Q := by
    dsimp only [U₀, V₀]
    rw [rowPick_map, repeatCol_map, Matrix.mul_assoc, rowPick_mul]
    rfl
  have hZ' : U₁.map (mapL φ) * (A⁻¹).val * V₁.map (mapL φ) =
      (piScale b ((A⁻¹).val * repeatCol vD)).submatrix (fun i => (i, a)) id := by
    dsimp only [U₁, V₁]
    rw [mapL_piScale_right, rowPick_map, repeatCol_map, piScale_mul_right, piScale_mul_right,
      Matrix.mul_assoc, rowPick_mul]
    rfl
  have hEq : (U₀.map (mapL φ) * (J⁻¹).val * V₀.map (mapL φ)) *
      (minorWitnessRead (K.map (mapL φ)) * (B⁻¹).val * minorWitnessCols (W.map (mapL φ))) =
        U₁.map (mapL φ) * (A⁻¹).val * V₁.map (mapL φ) := by
    rw [hQ, hXO, hZ', ← copyDiag_right_copy, hXeq]
  exact specializeRightMinorFactor ρ φ ψ hφ Y hh hFull hModel τ Z hZ0 hZ hFixed
    (hSize.trans hFixedSize) C C' V R S₀ K W U₀ V₀ U₁ V₁ J A hJ hA B hB' hI hEq P A₀ hP hA₀

end Counting.FixedJoin
