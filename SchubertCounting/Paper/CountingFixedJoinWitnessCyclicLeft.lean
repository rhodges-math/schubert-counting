module

public import SchubertCounting.Paper.CountingFixedJoinWitnessSelectedEquations
public import SchubertCounting.Paper.CountingFixedJoinWitnessBounds

/-! # Specializing each left block of the first-list integral witness -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E D S T ι α : Type} [Field E] [DivisionRing D] [Field S] [DivisionRing T]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype α] [DecidableEq α]
  {s hX h d bound fixed : ℕ}

private theorem mapL_piScale_left {a c : Type*} (φ : E →+* D) (b : ℤ)
    (A : Matrix a c (Laur E)) :
    (piScale b A).map (mapL φ) = piScale b (A.map (mapL φ)) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.map_apply, map_mul, mapL_piPow]

private theorem piScale_mul_left {a c l : Type*} [Fintype c] (b : ℤ)
    (A : Matrix a c (Laur D)) (B : Matrix c l (Laur D)) :
    piScale b A * B = piScale b (A * B) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private theorem copyDiag_left_copy {p : Type*} (F : Matrix (Fin hX) (Fin s) (Laur D))
    (X : Matrix p (Fin hX × α) (Laur D)) (a : α) :
    (X * copyDiag F).submatrix id (fun j => (j, a)) = X.submatrix id (fun i => (i, a)) * F := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply, Fintype.sum_prod_type, copyDiag, mul_ite]

/-- The left factor is built one active block at a time over the passive
division ring, then evaluated at the fixed passive tuple. -/
theorem specializeCyclicLeftBlocks
    (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h) (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hBound : 7 * hX * s + 1 ≤ bound)
    (τ : E →+* T) (Z : Option ι → Matrix (Fin d) (Fin d) T) (hZ0 : Z none = 1)
    (hZ : ∀ l a b c, Commute (Z l a b) (τ c)) (hFixed : PreservesFullness τ Z fixed)
    (hFixedSize : 4 * hX * s ≤ fixed) (hα : Fintype.card α ≤ hX + hX)
    (C : Option ι → Matrix (Fin s × Fin hX) (Fin s × Fin hX) (Laur E))
    (C' : Option ι → Matrix (Fin s × α) (Fin s × α) (Laur E))
    (e : Fin hX) (u : Fin s → Laur E) (b : ℕ)
    (J : (Matrix (Fin s × Fin hX) (Fin s × Fin hX) (Laur D))ˣ)
    (A : (Matrix (Fin s × α) (Fin s × α) (Laur D))ˣ)
    (hJ : J.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (hA : A.val = evalDivisionPencil (mapL φ) C' (fun l => MNSeries.C (Y l)))
    (hDom : ∀ a : α, rowOrderDominates (leftSlice e (repeatRow (mapL φ ∘ u) * (J⁻¹).val))
      ((piScale b (repeatRow (mapL φ ∘ u) * (A⁻¹).val)).submatrix id (fun i => (i, a))))
    (P : (Matrix ((Fin s × Fin hX) × Fin d) ((Fin s × Fin hX) × Fin d) (Laur T))ˣ)
    (A₀ : (Matrix ((Fin s × α) × Fin d) ((Fin s × α) × Fin d) (Laur T))ˣ)
    (hP : P.val = letterTensorLaur τ C Z) (hA₀ : A₀.val = letterTensorLaur τ C' Z) :
    ∀ a : α, ∃ X : Matrix (α × Fin d) (Fin hX × Fin d) (Laur T), IsIntMat X ∧
      X * (rankKronR (h := d) ((repeatRow (α := Fin hX) u).map (mapL τ)) * (P⁻¹).val *
        rankKronR (h := d) ((rowPick (fun i : Fin s => (i, e)) :
          Matrix (Fin s) (Fin s × Fin hX) (Laur E)).transpose.map (mapL τ))) =
      rankKronR (h := d) ((piScale b (repeatRow (α := α) u)).map (mapL τ)) * (A₀⁻¹).val *
        rankKronR (h := d) ((rowPick (fun i : Fin s => (i, a)) :
          Matrix (Fin s) (Fin s × α) (Laur E)).transpose.map (mapL τ)) := by
  let uD := mapL φ ∘ u
  let F := leftSlice e (repeatRow uD * (J⁻¹).val)
  obtain ⟨r, I, L, H, hr, hRank, hH, hMin⟩ := exists_min_left_minor F
  obtain ⟨X, hXInt, hXeq, hRead⟩ := selectedLeftWitness b e uD J A I L H hH hRank hMin hDom
  have hXpos : 0 < hX := Nat.zero_lt_of_lt e.isLt
  have hSize := affineWitness_card_le hXpos hα hr
  have hTarget : Fintype.card (Fin s × α) ≤ 2 * hX * s := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_left s hα).trans_eq (by ring)
  have hModel : Fintype.card (((((Fin s × Fin hX) ⊕ (Fin s × α)) ⊕ Fin r) ⊕ (Fin s × Fin hX)) ⊕
      (Fin s × α)) + 1 ≤ bound := by
    simp only [Fintype.card_sum] at hSize ⊢
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm s, Nat.mul_assoc]
      at hSize hTarget hBound ⊢
    omega
  intro a
  obtain ⟨B, hB, hOut⟩ := hRead a
  let V := (rowPick I : Matrix (Fin r) (Fin hX) (Laur E)) * repeatRow u
  let R : Matrix (Fin s × Fin hX) (Fin r) (Laur E) := (rowPick (fun i => (L i, e))).transpose
  let S₀ : Matrix (Fin s × α) (Fin r) (Laur E) := (rowPick (fun i => (L i, a))).transpose
  let K : Matrix (Fin r) (Fin hX) (Laur E) := rowPick I
  let W := piScale b (repeatRow (α := α) u)
  let U₀ := repeatRow (α := Fin hX) u
  let V₀ : Matrix (Fin s × Fin hX) (Fin s) (Laur E) := (rowPick (fun i => (i, e))).transpose
  let U₁ := piScale b (repeatRow (α := α) u)
  let V₁ : Matrix (Fin s × α) (Fin s) (Laur E) := (rowPick (fun i => (i, a))).transpose
  have hB' : B.val = leftMinorWitnessSquare J.val A.val
      (V.map (mapL φ)) (R.map (mapL φ)) (S₀.map (mapL φ)) := by
    dsimp only [V, R, S₀]
    simp only [Matrix.map_mul, Matrix.transpose_map, rowPick_map, repeatRow_map]
    exact hB
  have hXO : leftMinorWitnessRows (W.map (mapL φ)) * (B⁻¹).val *
      leftMinorWitnessRead (K.map (mapL φ)) =
      X.submatrix id (fun i => (i, a)) := by
    dsimp only [K, W]
    simp only [rowPick_map, mapL_piScale_left, repeatRow_map]
    exact hOut.symm
  have hI : IsIntMat (leftMinorWitnessRows (W.map (mapL φ)) * (B⁻¹).val *
      leftMinorWitnessRead (K.map (mapL φ))) :=
    hXO.symm ▸ fun i j => hXInt i (j, a)
  have hF : U₀.map (mapL φ) * (J⁻¹).val * V₀.map (mapL φ) = F := by
    dsimp only [U₀, V₀]
    rw [repeatRow_map, Matrix.transpose_map, rowPick_map, mul_rowPick_transpose]
    rfl
  have hZ' : U₁.map (mapL φ) * (A⁻¹).val * V₁.map (mapL φ) =
      (piScale b (repeatRow uD * (A⁻¹).val)).submatrix id (fun i => (i, a)) := by
    dsimp only [U₁, V₁]
    rw [mapL_piScale_left, Matrix.transpose_map, rowPick_map, repeatRow_map, piScale_mul_left,
        piScale_mul_left,
      mul_rowPick_transpose]
    rfl
  have hEq : (leftMinorWitnessRows (W.map (mapL φ)) * (B⁻¹).val *
      leftMinorWitnessRead (K.map (mapL φ))) *
      (U₀.map (mapL φ) * (J⁻¹).val * V₀.map (mapL φ)) = U₁.map (mapL φ) * (A⁻¹).val *
          V₁.map (mapL φ) := by
    rw [hXO, hF, hZ', ← copyDiag_left_copy, hXeq]
  exact specializeLeftMinorFactor ρ φ ψ hφ Y hh hFull hModel τ Z hZ0 hZ hFixed
    (hSize.trans hFixedSize) C C' V R S₀ K W U₀ V₀ U₁ V₁ J A hJ hA B hB' hI hEq P A₀ hP hA₀

end Counting.FixedJoin
