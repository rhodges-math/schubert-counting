module

public import SchubertCounting.Paper.CountingFixedJoinWitnessDual
public import SchubertCounting.Paper.CountingJoinCongruenceCopies

/-! # The shared minimum minor for all left-witness blocks -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields MulOpposite

variable {D : Type} [DivisionRing D] {α : Type*} [Fintype α] [DecidableEq α]
  {s h r : ℕ}

private theorem piScale_mul {a c d : Type*} [Fintype c] (b : ℤ)
    (U : Matrix a c (Laur D)) (A : Matrix c d (Laur D)) :
    piScale b U * A = piScale b (U * A) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private theorem reverseLaur_rowPick {m n : Type*} [DecidableEq m] (I : n → m) :
    reverseLaur (rowPick I : Matrix n m (Laur D)) =
      (rowPick I : Matrix n m (Laur Dᵐᵒᵖ)).transpose := by
  refine Matrix.ext fun i j => ?_
  change laurOpp D (op (if I j = i then 1 else 0)) = if I j = i then 1 else 0
  split_ifs <;> simp

/-- The same selected minor solves all left blocks. Each block has the bordered
inverse representation with the corresponding target selector. -/
theorem selectedLeftWitness (b : ℕ) (e : Fin h) (u : Fin s → Laur D)
    (J : (Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur D))ˣ)
    (A : (Matrix (Fin s × α) (Fin s × α) (Laur D))ˣ)
    (I : Fin r → Fin h) (L : Fin r → Fin s) (H : (Matrix (Fin r) (Fin r) (Laur D))ˣ)
    (hH : H.val = (leftSlice e (repeatRow u * (J⁻¹).val)).submatrix I L)
    (hRank : rightRank (reverseLaur (leftSlice e (repeatRow u * (J⁻¹).val))) = r)
    (hMin : ∀ (I' : Fin r → Fin s) (L' : Fin r → Fin h),
      detOrder H.val ≤
          detOrder ((reverseLaur (leftSlice e (repeatRow u * (J⁻¹).val))).submatrix I' L'))
    (hDom : ∀ a : α, rowOrderDominates (leftSlice e (repeatRow u * (J⁻¹).val))
      ((piScale b (repeatRow u * (A⁻¹).val)).submatrix id (fun i => (i, a)))) :
    ∃ X : Matrix α (Fin h × α) (Laur D), IsIntMat X ∧
      X * copyDiag (leftSlice e (repeatRow u * (J⁻¹).val)) = piScale b (repeatRow u * (A⁻¹).val) ∧
      ∀ a : α, ∃ B : (Matrix (((Fin s × Fin h) ⊕ (Fin s × α)) ⊕ Fin r)
          (((Fin s × Fin h) ⊕ (Fin s × α)) ⊕ Fin r) (Laur D))ˣ,
        B.val = leftMinorWitnessSquare J.val A.val
          (rowPick I * repeatRow u) (rowPick (fun i => (L i, e))).transpose
          (rowPick (fun i => (L i, a))).transpose ∧
        X.submatrix id (fun i => (i, a)) =
          leftMinorWitnessRows (piScale b (repeatRow u)) * (B⁻¹).val *
              leftMinorWitnessRead (rowPick I) := by
  let F := leftSlice e (repeatRow u * (J⁻¹).val)
  let Z := piScale b (repeatRow u * (A⁻¹).val)
  let Z₀ (a : α) : Matrix α (Fin s) (Laur D) := Z.submatrix id (fun i => (i, a))
  let X₀ (a : α) : Matrix α (Fin h) (Laur D) := ((Z₀ a).submatrix id L * (H⁻¹).val) * rowPick I
  have hX (a : α) : IsIntMat (X₀ a) ∧ X₀ a * F = Z₀ a := by
    have hH' : (reverseLaurUnit H).val = (reverseLaur F).submatrix L I := by
      change reverseLaur H.val = _
      rw [hH]
      rfl
    have hMin' (I' : Fin r → Fin s) (L' : Fin r → Fin h) :
        detOrder (reverseLaurUnit H).val ≤ detOrder ((reverseLaur F).submatrix I' L') := by
      change detOrder (reverseLaur H.val) ≤ _
      rw [detOrder_reverseLaur]
      exact hMin I' L'
    have hr := minor_integral_witness (reverseLaur F) (reverseLaur (Z₀ a)) L I
      (reverseLaurUnit H) hH' hRank hMin' (hDom a).reverseLaur
    have he : reverseLaur (X₀ a) =
        (rowPick I).transpose *
            (((reverseLaurUnit H)⁻¹).val * (reverseLaur (Z₀ a)).submatrix L id) := by
      simp only [X₀, reverseLaur_mul, reverseLaur_rowPick]
      rfl
    refine ⟨(reverseLaur_int _).mp (he.symm ▸ hr.1), reverseLaur_injective ?_⟩
    rw [reverseLaur_mul, he]
    exact hr.2
  let X : Matrix α (Fin h × α) (Laur D) := Matrix.of fun i j => X₀ j.2 i j.1
  refine ⟨X, fun i j => (hX j.2).1 i j.1, ?_, ?_⟩
  · refine Matrix.ext fun i ⟨j, a⟩ => ?_
    have he := congrArg (fun M : Matrix α (Fin s) (Laur D) => M i j) (hX a).2
    simpa [X, Z₀, copyDiag, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite] using he
  · intro a
    let V : Matrix (Fin r) (Fin s × Fin h) (Laur D) := rowPick I * repeatRow u
    let R : Matrix (Fin s × Fin h) (Fin r) (Laur D) := (rowPick (fun i => (L i, e))).transpose
    let S : Matrix (Fin s × α) (Fin r) (Laur D) := (rowPick (fun i => (L i, a))).transpose
    let W : Matrix α (Fin s × α) (Laur D) := piScale b (repeatRow u)
    have hH' : H.val = V * (J⁻¹).val * R := by
      change H.val = (rowPick I * repeatRow u) * (J⁻¹).val * R
      rw [Matrix.mul_assoc (rowPick I) (repeatRow u), mul_rowPick_transpose, rowPick_mul]
      exact hH
    obtain ⟨B, hB⟩ := isUnit_leftMinorWitnessSquare J A V R S H hH'
    refine ⟨B, hB, ?_⟩
    have hZ : W * (A⁻¹).val * S = (Z₀ a).submatrix id L := by
      change piScale b (repeatRow u) * (A⁻¹).val * (rowPick (fun i => (L i, a))).transpose = _
      rw [piScale_mul, mul_rowPick_transpose]
      rfl
    change X₀ a = leftMinorWitnessRows W * (B⁻¹).val * leftMinorWitnessRead (rowPick I)
    rw [leftMinorWitnessSquare_readback J A V R S H hH' B hB, hZ]

end Counting.FixedJoin
